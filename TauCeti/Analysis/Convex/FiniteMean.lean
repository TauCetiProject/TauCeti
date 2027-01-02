/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Field
import Mathlib.Tactic.Module
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.BigOperators.Finset.SquaredDeviation

/-!
# The mean of a finite family of vectors

The mean `m = (card ι)⁻¹ • ∑ i, z i` of a finite family `z : ι → E` in a vector space over a field
`R` is its center of mass with equal weights, `Finset.univ.centerMass (fun _ ↦ 1) z`. Through total
inversion, the mean is `0` whenever `card ι` is `0` in `R`, in particular for the empty family. When
`card ι` is not `0` in `R`, for instance for a nonempty family in characteristic zero, this is the
affine `Finset.centroid`, which has no canonical value on the empty family. Mathlib's average
`Finset.expect` needs a `ℚ≥0`-module structure, which a vector space over a general field, such
as an inner product space over `ℝ` or `ℂ`, does not carry as an instance.

Over a field of characteristic zero, this file records the identities of descriptive statistics
used for sample means and scatter operators: the sum of a family is its size times its mean, the
deviations `zᵢ - m` sum to zero (also when each member is centred at the mean of its group), the
means of the fibres of a map weighted by the fibre sizes sum to `card ι • m`, for a scalar family
the squared deviations from `m` sum to the squared deviations from any point `c` less
`card ι (m - c)²`, linear and affine maps commute with the mean (linear maps unconditionally, and
affine maps and constant shifts on nonempty families), and appending a point `y` to a family of `n`
points moves the mean by `(n + 1)⁻¹ (y - m)`, including for `n = 0`.

The sample variance of a scalar family `x : ι → R` is `s² = (r - 1)⁻¹ ∑ᵢ (x i - m)²`, where `r`
is the number of samples and `m` the mean. Through total inversion it is `0` for `r ≤ 1`. Over a
field of characteristic zero it equals `r / (r - 1)` times the mean of the squares less the square
of the mean. Its unbiasedness and strong consistency are proved in
`TauCeti.Probability.Moments.Sample.Variance`.

For real families, the square of the mean is at most the mean of the squares (Jensen's
inequality).

## Main declarations

* `TauCeti.finiteMean`: the mean of a finite family.
* `TauCeti.finiteMean_add` and `TauCeti.map_finiteMean`: additivity and commutation with `R`-linear
  maps.
* `TauCeti.finiteMean_of_isEmpty`: the mean of the empty family is `0`.
* `TauCeti.finiteMean_sub_mul_sub`, `TauCeti.inv_mul_sum_range_sub_mul_sub`: the empirical
  covariance of two scalar families, and of the first terms of two sequences.
* `TauCeti.inv_mul_sum_range_const_add_const_mul`: the mean of the first `n` terms of a scalar
  sequence commutes with affine maps, if `n` is not `0` in the field.
* `TauCeti.sum_eq_card_smul_finiteMean`: `∑ i, z i = card ι • m`.
* `TauCeti.sum_sub_finiteMean`: `∑ i, (z i - m) = 0`.
* `TauCeti.finiteMean_sub_finiteMean_fiber`: a family centred at the means of its groups has
  mean zero.
* `TauCeti.sum_card_smul_finiteMean_fiber`: the sizes of the fibres of a map times their means
  sum to `card ι • m`.
* `TauCeti.sum_sub_finiteMean_sq`: `∑ i, (z i - m) ^ 2 = ∑ i, (z i - c) ^ 2 - card ι * (m - c) ^ 2`
  for a scalar family.
* `TauCeti.finiteMean_const`, `TauCeti.finiteMean_const_add`, `TauCeti.finiteMean_add_const`,
  `TauCeti.finiteMean_sub_const`, and `AffineMap.map_finiteMean`: constant, translation, and
  affine-map transport of the mean of a nonempty family.
* `TauCeti.finiteMean_snoc`: the mean after appending a point.
* `TauCeti.sampleVariance`: the sample variance with divisor `r - 1`.
* `TauCeti.continuous_sampleVariance`: continuity over a topological field.
* `TauCeti.sampleVariance_nonneg`: nonnegativity over an ordered field.
* `TauCeti.card_sub_one_mul_sampleVariance`: the sum of the squared deviations from the mean.
* `TauCeti.sampleVariance_eq_mul_finiteMean_sub`: `s² = r / (r - 1) (mean of x² - m²)`.
* `TauCeti.sq_finiteMean_le`: `m² ≤` the mean of the squares, over an ordered field.
* `TauCeti.tendsto_sampleVariance_of_tendsto`: the sample variances along a sequence converge
  once the sample means of the terms and of their squares converge.

## References

* S. Asmussen and P. W. Glynn, *Stochastic Simulation: Algorithms and Analysis*, Springer, 2007,
  §III.1, (1.3), p. 69, and Exercise 1.1, p. 71 (the sample variance).

The definition of the sample variance follows `NASC/MonteCarlo/Sampling.lean`
(`sampleVariance`) of the project https://github.com/bjbraams/lean-NASC.
-/

public section

open Finset

namespace TauCeti

variable {R E ι : Type*} [Field R] [AddCommGroup E] [Module R E] [Fintype ι]

variable (R) in
/-- The mean `(card ι)⁻¹ • ∑ i, z i` of a finite family `z` of vectors: its center of mass with
equal weights. The mean of the empty family is `0`. -/
noncomputable def finiteMean (z : ι → E) : E :=
  univ.centerMass (fun _ ↦ (1 : R)) z

theorem finiteMean_def (z : ι → E) : finiteMean R z = univ.centerMass (fun _ ↦ (1 : R)) z :=
  (rfl)

theorem finiteMean_eq_inv_smul_sum (z : ι → E) :
    finiteMean R z = (Fintype.card ι : R)⁻¹ • ∑ i, z i := by
  simp [finiteMean_def, centerMass]

/-- Replacing the member `z i` of a finite family by `w` changes its mean by
`(card ι)⁻¹ • (w - z i)`. -/
theorem finiteMean_update_sub [DecidableEq ι] (z : ι → E) (i : ι) (w : E) :
    finiteMean R (Function.update z i w) - finiteMean R z =
      (Fintype.card ι : R)⁻¹ • (w - z i) := by
  rw [finiteMean_eq_inv_smul_sum, finiteMean_eq_inv_smul_sum, ← smul_sub,
    sum_update_of_mem (mem_univ i),
    sum_eq_add_sum_sdiff_singleton_of_mem (f := z) (mem_univ i), add_sub_add_right_eq_sub]

/-- Taking the mean commutes with a finite sum of families. -/
theorem finiteMean_sum {κ : Type*} (f : ι → κ → E) (s : Finset κ) :
    finiteMean R (fun i ↦ ∑ j ∈ s, f i j) = ∑ j ∈ s, finiteMean R (fun i ↦ f i j) := by
  simp only [finiteMean_eq_inv_smul_sum]
  rw [sum_comm, smul_sum]

/-- The two finite means of a doubly indexed family can be interchanged. -/
theorem finiteMean_comm {κ : Type*} [Fintype κ] (f : ι → κ → E) :
    finiteMean R (fun i ↦ finiteMean R (f i)) =
      finiteMean R (fun j ↦ finiteMean R (fun i ↦ f i j)) := by
  simp only [finiteMean_eq_inv_smul_sum, smul_sum]
  rw [sum_comm]
  simp only [smul_comm (Fintype.card ι : R)⁻¹ (Fintype.card κ : R)⁻¹]

/-- Reindexing a finite family by an equivalence preserves its mean. -/
theorem finiteMean_comp_equiv {κ : Type*} [Fintype κ] (f : κ → E) (e : ι ≃ κ) :
    finiteMean R (fun i ↦ f (e i)) = finiteMean R f := by
  simp only [finiteMean_eq_inv_smul_sum, Fintype.card_congr e, e.sum_comp]

/-- Taking the finite mean is additive in the family. -/
theorem finiteMean_add (f g : ι → E) :
    finiteMean R (fun i ↦ f i + g i) = finiteMean R f + finiteMean R g := by
  simp only [finiteMean_eq_inv_smul_sum, sum_add_distrib, smul_add]

/-- Applying an `R`-linear map commutes with taking the finite mean. -/
theorem map_finiteMean {F G : Type*} [AddCommGroup F] [Module R F] [FunLike G E F]
    [LinearMapClass G R E F] (L : G) (z : ι → E) :
    L (finiteMean R z) = finiteMean R (fun i ↦ L (z i)) := by
  rw [finiteMean_eq_inv_smul_sum, finiteMean_eq_inv_smul_sum, map_smul, map_sum]

/-- The finite mean of a scalar family is monotone in its entries. -/
@[gcongr]
theorem finiteMean_mono [LinearOrder R] [IsStrictOrderedRing R] {f g : ι → R}
    (h : ∀ i, f i ≤ g i) : finiteMean R f ≤ finiteMean R g := by
  simp only [finiteMean_eq_inv_smul_sum, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ h i) (by positivity)

/-- The finite mean is continuous in the input family. -/
@[fun_prop]
theorem continuous_finiteMean [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul R E] :
    Continuous (finiteMean R : (ι → E) → E) := by
  have h : Continuous (fun z : ι → E ↦ (Fintype.card ι : R)⁻¹ • ∑ i, z i) := by fun_prop
  simpa only [← finiteMean_eq_inv_smul_sum] using h

/-- The mean of the empty family is `0`. -/
@[simp]
theorem finiteMean_of_isEmpty [IsEmpty ι] (z : ι → E) : finiteMean R z = 0 := by
  simp [finiteMean_eq_inv_smul_sum]

/-- Centering two scalar families subtracts the product of their means from their mean
product. This also holds for an empty family, and in arbitrary characteristic. -/
theorem finiteMean_sub_mul_sub (f g : ι → R) :
    finiteMean R (fun i ↦ (f i - finiteMean R f) * (g i - finiteMean R g)) =
      finiteMean R (fun i ↦ f i * g i) - finiteMean R f * finiteMean R g := by
  classical
  by_cases hN : (Fintype.card ι : R) = 0
  · simp [finiteMean_eq_inv_smul_sum, hN]
  simp only [finiteMean_eq_inv_smul_sum, smul_eq_mul, sub_mul, mul_sub,
    sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- `TauCeti.finiteMean_sub_mul_sub` for the first `n` terms of two scalar sequences: their
empirical covariance is the mean of the products minus the product of the means. -/
theorem inv_mul_sum_range_sub_mul_sub (a b : ℕ → R) (n : ℕ) :
    (n : R)⁻¹ * ∑ i ∈ range n, (a i - (n : R)⁻¹ * ∑ k ∈ range n, a k) *
        (b i - (n : R)⁻¹ * ∑ k ∈ range n, b k) =
      (n : R)⁻¹ * ∑ i ∈ range n, a i * b i -
        ((n : R)⁻¹ * ∑ k ∈ range n, a k) * ((n : R)⁻¹ * ∑ k ∈ range n, b k) := by
  simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, sum_range] using
    finiteMean_sub_mul_sub (R := R) (fun i : Fin n ↦ a i) fun i ↦ b i

/-- The mean of the first `n` terms of a scalar sequence commutes with the affine map
`x ↦ a + b * x`, if `n` is not `0` in the field. -/
theorem inv_mul_sum_range_const_add_const_mul (a b : R) (u : ℕ → R) {n : ℕ} (hn : (n : R) ≠ 0) :
    (n : R)⁻¹ * ∑ k ∈ range n, (a + b * u k) = a + b * ((n : R)⁻¹ * ∑ k ∈ range n, u k) := by
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  field_simp

/-- The sample variance `(r - 1)⁻¹ ∑ᵢ (x i - m)²` of a finite family `x`, with `r` the number of
samples and `m = TauCeti.finiteMean R x` the sample mean. It is `0` for `r ≤ 1`. -/
noncomputable def sampleVariance (x : ι → R) : R :=
  ((Fintype.card ι : R) - 1)⁻¹ * ∑ i, (x i - finiteMean R x) ^ 2

/-- The defining formula of `TauCeti.sampleVariance`. -/
theorem sampleVariance_def (x : ι → R) :
    sampleVariance x = ((Fintype.card ι : R) - 1)⁻¹ * ∑ i, (x i - finiteMean R x) ^ 2 :=
  (rfl)

/-- The sample variance is continuous in the sample. -/
@[fun_prop]
theorem continuous_sampleVariance [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (sampleVariance : (ι → R) → R) := by
  have h : Continuous fun x : ι → R ↦
      ((Fintype.card ι : R) - 1)⁻¹ * ∑ i, (x i - finiteMean R x) ^ 2 := by fun_prop
  simpa only [← sampleVariance_def] using h

/-- The sample variance of at most one sample is `0`. -/
@[simp]
theorem sampleVariance_of_subsingleton [Subsingleton ι] (x : ι → R) : sampleVariance x = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Fintype.card_le_one_iff_subsingleton.2 ‹_›) with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h
    simp [sampleVariance_def]
  · simp [sampleVariance_def, h]

/-- A constant family has sample variance `0`. -/
@[simp]
theorem sampleVariance_const (c : R) : sampleVariance (fun _ : ι ↦ c) = 0 := by
  by_cases h : (Fintype.card ι : R) = 0
  · simp [sampleVariance_def, h]
  · simp [sampleVariance_def, finiteMean_eq_inv_smul_sum, h]

/-- The sample variance is nonnegative. -/
theorem sampleVariance_nonneg [LinearOrder R] [IsStrictOrderedRing R] (x : ι → R) :
    0 ≤ sampleVariance x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  refine mul_nonneg (inv_nonneg.2 (sub_nonneg.2 ?_)) (sum_nonneg fun i _ ↦ sq_nonneg _)
  exact_mod_cast Fintype.card_pos

/-- Jensen's inequality for the square: the square of the mean is at most the mean of the squares.
For an empty sample both are `0`. -/
theorem sq_finiteMean_le [LinearOrder R] [IsStrictOrderedRing R] (x : ι → R) :
    finiteMean R x ^ 2 ≤ finiteMean R fun i ↦ x i ^ 2 := by
  simpa only [finiteMean_eq_inv_smul_sum, smul_eq_mul, inv_mul_eq_div, Finset.card_univ] using
    (sum_div_card_sq_le_sum_sq_div_card (s := Finset.univ) (f := x))

variable [CharZero R]

/-- The sum of a finite family is its size times its mean. -/
theorem sum_eq_card_smul_finiteMean (z : ι → E) :
    ∑ i, z i = (Fintype.card ι : R) • finiteMean R z := by
  rcases isEmpty_or_nonempty ι <;> simp [finiteMean_eq_inv_smul_sum]

/-- The deviations of a finite family from its mean sum to zero. -/
theorem sum_sub_finiteMean (z : ι → E) : ∑ i, (z i - finiteMean R z) = 0 := by
  simp [← Nat.cast_smul_eq_nsmul R, ← sum_eq_card_smul_finiteMean]

/-- A family centred at the means of its groups, the fibres of a map `g`, has mean zero: each
member `z i` is replaced by its deviation from the mean of the group `{j | g j = g i}`. -/
theorem finiteMean_sub_finiteMean_fiber {κ : Type*} [DecidableEq κ] (g : ι → κ) (z : ι → E) :
    finiteMean R (fun i ↦ z i - finiteMean R fun j : {j // g j = g i} ↦ z j) = 0 := by
  rw [finiteMean_eq_inv_smul_sum, sum_eq_sum_image_fiber g]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun k _ ↦ ?_)
  calc ∑ i : {i // g i = k}, (z i - finiteMean R fun j : {j // g j = g i} ↦ z j)
      = ∑ i : {i // g i = k}, (z i - finiteMean R fun j : {j // g j = k} ↦ z j) :=
        sum_congr rfl fun i _ ↦ by rw [i.property]
    _ = 0 := sum_sub_finiteMean _

/-- **The mean is the weighted mean of the group means.** Splitting a finite family into the
fibres of a map `g`, the sizes of the fibres times their means add up to the size of the family
times its mean. Empty fibres contribute `0`. -/
theorem sum_card_smul_finiteMean_fiber {κ : Type*} [Fintype κ] [DecidableEq κ] (g : ι → κ)
    (z : ι → E) :
    ∑ k, (Fintype.card {i // g i = k} : R) • finiteMean R (fun i : {i // g i = k} ↦ z i) =
      (Fintype.card ι : R) • finiteMean R z := by
  simp_rw [← sum_eq_card_smul_finiteMean (R := R)]
  exact Fintype.sum_fiberwise g z

/-- **König–Huygens for a scalar family.** The sum of the squared deviations of a finite family
from its mean is the sum of its squared deviations from any point `c`, less the size of the family
times the squared deviation of the mean from `c`. This is `Finset.sum_sq_sub_mean` for the mean
`TauCeti.finiteMean`. -/
theorem sum_sub_finiteMean_sq (z : ι → R) (c : R) :
    ∑ i, (z i - finiteMean R z) ^ 2 =
      ∑ i, (z i - c) ^ 2 - Fintype.card ι * (finiteMean R z - c) ^ 2 := by
  rw [Finset.sum_sq_sub_mean univ z c, finiteMean_eq_inv_smul_sum, smul_eq_mul, inv_mul_eq_div,
    card_univ]
  ring

/-- The mean of a nonempty constant family is that constant. -/
@[simp]
theorem finiteMean_const [Nonempty ι] (c : E) : finiteMean R (fun _ : ι ↦ c) = c := by
  simp [finiteMean_eq_inv_smul_sum, ← Nat.cast_smul_eq_nsmul R, smul_smul]

/-- Adding a constant on the left to every member of a nonempty family adds it to the mean. -/
theorem finiteMean_const_add [Nonempty ι] (c : E) (z : ι → E) :
    finiteMean R (fun i ↦ c + z i) = c + finiteMean R z := by
  rw [finiteMean_add, finiteMean_const]

/-- Adding a constant on the right to every member of a nonempty family adds it to the mean. -/
theorem finiteMean_add_const [Nonempty ι] (z : ι → E) (c : E) :
    finiteMean R (fun i ↦ z i + c) = finiteMean R z + c := by
  rw [finiteMean_add, finiteMean_const]

/-- Subtracting a constant from every member of a nonempty family subtracts it from the mean. -/
theorem finiteMean_sub_const [Nonempty ι] (z : ι → E) (c : E) :
    finiteMean R (fun i ↦ z i - c) = finiteMean R z - c := by
  simp [finiteMean_eq_inv_smul_sum, sum_sub_distrib, smul_sub, ← Nat.cast_smul_eq_nsmul R,
    smul_smul]

/-- **Appending a point.** Appending `y` to a family `z` of `n` points with mean `m` moves the
mean by `(n + 1)⁻¹ • (y - m)`. For `n = 0` this says that the mean of the single point `y` is
`y`. -/
theorem finiteMean_snoc {n : ℕ} (z : Fin n → E) (y : E) :
    finiteMean R (Fin.snoc z y : Fin (n + 1) → E) =
      finiteMean R z + ((n : R) + 1)⁻¹ • (y - finiteMean R z) := by
  rw [finiteMean_eq_inv_smul_sum, Fintype.card_fin, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [sum_eq_card_smul_finiteMean (R := R), Fintype.card_fin]
  match_scalars <;> field

/-- `r - 1` times the sample variance of `r` samples is the sum of the squared deviations from the
sample mean; for `r = 1` both sides are `0`. -/
theorem card_sub_one_mul_sampleVariance (x : ι → R) :
    ((Fintype.card ι : R) - 1) * sampleVariance x = ∑ i, (x i - finiteMean R x) ^ 2 := by
  by_cases h : Fintype.card ι = 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h.le
    obtain ⟨a⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    simp [Fintype.sum_subsingleton _ a, finiteMean_eq_inv_smul_sum, h]
  have h' : (Fintype.card ι : R) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
  rw [sampleVariance_def, ← mul_assoc, mul_inv_cancel₀ h', one_mul]

/-- The sample variance of `r` samples is `r / (r - 1)` times the mean of the squares less the
square of the sample mean. -/
theorem sampleVariance_eq_mul_finiteMean_sub (x : ι → R) :
    sampleVariance x = (Fintype.card ι : R) / ((Fintype.card ι : R) - 1) *
      (finiteMean R (fun i ↦ x i ^ 2) - finiteMean R x ^ 2) := by
  have h := finiteMean_sub_mul_sub x x
  rw [sampleVariance_def, sum_eq_card_smul_finiteMean (R := R) fun i ↦ (x i - finiteMean R x) ^ 2,
    smul_eq_mul]
  simp only [sq, h]
  ring

open Filter Topology in
/-- **Sample variances along a sequence.** If the sample means of `z` and of `z ^ 2` over the
first `n` terms converge to `a` and `b`, the sample variances of the first `n` terms converge
to `b - a ^ 2`. -/
theorem tendsto_sampleVariance_of_tendsto {z : ℕ → ℝ} {a b : ℝ}
    (h1 : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ z j)) atTop (𝓝 a))
    (h2 : Tendsto (fun n : ℕ ↦ finiteMean ℝ (fun j : Fin n ↦ z j ^ 2)) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ sampleVariance (fun j : Fin n ↦ z j)) atTop (𝓝 (b - a ^ 2)) := by
  have hfactor : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    simpa only [← sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)
  simpa only [sampleVariance_eq_mul_finiteMean_sub, Fintype.card_fin, one_mul] using
    hfactor.mul (h2.sub (h1.pow 2))

end TauCeti

/-- Applying an affine map commutes with taking the finite mean of a nonempty family. -/
theorem AffineMap.map_finiteMean {R E F ι : Type*} [Field R] [CharZero R] [AddCommGroup E]
    [Module R E] [AddCommGroup F] [Module R F] [Fintype ι] [Nonempty ι] (f : E →ᵃ[R] F)
    (z : ι → E) :
    f (TauCeti.finiteMean R z) = TauCeti.finiteMean R (fun i ↦ f (z i)) := by
  have hdecomp (x : E) : f x = f.linear x + f 0 := by
    simpa [vadd_eq_add] using congrFun f.decomp x
  rw [hdecomp (TauCeti.finiteMean R z), TauCeti.map_finiteMean, ← TauCeti.finiteMean_add_const]
  exact congrArg (TauCeti.finiteMean R) (funext fun i ↦ (hdecomp (z i)).symm)

/-- Jensen's inequality for the mean of a nonempty finite family in a convex set. -/
theorem ConvexOn.map_finiteMean_le {R E F ι : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup E] [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] [Module R E] [Module R F] [IsStrictOrderedModule R F]
    [Fintype ι] [Nonempty ι] {s : Set E} {Φ : E → F} (hΦ : ConvexOn R s Φ)
    {z : ι → E} (hz : ∀ i, z i ∈ s) :
    Φ (TauCeti.finiteMean R z) ≤ TauCeti.finiteMean R (Φ ∘ z) := by
  simp only [TauCeti.finiteMean_def]
  exact hΦ.map_centerMass_le (t := univ) (w := fun _ ↦ (1 : R))
    (fun _ _ ↦ zero_le_one) (by simpa using (Fintype.card_pos : 0 < Fintype.card ι))
    (fun i _ ↦ hz i)
