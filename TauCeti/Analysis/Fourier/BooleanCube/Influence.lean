/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Plancherel
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.Analysis.Fourier.BooleanCube.DegreeOne
import TauCeti.Data.ZMod.Two

/-!
# Influences and the Poincaré inequality on the Boolean cube

For a real function `f` on a finite Boolean cube `ι → ZMod 2`, the *influence* of a coordinate `i`
is the mean square of the discrete directional Laplacian `x ↦ (f x - f (x + Pi.single i 1)) / 2`,
and the *total influence* is the sum of the influences over all coordinates. For a sign-valued
function (`f x = ±1`), the influence of `i` is the probability that flipping coordinate `i` changes
the value of `f`.

The *derivative* `cubeDeriv i f` in direction `i` of a function `f` with values in a real vector
space is half the difference between the values of `f` with coordinate `i` set to `0` and to `1`.
It is linear in `f`, and it is the directional Laplacian multiplied by the coordinate function
`walsh {i}`, so it shifts the Walsh expansion: its coefficient at `S` is
`walshCoeff f (insert i S)` when `i ∉ S`. For a real function, its mean square is the influence of
`i`, and for a sign-valued function it takes values in `{0, 1, -1}`, so its mean absolute value is
the influence as well.

The directional Laplacian projects the Walsh expansion onto the sets containing `i`. Parseval's
identity therefore gives the spectral formulas for individual and total influences, from which the
Poincaré inequality `variance f ≤ totalInfluence f` and its equality characterization (degree at
most one) follow immediately.

## Main definitions

* `TauCeti.influence i f`: the influence `𝔼 x, ((f x - f (x + Pi.single i 1)) / 2) ^ 2` of
  coordinate `i` on `f`.
* `TauCeti.totalInfluence f`: the sum `∑ i, influence i f` of the influences of all coordinates.
* `TauCeti.cubeDeriv i f`: the derivative
  `x ↦ (2 : ℝ)⁻¹ • (f (Function.update x i 0) - f (Function.update x i 1))` of `f` in
  direction `i`.

## Main results

* `TauCeti.influence_eq_dens_ne`: for a sign-valued function, `influence i f` is the density of the
  points where flipping coordinate `i` changes `f`.
* `TauCeti.influence_eq_two_mul_dens`: for a sign-valued function, `influence i f` is twice the
  density of the points where `f = -1` and flipping coordinate `i` gives `1`.
* `TauCeti.expect_mul_sub_add_single_div_two_eq_influence`: the inner product of `f` with its
  directional Laplacian equals its influence.
* `TauCeti.influence_eq_sum_sq_walshCoeff`: the spectral formula
  `influence i f = ∑ S with i ∈ S, walshCoeff f S ^ 2`.
* `TauCeti.totalInfluence_eq_sum_card_mul_sq`, `TauCeti.totalInfluence_eq_sum_nonempty`: the
  spectral formula `totalInfluence f = ∑ S, S.card * walshCoeff f S ^ 2`, also as a sum over the
  nonempty sets.
* `TauCeti.cubeDeriv_eq_walsh_smul`: the derivative is `walsh {i}` times the directional
  Laplacian.
* `TauCeti.walshCoeff_cubeDeriv`: the coefficient of `cubeDeriv i f` at `S` is
  `walshCoeff f (insert i S)` if `i ∉ S` and `0` otherwise.
* `TauCeti.expect_cubeDeriv_sq`, `TauCeti.expect_abs_cubeDeriv`: the mean square of
  `cubeDeriv i f` is `influence i f`, and so is its mean absolute value for a sign-valued `f`.
* `TauCeti.influence_le_variance`: every coordinate's influence is at most `variance f`.
* `TauCeti.mul_variance_le_totalInfluence`: if `walshCoeff f S = 0` for all `0 < S.card < k`, then
  `k * variance f ≤ totalInfluence f`.
* `TauCeti.sum_lt_card_sq_walshCoeff_le_totalInfluence_div`: the squared Walsh coefficients on the
  sets of size greater than `k` add up to at most `totalInfluence f / (k + 1)`.
* `TauCeti.variance_le_totalInfluence`: the Poincaré inequality `variance f ≤ totalInfluence f`.
* `TauCeti.variance_eq_totalInfluence_iff`: equality holds if and only if `walshCoeff f S = 0`
  whenever `2 ≤ S.card`.
* `TauCeti.variance_eq_totalInfluence_iff_of_sign`: among sign-valued functions, equality holds
  precisely for the constant signs and the signed coordinate functions.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Chapter 2: Definitions 2.13, 2.16 and 2.17, Theorems 2.20 and 2.38,
  Proposition 2.26, Section 2.3 (Poincaré Inequality), Exercise 2.8.
* C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*,
  Cambridge University Press, 2014 (arXiv:1102.5761), Theorem I.1.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Influences and total influence -/

/-- The **influence** of coordinate `i` on `f`: the mean square of half the change of `f` when
coordinate `i` is flipped. For a sign-valued function it is the probability that flipping
coordinate `i` changes the value. -/
noncomputable def influence (i : ι) (f : (ι → ZMod 2) → ℝ) : ℝ :=
  𝔼 x, ((f x - f (x + Pi.single i 1)) / 2) ^ 2

lemma influence_def (i : ι) (f : (ι → ZMod 2) → ℝ) :
    influence i f = 𝔼 x, ((f x - f (x + Pi.single i 1)) / 2) ^ 2 := (rfl)

lemma influence_nonneg (i : ι) (f : (ι → ZMod 2) → ℝ) : 0 ≤ influence i f :=
  expect_nonneg fun _ _ ↦ sq_nonneg _

/-- A coordinate has zero influence exactly when flipping it leaves the function unchanged. -/
lemma influence_eq_zero_iff (i : ι) (f : (ι → ZMod 2) → ℝ) :
    influence i f = 0 ↔ ∀ x, f (x + Pi.single i 1) = f x := by
  rw [influence_def, expect_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [mem_univ, forall_const, sq_eq_zero_iff, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, or_false, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

@[simp] lemma influence_zero (i : ι) : influence i (0 : (ι → ZMod 2) → ℝ) = 0 := by
  simp [influence_def]

@[simp] lemma influence_const (i : ι) (c : ℝ) : influence i (fun _ ↦ c) = 0 := by
  simp [influence_def]

@[simp] lemma influence_neg (i : ι) (f : (ι → ZMod 2) → ℝ) : influence i (-f) = influence i f := by
  simp only [influence_def, Pi.neg_apply]
  exact expect_congr rfl fun _ _ ↦ by ring

@[simp] lemma influence_smul (i : ι) (c : ℝ) (f : (ι → ZMod 2) → ℝ) :
    influence i (c • f) = c ^ 2 * influence i f := by
  simp only [influence_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_div_assoc, mul_pow,
    ← mul_expect]

/-- The influence of coordinate `i` on the Walsh character `walsh S` is `1` if `i ∈ S` and `0`
otherwise. -/
@[simp] lemma influence_walsh (i : ι) (S : Finset ι) :
    influence i (walsh S) = if i ∈ S then 1 else 0 := by
  simp only [influence_def, walsh_add, walsh_single_one]
  split_ifs <;> simp [sub_neg_eq_add, ← two_mul]

/-- The **total influence** of `f`: the sum of the influences of all coordinates. -/
noncomputable def totalInfluence (f : (ι → ZMod 2) → ℝ) : ℝ :=
  ∑ i, influence i f

lemma totalInfluence_def (f : (ι → ZMod 2) → ℝ) : totalInfluence f = ∑ i, influence i f := (rfl)

lemma totalInfluence_nonneg (f : (ι → ZMod 2) → ℝ) : 0 ≤ totalInfluence f :=
  sum_nonneg fun i _ ↦ influence_nonneg i f

/-- Total influence vanishes exactly when every coordinate influence vanishes. -/
lemma totalInfluence_eq_zero_iff (f : (ι → ZMod 2) → ℝ) :
    totalInfluence f = 0 ↔ ∀ i, influence i f = 0 := by
  rw [totalInfluence_def, sum_eq_zero_iff_of_nonneg (fun i _ ↦ influence_nonneg i f)]
  simp

@[simp] lemma totalInfluence_zero : totalInfluence (0 : (ι → ZMod 2) → ℝ) = 0 := by
  simp [totalInfluence_def]

@[simp] lemma totalInfluence_const (c : ℝ) : totalInfluence (fun _ : ι → ZMod 2 ↦ c) = 0 := by
  simp [totalInfluence_def]

@[simp] lemma totalInfluence_neg (f : (ι → ZMod 2) → ℝ) :
    totalInfluence (-f) = totalInfluence f := by
  simp [totalInfluence_def]

@[simp] lemma totalInfluence_smul (c : ℝ) (f : (ι → ZMod 2) → ℝ) :
    totalInfluence (c • f) = c ^ 2 * totalInfluence f := by
  simp [totalInfluence_def, mul_sum]

/-- The total influence of a Walsh character `walsh S` is `S.card`. -/
@[simp] lemma totalInfluence_walsh (S : Finset ι) : totalInfluence (walsh S) = S.card := by
  simp [totalInfluence_def]

/-- For a sign-valued function, the influence of coordinate `i` is the density of the points where
flipping coordinate `i` changes the value of `f`. -/
theorem influence_eq_dens_ne (i : ι) {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    influence i f = (({x | f x ≠ f (x + Pi.single i 1)} : Finset (ι → ZMod 2)).dens : ℝ) := by
  set s : Finset (ι → ZMod 2) := {x | f x ≠ f (x + Pi.single i 1)}
  rw [influence_def, ← expect_indicator_one s]
  refine expect_congr rfl fun x _ ↦ ?_
  rcases hf x with hx | hx <;> rcases hf (x + Pi.single i 1) with hx' | hx' <;>
    norm_num [s, Set.indicator_apply, hx, hx']

/-- For a sign-valued function, the influence of coordinate `i` is twice the density of the points
where `f = -1` and flipping coordinate `i` gives the value `1`. -/
theorem influence_eq_two_mul_dens (i : ι) {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    influence i f =
      2 * (({x | f x = -1 ∧ f (x + Pi.single i 1) = 1} : Finset (ι → ZMod 2)).dens : ℝ) := by
  rw [influence_eq_dens_ne i hf]
  set e : ι → ZMod 2 := Pi.single i 1
  have he (x : ι → ZMod 2) : x + e + e = x := by
    have h : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [add_assoc, show e + e = 0 from funext fun _ ↦ h _, add_zero]
  have hsplit : ({x | f x ≠ f (x + e)} : Finset (ι → ZMod 2)) =
      ({x | f x = -1 ∧ f (x + e) = 1} : Finset (ι → ZMod 2)) ∪
        ({x | f x = 1 ∧ f (x + e) = -1} : Finset (ι → ZMod 2)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union]
    rcases hf x with h | h <;> rcases hf (x + e) with h' | h' <;> norm_num [h, h']
  have hdisj : Disjoint ({x | f x = -1 ∧ f (x + e) = 1} : Finset (ι → ZMod 2))
      ({x | f x = 1 ∧ f (x + e) = -1} : Finset (ι → ZMod 2)) := by
    refine disjoint_filter.2 fun x _ h h' ↦ ?_
    linarith [h.1, h'.1]
  have hcard : #({x | f x = 1 ∧ f (x + e) = -1} : Finset (ι → ZMod 2)) =
      #({x | f x = -1 ∧ f (x + e) = 1} : Finset (ι → ZMod 2)) :=
    card_equiv (Equiv.addRight e) fun x ↦ by simp [he, and_comm]
  rw [hsplit, dens_union_of_disjoint hdisj]
  simp only [nnratCast_dens, NNRat.cast_add, hcard]
  ring

/-! ### Directional Laplacian and spectral formulas -/

/-- **Spectral formula for the influence:** the influence of coordinate `i` is the sum of the
squared Walsh coefficients on the sets containing `i`. -/
theorem influence_eq_sum_sq_walshCoeff (i : ι) (f : (ι → ZMod 2) → ℝ) :
    influence i f = ∑ S with i ∈ S, walshCoeff f S ^ 2 := by
  rw [influence_def, expect_sq_eq_sum_sq_walshCoeff]
  simp_rw [div_eq_inv_mul, ← smul_eq_mul (2 : ℝ)⁻¹,
    walshCoeff_half_smul_sub_add_single]
  rw [sum_filter]
  exact sum_congr rfl fun S _ ↦ by split_ifs <;> simp

/-- The average of `f` against its directional Laplacian in direction `i` equals `influence i f`. -/
@[simp] theorem expect_mul_sub_add_single_div_two_eq_influence (i : ι)
    (f : (ι → ZMod 2) → ℝ) :
    𝔼 x, f x * ((f x - f (x + Pi.single i 1)) / 2) = influence i f := by
  rw [expect_mul_eq_sum_walshCoeff, influence_eq_sum_sq_walshCoeff]
  simp_rw [div_eq_inv_mul, ← smul_eq_mul (2 : ℝ)⁻¹,
    walshCoeff_half_smul_sub_add_single, mul_ite, mul_zero, ← sq, sum_filter]

/-- **Spectral formula for the total influence:** the total influence is the sum of the squared
Walsh coefficients weighted by the sizes of the sets. -/
theorem totalInfluence_eq_sum_card_mul_sq (f : (ι → ZMod 2) → ℝ) :
    totalInfluence f = ∑ S, (S.card : ℝ) * walshCoeff f S ^ 2 := by
  simp_rw [totalInfluence_def, influence_eq_sum_sq_walshCoeff]
  rw [sum_comm' (s' := fun S ↦ S) (t' := univ) (by simp)]
  simp [sum_const, nsmul_eq_mul]

/-- Every coordinate's influence is at most the variance of `f`. -/
theorem influence_le_variance (i : ι) (f : (ι → ZMod 2) → ℝ) :
    influence i f ≤ variance f := by
  rw [influence_eq_sum_sq_walshCoeff, variance_eq_sum_sq_walshCoeff]
  exact sum_le_sum_of_subset_of_nonneg (fun S hS ↦ by
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    exact ⟨i, hS⟩) (fun _ _ _ ↦ sq_nonneg _)

/-! ### The coordinate derivative -/

section CubeDeriv

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **derivative** of `f` in direction `i`: half the difference between the values of `f` at
the points obtained by setting coordinate `i` to `0` and to `1`. It does not depend on the
coordinate `i` of its argument, and it equals `walsh {i} x` times the directional Laplacian
`(2 : ℝ)⁻¹ • (f x - f (x + Pi.single i 1))`. -/
noncomputable def cubeDeriv (i : ι) (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) : E :=
  (2 : ℝ)⁻¹ • (f (Function.update x i 0) - f (Function.update x i 1))

omit [Fintype ι] in
lemma cubeDeriv_def (i : ι) (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    cubeDeriv i f x = (2 : ℝ)⁻¹ • (f (Function.update x i 0) - f (Function.update x i 1)) :=
  (rfl)

omit [Fintype ι] in
/-- The derivative in direction `i` does not depend on the coordinate `i` of its argument. -/
@[simp] lemma cubeDeriv_update (i : ι) (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) (b : ZMod 2) :
    cubeDeriv i f (Function.update x i b) = cubeDeriv i f x := by
  simp [cubeDeriv_def]

omit [Fintype ι] in
@[simp] lemma cubeDeriv_zero (i : ι) : cubeDeriv i (0 : (ι → ZMod 2) → E) = 0 := by
  ext x
  simp [cubeDeriv_def]

omit [Fintype ι] in
@[simp] lemma cubeDeriv_const (i : ι) (c : E) : cubeDeriv i (fun _ ↦ c) = 0 := by
  ext x
  simp [cubeDeriv_def]

omit [Fintype ι] in
@[simp] lemma cubeDeriv_add (i : ι) (f g : (ι → ZMod 2) → E) :
    cubeDeriv i (f + g) = cubeDeriv i f + cubeDeriv i g := by
  ext x
  simp only [cubeDeriv_def, Pi.add_apply, ← smul_add, add_sub_add_comm]

omit [Fintype ι] in
@[simp] lemma cubeDeriv_neg (i : ι) (f : (ι → ZMod 2) → E) :
    cubeDeriv i (-f) = -cubeDeriv i f := by
  ext x
  simp only [cubeDeriv_def, Pi.neg_apply, ← smul_neg, neg_sub_neg, neg_sub]

omit [Fintype ι] in
@[simp] lemma cubeDeriv_sub (i : ι) (f g : (ι → ZMod 2) → E) :
    cubeDeriv i (f - g) = cubeDeriv i f - cubeDeriv i g := by
  simp [sub_eq_add_neg]

omit [Fintype ι] in
@[simp] lemma cubeDeriv_smul (i : ι) (c : ℝ) (f : (ι → ZMod 2) → E) :
    cubeDeriv i (c • f) = c • cubeDeriv i f := by
  ext x
  simp only [cubeDeriv_def, Pi.smul_apply, ← smul_sub, smul_comm c]

omit [Fintype ι] in
/-- The derivative in direction `i` is the directional Laplacian multiplied by the coordinate
function `walsh {i}`. -/
theorem cubeDeriv_eq_walsh_smul (i : ι) (f : (ι → ZMod 2) → E) (x : ι → ZMod 2) :
    cubeDeriv i f x = walsh {i} x • ((2 : ℝ)⁻¹ • (f x - f (x + Pi.single i 1))) := by
  have hx : x + Pi.single i 1 = Function.update x i (x i + 1) := by
    simpa only [Function.update_eq_self] using
      Function.update_add_single_eq_update_add x i (x i) 1
  rw [hx, cubeDeriv_def, walsh_singleton]
  rcases ZMod.eq_zero_or_eq_one (x i) with h | h
  · have hx0 : Function.update x i 0 = x := h ▸ Function.update_eq_self i x
    simp [hx0, h]
  · have hx1 : Function.update x i 1 = x := h ▸ Function.update_eq_self i x
    simp only [hx1, h, CharTwo.add_self_eq_zero, ZMod.val_one, pow_one, neg_one_smul,
      ← smul_neg, neg_sub]

/-- The Walsh coefficient of the derivative in direction `i` at `S` is `walshCoeff f (insert i S)`
if `i ∉ S`, and `0` if `i ∈ S`. -/
@[simp] theorem walshCoeff_cubeDeriv (i : ι) (f : (ι → ZMod 2) → E) (S : Finset ι) :
    walshCoeff (cubeDeriv i f) S = if i ∈ S then 0 else walshCoeff f (insert i S) := by
  have h : walshCoeff (cubeDeriv i f) S = walshCoeff
      (fun x ↦ (2 : ℝ)⁻¹ • (f x - f (x + Pi.single i 1))) (symmDiff {i} S) := by
    simp only [walshCoeff_eq_inv_card_smul_sum, cubeDeriv_eq_walsh_smul, smul_smul,
      ← walsh_mul_walsh]
    exact congrArg _ (sum_congr rfl fun x _ ↦ congrArg (· • _) (by ring))
  rw [h, walshCoeff_half_smul_sub_add_single]
  by_cases hi : i ∈ S
  · rw [symmDiff_of_le (singleton_subset_iff.mpr hi), sdiff_singleton_eq_erase]
    simp [hi]
  · rw [symmDiff_eq_union (disjoint_singleton_left.mpr hi), singleton_union]
    simp [hi]

end CubeDeriv

omit [Fintype ι] in
/-- The derivative of a Walsh character `walsh S` in direction `i` is `walsh (S.erase i)` if
`i ∈ S`, and `0` otherwise. -/
@[simp] lemma cubeDeriv_walsh (i : ι) (S : Finset ι) :
    cubeDeriv i (walsh S) = if i ∈ S then walsh (S.erase i) else 0 := by
  ext x
  rw [cubeDeriv_eq_walsh_smul, walsh_add, walsh_single_one]
  split_ifs with hi
  · rw [← sdiff_singleton_eq_erase, ← symmDiff_of_le (singleton_subset_iff.mpr hi),
      ← walsh_mul_walsh, smul_eq_mul, smul_eq_mul]
    ring
  · simp

/-- The mean square of the derivative in direction `i` is the influence of `i`. -/
@[simp] theorem expect_cubeDeriv_sq (i : ι) (f : (ι → ZMod 2) → ℝ) :
    𝔼 x, cubeDeriv i f x ^ 2 = influence i f := by
  simp [cubeDeriv_eq_walsh_smul, mul_pow, influence_def, div_eq_inv_mul]

/-- The derivative in direction `i` vanishes exactly when `i` has influence `0`. -/
theorem cubeDeriv_eq_zero_iff (i : ι) (f : (ι → ZMod 2) → ℝ) :
    cubeDeriv i f = 0 ↔ influence i f = 0 := by
  rw [← expect_cubeDeriv_sq, expect_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, funext_iff]
  simp

omit [Fintype ι] in
/-- A uniform bound on the absolute value of a function bounds its derivatives. -/
lemma abs_cubeDeriv_le (i : ι) {f : (ι → ZMod 2) → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C)
    (x : ι → ZMod 2) : |cubeDeriv i f x| ≤ C := by
  rw [cubeDeriv_def, smul_eq_mul, abs_mul, abs_inv, abs_two]
  linarith [abs_sub (f (Function.update x i 0)) (f (Function.update x i 1)),
    hf (Function.update x i 0), hf (Function.update x i 1)]

omit [Fintype ι] in
/-- The derivative of a sign-valued function has values in `{0, 1, -1}`. -/
lemma cubeDeriv_eq_zero_or_eq_one_or_eq_neg_one (i : ι) {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (x : ι → ZMod 2) :
    cubeDeriv i f x = 0 ∨ cubeDeriv i f x = 1 ∨ cubeDeriv i f x = -1 := by
  rw [cubeDeriv_def, smul_eq_mul]
  rcases hf (Function.update x i 0) with h0 | h0 <;>
    rcases hf (Function.update x i 1) with h1 | h1 <;> norm_num [h0, h1]

/-- For a sign-valued function, the mean absolute value of the derivative in direction `i` is the
influence of `i`. -/
theorem expect_abs_cubeDeriv (i : ι) {f : (ι → ZMod 2) → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    𝔼 x, |cubeDeriv i f x| = influence i f := by
  rw [← expect_cubeDeriv_sq]
  refine expect_congr rfl fun x _ ↦ ?_
  rcases cubeDeriv_eq_zero_or_eq_one_or_eq_neg_one i hf x with h | h | h <;> norm_num [h]

/-! ### The Poincaré inequality -/

/-- The total influence as a sum over the nonempty sets: the empty set has weight `0`. -/
lemma totalInfluence_eq_sum_nonempty (f : (ι → ZMod 2) → ℝ) :
    totalInfluence f = ∑ S with S.Nonempty, (S.card : ℝ) * walshCoeff f S ^ 2 := by
  rw [totalInfluence_eq_sum_card_mul_sq, ← sum_filter_of_ne (p := Finset.Nonempty)]
  intro S _ hS
  exact ne_empty_iff_nonempty.1 fun h ↦ by simp [h] at hS

/-- If all nonempty Walsh coefficients of `f` on sets of size less than `k` vanish, then
`k * variance f ≤ totalInfluence f`. -/
theorem mul_variance_le_totalInfluence (k : ℕ) {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ S : Finset ι, 0 < S.card → S.card < k → walshCoeff f S = 0) :
    (k : ℝ) * variance f ≤ totalInfluence f := by
  rw [variance_eq_sum_sq_walshCoeff, totalInfluence_eq_sum_nonempty, mul_sum]
  refine sum_le_sum fun S hS ↦ ?_
  have hpos : 0 < S.card := (mem_filter.1 hS).2.card_pos
  by_cases hk : S.card < k
  · simp [hf S hpos hk]
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (not_lt.1 hk)) (sq_nonneg _)

/-- The squared Walsh coefficients of `f` on the sets of size greater than `k` add up to at most
`totalInfluence f / (k + 1)`. -/
theorem sum_lt_card_sq_walshCoeff_le_totalInfluence_div (k : ℕ) (f : (ι → ZMod 2) → ℝ) :
    ∑ S with k < #S, walshCoeff f S ^ 2 ≤ totalInfluence f / (k + 1) := by
  rw [le_div_iff₀ (by positivity), sum_mul, totalInfluence_eq_sum_card_mul_sq]
  refine (sum_le_sum fun S hS ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
  rw [mul_comm]
  gcongr
  exact_mod_cast (mem_filter.1 hS).2

/-- An even cube function has spectral gap at least two: every nonconstant Walsh
coefficient below degree two vanishes, so twice its variance is at most its total influence.
This is the even-function Poincaré bound of Latała and Oleszkiewicz,
On the best constant in the Khinchin–Kahane inequality (1994), pp. 101–104. -/
theorem two_mul_variance_le_totalInfluence_of_add_one_eq {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f (x + 1) = f x) :
    2 * variance f ≤ totalInfluence f := by
  apply mul_variance_le_totalInfluence 2
  intro S hpos hlt
  have hcard : S.card = 1 := by omega
  exact walshCoeff_eq_zero_of_add_one_eq_of_odd hf (by simp [hcard])

/-- **The Poincaré inequality on the Boolean cube:** variance is at most total influence. -/
theorem variance_le_totalInfluence (f : (ι → ZMod 2) → ℝ) :
    variance f ≤ totalInfluence f := by
  simpa using mul_variance_le_totalInfluence 1 (f := f) (fun S hpos hlt ↦ by omega)

/-- Equality in the Poincaré inequality holds exactly when `f` has degree at most one. -/
theorem variance_eq_totalInfluence_iff (f : (ι → ZMod 2) → ℝ) :
    variance f = totalInfluence f ↔ ∀ S : Finset ι, 2 ≤ S.card → walshCoeff f S = 0 := by
  rw [variance_eq_sum_sq_walshCoeff, totalInfluence_eq_sum_nonempty]
  have hle : ∀ S ∈ univ.filter Finset.Nonempty,
      walshCoeff f S ^ 2 ≤ (S.card : ℝ) * walshCoeff f S ^ 2 := fun S hS ↦ by
    have h1 : (1 : ℝ) ≤ S.card := Nat.one_le_cast.2 (mem_filter.1 hS).2.card_pos
    simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg (walshCoeff f S))
  rw [sum_eq_sum_iff_of_le hle]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · have hzero := h S (mem_filter.2 ⟨mem_univ _, card_pos.1 (by omega)⟩)
    have htwo : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    have : 0 ≤ walshCoeff f S ^ 2 := sq_nonneg _
    exact sq_eq_zero_iff.1 (by nlinarith)
  · have hpos : 1 ≤ S.card := (mem_filter.1 hS).2.card_pos
    by_cases h2 : 2 ≤ S.card
    · simp [h S h2]
    · have h1 : S.card = 1 := by omega
      simp [h1]

/-- A sign-valued function attains equality in the Poincaré inequality exactly when it is
a constant sign or a coordinate function up to sign. -/
theorem variance_eq_totalInfluence_iff_of_sign {f : (ι → ZMod 2) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    variance f = totalInfluence f ↔
      (f = 1 ∨ f = -1) ∨ ∃ i, f = walsh {i} ∨ f = -walsh {i} := by
  rw [variance_eq_totalInfluence_iff]
  refine (forall_walshCoeff_eq_zero_iff_exists_eq_walsh hf).trans ?_
  constructor
  · rintro ⟨S, hS, h⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (by simpa using h)
    · obtain ⟨i, rfl⟩ := card_eq_one.mp (le_antisymm hS (card_pos.mpr hne))
      exact Or.inr ⟨i, h⟩
  · rintro (h | ⟨i, h⟩)
    · exact ⟨∅, by simp, by simpa using h⟩
    · exact ⟨{i}, by simp, h⟩

end TauCeti
