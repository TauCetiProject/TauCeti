/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Sparsity
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Restricted `ℓᵖ` quantities and Stechkin's bound

For `x : EuclideanSpace ℝ ι`, a real `p` and a finite set `S` of coordinates, this file defines
the restricted `ℓᵖ` quantity `(∑_{j ∈ S} |xⱼ|ᵖ)^{1/p}` and its value `lpNorm` on all coordinates.
For `0 < p` the value on all coordinates is the `Norm` of `x` in `PiLp p`
(`EuclideanSpace.lpNorm_eq_norm_toLp`): a quasi-norm for `0 < p < 1`, where the triangle
inequality can fail, and a genuine norm for `1 ≤ p`. At `p = 1` these quantities are the
restricted `ℓ¹` norm `EuclideanSpace.restrictedL1Norm`. At `p = 2`, `lpNorm x 2 = ‖x‖`,
while the restricted quantity is the Euclidean norm of the selected coordinates.
The inverse is Lean's total real inverse: `0⁻¹ = 0`. Thus both quantities equal `1` at `p = 0`,
even for the zero vector or an empty set of coordinates.

Stechkin's bound estimates the tail of `x` off a set `S` of `s ≥ 1` largest coordinates of `|x|`:
`‖x_{Sᶜ}‖_q ≤ s^{1/q - 1} ‖x‖₁` for `1 ≤ q`. Every coordinate off `S` is at most the average
`‖x_S‖₁ / s` of `|x|` on `S`, so `∑_{j ∉ S} |xⱼ|^q ≤ (‖x_S‖₁ / s)^{q - 1} ‖x_{Sᶜ}‖₁`, and the
weighted arithmetic-geometric mean inequality bounds
`‖x_S‖₁^{1 - 1/q} ‖x_{Sᶜ}‖₁^{1/q} ≤ ‖x_S‖₁ + ‖x_{Sᶜ}‖₁ = ‖x‖₁`.

## Main definitions

* `EuclideanSpace.restrictedLpNorm x p S`: the restricted `ℓᵖ` quantity
  `(∑_{j ∈ S} |xⱼ|ᵖ)^{1/p}`.
* `EuclideanSpace.lpNorm x p`: its value on all coordinates.

## Main results

* `EuclideanSpace.restrictedLpNorm_one`, `EuclideanSpace.lpNorm_two`,
  `EuclideanSpace.lpNorm_eq_norm_toLp`: the `ℓ¹` case is `restrictedL1Norm`, the `ℓ²` case is
  the Euclidean norm on the selected coordinates (on all coordinates for `lpNorm_two`).
  For `0 < p` the value on all coordinates is the `PiLp p` `Norm`, a quasi-norm for
  `0 < p < 1` and a norm for `1 ≤ p`.
* `EuclideanSpace.restrictedLpNorm_add_le`, `EuclideanSpace.restrictedLpNorm_smul` and their
  `lpNorm` versions: the triangle inequality for `1 ≤ p` and homogeneity for `p ≠ 0`.
* `EuclideanSpace.restrictedLpNorm_le_card_rpow_mul`: the power mean inequality
  `‖x_S‖_p ≤ |S|^{1/p - 1/q} ‖x_S‖_q` for `0 < p ≤ q`.
* `EuclideanSpace.restrictedLpNorm_compl_le`: Stechkin's bound
  `‖x_{Sᶜ}‖_q ≤ s^{1/q - 1} ‖x‖₁` (Foucart–Rauhut, Proposition 2.3 with `p = 1`).

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, 2013, §2.1, Proposition 2.3, p. 42.
-/

public section

noncomputable section

open Finset

namespace EuclideanSpace

variable {ι : Type*}

/-- The restricted `ℓᵖ` quantity `(∑_{j ∈ S} |xⱼ|ᵖ)^{1/p}` of `x` on a finite set `S` of
coordinates; for `1 ≤ p` it is the `ℓᵖ` norm of `x` restricted to `S`.
Here `1/p = p⁻¹`, with `0⁻¹ = 0`, so the value at `p = 0` is `1`, including on `S = ∅`. -/
def restrictedLpNorm (x : EuclideanSpace ℝ ι) (p : ℝ) (S : Finset ι) : ℝ :=
  (∑ j ∈ S, |x j| ^ p) ^ p⁻¹

/-- The restricted `ℓᵖ` quantity is `(∑_{j ∈ S} |xⱼ|ᵖ)^{1/p}`, with `1/0 = 0`. -/
theorem restrictedLpNorm_def (x : EuclideanSpace ℝ ι) (p : ℝ) (S : Finset ι) :
    x.restrictedLpNorm p S = (∑ j ∈ S, |x j| ^ p) ^ p⁻¹ :=
  (rfl)

/-- At exponent zero the restricted quantity is `1`, even on an empty set. -/
@[simp]
theorem restrictedLpNorm_exponent_zero (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    x.restrictedLpNorm 0 S = 1 := by
  simp [restrictedLpNorm_def]

/-- Vectors agreeing on `S` have the same restricted `ℓᵖ` quantity on `S`. -/
theorem restrictedLpNorm_congr {x y : EuclideanSpace ℝ ι} (p : ℝ) (S : Finset ι)
    (h : ∀ j ∈ S, x j = y j) : x.restrictedLpNorm p S = y.restrictedLpNorm p S := by
  simp only [restrictedLpNorm_def]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [h j hj]

/-- The restricted `ℓᵖ` quantity is nonnegative. -/
theorem restrictedLpNorm_nonneg (x : EuclideanSpace ℝ ι) (p : ℝ) (S : Finset ι) :
    0 ≤ x.restrictedLpNorm p S :=
  Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- On the empty set the restricted `ℓᵖ` quantity vanishes, for `p ≠ 0`. -/
@[simp]
theorem restrictedLpNorm_empty (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : p ≠ 0) :
    x.restrictedLpNorm p ∅ = 0 := by
  rw [restrictedLpNorm_def, sum_empty, Real.zero_rpow (inv_ne_zero hp)]

/-- The `p`-th power of the restricted `ℓᵖ` quantity is `∑_{j ∈ S} |xⱼ|ᵖ`, for `p ≠ 0`. -/
theorem restrictedLpNorm_rpow (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : p ≠ 0) (S : Finset ι) :
    x.restrictedLpNorm p S ^ p = ∑ j ∈ S, |x j| ^ p :=
  Real.rpow_inv_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hp

/-- The square of the restricted `ℓ²` quantity is the sum of the coordinate squares. -/
@[simp]
theorem restrictedLpNorm_sq (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    x.restrictedLpNorm 2 S ^ (2 : ℕ) = ∑ j ∈ S, x j ^ (2 : ℕ) := by
  simpa only [Real.rpow_two, sq_abs] using
    x.restrictedLpNorm_rpow (by norm_num : (2 : ℝ) ≠ 0) S

/-- The restricted `ℓ¹` quantity is the restricted `ℓ¹` norm. -/
@[simp]
theorem restrictedLpNorm_one (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    x.restrictedLpNorm 1 S = x.restrictedL1Norm S := by
  simp [restrictedLpNorm_def, restrictedL1Norm_def]

/-- For `0 ≤ p`, the restricted `ℓᵖ` quantity is monotone in the set of coordinates. -/
theorem restrictedLpNorm_mono (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : 0 ≤ p) {S T : Finset ι}
    (h : S ⊆ T) : x.restrictedLpNorm p S ≤ x.restrictedLpNorm p T :=
  Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (inv_nonneg.mpr hp)

/-- For `p ≠ 0`, the `p`-th power on a disjoint union is the sum of the `p`-th powers. -/
theorem restrictedLpNorm_union_rpow [DecidableEq ι] (x : EuclideanSpace ℝ ι) {p : ℝ}
    (hp : p ≠ 0) {S T : Finset ι} (h : Disjoint S T) :
    x.restrictedLpNorm p (S ∪ T) ^ p =
      x.restrictedLpNorm p S ^ p + x.restrictedLpNorm p T ^ p := by
  simp only [restrictedLpNorm_rpow x hp, sum_union h]

/-- For `p ≠ 0`, the restricted `ℓᵖ` quantity on a singleton is the absolute coordinate. -/
@[simp]
theorem restrictedLpNorm_singleton (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : p ≠ 0) (j : ι) :
    x.restrictedLpNorm p {j} = |x j| := by
  simp [restrictedLpNorm_def, Real.rpow_rpow_inv (abs_nonneg _) hp]

/-- For `p ≠ 0`, the restricted `ℓᵖ` quantity vanishes exactly when all its coordinates do. -/
theorem restrictedLpNorm_eq_zero_iff {x : EuclideanSpace ℝ ι} {p : ℝ} (hp : p ≠ 0)
    {S : Finset ι} : x.restrictedLpNorm p S = 0 ↔ ∀ j ∈ S, x j = 0 := by
  simp only [restrictedLpNorm_def, Real.rpow_eq_zero (sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) _) (inv_ne_zero hp),
    sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    Real.rpow_eq_zero (abs_nonneg _) hp, abs_eq_zero]

/-- The restricted `ℓᵖ` quantity of the zero vector vanishes for `p ≠ 0`. -/
@[simp]
theorem restrictedLpNorm_zero {p : ℝ} (hp : p ≠ 0) (S : Finset ι) :
    (0 : EuclideanSpace ℝ ι).restrictedLpNorm p S = 0 :=
  (restrictedLpNorm_eq_zero_iff hp).2 (by simp)

/-- The `ℓᵖ` quantity `(∑ⱼ |xⱼ|ᵖ)^{1/p}`, the restricted `ℓᵖ` quantity on all coordinates; for
`1 ≤ p` it is the `ℓᵖ` norm of `x`. The inverse uses `0⁻¹ = 0`, so at `p = 0` the value is
`1`, even when the index type is empty. -/
def lpNorm [Fintype ι] (x : EuclideanSpace ℝ ι) (p : ℝ) : ℝ :=
  x.restrictedLpNorm p univ

/-- The `ℓᵖ` quantity is the restricted quantity on all coordinates, using `0⁻¹ = 0`. -/
theorem lpNorm_def [Fintype ι] (x : EuclideanSpace ℝ ι) (p : ℝ) :
    x.lpNorm p = x.restrictedLpNorm p univ :=
  (rfl)

/-- For `0 < p`, the `ℓᵖ` quantity is the `PiLp p` `Norm` of `x`: a quasi-norm for `0 < p < 1`
and a norm for `1 ≤ p`. -/
theorem lpNorm_eq_norm_toLp [Fintype ι] (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : 0 < p) :
    x.lpNorm p = ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp x)‖ := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp.le]
  -- Intentionally let simp reduce the `WithLp.ofLp (WithLp.toLp _ _)` projection.
  simp [PiLp.norm_eq_sum hp', ENNReal.toReal_ofReal hp.le, lpNorm_def,
    restrictedLpNorm_def, one_div]

/-- For `0 < p`, the restricted `ℓᵖ` quantity is the `PiLp p` `Norm` of `x` on the subtype of
coordinates in `S`: a quasi-norm for `0 < p < 1` and a norm for `1 ≤ p`. -/
theorem restrictedLpNorm_eq_norm_toLp (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : 0 < p)
    (S : Finset ι) :
    x.restrictedLpNorm p S = ‖WithLp.toLp (ENNReal.ofReal p) (fun j : S ↦ x j)‖ := by
  -- Intentionally let simp reduce the `WithLp.ofLp (WithLp.toLp _ _)` projection.
  have h := lpNorm_eq_norm_toLp (WithLp.toLp 2 (fun j : S ↦ x j)) hp
  simp only [lpNorm_def, restrictedLpNorm_def] at h
  rwa [Finset.sum_coe_sort S (fun j ↦ |x j| ^ p)] at h

/-- The restricted `ℓᵖ` norm satisfies the triangle inequality for `1 ≤ p`. -/
theorem restrictedLpNorm_add_le (x y : EuclideanSpace ℝ ι) {p : ℝ} (hp : 1 ≤ p)
    (S : Finset ι) :
    (x + y).restrictedLpNorm p S ≤ x.restrictedLpNorm p S + y.restrictedLpNorm p S := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  simpa only [restrictedLpNorm_eq_norm_toLp _ hp0, PiLp.add_apply, ← WithLp.toLp_add,
    Pi.add_def] using norm_add_le (WithLp.toLp (ENNReal.ofReal p) (fun j : S ↦ x j))
      (WithLp.toLp (ENNReal.ofReal p) (fun j : S ↦ y j))

/-- For `p ≠ 0`, scalar multiplication scales the restricted `ℓᵖ` quantity by `|c|`. -/
theorem restrictedLpNorm_smul (c : ℝ) (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : p ≠ 0)
    (S : Finset ι) : (c • x).restrictedLpNorm p S = |c| * x.restrictedLpNorm p S := by
  simp only [restrictedLpNorm_def, PiLp.smul_apply, smul_eq_mul, abs_mul,
    Real.mul_rpow (abs_nonneg c) (abs_nonneg _), ← mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _) (sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_rpow_inv (abs_nonneg c) hp]

/-- The restricted `ℓᵖ` quantity is invariant under negation. -/
@[simp]
theorem restrictedLpNorm_neg (x : EuclideanSpace ℝ ι) (p : ℝ) (S : Finset ι) :
    (-x).restrictedLpNorm p S = x.restrictedLpNorm p S := by
  simp [restrictedLpNorm_def]

/-- Truncating to `S` restricts the `ℓᵖ` quantity on `T` to `T ∩ S`. -/
@[simp]
theorem restrictedLpNorm_toLp_indicator [DecidableEq ι] (x : EuclideanSpace ℝ ι)
    (p : ℝ) (S T : Finset ι) :
    restrictedLpNorm (WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp x))) p T =
      x.restrictedLpNorm p (T ∩ S) := by
  -- At `p = 0` both sides are a real number raised to the power `0⁻¹ = 0`.
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [restrictedLpNorm_exponent_zero]
  -- Intentionally reduce the `WithLp` constructor projection to expose the indicator.
  simp only [restrictedLpNorm_def,
    ← Function.comp_apply (f := fun a : ℝ ↦ |a| ^ p),
    ← Set.indicator_comp_of_zero (g := fun a : ℝ ↦ |a| ^ p)
      (by simp [Real.zero_rpow hp]),
    sum_indicator_eq_sum_inter]

/-- **Comparison of restricted `ℓᵖ` norms** (power mean inequality). For `0 < p ≤ q` and a finite
set `S` of coordinates, `‖x_S‖_p ≤ |S|^{1/p - 1/q} ‖x_S‖_q`. -/
theorem restrictedLpNorm_le_card_rpow_mul (x : EuclideanSpace ℝ ι) {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (S : Finset ι) :
    x.restrictedLpNorm p S ≤ (#S : ℝ) ^ (p⁻¹ - q⁻¹) * x.restrictedLpNorm q S := by
  simpa only [restrictedLpNorm_def, one_div] using
    Real.Lp_le_card_rpow_mul_Lq_of_nonneg S (fun j _ ↦ abs_nonneg (x j)) hp hpq

variable [Fintype ι]

/-- At exponent zero the full quantity is `1`, even when the index type is empty. -/
@[simp]
theorem lpNorm_exponent_zero (x : EuclideanSpace ℝ ι) : x.lpNorm 0 = 1 :=
  restrictedLpNorm_exponent_zero x univ

/-- For `p ≠ 0`, the `p`-th powers on a set and its complement add to the full `p`-th power. -/
theorem restrictedLpNorm_rpow_add_restrictedLpNorm_compl_rpow [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : p ≠ 0) (S : Finset ι) :
    x.restrictedLpNorm p S ^ p + x.restrictedLpNorm p Sᶜ ^ p = x.lpNorm p ^ p := by
  simpa only [union_compl, lpNorm_def] using
    (x.restrictedLpNorm_union_rpow hp (S := S) disjoint_compl_right).symm

/-- The `ℓᵖ` quantity is nonnegative. -/
theorem lpNorm_nonneg (x : EuclideanSpace ℝ ι) (p : ℝ) : 0 ≤ x.lpNorm p :=
  x.restrictedLpNorm_nonneg p univ

/-- For `p ≠ 0`, the `ℓᵖ` quantity vanishes exactly at the zero vector. -/
@[simp]
theorem lpNorm_eq_zero_iff {x : EuclideanSpace ℝ ι} {p : ℝ} (hp : p ≠ 0) :
    x.lpNorm p = 0 ↔ x = 0 := by
  simp [lpNorm_def, restrictedLpNorm_eq_zero_iff hp, PiLp.ext_iff]

/-- The `ℓᵖ` quantity of the zero vector vanishes for `p ≠ 0`. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : p ≠ 0) : (0 : EuclideanSpace ℝ ι).lpNorm p = 0 :=
  restrictedLpNorm_zero hp univ

/-- The `ℓᵖ` norm satisfies the triangle inequality for `1 ≤ p`. -/
theorem lpNorm_add_le (x y : EuclideanSpace ℝ ι) {p : ℝ} (hp : 1 ≤ p) :
    (x + y).lpNorm p ≤ x.lpNorm p + y.lpNorm p :=
  restrictedLpNorm_add_le x y hp univ

/-- For `p ≠ 0`, scalar multiplication scales the `ℓᵖ` quantity by `|c|`. -/
theorem lpNorm_smul (c : ℝ) (x : EuclideanSpace ℝ ι) {p : ℝ} (hp : p ≠ 0) :
    (c • x).lpNorm p = |c| * x.lpNorm p :=
  restrictedLpNorm_smul c x hp univ

/-- The `ℓᵖ` quantity is invariant under negation. -/
@[simp]
theorem lpNorm_neg (x : EuclideanSpace ℝ ι) (p : ℝ) : (-x).lpNorm p = x.lpNorm p :=
  restrictedLpNorm_neg x p univ

/-- The `ℓ¹` quantity is the `ℓ¹` norm `restrictedL1Norm univ`. -/
@[simp]
theorem lpNorm_one (x : EuclideanSpace ℝ ι) : x.lpNorm 1 = x.restrictedL1Norm univ :=
  restrictedLpNorm_one x univ

/-- The `ℓ²` quantity is the Euclidean norm. -/
@[simp]
theorem lpNorm_two (x : EuclideanSpace ℝ ι) : x.lpNorm 2 = ‖x‖ := by
  rw [lpNorm_eq_norm_toLp x (by norm_num : (0 : ℝ) < 2)]
  rw [ENNReal.ofReal_ofNat, WithLp.toLp_ofLp]

/-- The `ℓᵖ` quantity of the truncation to `S` is the restricted quantity on `S`. -/
@[simp]
theorem lpNorm_toLp_indicator (x : EuclideanSpace ℝ ι) (p : ℝ) (S : Finset ι) :
    lpNorm (WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp x))) p =
      x.restrictedLpNorm p S := by
  classical
  simp [lpNorm_def]

variable [DecidableEq ι]

/-- **Stechkin's bound** (Foucart–Rauhut, Proposition 2.3 with `p = 1`). If `S` is a set of
`s ≥ 1` largest coordinates of `|x|`, then for `1 ≤ q` the tail of `x` off `S` satisfies
`‖x_{Sᶜ}‖_q ≤ s^{1/q - 1} ‖x‖₁`. -/
theorem restrictedLpNorm_compl_le {q : ℝ} (hq : 1 ≤ q) {s : ℕ} (hs : 1 ≤ s)
    (x : EuclideanSpace ℝ ι) (S : Finset ι) (hS : #S = s)
    (hmax : ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i|) :
    x.restrictedLpNorm q Sᶜ ≤ (s : ℝ) ^ (q⁻¹ - 1) * x.restrictedL1Norm univ := by
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hA := x.restrictedL1Norm_nonneg S
  have hB := x.restrictedL1Norm_nonneg Sᶜ
  have ht0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  have ht1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hSne : S.Nonempty := card_pos.mp (by omega)
  have hsum := sum_abs_rpow_compl_le x hq hSne hmax
  rw [hS] at hsum
  have h1 : x.restrictedLpNorm q Sᶜ ≤
      ((x.restrictedL1Norm S / s) ^ (q - 1) * x.restrictedL1Norm Sᶜ) ^ q⁻¹ := by
    simpa only [restrictedLpNorm_def] using
      Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum ht0.le
  have h2 : ((x.restrictedL1Norm S / s) ^ (q - 1) * x.restrictedL1Norm Sᶜ) ^ q⁻¹ =
      (s : ℝ) ^ (q⁻¹ - 1) *
        (x.restrictedL1Norm S ^ (1 - q⁻¹) * x.restrictedL1Norm Sᶜ ^ q⁻¹) := by
    have hexp : (q - 1) * q⁻¹ = 1 - q⁻¹ := by field_simp
    calc
      _ = ((x.restrictedL1Norm S / s) ^ ((q - 1) * q⁻¹)) *
          x.restrictedL1Norm Sᶜ ^ q⁻¹ := by
        rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hA hs'.le) _) hB,
          Real.rpow_mul (div_nonneg hA hs'.le)]
      _ = (x.restrictedL1Norm S ^ (1 - q⁻¹) / (s : ℝ) ^ (1 - q⁻¹)) *
          x.restrictedL1Norm Sᶜ ^ q⁻¹ := by
        rw [hexp, Real.div_rpow hA hs'.le]
      _ = _ := by
        rw [Real.rpow_one_sub_eq_inv_rpow_sub_one hs'.le (q⁻¹), div_eq_mul_inv, inv_inv]
        ring
  have h3 : x.restrictedL1Norm S ^ (1 - q⁻¹) * x.restrictedL1Norm Sᶜ ^ q⁻¹ ≤
      x.restrictedL1Norm S + x.restrictedL1Norm Sᶜ := by
    refine (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht1) ht0.le hA hB
      (by ring)).trans ?_
    nlinarith
  rw [← restrictedL1Norm_add_restrictedL1Norm_compl x S]
  calc x.restrictedLpNorm q Sᶜ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hs'.le _)

end EuclideanSpace
