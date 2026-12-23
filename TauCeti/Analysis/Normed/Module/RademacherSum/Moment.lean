/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.Normed.Module.RademacherSum.Signs

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# General moments of finite Rademacher sums

For a real exponent `p` and a finite family `y : ι → E` in a seminormed group, the Rademacher
`p`-th moment is
`K_p(y) = (𝔼_ε ‖∑ i, εᵢ yᵢ‖ ^ p) ^ (1 / p)`,
averaged uniformly over the finite sign cube `ι → ℤˣ`. At `p = 1` this is the expected norm of the
random signed sum, and at `p = 2` it agrees with `TauCeti.rademacherSecondMoment` (proved in
`TauCeti.Analysis.Normed.Module.RademacherSum.Basic`).

We establish the basic algebra and convexity properties of `K_p`:

* vanishing characterization (`K_p(y) = 0 ↔ ∀ ε, ‖∑ i, εᵢ yᵢ‖ = 0` for `p ≠ 0`, and `K_p(y) = 0 ↔
  y = 0` in a real normed space);
* invariance under reindexing, coordinatewise sign changes, negation, zero-padding, and zero
  extension along injections;
* exact evaluation on a single-element index type, on `Pi.single i x`, and on multiples of a fixed
  vector (`K_p(aᵢ • y) = K_p(a) ‖y‖` for `p ≠ 0`);
* evaluation on two equal coefficients, giving a necessary lower bound for moment comparison
  multipliers at nonzero exponents on spaces with nontrivial topology;
* monotonicity in the exponent `0 < p ≤ q` via power means;
* Minkowski's triangle inequality `K_p(y + z) ≤ K_p(y) + K_p(z)` for `1 ≤ p` via the `PiLp` norm
  on the sign cube, together with the reverse triangle inequality;
* the elementary sandwich `‖yᵢ‖ ≤ K_p(y) ≤ ∑ i, ‖yᵢ‖` (the lower bound for `1 ≤ p` in a real
  normed space, the upper bound for `0 < p` in any seminormed group).

## Main declarations

* `TauCeti.rademacherMoment`: the `p`-th Rademacher moment `K_p(y)`.
* `TauCeti.ofReal_rademacherMoment_rpow`: `K_p(y) ^ p` as a sign-cube average in `ℝ≥0∞` for
  `0 ≤ p`.
* `TauCeti.rademacherMoment_eq_zero_iff`, `TauCeti.rademacherMoment_eq_zero`: vanishing
  characterizations for `p ≠ 0`.
* `TauCeti.rademacherMoment_comp_equiv`, `TauCeti.rademacherMoment_units_smul`,
  `TauCeti.rademacherMoment_sumElim_zero`, `TauCeti.rademacherMoment_extend_zero`,
  `TauCeti.rademacherMoment_subtype_eq_ite`: invariance under reindexing, sign changes, zero
  padding, and zero extension.
* `TauCeti.rademacherMoment_mono_exponent`: `K_p(y) ≤ K_q(y)` for `0 < p ≤ q`.
* `TauCeti.rademacherMoment_add_le`: Minkowski's inequality `K_p(y + z) ≤ K_p(y) + K_p(z)` for
  `1 ≤ p`.
* `TauCeti.norm_le_rademacherMoment`, `TauCeti.rademacherMoment_le_sum_norm`: lower and upper
  bounds in terms of the summand norms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Notes to §6.2, pp. 48–49 (the two-equal-coefficient extremal test).
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, §4.1–§4.3.
* G. Pisier and Q. Xu, *Non-commutative martingale inequalities*, Comm. Math. Phys. 189 (1997),
  667–698, §2.
-/

public section

noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal

namespace TauCeti

section Moment

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E]

/-- The Rademacher `p`-th moment `K_p(y) = (𝔼_ε ‖∑ i, εᵢ yᵢ‖ ^ p) ^ (1 / p)` of a finite family,
the signs `ε : ι → ℤˣ` being averaged uniformly over the sign cube. -/
def rademacherMoment (p : ℝ) (y : ι → E) : ℝ :=
  (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p) ^ (1 / p)

/-- The defining average of the Rademacher `p`-th moment. -/
theorem rademacherMoment_def (p : ℝ) (y : ι → E) :
    rademacherMoment p y = (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p) ^ (1 / p) :=
  (rfl)

/-- Rademacher moments are nonnegative. -/
theorem rademacherMoment_nonneg (p : ℝ) (y : ι → E) : 0 ≤ rademacherMoment p y :=
  Real.rpow_nonneg (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Raising `rademacherMoment p y` to the `p`-th power recovers the average `p`-th power of the
norms of the signed sums. -/
theorem rademacherMoment_rpow (p : ℝ) (y : ι → E) :
    rademacherMoment p y ^ p = 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p := by
  by_cases hp : p = 0
  · subst hp
    simp [rademacherMoment]
  · rw [rademacherMoment, ← Real.rpow_mul
      (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp, Real.rpow_one]

/-- The `p`-th power of a Rademacher moment, for `0 ≤ p`, as an average over the sign cube in
`ℝ≥0∞`. -/
theorem ofReal_rademacherMoment_rpow (y : ι → E) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (rademacherMoment p y) ^ p =
      (Fintype.card (ι → ℤˣ) : ℝ≥0∞)⁻¹ * ∑ ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ₑ ^ p := by
  have hexp : ENNReal.ofReal (rademacherMoment p y) ^ p =
      ENNReal.ofReal (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (rademacherMoment_nonneg _ _) hp, rademacherMoment_rpow]
  have hterm (ε : ι → ℤˣ) :
      ENNReal.ofReal (‖∑ i, ε i • y i‖ ^ p) = ‖∑ i, ε i • y i‖ₑ ^ p := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
  rw [hexp, expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos (by simp),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ENNReal.div_eq_inv_mul]
  simp [hterm]

/-- At exponent `0`, the Rademacher moment is `1` through `1 / 0 = 0` and `x ^ 0 = 1`. -/
@[simp]
theorem rademacherMoment_zero_left (y : ι → E) : rademacherMoment 0 y = 1 := by
  simp [rademacherMoment]

/-- At exponent `1`, the Rademacher moment is the expected norm of the signed sum. -/
theorem rademacherMoment_one (y : ι → E) :
    rademacherMoment 1 y = 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ := by
  simp [rademacherMoment]

/-- For `p ≠ 0`, `rademacherMoment p y` vanishes if and only if every signed sum of `y` has norm
zero. -/
theorem rademacherMoment_eq_zero_iff {p : ℝ} (hp : p ≠ 0) (y : ι → E) :
    rademacherMoment p y = 0 ↔ ∀ ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ = 0 := by
  rw [rademacherMoment, Real.rpow_eq_zero (expect_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) (one_div_ne_zero hp),
    Fintype.expect_eq_zero_iff_of_nonneg (fun ε ↦ Real.rpow_nonneg (norm_nonneg _) _), funext_iff]
  exact forall_congr' fun ε ↦ by simp [Real.rpow_eq_zero (norm_nonneg _) hp]

/-- For `p ≠ 0`, the zero family has Rademacher `p`-th moment zero. -/
@[simp]
theorem rademacherMoment_zero {p : ℝ} (hp : p ≠ 0) : rademacherMoment p (0 : ι → E) = 0 := by
  simp [rademacherMoment_eq_zero_iff hp]

/-- For `p ≠ 0`, an empty Rademacher sum has `p`-th moment zero. -/
@[simp]
theorem rademacherMoment_of_isEmpty [IsEmpty ι] {p : ℝ} (hp : p ≠ 0) (y : ι → E) :
    rademacherMoment p y = 0 := by
  simp [rademacherMoment_eq_zero_iff hp]

/-- On a single-element index type, `rademacherMoment p y` is the norm of the sole vector whenever
`p ≠ 0`. -/
theorem rademacherMoment_unique [Unique ι] {p : ℝ} (hp : p ≠ 0) (y : ι → E) :
    rademacherMoment p y = ‖y default‖ := by
  rw [rademacherMoment, expect_sum_units_smul_unique (g := fun x : E ↦ ‖x‖ ^ p) (fun x ↦ by simp),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp, Real.rpow_one]

/-- A bound on the average `p`-th power of the signed-sum norms bounds `rademacherMoment p y`
when `0 < p`. -/
theorem rademacherMoment_le_of_rpow_le {p : ℝ} (hp : 0 < p) {y : ι → E} {c : ℝ} (hc : 0 ≤ c)
    (h : 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p ≤ c ^ p) : rademacherMoment p y ≤ c := by
  calc rademacherMoment p y
      ≤ (c ^ p) ^ (1 / p) := Real.rpow_le_rpow
        (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) h (by positivity)
    _ = c := by rw [← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- If every signed sum of `y` has norm at most `K` times that of `z`, then
`K_p(y) ≤ K * K_p(z)` for `0 < p`. -/
theorem rademacherMoment_le_mul {F : Type*} [SeminormedAddCommGroup F] {p : ℝ} (hp : 0 < p)
    {y : ι → E} {z : ι → F} {K : ℝ}
    (h : ∀ ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ≤ K * ‖∑ i, ε i • z i‖) :
    rademacherMoment p y ≤ K * rademacherMoment p z := by
  rcases lt_or_ge K 0 with hK | hK
  · have hz (ε : ι → ℤˣ) : ‖∑ i, ε i • z i‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖∑ i, ε i • z i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      linarith [norm_nonneg (∑ i, ε i • y i), h ε, mul_neg_of_neg_of_pos hK hpos]
    have hy (ε : ι → ℤˣ) : ‖∑ i, ε i • y i‖ = 0 :=
      le_antisymm ((h ε).trans_eq (by simp [hz ε])) (norm_nonneg _)
    rw [(rademacherMoment_eq_zero_iff hp.ne' y).2 hy,
      (rademacherMoment_eq_zero_iff hp.ne' z).2 hz, mul_zero]
  · refine rademacherMoment_le_of_rpow_le hp (mul_nonneg hK (rademacherMoment_nonneg p z)) ?_
    rw [Real.mul_rpow hK (rademacherMoment_nonneg p z), rademacherMoment_rpow, mul_expect]
    refine expect_le_expect fun ε _ ↦ ?_
    rw [← Real.mul_rpow hK (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (h ε) hp.le

/-- An additive map satisfying `‖f x‖ ≤ M * ‖x‖` multiplies Rademacher `p`-th moments by at most
`M` for `0 < p`. -/
theorem rademacherMoment_map_le {F 𝓕 : Type*} [SeminormedAddCommGroup F] [FunLike 𝓕 E F]
    [AddMonoidHomClass 𝓕 E F] {p : ℝ} (hp : 0 < p) (f : 𝓕) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M * ‖x‖) (y : ι → E) :
    rademacherMoment p (fun i ↦ f (y i)) ≤ M * rademacherMoment p y :=
  rademacherMoment_le_mul hp fun ε ↦ by
    simpa [map_sum, Units.smul_def, map_zsmul] using hM (∑ i, ε i • y i)

/-- An additive map satisfying `‖x‖ ≤ K * ‖f x‖` divides Rademacher `p`-th moments by at most `K`
for `0 < p`. -/
theorem rademacherMoment_le_mul_map {F 𝓕 : Type*} [SeminormedAddCommGroup F] [FunLike 𝓕 E F]
    [AddMonoidHomClass 𝓕 E F] {p : ℝ} (hp : 0 < p) (f : 𝓕) {K : ℝ}
    (hK : ∀ x, ‖x‖ ≤ K * ‖f x‖) (y : ι → E) :
    rademacherMoment p y ≤ K * rademacherMoment p (fun i ↦ f (y i)) :=
  rademacherMoment_le_mul hp fun ε ↦ by
    simpa [map_sum, Units.smul_def, map_zsmul] using hK (∑ i, ε i • y i)

/-! ### Symmetries and zero padding -/

/-- Reindexing a family along an equivalence preserves its Rademacher `p`-th moment. -/
theorem rademacherMoment_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (p : ℝ)
    (y : ι → E) : rademacherMoment p (y ∘ e) = rademacherMoment p y := by
  rw [rademacherMoment, rademacherMoment,
    expect_sum_units_smul_comp_equiv e (fun x : E ↦ ‖x‖ ^ p) y]

/-- Multiplying the members of a family by fixed signs `δ : ι → ℤˣ` leaves its Rademacher `p`-th
moment unchanged. -/
@[simp]
theorem rademacherMoment_units_smul (δ : ι → ℤˣ) (p : ℝ) (y : ι → E) :
    rademacherMoment p (fun i ↦ δ i • y i) = rademacherMoment p y := by
  rw [rademacherMoment, rademacherMoment,
    expect_sum_units_smul_units_smul δ (fun x : E ↦ ‖x‖ ^ p) y]

/-- Negating a family leaves its Rademacher `p`-th moment unchanged. -/
@[simp]
theorem rademacherMoment_neg (p : ℝ) (y : ι → E) :
    rademacherMoment p (-y) = rademacherMoment p y := by
  rw [Pi.neg_def]
  simpa [Units.smul_def] using rademacherMoment_units_smul (fun _ ↦ (-1 : ℤˣ)) p y

/-- Padding a family with zeros preserves its Rademacher `p`-th moment. -/
theorem rademacherMoment_sumElim_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (p : ℝ)
    (y : ι → E) :
    rademacherMoment p (Sum.elim y (0 : κ → E)) = rademacherMoment p y := by
  rw [rademacherMoment, rademacherMoment,
    expect_sum_units_smul_sumElim_zero (κ := κ) (fun x : E ↦ ‖x‖ ^ p) y]

/-- Extending a family by zero along an injection preserves its Rademacher `p`-th moment. -/
theorem rademacherMoment_extend_zero {κ : Type*} [Fintype κ] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) (p : ℝ) (y : κ → E) :
    rademacherMoment p (Function.extend f y 0) = rademacherMoment p y := by
  rw [rademacherMoment, rademacherMoment,
    expect_sum_units_smul_extend_zero hf (fun x : E ↦ ‖x‖ ^ p) y]

/-- For `p ≠ 0`, the Rademacher `p`-th moment of `Pi.single i x` is `‖x‖`. -/
@[simp]
theorem rademacherMoment_single {p : ℝ} (hp : p ≠ 0) (i : ι) (x : E) :
    rademacherMoment p (Pi.single i x) = ‖x‖ := by
  rw [← Function.extend_const_eq_single (fun _ : Unit ↦ i) x,
    rademacherMoment_extend_zero (Function.injective_of_subsingleton _) p,
    rademacherMoment_unique hp]

/-- Restricting a family on a finite index type to `Finset.univ` leaves its Rademacher `p`-th
moment unchanged. -/
@[simp]
theorem rademacherMoment_subtype_univ (p : ℝ) (x : ι → E) :
    rademacherMoment p (fun i : (univ : Finset ι) ↦ x i) = rademacherMoment p x :=
  rademacherMoment_comp_equiv (Equiv.subtypeUnivEquiv mem_univ) p x

/-- Masking a family outside `s : Finset ι` by zero has the same Rademacher `p`-th moment as
restricting it to `s`. -/
theorem rademacherMoment_ite_mem (s : Finset ι) (p : ℝ) (x : ι → E) :
    rademacherMoment p (fun i ↦ if i ∈ s then x i else 0) =
      rademacherMoment p (fun i : s ↦ x i) := by
  rw [← rademacherMoment_extend_zero Subtype.val_injective p (fun i : s ↦ x i)]
  congr 1
  ext i
  by_cases hi : i ∈ s
  · simpa [hi] using (Subtype.val_injective.extend_apply (fun j : s ↦ x j) 0 ⟨i, hi⟩).symm
  · simp [hi]

/-! ### Scalar homogeneity -/

section Scalar

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- Multiplying a family by a scalar multiplies its Rademacher `p`-th moment by the norm of that
scalar whenever `p ≠ 0`. -/
theorem rademacherMoment_smul {p : ℝ} (hp : p ≠ 0) (c : 𝕜) (y : ι → E) :
    rademacherMoment p (fun i ↦ c • y i) = ‖c‖ * rademacherMoment p y := by
  have hs (ε : ι → ℤˣ) : ∑ i, ε i • c • y i = c • ∑ i, ε i • y i := by
    rw [smul_sum]
    exact sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [rademacherMoment, rademacherMoment]
  simp_rw [hs, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _), ← mul_expect]
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
    (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp, Real.rpow_one]

/-- The Rademacher `p`-th moment of multiples of one vector is that of the scalar family times the
norm of the vector whenever `p ≠ 0`. -/
theorem rademacherMoment_smul_const {p : ℝ} (hp : p ≠ 0) (a : ι → 𝕜) (y : E) :
    rademacherMoment p (fun i ↦ a i • y) = rademacherMoment p a * ‖y‖ := by
  have hs (ε : ι → ℤˣ) : ∑ i, ε i • a i • y = (∑ i, ε i • a i) • y := by
    rw [sum_smul]
    exact sum_congr rfl fun i _ ↦ (smul_assoc _ _ _).symm
  rw [rademacherMoment, rademacherMoment]
  simp_rw [hs, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg y), ← expect_mul]
  rw [Real.mul_rpow (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg y) _),
    ← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hp, Real.rpow_one]

end Scalar

/-! ### Two equal coefficients -/

/-- The moment of two equal vector coefficients at any nonzero exponent. -/
@[simp] theorem rademacherMoment_const_fin_two [NormedSpace ℝ E] {p : ℝ} (hp : p ≠ 0) (x : E) :
    rademacherMoment p (fun _ : Fin 2 ↦ x) = (2 : ℝ) ^ (1 - 1 / p) * ‖x‖ := by
  have hscalar : rademacherMoment p (fun _ : Fin 2 ↦ (1 : ℝ)) =
      (2 : ℝ) ^ (1 - 1 / p) := by
    rw [rademacherMoment_def, Fintype.expect_eq_sum_div_card, Fintype.sum_finTwoArrow]
    simp only [UnitsInt.univ, sum_pair (by decide : (1 : ℤˣ) ≠ -1),
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Real.zero_rpow hp]
    rw [show ((2 : ℝ) ^ p + 2 ^ p) / 4 = (2 : ℝ) ^ (p - 1) by
      rw [Real.rpow_sub_one (by norm_num)]
      ring, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  simpa only [one_smul, hscalar] using
    rademacherMoment_smul_const hp (fun _ : Fin 2 ↦ (1 : ℝ)) x

/-- Two equal coefficients give a necessary lower bound for every moment comparison
at nonzero exponents on any fixed real seminormed space with nontrivial topology. -/
theorem two_rpow_one_div_sub_one_div_le_of_rademacherMoment_le_mul
    [NormedSpace ℝ E] [NontrivialTopology E] {p q C : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hC : ∀ x : E, rademacherMoment q (fun _ : Fin 2 ↦ x) ≤
      C * rademacherMoment p (fun _ : Fin 2 ↦ x)) :
    (2 : ℝ) ^ (1 / p - 1 / q) ≤ C := by
  obtain ⟨x, hx⟩ := exists_norm_eq E (by norm_num : (0 : ℝ) ≤ 1)
  have h := hC x
  rw [rademacherMoment_const_fin_two hq, rademacherMoment_const_fin_two hp, hx,
    mul_one, mul_one] at h
  have hratio : (2 : ℝ) ^ (1 - 1 / q) / 2 ^ (1 - 1 / p) =
      (2 : ℝ) ^ (1 / p - 1 / q) := by
    rw [← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  rw [← hratio]
  exact (div_le_iff₀ (by positivity)).2 h

/-! ### Monotonicity in the exponent, Minkowski's inequality, and summand bounds -/

/-- `rademacherMoment p y` is monotone in the exponent `p` on `(0, ∞)`. -/
theorem rademacherMoment_mono_exponent {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (y : ι → E) :
    rademacherMoment p y ≤ rademacherMoment q y := by
  have hq : 0 < q := hp.trans_le hpq
  refine rademacherMoment_le_of_rpow_le hp (rademacherMoment_nonneg q y) ?_
  have hqp : 1 ≤ q / p := (one_le_div hp).2 hpq
  let N : ℝ := Fintype.card (ι → ℤˣ)
  have hN : 0 ≤ N⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hw : ∑ _ ∈ (univ : Finset (ι → ℤˣ)), N⁻¹ = 1 := by simp [N]
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun _ ↦ N⁻¹)
    (fun ε ↦ ‖∑ i, ε i • y i‖ ^ p) (fun _ _ ↦ hN) hw
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hqp
  have hexp (f : (ι → ℤˣ) → ℝ) : ∑ ε ∈ univ, N⁻¹ * f ε = 𝔼 ε : ι → ℤˣ, f ε := by
    rw [← mul_sum, expect_eq_sum_div_card, div_eq_inv_mul, card_univ]
  simp_rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp.ne', hexp] at hmean
  calc 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p
      ≤ ((𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ p) ^ (q / p)) ^ (p / q) := by
        rw [← Real.rpow_mul (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          div_mul_div_cancel₀ hp.ne', div_self hq.ne', Real.rpow_one]
    _ ≤ (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ q) ^ (p / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg
          (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) hmean (by positivity)
    _ = rademacherMoment q y ^ p := by
        rw [rademacherMoment, ← Real.rpow_mul
          (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_eq_div]

/-- Expresses `rademacherMoment p y` for `0 < p` as a normalized `PiLp` norm over the sign cube. -/
theorem rademacherMoment_eq_mul_norm_toLp {p : ℝ} (hp : 0 < p) (y : ι → E) :
    rademacherMoment p y =
      (2 ^ Fintype.card ι : ℝ) ^ (-(1 / p)) *
        ‖WithLp.toLp (ENNReal.ofReal p) (fun ε : ι → ℤˣ ↦ ∑ i, ε i • y i)‖ := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by simpa [ENNReal.toReal_ofReal hp.le] using hp
  rw [PiLp.norm_eq_sum hp', ENNReal.toReal_ofReal hp.le, rademacherMoment,
    expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_units_int]
  push_cast
  rw [div_eq_inv_mul, Real.mul_rpow (by positivity)
    (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _), Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity)]

/-- **Minkowski's inequality** for Rademacher moments: for `1 ≤ p`, `rademacherMoment p` is
subadditive. -/
theorem rademacherMoment_add_le {p : ℝ} (hp : 1 ≤ p) (y z : ι → E) :
    rademacherMoment p (y + z) ≤ rademacherMoment p y + rademacherMoment p z := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  simp_rw [rademacherMoment_eq_mul_norm_toLp hp₀, ← mul_add]
  gcongr
  have hsum : WithLp.toLp (ENNReal.ofReal p) (fun ε : ι → ℤˣ ↦ ∑ i, ε i • (y + z) i) =
      WithLp.toLp (ENNReal.ofReal p) (fun ε : ι → ℤˣ ↦ ∑ i, ε i • y i) +
        WithLp.toLp (ENNReal.ofReal p) (fun ε : ι → ℤˣ ↦ ∑ i, ε i • z i) := by
    ext ε : 1
    simp [Pi.add_apply, smul_add, sum_add_distrib]
  rw [hsum]
  exact norm_add_le _ _

/-- Reverse triangle inequality for `rademacherMoment p` when `1 ≤ p`. -/
theorem abs_rademacherMoment_sub_le {p : ℝ} (hp : 1 ≤ p) (y z : ι → E) :
    |rademacherMoment p y - rademacherMoment p z| ≤ rademacherMoment p (y - z) := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · have h := rademacherMoment_add_le hp (y - z) z
    simpa [sub_add_cancel] using sub_le_iff_le_add.2 h
  · have h := rademacherMoment_add_le hp (z - y) y
    have hneg : rademacherMoment p (z - y) = rademacherMoment p (y - z) := by
      rw [← neg_sub y z, rademacherMoment_neg]
    rw [sub_add_cancel, hneg] at h
    exact sub_le_iff_le_add.2 h

/-- For `0 < p`, the Rademacher `p`-th moment is bounded above by the sum of the norms. -/
theorem rademacherMoment_le_sum_norm {p : ℝ} (hp : 0 < p) (y : ι → E) :
    rademacherMoment p y ≤ ∑ i, ‖y i‖ := by
  refine rademacherMoment_le_of_rpow_le hp (sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
  refine expect_le univ_nonempty fun ε _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ ↦ norm_units_zsmul _ _)

/-- In a real normed space and for `1 ≤ p`, every member of a family has norm at most the
Rademacher `p`-th moment of the family. -/
theorem norm_le_rademacherMoment [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) (y : ι → E) (i : ι) :
    ‖y i‖ ≤ rademacherMoment p y := by
  refine le_trans ?_ (rademacherMoment_mono_exponent zero_lt_one hp y)
  rw [rademacherMoment_one]
  let σ := Equiv.mulLeft (-Pi.mulSingle i (-1) : ι → ℤˣ)
  have hσ (ε : ι → ℤˣ) : ∑ j, ε j • y j + ∑ j, σ ε j • y j = (2 : ℤ) • ε i • y i := by
    rw [← sum_add_distrib, ← Fintype.sum_ite_eq' i fun j ↦ (2 : ℤ) • ε j • y j]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp [σ, Units.smul_def, two_zsmul]
    · simp [σ, hj, Units.smul_def]
  have hle (ε : ι → ℤˣ) : 2 * ‖y i‖ ≤ ‖∑ j, ε j • y j‖ + ‖∑ j, σ ε j • y j‖ := by
    have h2 : ‖(2 : ℤ) • ε i • y i‖ = 2 * ‖y i‖ := by
      rw [norm_zsmul ℝ, norm_units_zsmul]; norm_num
    have := norm_add_le (∑ j, ε j • y j) (∑ j, σ ε j • y j)
    rwa [hσ, h2] at this
  have hσe : 𝔼 ε : ι → ℤˣ, ‖∑ j, σ ε j • y j‖ = 𝔼 ε : ι → ℤˣ, ‖∑ j, ε j • y j‖ :=
    Fintype.expect_equiv σ (fun ε ↦ ‖∑ j, σ ε j • y j‖) (fun ε ↦ ‖∑ j, ε j • y j‖) fun _ ↦ rfl
  have := expect_le_expect (s := univ) fun ε (_ : ε ∈ univ) ↦ hle ε
  rw [expect_const univ_nonempty, expect_add_distrib, hσe] at this
  linarith

end Moment

section Subtype

variable {α E : Type*} [DecidableEq α] [SeminormedAddCommGroup E]

/-- Padding a restriction to `s` with zeros on `t \ s` (`s ⊆ t`) gives the indicator-masked family
on `t`, with the same Rademacher `p`-th moment. -/
theorem rademacherMoment_subtype_eq_ite {s t : Finset α} (hst : s ⊆ t) (p : ℝ) (x : α → E) :
    rademacherMoment p (fun i : s ↦ x i) =
      rademacherMoment p (fun j : t ↦ if (j : α) ∈ s then x j else 0) := by
  have hf : Function.Injective (Set.inclusion hst) := Set.inclusion_injective hst
  rw [← rademacherMoment_extend_zero hf p (fun i : s ↦ x i)]
  congr 1
  ext ⟨j, hj⟩
  by_cases hjs : j ∈ s
  · simpa [hjs] using hf.extend_apply (fun i : s ↦ x i) 0 ⟨j, hjs⟩
  · simp [hjs]

end Subtype

section Normed

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space and for `p ≠ 0`, `rademacherMoment p y = 0` if and only if `y = 0`. -/
@[simp]
theorem rademacherMoment_eq_zero {p : ℝ} (hp : p ≠ 0) {y : ι → E} :
    rademacherMoment p y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ norm_le_zero_iff.1 ?_, fun h ↦ h ▸ rademacherMoment_zero hp⟩
  have h1 : rademacherMoment 1 y = 0 :=
    (rademacherMoment_eq_zero_iff one_ne_zero y).2 ((rademacherMoment_eq_zero_iff hp y).1 h)
  exact (norm_le_rademacherMoment le_rfl y i).trans_eq h1

end Normed

end TauCeti
