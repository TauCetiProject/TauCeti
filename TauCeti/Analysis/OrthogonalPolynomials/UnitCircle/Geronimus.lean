/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.Parameters
public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.SchurFunction
public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Support

/-!
# Geronimus' theorem

The Schur algorithm attaches to the Schur function `f` of a probability measure `μ` on the unit
circle its Schur parameters `γₙ`, and Szegő's recursion attaches to `μ` its Verblunsky coefficients
`αₙ`. Geronimus' theorem says that `γₙ = αₙ` for a nontrivial measure. More precisely, `γₙ = αₙ` as
long as `α₀, ..., αₙ₋₁` lie in the open unit disc; for a measure carried by exactly `N + 1` points
this covers the indices `n ≤ N`.

The proof uses functions of the second kind. Write `Φₙ = monicOP μ n` and
`Φₙ* = reversedPoly n Φₙ`, and let

`Aₙ(w) = ∫ z⁻ⁿ Φₙ(z) / (1 - w z⁻¹) dμ(z)` and `Bₙ(w) = ∫ z⁻ⁿ⁻¹ Φₙ*(z) / (1 - w z⁻¹) dμ(z)`.

Szegő's recursion gives `Aₙ₊₁ = Aₙ - conj αₙ Bₙ` and `w Bₙ₊₁ = Bₙ - αₙ Aₙ` on the unit disc, so the
quotients `Bₙ / Aₙ` obey the recursion of the Schur algorithm with the parameters `αₙ`. The first of
them is `f`, and `Bₙ(0) = αₙ Aₙ(0)` with `Aₙ(0) = ‖Φₙ‖² ≠ 0`.

## Main statements

* `TauCeti.schurParam_measureSchur_of_forall_norm_lt_one`: if `α₀, ..., αₙ₋₁` lie in the open unit
  disc, then the Schur parameter `γₙ` of the Schur function of `μ` is `αₙ`.
* `TauCeti.forall_norm_schurParam_measureSchur_lt_one_iff`: `γ₀, ..., γₙ₋₁` lie in the open unit
  disc if and only if `α₀, ..., αₙ₋₁` do.
* `TauCeti.schurParam_measureSchur`: **Geronimus' theorem**, the Schur parameters of the Schur
  function of a nontrivial probability measure are its Verblunsky coefficients.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), Theorem 3.1 in §3 of the preprint
  arXiv:math/0502485v1.
* S. Khrushchev, *Orthogonal Polynomials and Continued Fractions: From Euler's Point of View*,
  Encyclopedia of Mathematics and its Applications 122, Cambridge University Press, 2008,
  Theorems 8.20 and 8.21, p. 335.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Metric Polynomial Set Topology ComplexConjugate

namespace TauCeti

variable {μ : Measure Circle} {n : ℕ} {w : ℂ}

/-- The function `w ↦ ∫ z⁻ᵐ p(z) / (1 - w z⁻¹) dμ(z)`. For the orthogonal polynomials
`p = Φₙ` and `p = Φₙ*` these are the functions of the second kind. -/
private def secondKind (μ : Measure Circle) (p : ℂ[X]) (m : ℕ) (w : ℂ) : ℂ :=
  ∫ z : Circle, (z : ℂ)⁻¹ ^ m * p.eval (z : ℂ) / (1 - w * (z : ℂ)⁻¹) ∂μ

private theorem continuous_secondKind_integrand (p : ℂ[X]) (m : ℕ) (hw : w ∈ ball 0 1) :
    Continuous fun z : Circle ↦ (z : ℂ)⁻¹ ^ m * p.eval (z : ℂ) / (1 - w * (z : ℂ)⁻¹) := by
  have hinv : Continuous fun z : Circle ↦ (z : ℂ)⁻¹ :=
    continuous_subtypeVal.inv₀ Circle.coe_ne_zero
  exact ((hinv.pow m).mul (by fun_prop)).div (by fun_prop)
    (Circle.one_sub_mul_inv_coe_ne_zero (mem_ball_zero_iff.1 hw).ne)

private theorem integrable_secondKind_integrand [IsFiniteMeasure μ] (p : ℂ[X]) (m : ℕ)
    (hw : w ∈ ball 0 1) :
    Integrable (fun z : Circle ↦ (z : ℂ)⁻¹ ^ m * p.eval (z : ℂ) / (1 - w * (z : ℂ)⁻¹)) μ :=
  (continuous_secondKind_integrand p m hw).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem polyInner_X_pow_left (μ : Measure Circle) (p : ℂ[X]) (m : ℕ) :
    polyInner μ (X ^ m) p = ∫ z : Circle, (z : ℂ)⁻¹ ^ m * p.eval (z : ℂ) ∂μ := by
  simp [polyInner_def, ← Circle.coe_inv_eq_conj]

private theorem secondKind_zero (μ : Measure Circle) (p : ℂ[X]) (m : ℕ) :
    secondKind μ p m 0 = polyInner μ (X ^ m) p := by
  simp [secondKind, polyInner_X_pow_left]

/-- Splitting off the first term of the geometric series of `1 / (1 - w z⁻¹)`. -/
private theorem secondKind_eq_add [IsFiniteMeasure μ] (p : ℂ[X]) (m : ℕ) (hw : w ∈ ball 0 1) :
    secondKind μ p m w = polyInner μ (X ^ m) p + w * secondKind μ p (m + 1) w := by
  rw [polyInner_X_pow_left, secondKind, secondKind, ← integral_const_mul, ← integral_add]
  · congr 1 with z
    have h := Circle.one_sub_mul_inv_coe_ne_zero (mem_ball_zero_iff.1 hw).ne z
    rw [div_eq_iff h, add_mul, mul_div_assoc', div_mul_cancel₀ _ h]
    ring
  · simpa [← Circle.coe_inv_eq_conj] using integrable_conj_eval_mul_eval (μ := μ) (X ^ m) p
  · exact (integrable_secondKind_integrand p (m + 1) hw).const_mul w

private theorem secondKind_sub [IsFiniteMeasure μ] (p q : ℂ[X]) (m : ℕ) (hw : w ∈ ball 0 1) :
    secondKind μ (p - q) m w = secondKind μ p m w - secondKind μ q m w := by
  rw [secondKind, secondKind, secondKind, ← integral_sub (integrable_secondKind_integrand p m hw)
    (integrable_secondKind_integrand q m hw)]
  simp only [eval_sub, mul_sub, sub_div]

private theorem secondKind_C_mul (μ : Measure Circle) (c : ℂ) (p : ℂ[X]) (m : ℕ) (w : ℂ) :
    secondKind μ (C c * p) m w = c * secondKind μ p m w := by
  rw [secondKind, secondKind, ← integral_const_mul]
  simp only [eval_mul, eval_C, mul_left_comm _ c, mul_div_assoc]

private theorem secondKind_X_mul (μ : Measure Circle) (p : ℂ[X]) (m : ℕ) (w : ℂ) :
    secondKind μ (X * p) (m + 1) w = secondKind μ p m w := by
  rw [secondKind, secondKind]
  congr 1 with z
  rw [eval_mul, eval_X, pow_succ, mul_assoc, inv_mul_cancel_left₀ z.coe_ne_zero]

private theorem continuousAt_secondKind_zero [IsFiniteMeasure μ] (p : ℂ[X]) (m : ℕ) :
    ContinuousAt (secondKind μ p m) 0 := by
  have hball : ball (0 : ℂ) (1 / 2) ∈ 𝓝 0 := ball_mem_nhds 0 (by norm_num)
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  refine continuousAt_of_dominated (bound := fun z : Circle ↦ 2 * ‖p.eval (z : ℂ)‖) ?_ ?_ ?_ ?_
  · filter_upwards [hball] with w hw
    exact (continuous_secondKind_integrand p m (hsub hw)).aestronglyMeasurable
  · filter_upwards [hball] with w hw
    refine ae_of_all _ fun z ↦ ?_
    have hle : 1 / 2 ≤ ‖1 - w * (z : ℂ)⁻¹‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (w * (z : ℂ)⁻¹)
      rw [norm_one, show ‖w * (z : ℂ)⁻¹‖ = ‖w‖ by simp] at h
      linarith [mem_ball_zero_iff.1 hw]
    rw [norm_div, norm_mul, norm_pow, norm_inv, Circle.norm_coe, inv_one, one_pow, one_mul,
      div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (p.eval (z : ℂ))]
  · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  · refine ae_of_all _ fun z ↦ ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)

/-! ### The two recursions -/

/-- `Aₙ₊₁ = Aₙ - conj αₙ Bₙ`. -/
private theorem secondKind_monicOP_succ [IsFiniteMeasure μ]
    (hμ : ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0) (hw : w ∈ ball 0 1) :
    secondKind μ (monicOP μ (n + 1)) (n + 1) w = secondKind μ (monicOP μ n) n w -
      conj (verblunsky μ n) * secondKind μ (reversedPoly n (monicOP μ n)) (n + 1) w := by
  rw [monicOP_succ_of_forall_degree_lt hμ, secondKind_sub _ _ _ hw, secondKind_X_mul,
    secondKind_C_mul]

/-- `w Bₙ₊₁ = Bₙ - αₙ Aₙ`. -/
private theorem mul_secondKind_reversedPoly_monicOP_succ [IsFiniteMeasure μ]
    (hμ : ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0) (hw : w ∈ ball 0 1) :
    w * secondKind μ (reversedPoly (n + 1) (monicOP μ (n + 1))) (n + 1 + 1) w =
      secondKind μ (reversedPoly n (monicOP μ n)) (n + 1) w -
        verblunsky μ n * secondKind μ (monicOP μ n) n w := by
  have h := secondKind_eq_add (μ := μ) (reversedPoly (n + 1) (monicOP μ (n + 1))) (n + 1) hw
  rw [polyInner_X_pow_reversedPoly_monicOP_eq_zero n.succ_pos le_rfl, zero_add] at h
  rw [← h, reversedPoly_monicOP_succ_of_forall_degree_lt hμ, mul_assoc, secondKind_sub _ _ _ hw,
    secondKind_C_mul, secondKind_X_mul]

/-- `A₀ = (F + 1) / 2`, with `F` the Herglotz transform of `μ`. -/
private theorem secondKind_one_zero [IsProbabilityMeasure μ] (hw : w ∈ ball 0 1) :
    secondKind μ 1 0 w = (μ.herglotzTransform w + 1) / 2 := by
  have h : μ.herglotzTransform w = 2 * secondKind μ 1 0 w - 1 := by
    have h1 : (1 : ℂ) = ∫ _ : Circle, (1 : ℂ) ∂μ := by simp
    conv_rhs => rw [h1]
    rw [herglotzTransform_def, secondKind, ← integral_const_mul,
      ← integral_sub ((integrable_secondKind_integrand 1 0 hw).const_mul 2) (integrable_const _)]
    congr 1 with z
    have hz := z.coe_ne_zero
    have hzw := Circle.coe_sub_ne_zero (mem_ball_zero_iff.1 hw).ne z
    simp only [eval_one, pow_zero, mul_one]
    field_simp
    ring
  rw [h]
  ring

/-- The Schur function of `μ` is `B₀ / A₀`. -/
private theorem measureSchur_mul_secondKind [IsProbabilityMeasure μ] (hw : w ∈ ball 0 1)
    (hw0 : w ≠ 0) : measureSchur μ w * secondKind μ (monicOP μ 0) 0 w =
      secondKind μ (reversedPoly 0 (monicOP μ 0)) 1 w := by
  have h := secondKind_eq_add (μ := μ) 1 0 hw
  have hF := μ.herglotzTransform_add_one_ne_zero hw
  rw [pow_zero, polyInner_one_one, probReal_univ, Complex.ofReal_one, zero_add,
    secondKind_one_zero hw] at h
  rw [monicOP_zero, reversedPoly_one, pow_zero, secondKind_one_zero hw,
    measureSchur_of_ne_zero μ hw0]
  refine mul_left_cancel₀ hw0 ?_
  rw [← sub_eq_iff_eq_add'.2 h]
  field_simp
  ring

/-! ### Geronimus' theorem -/

/-- If `g` is continuous at `0` and `g Aₙ = Bₙ` off `0`, then `g 0 = αₙ`. -/
private theorem apply_zero_eq_verblunsky [IsFiniteMeasure μ]
    (hμ : ∀ p : ℂ[X], p.degree < (n + 1 : ℕ) → polyInner μ p p = 0 → p = 0) {g : ℂ → ℂ}
    (hg₀ : ContinuousAt g 0)
    (hg : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → g w * secondKind μ (monicOP μ n) n w =
      secondKind μ (reversedPoly n (monicOP μ n)) (n + 1) w) :
    g 0 = verblunsky μ n := by
  have hA : secondKind μ (monicOP μ n) n 0 ≠ 0 := by
    -- `Aₙ(0) = ⟨zⁿ, Φₙ⟩ = ‖Φₙ‖²`.
    have hlt : (monicOP μ n - X ^ n).degree < (n : WithBot ℕ) := by
      have h := degree_sub_lt_left (p := monicOP μ n) (q := X ^ n) (by simp)
        (monicOP_monic μ n).ne_zero (by simp)
      rwa [degree_monicOP] at h
    have h := polyInner_monicOP_eq_zero_of_degree_lt (μ := μ) hlt
    rw [polyInner_sub_left, sub_eq_zero] at h
    rw [secondKind_zero, ← h]
    exact re_polyInner_self_pos_iff.1 (re_polyInner_monicOP_self_pos hμ)
  have hg0 : g 0 * secondKind μ (monicOP μ n) n 0 =
      secondKind μ (reversedPoly n (monicOP μ n)) (n + 1) 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ))
      ((hg₀.mul (continuousAt_secondKind_zero _ _)).tendsto.mono_left nhdsWithin_le_nhds)
      ((continuousAt_secondKind_zero _ _).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
      with w hw0 hw using hg w hw hw0
  have hB := mul_secondKind_reversedPoly_monicOP_succ (μ := μ)
    (fun p hp ↦ hμ p (hp.trans (by exact_mod_cast n.lt_succ_self))) (mem_ball_self one_pos)
  rw [zero_mul, ← hg0, ← sub_mul] at hB
  exact sub_eq_zero.1 ((mul_eq_zero.1 hB.symm).resolve_right hA)

/-- The `n`-th iterate of the Schur algorithm for the Schur function of `μ` is `Bₙ / Aₙ`. -/
private theorem iterate_schurStep_measureSchur_mul [IsProbabilityMeasure μ]
    (h : ∀ j < n, ‖verblunsky μ j‖ < 1) (hw : w ∈ ball 0 1) (hw0 : w ≠ 0) :
    schurStep^[n] (measureSchur μ) w * secondKind μ (monicOP μ n) n w =
      secondKind μ (reversedPoly n (monicOP μ n)) (n + 1) w := by
  induction n generalizing w with
  | zero => exact measureSchur_mul_secondKind hw hw0
  | succ n ih =>
    have hdef := forall_degree_lt_succ_iff_forall_norm_verblunsky_lt_one.2 fun j hj ↦
      h j (hj.trans n.lt_succ_self)
    have hdef' : ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0 := fun p hp ↦
      hdef p (hp.trans (by exact_mod_cast n.lt_succ_self))
    have hg := (isSchurFunction_measureSchur μ).iterate_schurStep n
    replace ih {w : ℂ} := ih (w := w) fun j hj ↦ h j (hj.trans n.lt_succ_self)
    have hg0 := apply_zero_eq_verblunsky hdef
      (hg.analyticAt (mem_ball_self one_pos)).continuousAt fun w hw hw0 ↦ ih hw hw0
    have hden : 1 - schurStep^[n] (measureSchur μ) w * conj (verblunsky μ n) ≠ 0 := by
      refine sub_ne_zero.2 fun h1 ↦ ?_
      have h1 := congrArg norm h1
      rw [norm_one, norm_mul, Complex.norm_conj] at h1
      nlinarith [h n n.lt_succ_self, hg.norm_apply_le_one hw, norm_nonneg (verblunsky μ n)]
    refine mul_left_cancel₀ hw0 ?_
    rw [Function.iterate_succ_apply', schurStep_apply_of_ne hw0, hg0,
      mul_secondKind_reversedPoly_monicOP_succ hdef' hw, secondKind_monicOP_succ hdef' hw,
      ← ih hw hw0]
    field_simp

/-- **Geronimus' theorem at one index.** If the Verblunsky coefficients `α₀, ..., αₙ₋₁` of a
probability measure lie in the open unit disc, then `αₙ` is the `n`-th Schur parameter of its Schur
function. For a measure carried by exactly `N + 1` points this applies to `n ≤ N`. -/
theorem schurParam_measureSchur_of_forall_norm_lt_one [IsProbabilityMeasure μ]
    (h : ∀ j < n, ‖verblunsky μ j‖ < 1) : schurParam (measureSchur μ) n = verblunsky μ n := by
  rw [schurParam_apply]
  exact apply_zero_eq_verblunsky (forall_degree_lt_succ_iff_forall_norm_verblunsky_lt_one.2 h)
    (((isSchurFunction_measureSchur μ).iterate_schurStep n).analyticAt
      (mem_ball_self one_pos)).continuousAt
    fun _ hw hw0 ↦ iterate_schurStep_measureSchur_mul h hw hw0

/-- The Schur parameters `γ₀, ..., γₙ₋₁` of the Schur function of a probability measure lie in the
open unit disc if and only if the Verblunsky coefficients `α₀, ..., αₙ₋₁` do. -/
theorem forall_norm_schurParam_measureSchur_lt_one_iff [IsProbabilityMeasure μ] :
    (∀ j < n, ‖schurParam (measureSchur μ) j‖ < 1) ↔ ∀ j < n, ‖verblunsky μ j‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.forall_lt_succ_right, Nat.forall_lt_succ_right, ih]
    exact and_congr_right fun h ↦ by rw [schurParam_measureSchur_of_forall_norm_lt_one h]

/-- **Geronimus' theorem.** The Schur parameters of the Schur function of a nontrivial probability
measure on the unit circle are its Verblunsky coefficients. -/
theorem schurParam_measureSchur (μ : Measure Circle) [IsProbabilityMeasure μ]
    (hμ : IsNontrivial μ) : schurParam (measureSchur μ) = verblunsky μ :=
  funext fun _ ↦ schurParam_measureSchur_of_forall_norm_lt_one fun j _ ↦
    norm_verblunsky_lt_one hμ j

end TauCeti
