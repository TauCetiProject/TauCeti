/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.Harnack.Inhomogeneous
import TauCeti.Analysis.PDE.Regularity.InverseCoercive
import TauCeti.Analysis.PDE.Regularity.InverseCoercive.LowerOrder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Pointwise Harnack inequalities for classical divergence-form solutions and supersolutions

For a classical solution or supersolution with continuously differentiable principal coefficients,
Green's identity provides the weak equation or inequality on an interior ball. The weak Moser
estimates on that ball give pointwise bounds for the continuous function.

For nonnegative solutions, the values at any two points of the inner ball are comparable. The
lower-order version of this estimate allows measurable drift and potential and uses bounds on their
rescaled sizes. Both estimates for solutions go through the inverse-coercive form of the
ellipticity hypothesis, so that their constants depend on the ellipticity constants `λ, Λ` only
through `(Λ/λ)²`.

For nonnegative supersolutions `-div(a ∇g) ≥ f` of the principal equation, with `f ∈ Lᵖ` and
`p > n / 2`, the weak Harnack inequality bounds an `Lˢ` average of `g` by its value at any point of
the inner ball and the norm of `f`. Its constant depends on `λ` and `Λ` themselves, as well as on
`n`, `p`, `s` and the normalization of the Haar measure.

## Main statements

* `TauCeti.PDE.exists_pos_forall_le_mul_of_divMatrixGradient_eq_zero`: the pointwise estimate for
  the principal equation, uniform over coefficient fields with a fixed upper bound on the squared
  ellipticity ratio.
* `TauCeti.PDE.exists_pos_setAverage_rpow_rpow_inv_le_mul_add_of_divMatrixGradient_le`: the weak
  Harnack inequality at every point, for nonnegative classical supersolutions of the principal
  equation with a right-hand side.
* `TauCeti.PDE.exists_pos_forall_le_mul_of_divMatrixGradient_eq_lowerOrder`: the pointwise
  estimate in the presence of drift and potential, uniform over coefficient fields with a fixed
  upper bound on the squared ellipticity ratio and on the rescaled lower-order coefficients.

Otis Chodosh proved the principal-equation bridge and estimate. Riccardo Brasca extended the
argument to measurable drift and potential.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.18 and 8.20.
-/

public noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace Filter
open scoped ContDiff Distributions Gradient InnerProductSpace Matrix ENNReal NNReal Topology

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]

local notation "E" => EuclideanSpace ℝ ι

variable [DecidableEq ι]

include μ in
/-- For a nonnegative classical solution of `div(A ∇g) = 0` on the fourfold ball,
Moser's pointwise comparison constant on the inner ball depends only on an upper bound for the
squared ellipticity ratio, dimension and normalization of the additive Haar measure. The ambient
open set contains the closed fourfold ball and carries the differentiability hypotheses. -/
theorem exists_pos_forall_le_mul_of_divMatrixGradient_eq_zero (ratio : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Opens E} {a : E → Matrix ι ι ℝ} {g : E → ℝ}
      {lam Lam : ℝ} {x₀ : E} {r : ℝ},
      closedBall x₀ (4 * r) ⊆ U → (∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U) →
      ContDiffOn ℝ 2 g U →
      UniformlyEllipticOn (ball x₀ (4 * r)) a lam Lam → Lam ^ 2 / lam ≤ ratio * lam →
      (∀ᵐ x ∂μ.restrict (ball x₀ (4 * r)), 0 ≤ g x) →
      (∀ᵐ x ∂μ.restrict (ball x₀ (4 * r)), divMatrixGradient a g x = 0) →
      ∀ y ∈ ball x₀ r, ∀ z ∈ ball x₀ r, g y ≤ C * g z := by
  classical
  obtain ⟨C, hC, hH⟩ := exists_ae_ae_value_le_mul_value_of_isUniformlyEllipticAE (mu := μ) ratio
  refine ⟨C, hC, ?_⟩
  intro U a g lam Lam x₀ r hsub ha hg hA hratio hg₀ heq
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hsmall : ball x₀ r ⊆ ball x₀ (4 * r) := ball_subset_ball (by linarith)
  obtain ⟨v, hv, hweak, haB⟩ := exists_w1p_weak_ball (b := 0) (c := 0) hsub ha hg
    MemLp.zero MemLp.zero (by simpa using heq)
  have hv₀ : ∀ᵐ x ∂μ.restrict (ball x₀ (4 * r)), 0 ≤ W1p.value v x := by
    filter_upwards [hv, hg₀] with x hx hpos
    exact hx ▸ hpos
  have hae := hH (hA.isUniformlyEllipticAE isOpen_ball.measurableSet.nullMeasurableSet)
    hratio haB hweak hv₀
  exact ContinuousOn.forall_le_mul_of_ae_ae
    (hg.continuousOn.mono (hsmall.trans (ball_subset_closedBall.trans hsub))) isOpen_ball
    (ae_mono (Measure.restrict_mono hsmall le_rfl) hv) hae

omit [DecidableEq ι] in
/-- Let the coefficients `a` be `C¹` and `g` be `C²` near a closed ball, with `-div(a ∇g) ≥ f` on
the ball for a function `f` in `Lᵖ`. Then `g` has a Sobolev representative on the ball which is a
weak supersolution for a datum `h ∈ Lᵖ` with `‖h‖ₚ ≤ ‖f‖ₚ`. -/
private theorem exists_w1p_ball_supersolution {U : Opens E} {a : E → Matrix ι ι ℝ} {f g : E → ℝ}
    {x₀ : E} {R : ℝ} {p : ℝ≥0} (hsub : closedBall x₀ R ⊆ U)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U) (hg : ContDiffOn ℝ 2 g U)
    (hf : MemLp f p (μ.restrict (ball x₀ R)))
    (hle : ∀ᵐ x ∂μ.restrict (ball x₀ R), divMatrixGradient a g x ≤ -f x) :
    let B : Opens E := ⟨ball x₀ R, isOpen_ball⟩
    ∃ (v : W1p μ B 2) (h : E → ℝ), W1p.value v =ᵐ[μ.restrict B] g ∧
      AEStronglyMeasurable a (μ.restrict B) ∧ MemLp h p (μ.restrict B) ∧
      (eLpNorm h p (μ.restrict B)).toReal ≤ (eLpNorm f p (μ.restrict B)).toReal ∧
      ∀ w : W1p0 μ B 2, (∀ᵐ x ∂μ.restrict B, 0 ≤ W1p.value (w : W1p μ B 2) x) →
        ∫ x in B, h x * W1p.value (w : W1p μ B 2) x ∂μ ≤
          energyFormH1 a 0 0 v (w : W1p μ B 2) := by
  intro B
  -- `g` represents an element of `H¹(B)`, whose energy form is given by Green's identity.
  obtain ⟨v, hv, hgreen, haB⟩ :=
    exists_w1p_ball_energyFormH1_eq_neg_setIntegral_divMatrixGradient (mu := μ) hsub ha hg
  have hdc : ContinuousOn (divMatrixGradient a g) (closedBall x₀ R) :=
    (contDiffOn_divMatrixGradient (k := 0) U.isOpen (by simpa using ha)
      (by simpa using hg)).continuousOn.mono hsub
  have hL (q : ℝ≥0∞) {k : E → ℝ} (hk : ContinuousOn k (closedBall x₀ R)) :
      MemLp k q (μ.restrict B) :=
    hk.memLp_restrict_of_subset_isCompact (isCompact_closedBall x₀ R) measurableSet_ball
      ball_subset_closedBall q
  -- The datum is the continuous function `h = min (-div(a ∇g)) 0`, which is bounded by `|f|`.
  let h (x : E) : ℝ := min (-divMatrixGradient a g x) 0
  have hh (q : ℝ≥0∞) : MemLp h q (μ.restrict B) :=
    hL q fun x hx ↦ (hdc.neg x hx).min continuousWithinAt_const
  refine ⟨v, h, hv, haB, hh p, ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_ae (hh p).aestronglyMeasurable (hle.mono fun x hx ↦ ?_)), fun w hw ↦ ?_⟩
  · simp only [h, Real.norm_eq_abs, abs_of_nonpos (min_le_right _ (0 : ℝ))]
    rcases min_cases (-divMatrixGradient a g x) 0 with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he]
    · exact (by linarith : _ ≤ -f x).trans (neg_le_abs _)
    · simp
  · rw [hgreen, ← integral_neg]
    have hw₂ : MemLp (W1p.value (w : W1p μ B 2)) 2 (μ.restrict B) := Lp.memLp _
    refine integral_mono_ae ((hh 2).integrable_mul hw₂) (hw₂.integrable_mul (hL 2 hdc)).neg ?_
    filter_upwards [hw] with x hwx
    have := mul_le_mul_of_nonneg_right (min_le_left (-divMatrixGradient a g x) 0) hwx
    linarith

include μ in
/-- **The weak Harnack inequality for classical supersolutions.** Let `n` be the dimension, let
`p ≥ 1` with `p > n / 2`, and let `s > 0` with `(n - 2) s < n`. There is `C > 0`, depending only on
`λ`, `Λ`, `n`, `p`, `s` and the normalization of the Haar measure, with the following property. For
`C¹` coefficients `a` which are uniformly elliptic on `ball x₀ (2 * R)` with lower constant `λ` and
upper constant `Λ`, every `C²` function `g` which is nonnegative on `ball x₀ (2 * R)` and satisfies
`-div(a ∇g) ≥ f` there, for a function `f` in `Lᵖ`, obeys

`(⨍_{B(x₀, R)} g^s)^{1/s} ≤ C (g x + R^(2 - n/p) ‖f‖_{Lᵖ(B(x₀, 2R))} / λ)`

at every point `x ∈ ball x₀ R`. The ambient open set contains the closed ball of radius `2 * R` and
carries the differentiability hypotheses. -/
theorem exists_pos_setAverage_rpow_rpow_inv_le_mul_add_of_divMatrixGradient_le
    (lam Lam : ℝ) {p : ℝ≥0} (hp : 1 ≤ p) (hpn : (Fintype.card ι : ℝ) < 2 * p) {s : ℝ} (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Opens E} {a : E → Matrix ι ι ℝ} {f g : E → ℝ} {x₀ : E} {R : ℝ},
      closedBall x₀ (2 * R) ⊆ U → (∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U) →
      ContDiffOn ℝ 2 g U → UniformlyEllipticOn (ball x₀ (2 * R)) a lam Lam →
      MemLp f p (μ.restrict (ball x₀ (2 * R))) →
      (∀ᵐ x ∂μ.restrict (ball x₀ (2 * R)), 0 ≤ g x) →
      (∀ᵐ x ∂μ.restrict (ball x₀ (2 * R)), divMatrixGradient a g x ≤ -f x) →
      ∀ x ∈ ball x₀ R, (⨍ y in ball x₀ R, g y ^ s ∂μ) ^ s⁻¹ ≤
        C * (g x + R ^ (2 - (Fintype.card ι : ℝ) / p) *
          (eLpNorm f p (μ.restrict (ball x₀ (2 * R)))).toReal / lam) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- In dimension zero the ball is a point.
    refine ⟨1, one_pos, fun {U a f g x₀ R} hsub _ hg hA _ hg₀ _ x hx ↦ ?_⟩
    have hR : 0 < R := pos_of_mem_ball hx
    have hgx : 0 ≤ g x := ContinuousOn.le_of_ae_le (μ := μ) isOpen_ball continuousOn_const
      (hg.continuousOn.mono (ball_subset_closedBall.trans hsub)) hg₀ x
        (ball_subset_ball (by linarith) hx)
    have hconst : (fun y ↦ g y ^ s) = fun _ ↦ g x ^ s :=
      funext fun y ↦ by rw [Subsingleton.elim y x]
    rw [hconst, setAverage_const (measure_ball_pos μ x₀ hR).ne' measure_ball_lt_top.ne,
      Real.rpow_rpow_inv hgx hs.ne', one_mul]
    have := hA.pos
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨C, hC, hH⟩ := exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_of_memLp_add_divergence
    (mu := μ) (lam := lam) (Lam := Lam) hp hpn (q := Fintype.card ι + 3)
    (by push_cast; linarith [(Fintype.card ι).cast_nonneg (α := ℝ)]) (by push_cast; linarith) hs hsn
  refine ⟨C, hC, ?_⟩
  intro U a f g x₀ R hsub ha hg hA hf hg₀ hle x hx
  have hR : 0 < R := pos_of_mem_ball hx
  have hsmall : ball x₀ R ⊆ ball x₀ (2 * R) := ball_subset_ball (by linarith)
  let B : Opens E := ⟨ball x₀ (2 * R), isOpen_ball⟩
  have hBU : (B : Set E) ⊆ U := ball_subset_closedBall.trans hsub
  obtain ⟨v, h, hv, haB, hh, hhf, hweak⟩ := exists_w1p_ball_supersolution hsub ha hg hf hle
  obtain ⟨-, hae⟩ := hH (Omega := B) hA haB hh (F := 0) MemLp.zero
    (fun w hw ↦ by
      simp only [Pi.zero_apply, inner_zero_left, integral_zero, sub_zero]
      exact hweak w hw)
    (by filter_upwards [hv, hg₀] with x hx hpos
        exact hx ▸ hpos) Subset.rfl
  replace hv : W1p.value v =ᵐ[μ.restrict (ball x₀ R)] g :=
    ae_mono (Measure.restrict_mono hsmall le_rfl) hv
  have hav : ⨍ y in ball x₀ R, W1p.value v y ^ s ∂μ = ⨍ y in ball x₀ R, g y ^ s ∂μ :=
    average_congr (hv.mono fun y hy ↦ by simp only [hy])
  -- Both sides are continuous on the inner ball, so the inequality holds at every point.
  refine ContinuousOn.le_of_ae_le (μ := μ) isOpen_ball continuousOn_const
    (continuousOn_const.mul ((hg.continuousOn.mono (hsmall.trans hBU)).add continuousOn_const))
    ?_ x hx
  filter_upwards [hae, hv] with y hy hvy
  rw [hav, hvy] at hy
  refine hy.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC.le)
  simp only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhf (Real.rpow_nonneg hR.le _))
    hA.pos.le

include μ in
/-- Moser's pointwise Harnack estimate for a nonnegative classical solution with bounded measurable
drift and potential on the fourfold ball. The comparison constant depends only on an upper bound
`ratio` for the squared ellipticity ratio, a bound `σ` for the rescaled sizes `βr/λ` and `γr²/λ`
of the lower-order coefficients, the dimension and the normalization of the Haar measure. -/
theorem exists_pos_forall_le_mul_of_divMatrixGradient_eq_lowerOrder (ratio σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U : Opens E} {a : E → Matrix ι ι ℝ} {b : E → E} {c g : E → ℝ}
      {lam Lam β γ r : ℝ} {x₀ : E},
      let R := 4 * r
      closedBall x₀ R ⊆ U → (∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) U) →
      ContDiffOn ℝ 2 g U → UniformlyEllipticOn (ball x₀ R) a lam Lam →
      Lam ^ 2 / lam ≤ ratio * lam → AEStronglyMeasurable b (μ.restrict (ball x₀ R)) →
      AEStronglyMeasurable c (μ.restrict (ball x₀ R)) →
      (∀ x ∈ ball x₀ R, ‖b x‖ ≤ β) → (∀ x ∈ ball x₀ R, ‖c x‖ ≤ γ) →
      (∀ᵐ x ∂μ.restrict (ball x₀ R), 0 ≤ g x) →
      (∀ᵐ x ∂μ.restrict (ball x₀ R), divMatrixGradient a g x = ⟪b x, ∇ g x⟫_ℝ + c x * g x) →
      β * r ≤ σ * lam → γ * r ^ 2 ≤ σ * lam →
      ∀ y ∈ ball x₀ r, ∀ z ∈ ball x₀ r, g y ≤ C * g z := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, one_pos, ?_⟩
    intro U a b c g lam Lam β γ r x₀ R _ _ _ _ _ _ _ _ _ _ _ _ _ y _ z _
    rw [Subsingleton.elim y z, one_mul]
  obtain ⟨C, hC, hH⟩ :=
    IsUniformlyEllipticAE.exists_ae_ae_value_le_mul_value_lowerOrder (mu := μ) ratio σ
  refine ⟨C, hC, ?_⟩
  intro U a b c g lam Lam β γ r x₀ R hsub ha hg hA hratio hb hc hb' hc' hg₀ heq hβ hγ
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hsmall : ball x₀ r ⊆ ball x₀ R := ball_subset_ball (by dsimp [R]; linarith)
  have hbLp := memLp_top_of_bound hb β ((ae_restrict_mem isOpen_ball.measurableSet).mono hb')
  have hcLp := memLp_top_of_bound hc γ ((ae_restrict_mem isOpen_ball.measurableSet).mono hc')
  obtain ⟨v, hv, hweak, haB⟩ := exists_w1p_weak_ball hsub ha hg hbLp hcLp heq
  have hv₀ : ∀ᵐ x ∂μ.restrict (ball x₀ R), 0 ≤ W1p.value v x := by
    filter_upwards [hv, hg₀] with x hx hpos
    exact hx ▸ hpos
  have hae := hH (Omega := ⟨ball x₀ R, isOpen_ball⟩)
    (hA.isUniformlyEllipticAE isOpen_ball.measurableSet.nullMeasurableSet) hratio haB hb hc hb'
    hc' hweak hv₀ Subset.rfl hβ hγ
  exact ContinuousOn.forall_le_mul_of_ae_ae
    (hg.continuousOn.mono (hsmall.trans (ball_subset_closedBall.trans hsub))) isOpen_ball
    (ae_mono (Measure.restrict_mono hsmall le_rfl) hv) hae

end TauCeti.PDE
