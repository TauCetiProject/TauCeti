/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.ClosedBall.Conformal.Basic
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary

/-!
# Rotationally symmetric conformal metrics on the closed unit ball

Let `B` be the closed unit ball of a real inner product space `E` of dimension `n + 1`, with its
Euclidean metric `g` (`TauCeti.closedBallEuclideanMetric`), and for an analytic `φ : ℝ → ℝ` let
`ĝ = e^{2φ(|x|²)} g` and `b(r) = r e^{φ(r²)}`. At every point of the unit sphere `∂B`,

`II^ĝ = e^{φ(1)} (1 + 2φ′(1)) h = b′(1) h`

(`TauCeti.boundarySecondFundamentalForm_closedBall_rescale_exp_two_mul_comp_norm_sq`,
`TauCeti.deriv_mul_exp_comp_sq_one`), where `h` is the induced metric of `g`. So for `n ≥ 1` the
sphere is strictly convex for `ĝ` exactly when `b′(1) > 0`
(`TauCeti.isStrictlyConvexAt_closedBall_rescale_exp_two_mul_comp_norm_sq_iff`,
`TauCeti.isStrictlyConvexBoundary_closedBall_rescale_exp_two_mul_comp_norm_sq_iff`), strictly
concave exactly when `b′(1) < 0`, and totally geodesic when `b′(1) = 0`; this is the
outer-boundary form of the Herglotz condition.

For `φ(s) = s² - 2s`, `b′(r) = e^{r⁴ - 2r²} (2r² - 1)²`
(`TauCeti.deriv_mul_exp_sq_sq_sub_two_mul_sq`), so `b′(1) = e^{-1} > 0` and the unit sphere is
strictly convex for `n ≥ 1`
(`TauCeti.isStrictlyConvexBoundary_closedBall_rescale_exp_two_mul_sq_sub_two_mul`), although
`b′(1/√2) = 0`: the outer-boundary test does not give `b′ > 0` on `(0, 1]`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 2.5.2 and Corollary 2.5.3.
-/

public section

open Bundle Metric Module
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For an analytic `φ : ℝ → ℝ`, the conformal factor `x ↦ e^{2φ(|x|²)}` is analytic. -/
theorem contDiff_exp_two_mul_comp_norm_sq {φ : ℝ → ℝ} (hφ : ContDiff ℝ ω φ) :
    ContDiff ℝ ω fun y : E ↦ Real.exp (2 * φ (‖y‖ ^ 2)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (hφ.comp (contDiff_norm_sq ℝ)))

/-- On the unit sphere, `x ↦ e^{2φ(|x|²)}` has derivative `4 φ′(1) e^{2φ(1)}` in the radial
direction. -/
private theorem fderiv_exp_two_mul_comp_norm_sq_apply_self {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) {x : E} (hx : ‖x‖ = 1) :
    fderiv ℝ (fun y : E ↦ Real.exp (2 * φ (‖y‖ ^ 2))) x x =
      4 * deriv φ 1 * Real.exp (2 * φ 1) := by
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  have h2 := ((hφ (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x h1).const_mul 2
  have h3 : HasFDerivAt (fun y : E ↦ Real.exp (2 * φ (‖y‖ ^ 2))) _ x := h2.exp
  rw [h3.fderiv]
  simp [hx]
  ring

variable [Fact (finrank ℝ E = n + 1)]

/-- **The second fundamental form of the sphere for `e^{2φ(|x|²)} g`.** For an analytic
`φ : ℝ → ℝ` and `ĝ = e^{2φ(|x|²)} g` on the closed unit ball, `II^ĝ = e^{φ(1)} (1 + 2φ′(1)) h`
at every point of the unit sphere. -/
theorem boundarySecondFundamentalForm_closedBall_rescale_exp_two_mul_comp_norm_sq {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ω φ) (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (2 * φ (‖y‖ ^ 2))) ∘ Subtype.val)
          ((contDiff_exp_two_mul_comp_norm_sq hφ).contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundarySecondFundamentalForm q u w) =
    Real.exp (φ 1) * (1 + 2 * deriv φ 1) * boundaryInducedForm q u w := by
  have hq : ‖((q : closedBall (0 : E) 1) : E)‖ = 1 :=
    (isBoundaryPoint_closedBall_iff (n := n + 1)).mp q.property
  refine (boundarySecondFundamentalForm_closedBall_rescale
    (contDiff_exp_two_mul_comp_norm_sq hφ) (fun _ _ ↦ Real.exp_pos _) q u w).trans ?_
  have hs : √(Real.exp (2 * φ 1)) = Real.exp (φ 1) := by
    rw [show 2 * φ 1 = φ 1 + φ 1 by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [fderiv_exp_two_mul_comp_norm_sq_apply_self (hφ.differentiable (by simp)) hq, hq, one_pow,
    hs]
  field_simp
  ring

omit [Fact (finrank ℝ E = n + 1)] in
/-- For `b(r) = r e^{φ(r²)}`, `b′(1) = e^{φ(1)} (1 + 2φ′(1))`. -/
theorem deriv_mul_exp_comp_sq_one {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ 1) :
    deriv (fun r : ℝ ↦ r * Real.exp (φ (r ^ 2))) 1 = Real.exp (φ 1) * (1 + 2 * deriv φ 1) := by
  have hφ' : HasDerivAt φ (deriv φ 1) ((1 : ℝ) ^ 2) := by simpa using hφ.hasDerivAt
  have h : HasDerivAt (fun r : ℝ ↦ r * Real.exp (φ (r ^ 2))) _ 1 :=
    (hasDerivAt_id' (1 : ℝ)).mul (HasDerivAt.comp (h := fun r : ℝ ↦ r ^ 2) (1 : ℝ) hφ'
      (hasDerivAt_pow 2 (1 : ℝ))).exp
  rw [h.deriv]
  simp only [one_pow, Function.comp_apply]
  ring

/-- **Strict convexity for `e^{2φ(|x|²)} g`.** For `n ≥ 1`, the unit sphere is strictly convex
at a point `q` for `ĝ = e^{2φ(|x|²)} g` exactly when `b′(1) > 0`, where `b(r) = r e^{φ(r²)}`. -/
theorem isStrictlyConvexAt_closedBall_rescale_exp_two_mul_comp_norm_sq_iff [NeZero n]
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ω φ) (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (2 * φ (‖y‖ ^ 2))) ∘ Subtype.val)
          ((contDiff_exp_two_mul_comp_norm_sq hφ).contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      IsStrictlyConvexAt q) ↔ 0 < deriv (fun r : ℝ ↦ r * Real.exp (φ (r ^ 2))) 1 := by
  rw [deriv_mul_exp_comp_sq_one (hφ.differentiable (by simp) 1)]
  -- `rw` would synthesize the Euclidean instance for the lemma instead of the rescaled one in
  -- the goal; `simp only` takes it from the goal.
  simp only [isStrictlyConvexAt_iff_of_eq_mul (fun _ ↦ boundaryInducedForm_self_pos _)
    fun u ↦ boundarySecondFundamentalForm_closedBall_rescale_exp_two_mul_comp_norm_sq hφ _ u u]

/-- **Strict concavity for `e^{2φ(|x|²)} g`.** For `n ≥ 1`, the unit sphere is strictly concave
at a point `q` for `ĝ = e^{2φ(|x|²)} g` exactly when `b′(1) < 0`, where `b(r) = r e^{φ(r²)}`. -/
theorem isStrictlyConcaveAt_closedBall_rescale_exp_two_mul_comp_norm_sq_iff [NeZero n]
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ω φ) (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (2 * φ (‖y‖ ^ 2))) ∘ Subtype.val)
          ((contDiff_exp_two_mul_comp_norm_sq hφ).contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      IsStrictlyConcaveAt q) ↔ deriv (fun r : ℝ ↦ r * Real.exp (φ (r ^ 2))) 1 < 0 := by
  rw [deriv_mul_exp_comp_sq_one (hφ.differentiable (by simp) 1)]
  simp only [isStrictlyConcaveAt_iff_of_eq_mul (fun _ ↦ boundaryInducedForm_self_pos _)
    fun u ↦ boundarySecondFundamentalForm_closedBall_rescale_exp_two_mul_comp_norm_sq hφ _ u u,
    ← neg_pos (a := Real.exp (φ 1) * _)]

/-- **Total geodesicity at `b′(1) = 0`.** If `b(r) = r e^{φ(r²)}` has `b′(1) = 0`, the unit sphere
has vanishing second fundamental form for `ĝ = e^{2φ(|x|²)} g`. -/
theorem boundarySecondFundamentalForm_closedBall_rescale_exp_two_mul_comp_norm_sq_eq_zero
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ω φ)
    (hb : deriv (fun r : ℝ ↦ r * Real.exp (φ (r ^ 2))) 1 = 0)
    (q : (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1))
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (2 * φ (‖y‖ ^ 2))) ∘ Subtype.val)
          ((contDiff_exp_two_mul_comp_norm_sq hφ).contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      boundarySecondFundamentalForm q u w) = 0 := by
  refine (boundarySecondFundamentalForm_closedBall_rescale_exp_two_mul_comp_norm_sq
    hφ q u w).trans ?_
  rw [← deriv_mul_exp_comp_sq_one (hφ.differentiable (by simp) 1), hb, zero_mul]

/-- **The outer-boundary Herglotz test.** For `n ≥ 1`, the unit sphere is strictly convex for
`ĝ = e^{2φ(|x|²)} g` exactly when `b′(1) > 0`, where `b(r) = r e^{φ(r²)}`. -/
theorem isStrictlyConvexBoundary_closedBall_rescale_exp_two_mul_comp_norm_sq_iff [NeZero n]
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ω φ) :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (2 * φ (‖y‖ ^ 2))) ∘ Subtype.val)
          ((contDiff_exp_two_mul_comp_norm_sq hφ).contMDiff.comp contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      IsStrictlyConvexBoundary n (closedBall (0 : E) 1)) ↔
      0 < deriv (fun r : ℝ ↦ r * Real.exp (φ (r ^ 2))) 1 := by
  obtain ⟨q⟩ : Nonempty ((𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1)) := inferInstance
  simp only [isStrictlyConvexBoundary_iff]
  exact ⟨fun H ↦ (isStrictlyConvexAt_closedBall_rescale_exp_two_mul_comp_norm_sq_iff hφ q).1 (H q),
    fun hb q ↦ (isStrictlyConvexAt_closedBall_rescale_exp_two_mul_comp_norm_sq_iff hφ q).2 hb⟩

/-! ### Check: the outer boundary versus the full Herglotz condition -/

omit [Fact (finrank ℝ E = n + 1)] in
/-- For `φ(s) = s² - 2s` and `b(r) = r e^{φ(r²)}`, `b′(r) = e^{r⁴ - 2r²} (2r² - 1)²`. -/
theorem deriv_mul_exp_sq_sq_sub_two_mul_sq (r : ℝ) :
    deriv (fun r : ℝ ↦ r * Real.exp ((r ^ 2) ^ 2 - 2 * r ^ 2)) r =
      Real.exp (r ^ 4 - 2 * r ^ 2) * (2 * r ^ 2 - 1) ^ 2 := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (r ^ 2) ^ 2 - 2 * r ^ 2) (4 * r ^ 3 - 4 * r) r := by
    have := ((hasDerivAt_pow 2 r).pow 2).sub ((hasDerivAt_pow 2 r).const_mul 2)
    convert this using 1
    push_cast
    ring
  have h : HasDerivAt (fun r : ℝ ↦ r * Real.exp ((r ^ 2) ^ 2 - 2 * r ^ 2)) _ r :=
    (hasDerivAt_id' r).mul h1.exp
  rw [h.deriv]
  rw [show (r ^ 2) ^ 2 = r ^ 4 by ring]
  ring

/-- **Check: `φ(s) = s² - 2s`.** For `n ≥ 1` and `ĝ = e^{2(|x|⁴ - 2|x|²)} g`, `b′(1) = e^{-1} > 0`,
so the unit sphere is strictly convex; yet `b′(1/√2) = 0`, so `b′ > 0` fails on `(0, 1]`. -/
theorem isStrictlyConvexBoundary_closedBall_rescale_exp_two_mul_sq_sub_two_mul [NeZero n] :
    (letI : RiemannianBundle (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(closedBallEuclideanMetric.rescale
          ((fun y : E ↦ Real.exp (2 * (fun s : ℝ ↦ s ^ 2 - 2 * s) (‖y‖ ^ 2))) ∘ Subtype.val)
          ((contDiff_exp_two_mul_comp_norm_sq (φ := fun s : ℝ ↦ s ^ 2 - 2 * s)
            ((contDiff_id.pow 2).sub (contDiff_const.mul contDiff_id))).contMDiff.comp
              contMDiff_subtypeVal_closedBall)
          fun _ ↦ Real.exp_pos _).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : closedBall (0 : E) 1 ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ω) le_top;
      IsStrictlyConvexBoundary n (closedBall (0 : E) 1)) ∧
      deriv (fun r : ℝ ↦ r * Real.exp ((r ^ 2) ^ 2 - 2 * r ^ 2)) 1 = Real.exp (-1) ∧
      deriv (fun r : ℝ ↦ r * Real.exp ((r ^ 2) ^ 2 - 2 * r ^ 2)) (1 / √2) = 0 := by
  have h1 : deriv (fun r : ℝ ↦ r * Real.exp ((r ^ 2) ^ 2 - 2 * r ^ 2)) 1 = Real.exp (-1) := by
    rw [deriv_mul_exp_sq_sq_sub_two_mul_sq]
    norm_num
  refine ⟨?_, h1, ?_⟩
  · refine (isStrictlyConvexBoundary_closedBall_rescale_exp_two_mul_comp_norm_sq_iff
      ((contDiff_id.pow 2).sub (contDiff_const.mul contDiff_id))).2 ?_
    exact h1 ▸ Real.exp_pos _
  · rw [deriv_mul_exp_sq_sq_sub_two_mul_sq]
    have h2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), one_pow]
    rw [h2]
    norm_num

end TauCeti
