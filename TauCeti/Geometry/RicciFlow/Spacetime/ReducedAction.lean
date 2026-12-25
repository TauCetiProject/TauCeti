/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Spacetime.Product.Basic
public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic

/-!
# Reduced action on an ordinary product spacetime

For a path through the product with time coordinate `T - s`, the horizontal velocity
projects to the ordinary spatial velocity. This compares the two action integrals on
every subinterval where the path survives. An ordinary spatial path lifts by adjoining
the backward clock.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definitions 14.1 and 14.8.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differentiated backward clock contributes minus one to product velocity. -/
theorem tangentSpaceProdEquiv_curveVelocity_of_fst_eventuallyEq_sub
    {q : ℝ → ℝ × M} {T s : ℝ}
    (hclock : Prod.fst ∘ q =ᶠ[𝓝 s] fun r ↦ T - r)
    (hq : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) q s) :
    tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (q s)
        (curveVelocity (𝓘(ℝ).prod I) q s) =
      ((-1 : ℝ), curveVelocity I (Prod.snd ∘ q) s) := by
  exact tangentSpaceProdEquiv_curveVelocity_of_hasDerivAt_fst hq
    (((hasDerivAt_id' s).const_sub T).congr_of_eventuallyEq hclock)

/-- The horizontal component of the velocity of a spacetime curve. -/
def productHorizontalVelocity (I : ModelWithCorners ℝ E H) (q : ℝ → ℝ × M) (s : ℝ) :
    productHorizontal I (q s) :=
  (productHorizontalEquiv I (q s)).symm
    (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (q s)
      (curveVelocity (𝓘(ℝ).prod I) q s)).2

/-- The horizontal representative is the second coordinate of the product velocity. -/
@[simp]
theorem productHorizontalEquiv_productHorizontalVelocity (q : ℝ → ℝ × M) (s : ℝ) :
    productHorizontalEquiv I (q s) (productHorizontalVelocity I q s) =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (q s)
        (curveVelocity (𝓘(ℝ).prod I) q s)).2 := by
  rw [productHorizontalVelocity, LinearEquiv.apply_symm_apply]

/-- At a differentiable parameter, the horizontal representative is the spatial curve velocity. -/
theorem productHorizontalEquiv_productHorizontalVelocity_of_mdifferentiableAt
    {q : ℝ → ℝ × M} {s : ℝ}
    (hq : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) q s) :
    productHorizontalEquiv I (q s) (productHorizontalVelocity I q s) =
      curveVelocity I (Prod.snd ∘ q) s := by
  rw [productHorizontalEquiv_productHorizontalVelocity, tangentSpaceProdEquiv_curveVelocity hq]

/-- A backward path's velocity is the sum of its negative time field and its horizontal
velocity. -/
theorem curveVelocity_eq_neg_productTimeVector_add_productHorizontalVelocity
    {q : ℝ → ℝ × M} {T s : ℝ}
    (hclock : Prod.fst ∘ q =ᶠ[𝓝 s] fun r ↦ T - r)
    (hq : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) q s) :
    curveVelocity (𝓘(ℝ).prod I) q s =
      -productTimeVector I (q s) + (productHorizontalVelocity I q s).val := by
  apply (tangentSpaceProdEquiv (q s)).injective
  rw [tangentSpaceProdEquiv_curveVelocity_of_fst_eventuallyEq_sub hclock hq, map_add, map_neg,
    tangentSpaceProdEquiv_productTimeVector, productHorizontalVelocity,
    tangentSpaceProdEquiv_productHorizontalEquiv_symm, tangentSpaceProdEquiv_curveVelocity hq]
  -- Addition and negation act componentwise in the product tangent model.
  change ((-1 : ℝ), _) = ((-1 : ℝ) + 0, -0 + curveVelocity I (Prod.snd ∘ q) s)
  simp only [add_zero, neg_zero, zero_add]

/-- Adjoining the backward clock lifts a spatial curve to the ordinary product. -/
def productBackwardCurve (T : ℝ) (γ : ℝ → M) (s : ℝ) : ℝ × M :=
  (T - s, γ s)

omit [TopologicalSpace M] in
/-- The time coordinate of the product lift is the backward clock. -/
@[simp]
theorem productBackwardCurve_fst (T : ℝ) (γ : ℝ → M) (s : ℝ) :
    (productBackwardCurve T γ s).1 = T - s := (rfl)

omit [TopologicalSpace M] in
/-- Spatial projection recovers the original curve. -/
@[simp]
theorem productBackwardCurve_snd (T : ℝ) (γ : ℝ → M) (s : ℝ) :
    (productBackwardCurve T γ s).2 = γ s := (rfl)

/-- The horizontal representative of a backward lift is the original spatial velocity
at every parameter. If the spatial curve is not differentiable, both velocities
use the zero value of the totalized derivative. -/
@[simp high]
theorem productHorizontalEquiv_productHorizontalVelocity_productBackwardCurve
    (T : ℝ) (γ : ℝ → M) (s : ℝ) :
    productHorizontalEquiv I (productBackwardCurve T γ s)
        (productHorizontalVelocity I (productBackwardCurve T γ) s) =
      curveVelocity I γ s := by
  have hsnd : Prod.snd ∘ productBackwardCurve T γ = γ :=
    funext (productBackwardCurve_snd T γ)
  by_cases hγ : MDifferentiableAt 𝓘(ℝ) I γ s
  · have hclock : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t ↦ T - t) s :=
      (contMDiff_const.sub contMDiff_id).mdifferentiable (n := 1) one_ne_zero s
    have hcurve : productBackwardCurve T γ = fun t ↦ (T - t, γ t) :=
      funext fun t ↦ Prod.ext (productBackwardCurve_fst T γ t) (productBackwardCurve_snd T γ t)
    have hq : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (productBackwardCurve T γ) s := by
      rw [hcurve]
      exact hclock.prodMk hγ
    rw [productHorizontalEquiv_productHorizontalVelocity_of_mdifferentiableAt hq, hsnd]
  · have hq : ¬ MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (productBackwardCurve T γ) s :=
      fun h ↦ hγ (by rw [← hsnd]; exact h.snd)
    rw [productHorizontalEquiv_productHorizontalVelocity, curveVelocity_apply, curveVelocity_apply,
      mfderiv_zero_of_not_mdifferentiableAt hq, mfderiv_zero_of_not_mdifferentiableAt hγ]
    -- The real vector `1` is in the tangent space of the parameter at `s`.
    -- Give zero evaluation this tangent-space type before applying the projection.
    rw [show (0 : TangentSpace 𝓘(ℝ) s →L[ℝ]
      TangentSpace (𝓘(ℝ).prod I) (productBackwardCurve T γ s)) (1 : ℝ) = 0 from
        zero_apply _]
    rw [map_zero, Prod.snd_zero]
    exact (show (0 : TangentSpace 𝓘(ℝ) s →L[ℝ] TangentSpace I (γ s)) (1 : ℝ) = 0 from
      zero_apply _).symm

omit [TopologicalSpace M] in
/-- The backward lift of the spatial projection agrees with the path wherever the clock agrees. -/
theorem productBackwardCurve_snd_comp_eqOn {q : ℝ → ℝ × M} {T : ℝ} {S : Set ℝ}
    (hclock : EqOn (Prod.fst ∘ q) (fun s ↦ T - s) S) :
    EqOn (productBackwardCurve T (Prod.snd ∘ q)) q S :=
  fun _ hs ↦ Prod.ext (hclock hs).symm rfl

section Action

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- The backward action density in the product uses the horizontal kinetic form and slice scalar
curvature at the actual spacetime point. -/
def productBackwardActionDensity (q : ℝ → ℝ × M) (s : ℝ) : ℝ :=
  Real.sqrt s * ((g (q s).1).scalarCurvature (q s).2 +
    productHorizontalInner g (q s) (productHorizontalVelocity I q s)
      (productHorizontalVelocity I q s))

/-- Evaluate the product backward action density using the horizontal kinetic form. -/
theorem productBackwardActionDensity_def (q : ℝ → ℝ × M) (s : ℝ) :
    productBackwardActionDensity g q s =
      Real.sqrt s * ((g (q s).1).scalarCurvature (q s).2 +
        productHorizontalInner g (q s) (productHorizontalVelocity I q s)
          (productHorizontalVelocity I q s)) := (rfl)

/-- The backward action of a product spacetime curve. -/
def productBackwardAction (q : ℝ → ℝ × M) (a b : ℝ) : ℝ :=
  ∫ s in a..b, productBackwardActionDensity g q s

/-- The defining integral of the product backward action. -/
theorem productBackwardAction_def (q : ℝ → ℝ × M) (a b : ℝ) :
    productBackwardAction g q a b = ∫ s in a..b, productBackwardActionDensity g q s := (rfl)

/-- At a differentiable parameter with the backward clock value, the spacetime density
equals the ordinary density of the projected curve. -/
theorem productBackwardActionDensity_eq_backwardReducedActionDensity
    {q : ℝ → ℝ × M} {T s : ℝ}
    (ht : (q s).1 = T - s) (hq : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) q s) :
    productBackwardActionDensity g q s = backwardReducedActionDensity g T (Prod.snd ∘ q) s := by
  simp only [productBackwardActionDensity_def, productHorizontalInner_def,
    productHorizontalEquiv_productHorizontalVelocity_of_mdifferentiableAt hq, ht,
    backwardReducedActionDensity_def, Function.comp_apply]

/-- The spacetime action on a surviving backward path equals the ordinary action
of its spatial projection. -/
theorem productBackwardAction_eq_backwardReducedAction {q : ℝ → ℝ × M} {T a b : ℝ}
    (hclock : EqOn (Prod.fst ∘ q) (fun s ↦ T - s) (uIoo a b))
    (hq : ∀ s ∈ uIoo a b, MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) q s) :
    productBackwardAction g q a b = backwardReducedAction I g T (Prod.snd ∘ q) a b := by
  rw [productBackwardAction_def, backwardReducedAction_def]
  apply intervalIntegral.integral_congr_uIoo
  exact fun s hs ↦ productBackwardActionDensity_eq_backwardReducedActionDensity g
    (hclock hs) (hq s hs)

/-- Adjoining the backward clock preserves the ordinary reduced action. -/
theorem productBackwardAction_productBackwardCurve {γ : ℝ → M} {T a b : ℝ}
    (hγ : ∀ s ∈ uIoo a b, MDifferentiableAt 𝓘(ℝ) I γ s) :
    productBackwardAction g (productBackwardCurve T γ) a b =
      backwardReducedAction I g T γ a b := by
  exact productBackwardAction_eq_backwardReducedAction g (fun _ _ ↦ rfl)
    fun s hs ↦ (((hasDerivAt_id s).const_sub T).differentiableAt.mdifferentiableAt).prodMk
      (hγ s hs)

end Action

end TauCeti.Manifold

end
