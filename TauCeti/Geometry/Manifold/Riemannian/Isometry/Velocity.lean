/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Velocities of curves under local Riemannian isometries

Local isometries preserve norms and pairings of velocities of differentiable curves, including
explicit transports between equal tangent fibres.

The velocities within a set are the totalized ones of `TauCeti.Manifold.curveVelocityWithin`. At a
parameter where the curve is differentiable within the set, such a velocity is the derivative of the
curve if derivatives within the set are unique there (`UniqueDiffWithinAt`), for instance at the
endpoints of a nondegenerate interval. Otherwise it is `0` by convention, for the curve and for its
image alike, and the identities say nothing about an actual speed or pairing.

Adapted from Riccardo Brasca's `ForTauCeti` formalization.
-/

public noncomputable section
open Bundle Filter Function Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology InnerProductSpace
namespace TauCeti
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
/-- Local Riemannian isometries preserve the pairing of the velocities of two differentiable curves
within independent parameter sets, at equal base points. A velocity within a set is the derivative
of the curve where derivatives within the set are unique, and `0` by convention otherwise. -/
theorem IsLocalRiemannianIsometry.inner_curveVelocityWithin_curveVelocityWithin_comp
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) {γ σ : ℝ → M} {a u : ℝ}
    {s T : Set ℝ} (hbase : σ u = γ a)
    (hσ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I σ T u)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s a) :
    ⟪tangentSpaceCast J (f (σ u)) (f (γ a))
        (Manifold.curveVelocityWithin J (f ∘ σ) T u),
      Manifold.curveVelocityWithin J (f ∘ γ) s a⟫_ℝ =
      ⟪tangentSpaceCast I (σ u) (γ a) (Manifold.curveVelocityWithin I σ T u),
        Manifold.curveVelocityWithin I γ s a⟫_ℝ := by
  rw [Manifold.curveVelocityWithin_map (hf.mdifferentiableAt (σ u)) hσ,
    Manifold.curveVelocityWithin_map (hf.mdifferentiableAt (γ a)) hγ]
  exact hf.inner_mfderiv_cast hbase _ _

/-- Local Riemannian isometries preserve the pairing of the velocity of one differentiable curve
with the velocity of another within a set, at equal base points. The latter is the derivative of
the curve where derivatives within the set are unique, and `0` by convention otherwise. -/
theorem IsLocalRiemannianIsometry.inner_curveVelocity_curveVelocityWithin_comp
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) {γ σ : ℝ → M} {a u : ℝ}
    {s : Set ℝ} (hbase : σ u = γ a)
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) I σ u)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s a) :
    ⟪tangentSpaceCast J (f (σ u)) (f (γ a))
        (Manifold.curveVelocity J (f ∘ σ) u),
      Manifold.curveVelocityWithin J (f ∘ γ) s a⟫_ℝ =
      ⟪tangentSpaceCast I (σ u) (γ a) (Manifold.curveVelocity I σ u),
        Manifold.curveVelocityWithin I γ s a⟫_ℝ := by
  simpa only [Manifold.curveVelocityWithin_univ] using
    hf.inner_curveVelocityWithin_curveVelocityWithin_comp (T := Set.univ) hbase
      hσ.mdifferentiableWithinAt hγ

/-- Local Riemannian isometries preserve the norm of the velocity of a differentiable curve within a
set. This is its speed within the set where derivatives within the set are unique; otherwise both
velocities are `0` by convention. -/
@[simp]
theorem IsLocalRiemannianIsometry.norm_curveVelocityWithin_comp
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) {γ : ℝ → M}
    {T : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ T t) :
    ‖Manifold.curveVelocityWithin J (f ∘ γ) T t‖ =
      ‖Manifold.curveVelocityWithin I γ T t‖ := by
  rw [Manifold.curveVelocityWithin_map (hf.mdifferentiableAt (γ t)) hγ]
  exact hf.norm_mfderiv _ _
/-- Local Riemannian isometries preserve the speed of a differentiable curve. -/
@[simp]
theorem IsLocalRiemannianIsometry.norm_curveVelocity_comp
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) :
    ‖Manifold.curveVelocity J (f ∘ γ) t‖ = ‖Manifold.curveVelocity I γ t‖ := by
  simpa only [Manifold.curveVelocityWithin_univ] using
    hf.norm_curveVelocityWithin_comp (T := Set.univ) hγ.mdifferentiableWithinAt
end TauCeti
