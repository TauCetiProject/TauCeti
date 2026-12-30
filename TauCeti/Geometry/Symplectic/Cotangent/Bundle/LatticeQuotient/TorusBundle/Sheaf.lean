/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.ShortExact
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.Basic

/-!
# The sheaf of a closed cotangent lattice family

Let `Λ` be a closed lattice family on a smooth manifold whose model is finite-dimensional
whenever the manifold is nonempty. Every smooth one-form with values in `Λ` is locally closed.
Thus the sheaf of closed one-forms with values in `Λ` maps isomorphically to the sheaf of
smooth one-forms with values in `Λ`
(`TauCeti.CotangentBundle.IsClosedLatticeFamily.isIso_formModSequenceMap_τ₁`).
-/

public section

open CategoryTheory
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H} {B : Type u} [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold J ∞ B] {ι : Type*}
  {Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}

/-- **The sheaf `Λ` of a closed lattice family does not see closedness.** For a closed lattice
family `Λ`, such as the period lattice of a regular Lagrangian torus fibration, the morphism from
the sheaf `Λ` of `0 → Λ → Z¹ → Z¹/Λ → 0` to the sheaf `Λ` of `0 → Λ → Ω¹ → Ω¹/Λ → 0` induced by
the inclusion `Z¹ → Ω¹` is an isomorphism: a local one-form with values in `Λ` is closed
(`TauCeti.CotangentBundle.IsClosedLatticeFamily.eventually_mextDerivₗ_eq_zero`). The base model
need only be finite-dimensional when the base is nonempty. -/
theorem CotangentBundle.IsClosedLatticeFamily.isIso_formModSequenceMap_τ₁
    (hΛ : CotangentBundle.IsClosedLatticeFamily ι Λ) (hfin : B → FiniteDimensional ℝ F) :
    IsIso (formModSequenceMap J Λ (P := closedAtForms J 1) (P' := fun _ ↦ ⊤)
      fun _ ↦ le_top).τ₁ :=
  TauCeti.isIso_formModSequenceMap_τ₁ J Λ _ fun _ b _ hγ ↦
    have := hfin b
    (hΛ.eventually_mextDerivₗ_eq_zero hγ).mono fun _ hy ↦ mem_closedAtForms_iff_mextDerivₗ.2 hy

end TauCeti
