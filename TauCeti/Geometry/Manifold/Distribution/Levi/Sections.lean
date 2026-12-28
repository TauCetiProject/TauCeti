/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.Distribution.Levi
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Involutivity tested on global vector fields

Involutivity of a distribution `D` is a local condition on vector fields defined on open subsets
(`TauCeti.IsInvolutiveDistribution`). For a smooth distribution of constant rank on a Hausdorff
real manifold it suffices to test it on globally defined smooth vector fields: if the Lie bracket
of any two smooth vector fields tangent to `D` is tangent to `D`, then `D` is involutive
(`TauCeti.isInvolutiveDistribution_of_forall_mlieBracket_mem`). The proof evaluates the Levi form
(`TauCeti.distributionLeviForm`) on global smooth sections of `D` through prescribed vectors, which
exist because `D` is a smooth vector bundle and smooth sections extend from a point.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField
open scoped ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k : ℕ}
  {D : Π x : M, Submodule ℝ (TangentSpace I x)}

/-- Over a Hausdorff base, a smooth constant-rank distribution `D` is involutive as soon as the Lie
bracket of any two smooth vector fields tangent to `D` is tangent to `D`. -/
theorem isInvolutiveDistribution_of_forall_mlieBracket_mem (hD : IsContMDiffDistribution I ∞ k D)
    (h : ∀ X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, (∀ x, X x ∈ D x) →
      (∀ x, Y x ∈ D x) → ∀ x, mlieBracket I X Y x ∈ D x) :
    IsInvolutiveDistribution I D := by
  have : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
  let := hD.fiberBundle; let := hD.vectorBundle; let := hD.contMDiffVectorBundle
  refine (isInvolutiveDistribution_iff_distributionLeviForm_eq_zero hD (by simp)).2 fun x ↦ ?_
  ext u v
  have hex (w : D x) :=
    ContMDiffSection.evalLinearMap_surjective (I := I) (F := Fin k → ℝ) (V := fun y ↦ D y) ∞ x w
  obtain ⟨sa, hax⟩ := hex u; obtain ⟨sb, hbx⟩ := hex v
  have hall (s : Cₛ^∞⟮I; Fin k → ℝ, fun y ↦ D y⟯) (y : M) : hD.toTangentSection s y ∈ D y := by
    rw [hD.toTangentSection_apply]; exact (s y).property
  have hsub (s : Cₛ^∞⟮I; Fin k → ℝ, fun y ↦ D y⟯) :
      (⟨hD.toTangentSection s x, hall s x⟩ : D x) = s x :=
    Subtype.ext (hD.toTangentSection_apply s x)
  rw [← hax, ← hbx, ContMDiffSection.evalLinearMap_apply, ContMDiffSection.evalLinearMap_apply,
    ← hsub sa, ← hsub sb, LinearMap.zero_apply, LinearMap.zero_apply]
  exact (distributionLeviForm_apply_eq_zero_iff hD (by simp)
    ((hD.toTangentSection sa).contMDiff.mdifferentiableAt (by simp))
    ((hD.toTangentSection sb).contMDiff.mdifferentiableAt (by simp))
    (Eventually.of_forall (hall sa)) (Eventually.of_forall (hall sb))).2
    (h _ _ (hall sa) (hall sb) x)

end TauCeti
