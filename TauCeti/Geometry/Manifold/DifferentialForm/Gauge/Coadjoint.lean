/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer

/-!
# Curvature pairings with coadjoint-fixed covectors

Let `G` be a finite-dimensional real Lie group with Lie algebra `𝔤`, and let `β` be the bracket of
`𝔤`, read on the model space. A covector `ν ∈ 𝔤*` fixed by the coadjoint action vanishes on all
brackets (`TauCeti.apply_lie_eq_zero_of_lieAnnihilator_eq_top`). So pairing the curvature
`F_α = dα + ½ [α ∧ α]` (`TauCeti.gaugeCurvature`) of a `𝔤`-valued one-form `α` with `ν` kills the
bracket term, and the real two-form `⟨ν, F_α⟩` is the exact form `d⟨ν, α⟩`.

## Main results

* `TauCeti.Lie.toContinuousLinearMap_apply_adjointContinuousLinearMap`: a coadjoint-fixed `ν`,
  read on the model space, is invariant under the adjoint action, `ν ∘ Ad(g) = ν`.
* `TauCeti.Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ`: `⟨ν, F_α⟩ = d⟨ν, α⟩` for a
  coadjoint-fixed `ν` and every `𝔤`-valued one-form `α`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (curvature forms and the structure equation).
-/

public section

noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' 2 M]

/-- A covector `ν` fixed by the coadjoint action, read as a continuous functional on the model
space, is invariant under the adjoint action: `ν ∘ Ad(g) = ν`. -/
theorem toContinuousLinearMap_apply_adjointContinuousLinearMap
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)} (hν : ∀ g : G, coadjointRepresentation ℝ I G g ν = ν)
    (g : G) (X : E) :
    (LinearMap.toContinuousLinearMap ν : E →L[ℝ] ℝ) (adjointContinuousLinearMap (I := I) g X) =
      (LinearMap.toContinuousLinearMap ν : E →L[ℝ] ℝ) X := by
  -- `g` stabilizes `ν`, and the stabilizer condition reads `ν ∘ Ad(g) = ν`.
  exact mem_stabilizer_coadjointRepresentation_iff.1 (Representation.mem_stabilizer.2 (hν g)) X

/-- **The curvature pairing with a coadjoint-fixed covector is exact.** Let `β` be the bracket of
the Lie algebra `𝔤` of `G`, read on the model space, and let `ν ∈ 𝔤*` be fixed by the coadjoint
action. Then `ν` vanishes on all brackets, so pairing the curvature `F_α = dα + ½ [α ∧ α]` of a
`𝔤`-valued one-form `α` with `ν` gives the exterior derivative: `⟨ν, F_α⟩ = d⟨ν, α⟩`. -/
theorem mapCoeff_gaugeCurvature_eq_mextDerivₗ {β : E →L[ℝ] E →L[ℝ] E}
    (hβ : ∀ a b : GroupLieAlgebra I G, β a b = ⁅a, b⁆) {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hν : ∀ g : G, coadjointRepresentation ℝ I G g ν = ν) (α : SmoothForm I' M E 1) :
    SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) (gaugeCurvature β α) =
      mextDerivₗ I' 1 (SmoothForm.mapCoeff (F := E) (LinearMap.toContinuousLinearMap ν) α) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- Every one-parameter subgroup fixes `ν`, so every element of `𝔤` annihilates `ν`.
  have hann : lieAnnihilator ℝ (GroupLieAlgebra I G) ν = ⊤ :=
    eq_top_iff.2 fun ξ _ ↦ mulInvariantExp_smul_mem_stabilizer_coadjointRepresentation_iff.1
      fun _ ↦ Representation.mem_stabilizer.2 (hν _)
  -- The continuous functional `ν` on the model space applies `ν` to the bracket `β a b = ⁅a, b⁆`.
  exact TauCeti.mapCoeff_gaugeCurvature_eq_mextDerivₗ β _ (fun a b ↦ (congrArg ν (hβ a b)).trans
    (apply_lie_eq_zero_of_lieAnnihilator_eq_top hann a b)) α

end TauCeti.Lie
