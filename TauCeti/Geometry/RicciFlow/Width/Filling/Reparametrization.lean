/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Reparametrization
public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic

/-!
# Reparametrization of filling width

Applying the same bi-Lipschitz boundary homeomorphism to every loop preserves both the family
filling width and the infimum over its homotopy class.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Function Manifold
open scoped Manifold NNReal Topology

namespace TauCeti

variable {E H X P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [EMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [ChartedSpace H X] [IsManifold I 1 X] [TopologicalSpace P]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsRiemannianManifold I X]
  [IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x)]
  {σ : Circle ≃ₜ Circle} {L L' : ℝ≥0}

/-- The family filling width is invariant under a common bi-Lipschitz reparametrization of
the loops in the family. -/
theorem familyFillingWidth_precompContractibleLoops (F : C(P, contractibleLoops X))
    (hσ : LipschitzWith L σ) (hσ' : LipschitzWith L' σ.symm) :
    familyFillingWidth I ((precompContractibleLoops σ.toContinuousMap).comp F) =
      familyFillingWidth I F := by
  let e := EuclideanSpace.sphereIsometryEquivCircle
  let τ := e.toHomeomorph.trans (σ.trans e.toHomeomorph.symm)
  have he (z) : EuclideanSpace.sphereHomeomorphCircle z = e z :=
    Subtype.ext (EuclideanSpace.coe_sphereHomeomorphCircle_apply z |>.trans
      (EuclideanSpace.coe_sphereIsometryEquivCircle_apply z).symm)
  have hτ : LipschitzWith L τ := by
    intro x y
    simpa only [τ, Homeomorph.trans_apply, IsometryEquiv.coe_toHomeomorph,
      IsometryEquiv.coe_toHomeomorph_symm, e.symm.isometry.edist_eq, e.isometry.edist_eq] using
      hσ (e x) (e y)
  have hτ' : LipschitzWith L' τ.symm := by
    intro x y
    simpa only [τ, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
      IsometryEquiv.coe_toHomeomorph, IsometryEquiv.coe_toHomeomorph_symm,
      e.symm.isometry.edist_eq, e.isometry.edist_eq] using hσ' (e x) (e y)
  rw [familyFillingWidth_eq_iSup, familyFillingWidth_eq_iSup]
  congr 1
  funext p
  have heq :
      (((precompContractibleLoops σ.toContinuousMap).comp F) p).val ∘
          EuclideanSpace.sphereHomeomorphCircle =
        ((F p).val ∘ EuclideanSpace.sphereHomeomorphCircle) ∘ τ := by
    funext z
    simp [Function.comp_def, τ, he]
  rw [heq]
  exact fillingArea_comp_homeomorph _ hτ hτ'

private theorem classFillingWidth_precompContractibleLoops_le (F : C(P, contractibleLoops X))
    (hσ : LipschitzWith L σ) (hσ' : LipschitzWith L' σ.symm) :
    classFillingWidth I ((precompContractibleLoops σ.toContinuousMap).comp F) ≤
      classFillingWidth I F := by
  refine le_classFillingWidth_iff.mpr fun G hG ↦ ?_
  exact (classFillingWidth_le_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hG)).trans_eq
    (familyFillingWidth_precompContractibleLoops G hσ hσ')

/-- The class filling width is invariant under a common bi-Lipschitz reparametrization. The
inverse reparametrization transports homotopies in the reverse direction. -/
theorem classFillingWidth_precompContractibleLoops (F : C(P, contractibleLoops X))
    (hσ : LipschitzWith L σ) (hσ' : LipschitzWith L' σ.symm) :
    classFillingWidth I ((precompContractibleLoops σ.toContinuousMap).comp F) =
      classFillingWidth I F := by
  refine le_antisymm (classFillingWidth_precompContractibleLoops_le F hσ hσ') ?_
  let G := (precompContractibleLoops σ.toContinuousMap).comp F
  have hcancel : (precompContractibleLoops σ.symm.toContinuousMap).comp G = F := by
    dsimp only [G]
    rw [← ContinuousMap.comp_assoc, ← precompContractibleLoops_comp,
      Homeomorph.toContinuousMap_comp_symm, precompContractibleLoops_id, ContinuousMap.id_comp]
  simpa only [hcancel] using classFillingWidth_precompContractibleLoops_le (I := I) G hσ' hσ

end TauCeti
