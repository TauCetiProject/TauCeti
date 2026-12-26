/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Trace.Duality.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Residue duality for affine maps of smooth proper curves

An affine morphism of smooth proper curves preserves first cohomology of quasi-coherent
modules. Serre duality therefore identifies morphisms from a coefficient to the source
differentials with morphisms from its direct image to the target differentials. The image
of the identity of the source differentials is the residue trace morphism.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [IsProper (Y ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsAffineHom f]

/-- Residue duality transports morphisms into differentials across an affine direct image. -/
def residueDualityPushforwardEquiv (F : X.Modules) [F.IsQuasicoherent] :
    (F ⟶ X.relativeDifferentials k) ≃+
      ((pushforward f).obj F ⟶ Y.relativeDifferentials k) :=
  (groundFieldResidueDualityEquiv F).trans
    ((f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k F 1).dualMap.toAddEquiv.trans
      (groundFieldResidueDualityEquiv ((pushforward f).obj F)).symm)

/-- The pushforward pairing transports the source functional along the cohomology comparison. -/
theorem groundFieldResidueDualityHom_residueDualityPushforwardEquiv
    (F : X.Modules) [F.IsQuasicoherent] (φ : F ⟶ X.relativeDifferentials k) :
    groundFieldResidueDualityHom ((pushforward f).obj F)
      (residueDualityPushforwardEquiv f F φ) =
    (groundFieldResidueDualityHom F φ).comp
      (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k F 1).toLinearMap := by
  rw [residueDualityPushforwardEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply,
    groundFieldResidueDualityHom_groundFieldResidueDualityEquiv_symm]
  ext x
  rw [LinearMap.comp_apply, ← groundFieldResidueDualityEquiv_apply_eq_groundFieldResidueDualityHom]
  exact LinearEquiv.dualMap_apply _ _ _

/-- The trace morphism on differentials is the morphism representing the source residue trace
under affine cohomology comparison and Serre duality on the target. -/
def residueTracePushforward :
    (pushforward f).obj (X.relativeDifferentials k) ⟶ Y.relativeDifferentials k :=
  residueDualityPushforwardEquiv f _ (𝟙 _)

/-- Applying cohomology to the trace morphism and then taking target residues recovers
the source residue trace. -/
theorem residueTracePushforward_cohomology (x : Cohomology
    ((pushforward f).obj (X.relativeDifferentials k)) 1) :
    relativeDifferentialsResidueTraceOverGroundField
      (cohomologyMapBaseLinear k Y (residueTracePushforward f) 1 x) =
    relativeDifferentialsResidueTraceOverGroundField
      (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k (X.relativeDifferentials k) 1 x) := by
  have h := LinearMap.congr_fun
    (groundFieldResidueDualityHom_residueDualityPushforwardEquiv f _ (𝟙 _)) x
  simpa only [residueTracePushforward, cohomologyFunctionalHom_apply, LinearMap.comp_apply,
    cohomologyMapBaseLinear_id, LinearMap.id_apply, LinearEquiv.coe_toLinearMap] using h

/-- The relative duality map is pushforward followed by the trace morphism. -/
theorem residueDualityPushforwardEquiv_apply (F : X.Modules) [F.IsQuasicoherent]
    (φ : F ⟶ X.relativeDifferentials k) :
    residueDualityPushforwardEquiv f F φ = (pushforward f).map φ ≫ residueTracePushforward f := by
  apply (bijective_groundFieldResidueDualityHom (k := k) ((pushforward f).obj F)).injective
  rw [groundFieldResidueDualityHom_residueDualityPushforwardEquiv, cohomologyFunctionalHom_comp]
  ext x
  simp only [LinearMap.comp_apply, cohomologyFunctionalHom_apply]
  rw [residueTracePushforward_cohomology]
  congr 1
  symm
  rw [LinearEquiv.coe_toLinearMap,
    Scheme.Hom.cohomologyPushforwardBaseLinearEquivOfIsAffineHom_apply,
    Scheme.Hom.cohomologyPushforwardBaseLinearEquivOfIsAffineHom_apply]
  simp only [cohomologyMapBaseLinear_apply]
  have h := ConcreteCategory.congr_hom (f.cohomologyPushforwardIsoOfIsAffineHom_naturality φ 1) x
  erw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply] at h
  exact h

/-- Postcomposition with the trace represents functionals on the first cohomology of
the pushforward coefficient by morphisms on the source. -/
theorem existsUnique_pushforward_comp_residueTrace (F : X.Modules) [F.IsQuasicoherent]
    (ψ : (pushforward f).obj F ⟶ Y.relativeDifferentials k) :
    ∃! φ : F ⟶ X.relativeDifferentials k,
      (pushforward f).map φ ≫ residueTracePushforward f = ψ := by
  simpa only [← residueDualityPushforwardEquiv_apply] using
    (residueDualityPushforwardEquiv f F).bijective.existsUnique ψ

/-- The relative duality map is contravariantly natural in the source coefficient. -/
theorem residueDualityPushforwardEquiv_comp {F G : X.Modules} [F.IsQuasicoherent]
    [G.IsQuasicoherent] (α : F ⟶ G) (φ : G ⟶ X.relativeDifferentials k) :
    residueDualityPushforwardEquiv f F (α ≫ φ) =
      (pushforward f).map α ≫ residueDualityPushforwardEquiv f G φ := by
  simp only [residueDualityPushforwardEquiv_apply, Functor.map_comp, Category.assoc]

/-- For a nonempty source, the cohomology image of the trace contains a class with any given
target residue. -/
theorem surjective_residueTrace_comp_cohomologyMap_residueTracePushforward [Nonempty X] :
    Function.Surjective (relativeDifferentialsResidueTraceOverGroundField.comp
      (cohomologyMapBaseLinear k Y (residueTracePushforward f) 1)) := by
  have h := (relativeDifferentialsResidueTraceOverGroundField_surjective (k := k) (X := X)).comp
    (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k (X.relativeDifferentials k) 1).surjective
  simpa only [LinearMap.coe_comp, Function.comp_def, residueTracePushforward_cohomology] using h

/-- The trace of a nonempty source induces a surjection in degree one when the target residue
trace is injective. -/
theorem surjective_cohomologyMap_residueTracePushforward [Nonempty X]
    (hY : Function.Injective (relativeDifferentialsResidueTraceOverGroundField (k := k) (X := Y))) :
    Function.Surjective (cohomologyMapBaseLinear k Y (residueTracePushforward (k := k) f) 1) := by
  intro y
  obtain ⟨x, hx⟩ := surjective_residueTrace_comp_cohomologyMap_residueTracePushforward
    (k := k) f (relativeDifferentialsResidueTraceOverGroundField y)
  exact ⟨x, hY hx⟩

end TauCeti.AlgebraicGeometry
