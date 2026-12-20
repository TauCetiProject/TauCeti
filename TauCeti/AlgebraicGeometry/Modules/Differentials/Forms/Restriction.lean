/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Restriction of relative differential forms

The adjoint of the pullback of forms sends wedges of differentials to wedges
of the differentials of the pulled-back functions.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R]
section OpenImmersion

variable {U X : Scheme.{u}} [X.Over (Spec (.of R))] [U.Over (Spec (.of R))]
  (j : U ⟶ X) [j.IsOver (Spec (.of R))]

/-- Relative differential `p`-forms commute with restriction along an open immersion over
`Spec R`. -/
@[simps! hom inv, expose]
def differentialFormsRestrictIso [IsOpenImmersion j] (p : ℕ) :
    (differentialForms R (X ↘ Spec (.of R)) p).restrict j ≅
      differentialForms R (U ↘ Spec (.of R)) p :=
  (Scheme.Modules.restrictFunctor j).mapIso (eqToIso (differentialForms_def R X p)) ≪≫
    (restrictExteriorPowerIso j p).symm.app (X.relativeDifferentials R) ≪≫
    (SheafOfModules.exteriorPower U.sheaf p).mapIso (relativeDifferentialsRestrictIso R j) ≪≫
    eqToIso (differentialForms_def R U p).symm

/-- The canonical restriction morphism `Ωᵖ_{X/R} ⟶ j_* Ωᵖ_{U/R}` along a morphism
`j : U ⟶ X` over `Spec R`. -/
def differentialFormsToPushforward (p : ℕ) :
    differentialForms R (X ↘ Spec (.of R)) p ⟶
      (Scheme.Modules.pushforward j).obj (differentialForms R (U ↘ Spec (.of R)) p) :=
  (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
    (differentialFormsPullbackHom R j p)

/-- Restriction along a morphism preserves wedges of exact one-forms. -/
lemma differentialFormsToPushforward_app_wedge (W : X.Opens) (p : ℕ)
    (v : Fin p → Γ(X, W)) :
    (differentialFormsToPushforward R j p).app W
      ((eqToHom (differentialForms_def R X p).symm).app W
        ((X.relativeDifferentials R).exteriorPowerSections W p
          (ModuleCat.exteriorPower.mk (fun k ↦ (X.universalDerivation R).d (X := op W) (v k))))) =
      (eqToHom (differentialForms_def R U p).symm).app (j ⁻¹ᵁ W)
        ((U.relativeDifferentials R).exteriorPowerSections (j ⁻¹ᵁ W) p
          (ModuleCat.exteriorPower.mk (fun k ↦ (U.universalDerivation R).d (X := op (j ⁻¹ᵁ W))
            (j.app W (v k))))) := by
  rw [differentialFormsToPushforward,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply,
    differentialFormsPullbackHom_def]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hn := j.pullbackSections_naturality _ W (eqToHom (differentialForms_def R X p))
    ((eqToHom (differentialForms_def R X p).symm).app W
      ((X.relativeDifferentials R).exteriorPowerSections W p
        (ModuleCat.exteriorPower.mk (fun k ↦ (X.universalDerivation R).d (X := op W) (v k)))))
  erw [Scheme.Modules.eqToHom_app_eqToHom_symm_app (differentialForms_def R X p) W] at hn
  erw [hn]
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  let m := fun i ↦ (X.universalDerivation R).d (X := op W) (v i)
  have hw := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
    adj p (X.relativeDifferentials R) (op W) m
  rw [← Scheme.Modules.pullbackExteriorPowerComparison_eq] at hw
  refine congrArg ((eqToHom (differentialForms_def R U p).symm).app (j ⁻¹ᵁ W)) ?_
  erw [Scheme.Hom.pullbackSections_apply, Scheme.Modules.exteriorPowerSections_mk]
  refine (congrArg (((SheafOfModules.exteriorPower U.sheaf p).map (cotangentMap R j)).val.app
    (op (j ⁻¹ᵁ W))) hw).trans ?_
  have hc := SheafOfModules.exteriorPower_map_val_app_mk p (cotangentMap R j) (op (j ⁻¹ᵁ W))
    (fun i ↦ (adj.unit.app (X.relativeDifferentials R)).val.app (op W) (m i))
  refine hc.trans ?_
  erw [Scheme.Modules.exteriorPowerSections_mk]
  congr 1
  funext k
  have hd := cotangentMap_app_pullbackSections_d R j W (v k)
  erw [Scheme.Hom.pullbackSections_apply] at hd
  exact hd

end OpenImmersion

end

end TauCeti.AlgebraicGeometry
