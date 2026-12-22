/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.RingTheory.Unramified.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Relative differentials over a formally unramified base extension

For a scheme over `S` regarded as a scheme over `R` through a formally unramified
ring map `R → S`, the comparison `Ω_{X/R} ⟶ Ω_{X/S}` is an isomorphism.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme.{u}}
  [X.Over (Spec (.of R))] [X.Over (Spec (.of S))]
  (h : (X ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
    (X ↘ Spec (.of R)))

namespace Modules.Derivation

/-- Restrict a relative derivation along a factorization of the structure morphism. -/
def restrictScalars {M : X.Modules} (D : M.Derivation S) : M.Derivation R where
  d := D.d
  d_mul := D.d_mul
  d_map := D.d_map
  d_app {U} r := by
    rw [← X.baseRingToStructurePresheaf_app_algebraMap h U.unop r]
    exact D.d_app (algebraMap R S r)

/-- Restriction of scalars preserves the underlying sectionwise derivation. -/
@[simp]
lemma restrictScalars_d {M : X.Modules} (D : M.Derivation S) (U : X.Opensᵒᵖ) :
    (restrictScalars h D).d (X := U) = D.d (X := U) :=
  (rfl)

variable [Algebra.FormallyUnramified R S]

include h in
private lemma d_app_eq_zero_of_formallyUnramified {M : X.Modules} (D : M.Derivation R)
    (U : X.Opensᵒᵖ) (s : S) :
    D.d ((X.baseRingToStructurePresheaf S).app U s) = 0 := by
  let α := (X.baseRingToStructurePresheaf R).app U
  let β := (X.baseRingToStructurePresheaf S).app U
  let _ : Algebra R (X.presheaf.obj U) := α.hom.toAlgebra
  let _ : Algebra S (X.presheaf.obj U) := β.hom.toAlgebra
  have : IsScalarTower R S (X.presheaf.obj U) :=
    .of_algebraMap_eq' (RingHom.ext fun r ↦
      (X.baseRingToStructurePresheaf_app_algebraMap h U.unop r).symm)
  let _ : Module R (M.val.obj U) := Module.compHom _ α.hom
  let _ : Module S (M.val.obj U) := Module.compHom _ β.hom
  have : IsScalarTower R (X.presheaf.obj U) (M.val.obj U) := IsScalarTower.of_compHom _ _ _
  have : IsScalarTower S (X.presheaf.obj U) (M.val.obj U) := IsScalarTower.of_compHom _ _ _
  have : IsScalarTower R S (M.val.obj U) := .of_algebraMap_smul fun r x ↦
    congrArg (· • x) (X.baseRingToStructurePresheaf_app_algebraMap h U.unop r)
  let D₀ : _root_.Derivation R (X.presheaf.obj U) (M.val.obj U) := D.app U
  let D₁ := D₀.compAlgebraMap S
  have hs : KaehlerDifferential.D R S s = 0 := Subsingleton.elim _ _
  have hz : D₁ s = 0 := by rw [← D₁.liftKaehlerDifferential_comp_D, hs, map_zero]
  -- Restricting `D.app U` evaluates it at the algebra map from `S` to the sections over `U`.
  have hcomp : D₁ s = (D.app U).d ((X.baseRingToStructurePresheaf S).app U s) := rfl
  rwa [hcomp, PresheafOfModulesOfCommRing.Derivation'.app_apply] at hz

/-- Derivations over `R` on a scheme over `S` automatically vanish on `S`
when `S` is formally unramified over `R`. -/
def extendScalarsOfFormallyUnramified {M : X.Modules} (D : M.Derivation R) : M.Derivation S where
  d := D.d
  d_mul := D.d_mul
  d_map := D.d_map
  d_app {U} s := d_app_eq_zero_of_formallyUnramified h D U s

/-- Extension of scalars preserves the underlying sectionwise derivation. -/
@[simp]
lemma extendScalarsOfFormallyUnramified_d {M : X.Modules} (D : M.Derivation R) (U : X.Opensᵒᵖ) :
    (extendScalarsOfFormallyUnramified h D).d (X := U) = D.d (X := U) :=
  (rfl)

/-- Restricting an extended derivation recovers the original derivation. -/
@[simp]
lemma restrictScalars_extendScalarsOfFormallyUnramified {M : X.Modules} (D : M.Derivation R) :
    restrictScalars h (extendScalarsOfFormallyUnramified h D) = D := by
  ext
  simp

/-- Extending a restricted derivation recovers the original derivation. -/
@[simp]
lemma extendScalarsOfFormallyUnramified_restrictScalars {M : X.Modules} (D : M.Derivation S) :
    extendScalarsOfFormallyUnramified h (restrictScalars h D) = D := by
  ext
  simp

end Modules.Derivation

end

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {X : Scheme.{u}}
  [X.Over (Spec (.of R))] [X.Over (Spec (.of S))]
  (h : (X ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
    (X ↘ Spec (.of R)))

/-- The canonical map on relative differentials for two compatible base rings. -/
def relativeDifferentialsBaseTowerHom :
    X.relativeDifferentials R ⟶ X.relativeDifferentials S :=
  (X.relativeDifferentialsHomEquiv R _).symm
    (Scheme.Modules.Derivation.restrictScalars h (X.universalDerivation S))

/-- The base comparison sends each local differential to the differential of the same
section over the larger base ring. -/
@[simp↓]
lemma relativeDifferentialsBaseTowerHom_app_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (relativeDifferentialsBaseTowerHom h).val.app U ((X.universalDerivation R).d a) =
      (X.universalDerivation S).d a :=
  PresheafOfModulesOfCommRing.Derivation.congr_d
    (X.relativeDifferentialsHomEquiv_symm_fac R
      (Scheme.Modules.Derivation.restrictScalars h (X.universalDerivation S))) a

variable [Algebra.FormallyUnramified R S]

/-- The two sheaves of relative differentials agree when the larger base is formally
unramified over the smaller base. -/
def relativeDifferentialsBaseTowerIso :
    X.relativeDifferentials R ≅ X.relativeDifferentials S :=
  let D := Scheme.Modules.Derivation.extendScalarsOfFormallyUnramified h (X.universalDerivation R)
  let inv := (X.relativeDifferentialsHomEquiv S _).symm D
  have hinv (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
      inv.val.app U ((X.universalDerivation S).d a) = (X.universalDerivation R).d a :=
    PresheafOfModulesOfCommRing.Derivation.congr_d (X.relativeDifferentialsHomEquiv_symm_fac S D) a
  { hom := relativeDifferentialsBaseTowerHom h
    inv := inv
    hom_inv_id := by
      apply X.relativeDifferentials_hom_ext R
      intro U a
      rw [Scheme.Modules.Hom.comp_val_app_apply _ _ U.unop,
        relativeDifferentialsBaseTowerHom_app_d, hinv]
      exact (Scheme.Modules.Hom.id_val_app_apply U.unop _).symm
    inv_hom_id := by
      apply X.relativeDifferentials_hom_ext S
      intro U a
      rw [Scheme.Modules.Hom.comp_val_app_apply _ _ U.unop,
        hinv, relativeDifferentialsBaseTowerHom_app_d]
      exact (Scheme.Modules.Hom.id_val_app_apply U.unop _).symm }

/-- The forward map of the isomorphism is the canonical base comparison. -/
@[simp]
lemma relativeDifferentialsBaseTowerIso_hom :
    (relativeDifferentialsBaseTowerIso h).hom = relativeDifferentialsBaseTowerHom h := by
  rfl

/-- The inverse comparison sends a relative differential to the differential of the same
section over the original base ring. -/
@[simp↓]
lemma relativeDifferentialsBaseTowerIso_inv_app_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (relativeDifferentialsBaseTowerIso h).inv.val.app U ((X.universalDerivation S).d a) =
      (X.universalDerivation R).d a :=
  PresheafOfModulesOfCommRing.Derivation.congr_d
    (X.relativeDifferentialsHomEquiv_symm_fac S
      (Scheme.Modules.Derivation.extendScalarsOfFormallyUnramified h
        (X.universalDerivation R))) a

end

end TauCeti.AlgebraicGeometry
