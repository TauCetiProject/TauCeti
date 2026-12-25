/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.RingTheory.Unramified.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic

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
      (X.universalDerivation S).d a := by
  unfold relativeDifferentialsBaseTowerHom
  simpa only [Scheme.Modules.Derivation.restrictScalars_d] using
    X.relativeDifferentialsHomEquiv_symm_app_d R
      (Scheme.Modules.Derivation.restrictScalars h (X.universalDerivation S)) a

variable [Algebra.FormallyUnramified R S]

local notation "i" => Spec.algebraMap R S
local notation "g" => (X ↘ Spec (CommRingCat.of S))

private def relativeDifferentialsBaseTowerCompIso :
    (X ↘ Spec (CommRingCat.of R)).relativeDifferentials ≅ (g).relativeDifferentials :=
  eqToIso (congrArg Scheme.Hom.relativeDifferentials h.symm) ≪≫
    (g).relativeDifferentialsCompIso i (Scheme.Hom.isZero_relativeDifferentials i)

/-- The two sheaves of relative differentials agree when the larger base is formally
unramified over the smaller base. -/
def relativeDifferentialsBaseTowerIso :
    X.relativeDifferentials R ≅ X.relativeDifferentials S :=
  (X.relativeDifferentialsOverSpecIso R).symm ≪≫ relativeDifferentialsBaseTowerCompIso h ≪≫
    X.relativeDifferentialsOverSpecIso S

/-- The forward map of the isomorphism is the canonical base comparison. -/
@[simp]
lemma relativeDifferentialsBaseTowerIso_hom :
    (relativeDifferentialsBaseTowerIso h).hom = relativeDifferentialsBaseTowerHom h := by
  apply X.relativeDifferentials_hom_ext R
  intro U a
  refine Eq.trans ?_ (relativeDifferentialsBaseTowerHom_app_d h U a).symm
  unfold relativeDifferentialsBaseTowerIso relativeDifferentialsBaseTowerCompIso
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  exact Scheme.Modules.Hom.comp_val_app_apply_of_eq U.unop
    (X.relativeDifferentialsOverSpecIso_inv_app_d R a)
    (Scheme.Modules.Hom.comp_val_app_apply_of_eq U.unop
      (Scheme.Hom.relativeDifferentials_congr_hom_app_d _ h.symm a)
      (Scheme.Modules.Hom.comp_val_app_apply_of_eq U.unop
        ((g).relativeDifferentialsCompIso_hom_app_d i (Scheme.Hom.isZero_relativeDifferentials i) a)
        (X.relativeDifferentialsOverSpecIso_hom_app_d S a)))

/-- The inverse comparison sends a relative differential to the differential of the same
section over the original base ring. -/
@[simp↓]
lemma relativeDifferentialsBaseTowerIso_inv_app_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (relativeDifferentialsBaseTowerIso h).inv.val.app U ((X.universalDerivation S).d a) =
      (X.universalDerivation R).d a := by
  rw [← relativeDifferentialsBaseTowerHom_app_d h U a, ← relativeDifferentialsBaseTowerIso_hom]
  exact (relativeDifferentialsBaseTowerIso h).modules_hom_inv_id_app_apply U.unop _

end

end TauCeti.AlgebraicGeometry
