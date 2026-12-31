/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Restriction of relative differentials

The sheaf of relative differentials commutes with restriction along an open immersion over
an affine base. The canonical isomorphism sends the differential of a local function to the
differential of its restriction. This permits affine computations of differentials to be used
on arbitrary schemes. The isomorphism is `relativeDifferentialsRestrictIso`, characterized by
`relativeDifferentialsRestrictIso_hom_app_d` and `relativeDifferentialsRestrictIso_inv_app_d`.
For functions on an open subset of the target, not necessarily contained in the image, the formula
is `relativeDifferentialsRestrictIso_hom_app_unit_app_d`.

The definition `restrictDerivation` restricts an `R`-derivation of the structure sheaf along an open
immersion.

## References

* The Stacks Project, Section 29.33, Lemma 29.33.3 (Tag 01UM).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  (f : X ⟶ Y) [hf : f.IsOver (Spec (.of R))]

variable [IsOpenImmersion f]

/-- On an open immersion over `Spec R`, an `R`-derivation restricts by identifying the functions
on each open with the functions on its image. This is `Scheme.Hom.relativeRestrictDerivation` for
the structure morphism of `Y`. -/
def restrictDerivation {M : Y.Modules} (d : M.Derivation R) : (M.restrict f).Derivation R :=
  let E := (Y ↘ Spec (.of R)).relativeRestrictDerivation f
    ((Y.derivationOverSpecEquiv R M).symm d)
  { d := E.d
    d_mul := E.d_mul
    d_map := E.d_map
    d_app := fun {U} r ↦ by
      -- The scalar map of the algebra structure on sections is `baseRingToStructurePresheaf`.
      let := X.algebraOfOver (k := R)
      let := Y.algebraOfOver (k := R)
      refine ((Y ↘ Spec (.of R)).relativeRestrictDerivation_d f _ U.unop _).trans ?_
      refine (Y.derivationOverSpecEquiv_symm_apply_d R d _).trans ?_
      exact (congrArg d.d (Scheme.Hom.appIso_inv_algebraMap (k := R) f U.unop r)).trans
        (d.d_app r) }

/-- The restricted derivation differentiates the corresponding function on the image open. -/
@[simp]
lemma restrictDerivation_d {M : Y.Modules} (d : M.Derivation R) (U : X.Opens) (a : Γ(X, U)) :
    (restrictDerivation R f d).d a = d.d ((f.appIso U).inv a) := by
  unfold restrictDerivation
  exact ((Y ↘ Spec (.of R)).relativeRestrictDerivation_d f _ U a).trans
    (Y.derivationOverSpecEquiv_symm_apply_d R d _)

/-- Relative differentials commute with restriction along an open immersion over `Spec R`.
The inverse sends `d a` on `X` to the differential of the corresponding function on `Y`.
-/
def relativeDifferentialsRestrictIso : (Y.relativeDifferentials R).restrict f ≅
    X.relativeDifferentials R :=
  (Scheme.Modules.restrictFunctor f).mapIso (Y.relativeDifferentialsOverSpecIso R).symm ≪≫
    (Y ↘ Spec (.of R)).relativeDifferentialsRestrictIso f ≪≫
    eqToIso (congrArg Scheme.Hom.relativeDifferentials hf.comp_over) ≪≫
    X.relativeDifferentialsOverSpecIso R

/-- The restriction comparison over `Spec R` is the one for the structure morphism of `Y`, carried
over to the differentials over `R`. -/
lemma relativeDifferentialsRestrictIso_hom :
    (relativeDifferentialsRestrictIso R f).hom =
      (Scheme.Modules.restrictFunctor f).map (Y.relativeDifferentialsOverSpecIso R).inv ≫
        ((Y ↘ Spec (.of R)).relativeDifferentialsRestrictIso f).hom ≫
          (eqToIso (congrArg Scheme.Hom.relativeDifferentials hf.comp_over)).hom ≫
            (X.relativeDifferentialsOverSpecIso R).hom := by
  simp only [relativeDifferentialsRestrictIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]

/-- The restriction comparison carries the differential of a function on `Y` to the
differential of that function on `X`. -/
@[simp↓]
lemma relativeDifferentialsRestrictIso_hom_app_d (U : X.Opens) (a : Γ(Y, f ''ᵁ U)) :
    (relativeDifferentialsRestrictIso R f).hom.app U ((Y.universalDerivation R).d a) =
      (X.universalDerivation R).d ((f.appIso U).hom a) := by
  unfold relativeDifferentialsRestrictIso
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
  refine (Scheme.Modules.Hom.app_apply _ U _).trans ?_
  -- Restriction evaluates the original comparison on the image open.
  have hfirst : ((Scheme.Modules.restrictFunctor f).mapIso
      (Y.relativeDifferentialsOverSpecIso R).symm).hom.val.app (op U)
        ((Y.universalDerivation R).d a) = (Y ↘ Spec (.of R)).universalDerivation.d a :=
    Y.relativeDifferentialsOverSpecIso_inv_app_d R a
  exact Scheme.Modules.Hom.comp_val_app_apply_of_eq U hfirst
    (Scheme.Modules.Hom.comp_val_app_apply_of_eq U
      ((Y ↘ Spec (.of R)).relativeDifferentialsRestrictIso_hom_app_d f U a)
      (Scheme.Modules.Hom.comp_val_app_apply_of_eq U
        (Scheme.Hom.relativeDifferentials_congr_hom_app_d _ hf.comp_over _)
        (X.relativeDifferentialsOverSpecIso_hom_app_d R _)))

/-- The inverse restriction comparison sends `d a` to the differential of the corresponding
function on the image open. -/
@[simp]
lemma relativeDifferentialsRestrictIso_inv_app_d (U : X.Opens) (a : Γ(X, U)) :
    (relativeDifferentialsRestrictIso R f).inv.app U ((X.universalDerivation R).d a) =
      (Y.universalDerivation R).d ((f.appIso U).inv a) := by
  have h := relativeDifferentialsRestrictIso_hom_app_d R f U ((f.appIso U).inv a)
  rw [Iso.inv_hom_id_apply] at h
  rw [← h]
  exact (relativeDifferentialsRestrictIso R f).modules_hom_inv_id_app_apply U _

/-- For a function `a` on an open subset `V` of `Y`, the restriction comparison carries the
restriction of `d a` to `f⁻¹(V)`, given by the unit of the adjunction between restriction and
pushforward, to the differential of the pullback of `a` to `f⁻¹(V)`. -/
@[simp↓]
lemma relativeDifferentialsRestrictIso_hom_app_unit_app_d (V : Y.Opens) (a : Γ(Y, V)) :
    (relativeDifferentialsRestrictIso R f).hom.app (f ⁻¹ᵁ V)
        (((Scheme.Modules.restrictAdjunction f).unit.app (Y.relativeDifferentials R)).app V
          ((Y.universalDerivation R).d a)) =
      (X.universalDerivation R).d (f.app V a) := by
  -- The unit of the adjunction is the restriction to `f(f⁻¹(V))`, and `d` commutes with it.
  have hunit := (ConcreteCategory.congr_hom (Scheme.Modules.restrictAdjunction_unit_app_app f
    (Y.relativeDifferentials R) V) ((Y.universalDerivation R).d a)).trans
      ((Y.universalDerivation R).d_map (homOfLE (f.image_preimage_le V)).op a).symm
  refine (congrArg _ hunit).trans
    ((relativeDifferentialsRestrictIso_hom_app_d R f _ _).trans (congrArg _ ?_))
  rw [Scheme.Hom.appIso_hom', ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_eq_app]

end

end TauCeti.AlgebraicGeometry
