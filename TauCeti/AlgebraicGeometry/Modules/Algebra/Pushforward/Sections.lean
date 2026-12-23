/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.Modules.Algebra.RegularFunctions
public import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Algebra.Quasicoherent
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

/-!
# Sections of the function algebra over an affine open

Let `f : Y ⟶ X` be an affine morphism of schemes and `U` an affine open of `X`. The base change
`Y ×_X Spec Γ(X, U)` of `f` along `Spec Γ(X, U) ⟶ X` is an affine scheme over `Spec Γ(X, U)`,
and its projection to `Y` is an open immersion onto `f⁻¹ U`. This file identifies the sections
of the function algebra `f_* 𝒪_Y` over `U`, that is the functions on `f⁻¹ U`, with the global
functions on this base change, as `Γ(X, U)`-modules
(`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`). The base change is a pullback of
`f` along the inclusion of `U` (`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackFst_fromSpec`),
so the comparison of sections is an isomorphism by `CategoryTheory.IsPullback.isIso_appLE`.
The `Γ(X, U)`-algebra structure of the global functions is the second projection on global sections
(`AlgebraicGeometry.Scheme.Hom.algebraMap_pullbackFromSpec`).

For affine opens `V ≤ U` of `X`, the base changes are related by the canonical morphism
`Y ×_X Spec Γ(X, V) ⟶ Y ×_X Spec Γ(X, U)` (`AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMap`),
which acts on global functions as restriction of sections of `f_* 𝒪_Y`
(`AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMap_appTop_pushforwardSectionsLinearEquiv`).
As a `Γ(X, U)`-algebra map (`AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMapAlgHom`), this
restriction of functions exhibits `Γ(Y ×_X Spec Γ(X, V), ⊤)` as the base change of
`Γ(Y ×_X Spec Γ(X, U), ⊤)` along `Γ(X, U) → Γ(X, V)`
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackFromSpecMapAlgHom`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.1, for schemes affine over
  a base and their function algebras.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)

/-- The base change `Y ×_X Spec Γ(X, U)` of `f : Y ⟶ X` to an affine open `U` lies over
`Spec Γ(X, U)` through the second projection. -/
noncomputable instance overSpecPullbackFromSpec :
    (pullback f hU.fromSpec).Over (Spec Γ(X, U)) :=
  ⟨pullback.snd f hU.fromSpec⟩

/-- The structure morphism of `Y ×_X Spec Γ(X, U)` over `Spec Γ(X, U)` is the second
projection. -/
@[simp]
theorem pullback_fromSpec_over :
    pullback f hU.fromSpec ↘ Spec Γ(X, U) = pullback.snd f hU.fromSpec := (rfl)

/-- `AlgebraicGeometry.Scheme.Hom.overSpecPullbackFromSpec` at an affine open given as an element
of `X.affineOpens`, so that instance search finds it in families indexed by affine opens. -/
noncomputable instance overSpecPullbackFromSpecAffineOpens (U : X.affineOpens) :
    (pullback f U.property.fromSpec).Over (Spec Γ(X, U.val)) :=
  overSpecPullbackFromSpec f U.property

/-- The base change `Y ×_X Spec Γ(X, U)` of `f` is the pullback of `f` along the inclusion of the
open subscheme `U`, through the identification `Spec Γ(X, U) ≅ U`. -/
theorem isPullback_pullbackFst_fromSpec :
    IsPullback (pullback.fst f hU.fromSpec) (pullback.snd f hU.fromSpec ≫ hU.isoSpec.inv) f
      U.ι :=
  (IsPullback.of_hasPullback f hU.fromSpec).of_iso (Iso.refl _) (Iso.refl _) hU.isoSpec.symm
    (Iso.refl _) (by simp) (by simp) (by simp) (by simp [IsAffineOpen.isoSpec_inv_ι])

/-- Pullback along the projection `Y ×_X Spec Γ(X, U) ⟶ Y` identifies the functions on `f⁻¹ U`
with the global functions on `Y ×_X Spec Γ(X, U)`. -/
instance isIso_pullbackFst_fromSpec_appLE :
    IsIso ((pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
      (isPullback_pullbackFst_fromSpec f hU).toCommSq.top_le_preimage_preimage) :=
  (isPullback_pullbackFst_fromSpec f hU).isIso_appLE

section Restriction

variable {V : X.Opens} (hV : IsAffineOpen V) (h : V ≤ U)

/-- For affine opens `V ≤ U` of `X`, the canonical morphism
`Y ×_X Spec Γ(X, V) ⟶ Y ×_X Spec Γ(X, U)` of base changes of `f : Y ⟶ X`, lying over
`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
noncomputable def pullbackFromSpecMap : pullback f hV.fromSpec ⟶ pullback f hU.fromSpec :=
  pullback.mapSnd f hU.fromSpec hV.fromSpec _ (hU.map_fromSpec hV (homOfLE h).op)

/-- `AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMap` lies over `Y`. -/
@[reassoc (attr := simp)]
theorem pullbackFromSpecMap_fst :
    f.pullbackFromSpecMap hU hV h ≫ pullback.fst f hU.fromSpec = pullback.fst f hV.fromSpec :=
  pullback.mapSnd_fst _ _ _ _ _

/-- `AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMap` lies over
`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
@[reassoc (attr := simp)]
theorem pullbackFromSpecMap_snd :
    f.pullbackFromSpecMap hU hV h ≫ pullback.snd f hU.fromSpec =
      pullback.snd f hV.fromSpec ≫ Spec.map (X.presheaf.map (homOfLE h).op) :=
  pullback.mapSnd_snd _ _ _ _ _

end Restriction

section RestrictionAffineOpens

variable {U V : X.affineOpens} (h : V.val ≤ U.val)

/-- `AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMap_fst` for affine opens given as elements of
`X.affineOpens`. The general lemma does not fire there under `simp`: the proof `U.property` has
type `U.val ∈ X.affineOpens`, which is not reducibly `IsAffineOpen U.val`. -/
@[reassoc (attr := simp)]
theorem pullbackFromSpecMap_fst_affineOpens :
    f.pullbackFromSpecMap U.property V.property h ≫ pullback.fst f U.property.fromSpec =
      pullback.fst f V.property.fromSpec :=
  f.pullbackFromSpecMap_fst U.property V.property h

/-- `AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMap_snd` for affine opens given as elements of
`X.affineOpens`, where the general lemma does not fire under `simp`. -/
@[reassoc (attr := simp)]
theorem pullbackFromSpecMap_snd_affineOpens :
    f.pullbackFromSpecMap U.property V.property h ≫ pullback.snd f U.property.fromSpec =
      pullback.snd f V.property.fromSpec ≫ Spec.map (X.presheaf.map (homOfLE h).op) :=
  f.pullbackFromSpecMap_snd U.property V.property h

end RestrictionAffineOpens

variable [IsAffineHom f]

/-- The affine scheme `Y ×_X Spec Γ(X, U)` lies over `Spec Γ(X, U)` through its global
functions. -/
@[reassoc]
theorem isoSpec_hom_SpecMap_algebraMap :
    (pullback f hU.fromSpec).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X, U) Γ(pullback f hU.fromSpec, ⊤))) = pullback.snd f hU.fromSpec :=
  (comp_over (pullback f hU.fromSpec).isoSpec.hom (Spec Γ(X, U))).trans
    (pullback_fromSpec_over f hU)

/-- The `Γ(X, U)`-algebra structure of `Γ(Y ×_X Spec Γ(X, U), ⊤)` is the second projection on
global sections. -/
theorem algebraMap_pullbackFromSpec (r : Γ(X, U)) :
    algebraMap Γ(X, U) Γ(pullback f hU.fromSpec, ⊤) r =
      (pullback.snd f hU.fromSpec).appTop ((Scheme.ΓSpecIso Γ(X, U)).inv r) := by
  have h : (pullback f hU.fromSpec).isoSpec.inv ≫ pullback.snd f hU.fromSpec =
      Spec.map ((Scheme.ΓSpecIso Γ(X, U)).inv ≫ (pullback.snd f hU.fromSpec).appTop) := by
    rw [← IsAffineOpen.fromSpec_top, IsAffineOpen.fromSpec_comp_eq_SpecMap]
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.preimage_top]
  rw [algebraMap_presheafObj, pullback_fromSpec_over, h,
    Spec.map_injective (Spec.map_preimage_unop _), CommRingCat.comp_apply]

/-- The projection `Y ×_X Spec Γ(X, U) ⟶ Y` carries `f^♯ r` to `r`, for `r ∈ Γ(X, U)`. -/
private theorem pullbackFst_appLE_app (r : Γ(X, U)) :
    (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (isPullback_pullbackFst_fromSpec f hU).toCommSq.top_le_preimage_preimage (f.app U r) =
      algebraMap Γ(X, U) Γ(pullback f hU.fromSpec, ⊤) r := by
  have h := (isPullback_pullbackFst_fromSpec f hU).toCommSq.appLE_app_topIso_hom (U.topIso.inv r)
  rw [Iso.inv_hom_id_apply] at h
  rw [h, algebraMap_pullbackFromSpec, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    hU.isoSpec_inv_appTop, CommRingCat.comp_apply, Iso.inv_hom_id_apply]

/-- **Sections of the function algebra over an affine open.** For an affine morphism `f : Y ⟶ X`
and an affine open `U` of `X`, the sections of `f_* 𝒪_Y` over `U`, that is the functions on
`f⁻¹ U`, are the global functions on the base change `Y ×_X Spec Γ(X, U)`, as `Γ(X, U)`-modules.
The map is pullback along the projection, an open immersion onto `f⁻¹ U`. -/
noncomputable def pushforwardSectionsLinearEquiv :
    Γ(f.pushforwardStructureAlgebra.X, U) ≃ₗ[Γ(X, U)] Γ(pullback f hU.fromSpec, ⊤) :=
  LinearEquiv.ofBijective (M := Γ(f.pushforwardStructureAlgebra.X, U))
    { toFun s := (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (isPullback_pullbackFst_fromSpec f hU).toCommSq.top_le_preimage_preimage s
      map_add' := map_add _
      map_smul' r s := by
        have key := map_mul ((pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
          (isPullback_pullbackFst_fromSpec f hU).toCommSq.top_le_preimage_preimage).hom
          (f.app U r) s
        rw [pullbackFst_appLE_app, ← Algebra.smul_def] at key
        -- `r` acts on `Γ(f_* 𝒪_Y, U) = Γ(Y, f⁻¹ U)` by multiplication with `f^♯ r`
        exact key }
    (ConcreteCategory.bijective_of_isIso ((pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
        (isPullback_pullbackFst_fromSpec f hU).toCommSq.top_le_preimage_preimage))

/-- `AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv` is pullback of functions along the
projection `Y ×_X Spec Γ(X, U) ⟶ Y`. -/
@[simp]
theorem pushforwardSectionsLinearEquiv_apply (s : Γ(f.pushforwardStructureAlgebra.X, U)) :
    f.pushforwardSectionsLinearEquiv hU s = (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
      (isPullback_pullbackFst_fromSpec f hU).toCommSq.top_le_preimage_preimage s := (rfl)

section Restriction

variable {V : X.Opens} (hV : IsAffineOpen V) (h : V ≤ U)

/-- `Γ(Y ×_X Spec Γ(X, V), ⊤)` as a `Γ(X, U)`-algebra through restriction of functions
`Γ(X, U) → Γ(X, V)`, for affine opens `V ≤ U` of `X`. -/
@[instance_reducible]
noncomputable def pullbackFromSpecRestrictionAlgebra :
    Algebra Γ(X, U) Γ(pullback f hV.fromSpec, ⊤) :=
  Algebra.compHom _ (X.presheaf.map (homOfLE h).op).hom

/-- `Scheme.restrictionAlgebra` and
`AlgebraicGeometry.Scheme.Hom.pullbackFromSpecRestrictionAlgebra` form a scalar tower
`Γ(X, U) → Γ(X, V) → Γ(Y ×_X Spec Γ(X, V), ⊤)`. -/
theorem isScalarTower_pullbackFromSpecRestrictionAlgebra :
    letI := Scheme.restrictionAlgebra h
    letI := f.pullbackFromSpecRestrictionAlgebra hV h
    IsScalarTower Γ(X, U) Γ(X, V) Γ(pullback f hV.fromSpec, ⊤) :=
  letI := Scheme.restrictionAlgebra h
  letI := f.pullbackFromSpecRestrictionAlgebra hV h
  .of_algebraMap_eq' rfl

/-- The morphism `Y ×_X Spec Γ(X, V) ⟶ Y ×_X Spec Γ(X, U)` is compatible on global functions with
the algebra structures over `Γ(X, U)` and `Γ(X, V)`. -/
theorem pullbackFromSpecMap_appTop_algebraMap (r : Γ(X, U)) :
    (f.pullbackFromSpecMap hU hV h).appTop (algebraMap Γ(X, U) Γ(pullback f hU.fromSpec, ⊤) r) =
      algebraMap Γ(X, V) Γ(pullback f hV.fromSpec, ⊤) (X.presheaf.map (homOfLE h).op r) := by
  have key := congrArg Scheme.Hom.appTop (f.pullbackFromSpecMap_snd hU hV h)
  simp only [Scheme.Hom.comp_appTop] at key
  simp only [algebraMap_pullbackFromSpec, ← CommRingCat.comp_apply, Category.assoc, key,
    Scheme.ΓSpecIso_inv_naturality_assoc]

/-- Through `AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`, the morphism
`Y ×_X Spec Γ(X, V) ⟶ Y ×_X Spec Γ(X, U)` acts on global functions as restriction of sections of
`f_* 𝒪_Y` from `U` to `V`. -/
theorem pullbackFromSpecMap_appTop_pushforwardSectionsLinearEquiv
    (s : Γ(f.pushforwardStructureAlgebra.X, U)) :
    (f.pullbackFromSpecMap hU hV h).appTop (f.pushforwardSectionsLinearEquiv hU s) =
      f.pushforwardSectionsLinearEquiv hV
        (f.pushforwardStructureAlgebra.X.presheaf.map (homOfLE h).op s) := by
  have key : (pullback.fst f hU.fromSpec).appLE (f ⁻¹ᵁ U) ⊤
      (isPullback_pullbackFst_fromSpec f hU).toCommSq.top_le_preimage_preimage ≫
        (f.pullbackFromSpecMap hU hV h).appTop =
      Y.presheaf.map (homOfLE (f.preimage_mono h)).op ≫
        (pullback.fst f hV.fromSpec).appLE (f ⁻¹ᵁ V) ⊤
          (isPullback_pullbackFst_fromSpec f hV).toCommSq.top_le_preimage_preimage := by
    have e : (f.pullbackFromSpecMap hU hV h).appTop =
        (f.pullbackFromSpecMap hU hV h).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge := by
      simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.preimage_top]
    rw [Scheme.Hom.map_appLE, e, Scheme.Hom.appLE_comp_appLE]
    -- replace `pullbackFromSpecMap ≫ pullback.fst` by `pullback.fst`, carrying the inclusion proof
    simp only [pullbackFromSpecMap_fst]
  rw [pushforwardSectionsLinearEquiv_apply, pushforwardSectionsLinearEquiv_apply]
  -- restriction of sections of `f_* 𝒪_Y` from `U` to `V` is, by definition, restriction of
  -- sections of `𝒪_Y` from `f ⁻¹ᵁ U` to `f ⁻¹ᵁ V`
  exact ConcreteCategory.congr_hom key s

/-- Restriction of functions `Γ(Y ×_X Spec Γ(X, U), ⊤) → Γ(Y ×_X Spec Γ(X, V), ⊤)` along
`AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMap`, as a `Γ(X, U)`-algebra map. -/
noncomputable def pullbackFromSpecMapAlgHom :
    letI := f.pullbackFromSpecRestrictionAlgebra hV h
    Γ(pullback f hU.fromSpec, ⊤) →ₐ[Γ(X, U)] Γ(pullback f hV.fromSpec, ⊤) :=
  letI := f.pullbackFromSpecRestrictionAlgebra hV h
  { (f.pullbackFromSpecMap hU hV h).appTop.hom with
    commutes' r := f.pullbackFromSpecMap_appTop_algebraMap hU hV h r }

/-- The ring map underlying `AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMapAlgHom` is the map
of global functions of `AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMap`. -/
@[simp]
theorem ofHom_pullbackFromSpecMapAlgHom :
    letI := f.pullbackFromSpecRestrictionAlgebra hV h
    CommRingCat.ofHom (f.pullbackFromSpecMapAlgHom hU hV h : _ →+* _) =
      (f.pullbackFromSpecMap hU hV h).appTop :=
  (rfl)

/-- `AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMapAlgHom` applies the map of global functions
of `AlgebraicGeometry.Scheme.Hom.pullbackFromSpecMap`. -/
@[simp]
theorem pullbackFromSpecMapAlgHom_apply (x : Γ(pullback f hU.fromSpec, ⊤)) :
    letI := f.pullbackFromSpecRestrictionAlgebra hV h
    f.pullbackFromSpecMapAlgHom hU hV h x = (f.pullbackFromSpecMap hU hV h).appTop x :=
  (rfl)

/-- **Restriction of functions on the base changes is a base change.** For affine opens `V ≤ U`
of `X`, restriction of functions `Γ(Y ×_X Spec Γ(X, U), ⊤) → Γ(Y ×_X Spec Γ(X, V), ⊤)` exhibits
the target as the base change of the source along `Γ(X, U) → Γ(X, V)`. -/
theorem isBaseChange_pullbackFromSpecMapAlgHom :
    letI := Scheme.restrictionAlgebra h
    letI := f.pullbackFromSpecRestrictionAlgebra hV h
    haveI := f.isScalarTower_pullbackFromSpecRestrictionAlgebra hV h
    IsBaseChange Γ(X, V) (f.pullbackFromSpecMapAlgHom hU hV h).toLinearMap :=
  letI := Scheme.restrictionAlgebra h
  letI := f.pullbackFromSpecRestrictionAlgebra hV h
  haveI := f.isScalarTower_pullbackFromSpecRestrictionAlgebra hV h
  f.pushforwardStructureAlgebra.X.isBaseChange_of_sectionsRestriction_comm hU hV h (fun _ ↦ rfl)
    (f.pushforwardSectionsLinearEquiv hU) (f.pushforwardSectionsLinearEquiv hV) _
    (f.pullbackFromSpecMap_appTop_pushforwardSectionsLinearEquiv hU hV h)

end Restriction

end AlgebraicGeometry.Scheme.Hom
