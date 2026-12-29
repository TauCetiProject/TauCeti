/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.CategoryTheory.Abelian.LeftDerived.Comp
public import TauCeti.CategoryTheory.Abelian.Projective.Ext

import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import TauCeti.Algebra.Homology.Functor.QuasiIso
import TauCeti.CategoryTheory.Abelian.Projective.Resolution

/-!
# Ext and the duals of left derived functors

Let `T : 𝒜 ⥤ ℬ` be an additive functor between abelian categories, where `𝒜` has projective
resolutions, and let `E` be an injective object of `ℬ`. Suppose that `Y` is an object of `𝒜` such
that `Hom(-, Y)` is a retract of the functor `Hom(T -, E)`; for instance, `Y` may represent this
functor. Then `Extⁿ(-, Y)` is a retract of `Hom(Lₙ T -, E)`, for every `n`. This has two
consequences.

* If a morphism `α : X' ⟶ X` of `𝒜` induces an isomorphism `Lₙ T X' ⟶ Lₙ T X`, then it induces a
  bijection `Extⁿ(X, Y) ⟶ Extⁿ(X', Y)`.
* If `Lₙ T` preserves colimits of some shape, then `Extⁿ(-, Y)` turns them into limits.

For `T = K ⊗ -` the left derived functors are `Torₙ(K, -)`, which commute with filtered colimits,
and `Y` is a summand of a dual of `K`.

## Main definitions

* `CategoryTheory.Abelian.Ext.retractHomLeftDerived`: `Extⁿ(-, Y)` as a retract of
  `Hom(Lₙ T -, E)`.

## Main results

* `CategoryTheory.Abelian.Ext.precomp_mk₀_bijective_of_isIso_leftDerived_map`
* `CategoryTheory.Abelian.Ext.preservesLimitsOfShape_linearExtFunctor_flip_obj`, and
  `CategoryTheory.Abelian.Ext.preservesLimitsOfShape_linearExtFunctor_flip_obj_comp_forget` for the
  underlying sets

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956), Chapter VI, §5,
  for the duality between `Tor` and `Ext` behind these statements.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

universe t v

namespace CategoryTheory.Abelian.Ext

variable {𝒜 ℬ : Type*} [Category.{v} 𝒜] [Abelian 𝒜] [Category.{v} ℬ] [Abelian ℬ]
  [HasProjectiveResolutions 𝒜] {k : Type*} [Ring k] [Linear k 𝒜] [Linear k ℬ]
  (T : 𝒜 ⥤ ℬ) [T.Additive] (E : ℬ) [Injective E] {Y : 𝒜}

section Retract

variable {T E} {k : Type*} [Ring k] [Linear k 𝒜] [Linear k ℬ]
  (r : Retract ((linearYoneda k 𝒜).obj Y) (T.op ⋙ (linearYoneda k ℬ).obj E)) (n : ℕ)

/-- If `Hom(-, Y)` is a retract of `Hom(T -, E)`, then the cohomology of `Hom(P, Y)` is a retract of
`Hom(Lₙ T X, E)`, for every projective resolution `P` of `X`. -/
private def homologyRetract {X : 𝒜} (P : ProjectiveResolution X) :
    Retract ((P.linearYonedaComplex k Y).homology n)
      (((linearYoneda k ℬ).obj E).obj (op ((T.leftDerived n).obj X))) where
  i := homologyMap ((NatTrans.mapHomologicalComplex r.i _).app P.complex.op) n ≫
    (P.opLeftDerivedObjIso T ((linearYoneda k ℬ).obj E) n).inv
  r := (P.opLeftDerivedObjIso T ((linearYoneda k ℬ).obj E) n).hom ≫
    homologyMap ((NatTrans.mapHomologicalComplex r.r _).app P.complex.op) n
  retract := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← homologyMap_comp, ← homologyMap_id]
    congr 1
    ext i : 1
    -- `NatTrans.mapHomologicalComplex` applies the transformation in each degree, by definition.
    exact r.retract_app _

variable {X' X : 𝒜} {α : X' ⟶ X} {P' : ProjectiveResolution X'} {P : ProjectiveResolution X}
  (φ : ProjectiveResolution.Hom P' P α)

private theorem homologyRetract_i_naturality :
    homologyMap ((((linearYoneda k 𝒜).obj Y).mapHomologicalComplex _).map
        ((opFunctor 𝒜 _).map φ.hom.op)) n ≫ (homologyRetract r n P').i =
      (homologyRetract r n P).i ≫ ((linearYoneda k ℬ).obj E).map ((T.leftDerived n).map α).op := by
  dsimp only [homologyRetract]
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc,
    ProjectiveResolution.opLeftDerivedObjIso_hom_naturality α P' P φ.hom (by simp),
    Iso.inv_hom_id_assoc, ← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (homologyMap · n) ((NatTrans.mapHomologicalComplex r.i _).naturality _)

private theorem homologyRetract_r_naturality :
    ((linearYoneda k ℬ).obj E).map ((T.leftDerived n).map α).op ≫ (homologyRetract r n P').r =
      (homologyRetract r n P).r ≫ homologyMap ((((linearYoneda k 𝒜).obj Y).mapHomologicalComplex
        _).map ((opFunctor 𝒜 _).map φ.hom.op)) n := by
  dsimp only [homologyRetract]
  rw [← Category.assoc, ProjectiveResolution.opLeftDerivedObjIso_hom_naturality α P' P φ.hom
    (by simp), Category.assoc, Category.assoc, ← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (_ ≫ homologyMap · n) ((NatTrans.mapHomologicalComplex r.r _).naturality _)

variable [HasExt.{t} 𝒜]

/-- The inclusion `Extⁿ(X, Y) ⟶ Hom(Lₙ T X, E)`, computed on a projective resolution of `X`. -/
private def extInclusion (P : ProjectiveResolution X) :
    Ext.{t} X Y n →ₗ[k] ((T.leftDerived n).obj X ⟶ E) :=
  (homologyRetract r n P).i.hom ∘ₗ (P.homologyLinearYonedaEquiv n).symm.toLinearMap

/-- The projection `Hom(Lₙ T X, E) ⟶ Extⁿ(X, Y)`, computed on a projective resolution of `X`. -/
private def extProjection (P : ProjectiveResolution X) :
    ((T.leftDerived n).obj X ⟶ E) →ₗ[k] Ext.{t} X Y n :=
  (P.homologyLinearYonedaEquiv n).toLinearMap ∘ₗ (homologyRetract r n P).r.hom

include φ in
private theorem extInclusion_naturality (x : Ext.{t} X Y n) :
    extInclusion r n P' ((mk₀ α).comp x (zero_add n)) =
      (T.leftDerived n).map α ≫ extInclusion r n P x := by
  obtain ⟨y, rfl⟩ := (P.homologyLinearYonedaEquiv (k := k) n).surjective x
  simp only [extInclusion, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← P.homologyLinearYonedaEquiv_naturality P' φ n y, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (homologyRetract_i_naturality r n φ) y

include φ in
private theorem extProjection_naturality (f : (T.leftDerived n).obj X ⟶ E) :
    extProjection.{t} r n P' ((T.leftDerived n).map α ≫ f) =
      (mk₀ α).comp (extProjection r n P f) (zero_add n) := by
  simp only [extProjection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← P.homologyLinearYonedaEquiv_naturality P' φ n]
  exact congrArg _ (ConcreteCategory.congr_hom (homologyRetract_r_naturality r n φ) f)

private theorem extProjection_extInclusion (P : ProjectiveResolution X) (x : Ext.{t} X Y n) :
    extProjection r n P (extInclusion r n P x) = x := by
  simp only [extProjection, extInclusion, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← LinearEquiv.eq_symm_apply]
  exact ConcreteCategory.congr_hom (homologyRetract r n P).retract _

end Retract

section RetractHomLeftDerived

variable {T E} [HasExt.{t} 𝒜] {k : Type*} [CommRing k] [Linear k 𝒜] [Linear k ℬ]
  (r : Retract ((linearYoneda k 𝒜).obj Y) (T.op ⋙ (linearYoneda k ℬ).obj E)) (n : ℕ)

/-- **`Ext` as a retract of the dual of a left derived functor.** Let `T : 𝒜 ⥤ ℬ` be an additive
functor of `k`-linear abelian categories, `E` an injective object of `ℬ` and `Y` an object of `𝒜`
such that `Hom(-, Y)` is a retract of `Hom(T -, E)`. Then the functor `Extⁿ(-, Y)` is a retract of
`Hom(Lₙ T -, E)`. The two functors take values in different universes, so both are lifted to the
maximum. -/
def retractHomLeftDerived :
    Retract ((linearExtFunctor.{t} k 𝒜 n).flip.obj Y ⋙ ModuleCat.uliftFunctor.{v} k)
      ((T.leftDerived n).op ⋙ (linearYoneda k ℬ).obj E ⋙ ModuleCat.uliftFunctor.{t} k) where
  i :=
    { app X := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
        extInclusion r n (projectiveResolution X.unop) ∘ₗ ULift.moduleEquiv.toLinearMap)
      naturality X X' f := by
        ext ⟨x⟩
        -- Both functors act on `ULift.up x` by precomposing `x`, by definition.
        exact congrArg ULift.up
          (extInclusion_naturality r n (ProjectiveResolution.liftHom f.unop _ _) x) }
  r :=
    { app X := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
        extProjection r n (projectiveResolution X.unop) ∘ₗ ULift.moduleEquiv.toLinearMap)
      naturality X X' f := by
        ext ⟨x⟩
        -- As above, both functors act on `ULift.up x` by precomposing `x`.
        exact congrArg ULift.up
          (extProjection_naturality r n (ProjectiveResolution.liftHom f.unop _ _) x) }
  retract := by
    ext X ⟨x⟩
    -- The components of the two transformations are the displayed maps on `ULift.up x`.
    exact congrArg ULift.up (extProjection_extInclusion r n _ x)

variable {X : 𝒜} (P : ProjectiveResolution X)

/-- On any projective resolution `P` of `X`, the inclusion of `retractHomLeftDerived` is the map
induced by `r.i` on the cohomology of `Hom(P, Y)`. -/
theorem retractHomLeftDerived_i_app_up (x : Ext.{t} X Y n) :
    (retractHomLeftDerived r n).i.app (op X) (ULift.up x) =
      ULift.up ((P.opLeftDerivedObjIso T ((linearYoneda k ℬ).obj E) n).inv
        (homologyMap ((NatTrans.mapHomologicalComplex r.i _).app P.complex.op) n
          ((P.homologyLinearYonedaEquiv n).symm x))) := by
  have h := extInclusion_naturality r n
    (ProjectiveResolution.liftHom (𝟙 X) (projectiveResolution X) P) x
  rw [mk₀_id_comp, Functor.map_id, Category.id_comp] at h
  -- By definition, the left side is `ULift.up` of `extInclusion` at the chosen resolution, and the
  -- right side is `ULift.up` of `extInclusion` at `P`.
  exact congrArg ULift.up h

/-- On any projective resolution `P` of `X`, the projection of `retractHomLeftDerived` is the map
induced by `r.r` on the cohomology of `Hom(T P, E)`. -/
theorem retractHomLeftDerived_r_app_up (f : (T.leftDerived n).obj X ⟶ E) :
    (retractHomLeftDerived.{t} r n).r.app (op X) (ULift.up f) =
      ULift.up (P.homologyLinearYonedaEquiv n
        (homologyMap ((NatTrans.mapHomologicalComplex r.r _).app P.complex.op) n
          ((P.opLeftDerivedObjIso T ((linearYoneda k ℬ).obj E) n).hom f))) := by
  have h := extProjection_naturality.{t} r n
    (ProjectiveResolution.liftHom (𝟙 X) (projectiveResolution X) P) f
  rw [mk₀_id_comp, Functor.map_id, Category.id_comp] at h
  -- As above, both sides are `ULift.up` of `extProjection`, by definition.
  exact congrArg ULift.up h

end RetractHomLeftDerived

/-- **An isomorphism on a left derived functor gives a bijection on Ext.** Let `T : 𝒜 ⥤ ℬ` be an
additive functor of `k`-linear abelian categories, `E` an injective object of `ℬ` and `Y` an object
of `𝒜` such that `Hom(-, Y)` is a retract of `Hom(T -, E)`. If `α : X' ⟶ X` induces an isomorphism
on the `n`-th left derived functor of `T`, then precomposition with `α` is a bijection
`Extⁿ(X, Y) ⟶ Extⁿ(X', Y)`. -/
theorem precomp_mk₀_bijective_of_isIso_leftDerived_map [HasExt.{t} 𝒜]
    {k : Type*} [Ring k] [Linear k 𝒜] [Linear k ℬ] (T : 𝒜 ⥤ ℬ) [T.Additive] (E : ℬ)
    [Injective E] {Y : 𝒜} (r : Retract ((linearYoneda k 𝒜).obj Y) (T.op ⋙ (linearYoneda k ℬ).obj E))
    {X X' : 𝒜} (α : X' ⟶ X) (n : ℕ) [IsIso ((T.leftDerived n).map α)] :
    Function.Bijective ((mk₀.{t} α).precomp Y (zero_add n)) := by
  let P' := projectiveResolution X'
  let P := projectiveResolution X
  let φ := ProjectiveResolution.liftHom α P' P
  let G := T.op ⋙ (linearYoneda k ℬ).obj E
  -- The exact functor `Hom(-, E)` turns `T φ` into a quasi-isomorphism in degree `n`,
  have hG : QuasiIsoAt ((G.mapHomologicalComplex _).map ((opFunctor 𝒜 _).map φ.hom.op)) n := by
    have h := ProjectiveResolution.opLeftDerivedObjIso_hom_naturality α P' P φ.hom (by simp [φ]) T
      ((linearYoneda k ℬ).obj E) n
    rw [← Iso.inv_comp_eq] at h
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).2 (h ▸ inferInstance)
  -- and so does its retract `Hom(-, Y)`, which computes `Extⁿ(-, Y)`.
  have hY := (quasiIsoAt_iff_isIso_homologyMap _ n).1
    (r.quasiIsoAt_map ((opFunctor 𝒜 (.down ℕ)).map φ.hom.op) n)
  have h : P'.homologyLinearYonedaEquiv (k := k) (Y := Y) n ∘ homologyMap
      ((((linearYoneda k 𝒜).obj Y).mapHomologicalComplex _).map ((opFunctor _ _).map φ.hom.op)) n =
      (mk₀ α).precomp Y (zero_add n) ∘ P.homologyLinearYonedaEquiv (k := k) (Y := Y) n :=
    funext fun x ↦ P.homologyLinearYonedaEquiv_naturality P' φ n x
  rw [← Function.Bijective.of_comp_iff _
    (P.homologyLinearYonedaEquiv (k := k) (Y := Y) n).bijective, ← h]
  exact (P'.homologyLinearYonedaEquiv n).bijective.comp (ConcreteCategory.bijective_of_isIso _)

section Limits

variable {T E} [HasExt.{t} 𝒜] {k : Type*} [CommRing k] [Linear k 𝒜] [Linear k ℬ]
  (r : Retract ((linearYoneda k 𝒜).obj Y) (T.op ⋙ (linearYoneda k ℬ).obj E)) (n : ℕ)
  {J : Type*} [Category* J] [PreservesColimitsOfShape Jᵒᵖ (T.leftDerived n)]

include r in
/-- Let `T : 𝒜 ⥤ ℬ` be an additive functor of `k`-linear abelian categories, `E` an injective object
of `ℬ` and `Y` an object of `𝒜` such that `Hom(-, Y)` is a retract of `Hom(T -, E)`. If the `n`-th
left derived functor of `T` preserves colimits of shape `Jᵒᵖ`, then `Extⁿ(-, Y) : 𝒜ᵒᵖ ⥤ Type` turns
them into limits of sets. The shape `J` may be larger than the universe of the `Ext` groups, where
the forgetful functor of `k`-modules need not preserve limits. -/
theorem preservesLimitsOfShape_linearExtFunctor_flip_obj_comp_forget :
    PreservesLimitsOfShape J ((linearExtFunctor.{t} k 𝒜 n).flip.obj Y ⋙ forget _) := by
  have := preservesLimitsOfShape_op J (T.leftDerived n)
  -- The set underlying the lift of `Hom(Lₙ T X, E)` is the lift of the set `Hom(Lₙ T X, E)`, by
  -- definition, and similarly for `Ext`.
  have : PreservesLimitsOfShape J (((T.leftDerived n).op ⋙ (linearYoneda k ℬ).obj E ⋙
      ModuleCat.uliftFunctor.{t} k) ⋙ forget _) :=
    inferInstanceAs (PreservesLimitsOfShape J
      ((T.leftDerived n).op ⋙ yoneda.obj E ⋙ CategoryTheory.uliftFunctor.{t}))
  have : PreservesLimitsOfShape J (((linearExtFunctor.{t} k 𝒜 n).flip.obj Y ⋙ forget _) ⋙
      CategoryTheory.uliftFunctor.{v}) :=
    (ObjectProperty.preservesLimitsOfShape J).prop_of_retract
      ((retractHomLeftDerived r n).map ((Functor.whiskeringRight _ _ _).obj (forget _))) this
  exact preservesLimitsOfShape_of_reflects_of_preserves _ CategoryTheory.uliftFunctor.{v}

include r in
/-- **`Ext` turns colimits preserved by a left derived functor into limits.** Let `T : 𝒜 ⥤ ℬ` be an
additive functor of `k`-linear abelian categories, `E` an injective object of `ℬ` and `Y` an object
of `𝒜` such that `Hom(-, Y)` is a retract of `Hom(T -, E)`. If the `n`-th left derived functor of
`T` preserves colimits of shape `Jᵒᵖ`, then `Extⁿ(-, Y) : 𝒜ᵒᵖ ⥤ ModuleCat k` preserves limits of
shape `J`. -/
theorem preservesLimitsOfShape_linearExtFunctor_flip_obj :
    PreservesLimitsOfShape J ((linearExtFunctor.{t} k 𝒜 n).flip.obj Y) := by
  have := preservesLimitsOfShape_linearExtFunctor_flip_obj_comp_forget.{t} r n (J := J)
  -- The forgetful functor of `k`-modules factors through additive groups, by definition.
  have : ReflectsLimitsOfShape J (forget (ModuleCat.{t} k)) :=
    inferInstanceAs (ReflectsLimitsOfShape J
      (forget₂ (ModuleCat.{t} k) AddCommGrpCat.{t} ⋙ forget AddCommGrpCat.{t}))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget (ModuleCat.{t} k))

end Limits

end CategoryTheory.Abelian.Ext
