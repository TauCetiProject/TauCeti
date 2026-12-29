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

import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import TauCeti.Algebra.Homology.Opposite
import TauCeti.CategoryTheory.Abelian.Projective.Ext
import TauCeti.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.CategoryTheory.Linear.Yoneda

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
* `CategoryTheory.Abelian.Ext.preservesLimitsOfShape_linearExtFunctor_flip_obj`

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

/-- The contravariant functor `Hom(T -, E)`. -/
private abbrev homComp (k : Type*) [Ring k] [Linear k ℬ] : 𝒜ᵒᵖ ⥤ ModuleCat.{v} k :=
  T.op ⋙ (linearYoneda k ℬ).obj E

/-- For an additive functor `T` and an injective object `E`, `Hom(Lₙ T X, E)` is the `n`-th
cohomology of `Hom(T P, E)`, where `P` is the chosen projective resolution of `X`. -/
private def homLeftDerivedIso (k : Type*) [Ring k] [Linear k ℬ] (n : ℕ) (X : 𝒜) :
    ((linearYoneda k ℬ).obj E).obj (op ((T.leftDerived n).obj X)) ≅
      (((homComp T E k).mapHomologicalComplex (ComplexShape.down ℕ).symm).obj
        (projectiveResolution X).complex.op).homology n :=
  ((linearYoneda k ℬ).obj E).mapIso ((projectiveResolution X).isoLeftDerivedObj T n).op.symm ≪≫
    opHomologyCompIso (Iso.refl (homComp T E k)) (projectiveResolution X).complex n

private theorem homLeftDerivedIso_naturality (k : Type*) [Ring k] [Linear k ℬ] (n : ℕ)
    {X' X : 𝒜} (α : X' ⟶ X) :
    ((linearYoneda k ℬ).obj E).map ((T.leftDerived n).map α).op ≫
        (homLeftDerivedIso T E k n X').hom =
      (homLeftDerivedIso T E k n X).hom ≫ homologyMap
        (((homComp T E k).mapHomologicalComplex (ComplexShape.down ℕ).symm).map
          ((opFunctor 𝒜 (ComplexShape.down ℕ)).map (ProjectiveResolution.liftHom α
            (projectiveResolution X') (projectiveResolution X)).hom.op)) n := by
  let φ := ProjectiveResolution.liftHom α (projectiveResolution X') (projectiveResolution X)
  have h := (projectiveResolution X').isoLeftDerivedObj_inv_naturality α (projectiveResolution X)
    φ.hom (by simp [φ]) T n
  have h2 := opHomologyCompIso_naturality_complex (Iso.refl (homComp T E k)) φ.hom n
  -- both sides, with `isoLeftDerivedObj` moved across `Lₙ T α`
  have h' : ((linearYoneda k ℬ).obj E).map ((T.leftDerived n).map α).op ≫
      ((linearYoneda k ℬ).obj E).map ((projectiveResolution X').isoLeftDerivedObj T n).op.inv =
      ((linearYoneda k ℬ).obj E).map ((projectiveResolution X).isoLeftDerivedObj T n).op.inv ≫
        ((linearYoneda k ℬ).obj E).map
          (homologyMap ((T.mapHomologicalComplex (.down ℕ)).map φ.hom) n).op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f ↦ ((linearYoneda k ℬ).obj E).map f.op) h
  dsimp only [homLeftDerivedIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [reassoc_of% h', h2, Category.assoc]

section Retract

variable {T E} {k : Type*} [Ring k] [Linear k 𝒜] [Linear k ℬ]
  (r : Retract ((linearYoneda k 𝒜).obj Y) (T.op ⋙ (linearYoneda k ℬ).obj E)) (n : ℕ)

/-- The cochain map `Hom(P, Y) ⟶ Hom(P', Y)` induced by the lift `P' ⟶ P` of `α : X' ⟶ X` to the
chosen projective resolutions. -/
private abbrev linearYonedaMap (k : Type*) [Ring k] [Linear k 𝒜] {X' X : 𝒜} (α : X' ⟶ X) :
    (projectiveResolution X).linearYonedaComplex k Y ⟶
      (projectiveResolution X').linearYonedaComplex k Y :=
  (((linearYoneda k 𝒜).obj Y).mapHomologicalComplex _).map ((opFunctor 𝒜 _).map
    (ProjectiveResolution.liftHom α (projectiveResolution X') (projectiveResolution X)).hom.op)

/-- If `Hom(-, Y)` is a retract of `Hom(T -, E)`, then the cohomology of `Hom(P, Y)` is a retract of
`Hom(Lₙ T X, E)`, where `P` is the chosen projective resolution of `X`. -/
private def homologyRetract (X : 𝒜) :
    Retract (((projectiveResolution X).linearYonedaComplex k Y).homology n)
      (((linearYoneda k ℬ).obj E).obj (op ((T.leftDerived n).obj X))) where
  i := homologyMap ((NatTrans.mapHomologicalComplex r.i _).app (projectiveResolution X).complex.op)
    n ≫ (homLeftDerivedIso T E k n X).inv
  r := (homLeftDerivedIso T E k n X).hom ≫
    homologyMap ((NatTrans.mapHomologicalComplex r.r _).app (projectiveResolution X).complex.op) n
  retract := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← homologyMap_comp, ← homologyMap_id]
    congr 1
    ext i : 1
    exact r.retract_app _

private theorem homologyRetract_i_naturality {X' X : 𝒜} (α : X' ⟶ X) :
    homologyMap (linearYonedaMap k α) n ≫ (homologyRetract r n X').i =
      (homologyRetract r n X).i ≫ ((linearYoneda k ℬ).obj E).map ((T.leftDerived n).map α).op := by
  dsimp only [homologyRetract]
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc,
    homLeftDerivedIso_naturality, Iso.inv_hom_id_assoc, ← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (homologyMap · n) ((NatTrans.mapHomologicalComplex r.i _).naturality _)

private theorem homologyRetract_r_naturality {X' X : 𝒜} (α : X' ⟶ X) :
    ((linearYoneda k ℬ).obj E).map ((T.leftDerived n).map α).op ≫ (homologyRetract r n X').r =
      (homologyRetract r n X).r ≫ homologyMap (linearYonedaMap k α) n := by
  dsimp only [homologyRetract]
  rw [← Category.assoc, homLeftDerivedIso_naturality, Category.assoc, Category.assoc,
    ← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (_ ≫ homologyMap · n) ((NatTrans.mapHomologicalComplex r.r _).naturality _)

end Retract

variable {T E} in
/-- **`Ext` as a retract of the dual of a left derived functor.** Let `T : 𝒜 ⥤ ℬ` be an additive
functor of `k`-linear abelian categories, `E` an injective object of `ℬ` and `Y` an object of `𝒜`
such that `Hom(-, Y)` is a retract of `Hom(T -, E)`. Then the functor `Extⁿ(-, Y)` is a retract of
`Hom(Lₙ T -, E)`. The two functors take values in different universes, so both are lifted to the
maximum. -/
def retractHomLeftDerived [HasExt.{t} 𝒜] {k : Type*} [CommRing k] [Linear k 𝒜] [Linear k ℬ]
    (r : Retract ((linearYoneda k 𝒜).obj Y) (T.op ⋙ (linearYoneda k ℬ).obj E)) (n : ℕ) :
    Retract ((linearExtFunctor.{t} k 𝒜 n).flip.obj Y ⋙ ModuleCat.uliftFunctor.{v} k)
      ((T.leftDerived n).op ⋙ (linearYoneda k ℬ).obj E ⋙ ModuleCat.uliftFunctor.{t} k) :=
  let e (X : 𝒜) := (projectiveResolution X).homologyLinearYonedaEquiv (k := k) (Y := Y) n
  { i :=
      { app X := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
          (homologyRetract r n X.unop).i.hom ∘ₗ (e X.unop).symm.toLinearMap ∘ₗ
              ULift.moduleEquiv.toLinearMap)
        naturality X X' f := by
          ext ⟨x⟩
          obtain ⟨y, rfl⟩ := (e X.unop).surjective x
          refine congrArg ULift.up ?_
          have h := (projectiveResolution X.unop).homologyLinearYonedaEquiv_naturality (k := k)
            (Y := Y) (projectiveResolution X'.unop) (ProjectiveResolution.liftHom f.unop _ _) n y
          have h' := ConcreteCategory.congr_hom (homologyRetract_i_naturality r n f.unop) y
          exact (congrArg (homologyRetract r n X'.unop).i
            ((e X'.unop).symm_apply_eq.2 h.symm)).trans (h'.trans (congrArg
              (fun z ↦ ((linearYoneda k ℬ).obj E).map ((T.leftDerived n).map f.unop).op
                ((homologyRetract r n X.unop).i z)) ((e X.unop).symm_apply_apply y).symm)) }
    r :=
      { app X := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ (e X.unop).toLinearMap ∘ₗ
          (homologyRetract r n X.unop).r.hom ∘ₗ ULift.moduleEquiv.toLinearMap)
        naturality X X' f := by
          ext ⟨x⟩
          refine congrArg ULift.up ?_
          exact (congrArg (e X'.unop)
            (ConcreteCategory.congr_hom (homologyRetract_r_naturality r n f.unop) x)).trans
              ((projectiveResolution X.unop).homologyLinearYonedaEquiv_naturality (k := k)
                (projectiveResolution X'.unop) (ProjectiveResolution.liftHom f.unop _ _) n _) }
    retract := by
      ext X ⟨x⟩
      exact congrArg ULift.up ((congrArg (e X.unop) (ConcreteCategory.congr_hom
        (homologyRetract r n X.unop).retract _)).trans ((e X.unop).apply_symm_apply x)) }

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
  -- the map induced by `α` on the cohomology of `Hom(P, Y)` is a retract of `Hom(Lₙ T α, E)`
  have : IsIso (homologyMap (linearYonedaMap (Y := Y) k α) n) :=
    MorphismProperty.of_retract (P := .isomorphisms _)
      { i := Arrow.homMk (homologyRetract r n X).i (homologyRetract r n X').i
          (homologyRetract_i_naturality r n α).symm
        r := Arrow.homMk (homologyRetract r n X).r (homologyRetract r n X').r
          (homologyRetract_r_naturality r n α).symm
        retract := by ext1 <;> exact (homologyRetract r n _).retract }
      (MorphismProperty.isomorphisms.infer_property
        (((linearYoneda k ℬ).obj E).map ((T.leftDerived n).map α).op))
  -- and the cohomology of `Hom(P, Y)` is `Extⁿ(-, Y)`
  let P' := projectiveResolution X'
  let P := projectiveResolution X
  have h : P'.homologyLinearYonedaEquiv (k := k) (Y := Y) n ∘
      homologyMap (linearYonedaMap (Y := Y) k α) n =
      (mk₀ α).precomp Y (zero_add n) ∘ P.homologyLinearYonedaEquiv (k := k) (Y := Y) n :=
    funext fun x ↦
      P.homologyLinearYonedaEquiv_naturality P' (ProjectiveResolution.liftHom α P' P) n x
  rw [← Function.Bijective.of_comp_iff _
    (P.homologyLinearYonedaEquiv (k := k) (Y := Y) n).bijective, ← h]
  exact (P'.homologyLinearYonedaEquiv n).bijective.comp (ConcreteCategory.bijective_of_isIso _)

variable {T E} in
/-- **`Ext` turns colimits preserved by a left derived functor into limits.** Let `T : 𝒜 ⥤ ℬ` be an
additive functor of `k`-linear abelian categories, `E` an injective object of `ℬ` and `Y` an object
of `𝒜` such that `Hom(-, Y)` is a retract of `Hom(T -, E)`. If the `n`-th left derived functor of
`T` preserves colimits of shape `Jᵒᵖ`, then `Extⁿ(-, Y) : 𝒜ᵒᵖ ⥤ ModuleCat k` preserves limits of
shape `J`. -/
theorem preservesLimitsOfShape_linearExtFunctor_flip_obj [HasExt.{t} 𝒜] {k : Type*} [CommRing k]
    [Linear k 𝒜] [Linear k ℬ]
    (r : Retract ((linearYoneda k 𝒜).obj Y) (T.op ⋙ (linearYoneda k ℬ).obj E)) (n : ℕ)
    {J : Type v} [Category.{v} J] [PreservesColimitsOfShape Jᵒᵖ (T.leftDerived n)] :
    PreservesLimitsOfShape J ((linearExtFunctor.{t} k 𝒜 n).flip.obj Y) := by
  have := preservesLimitsOfShape_op J (T.leftDerived n)
  have : PreservesLimitsOfShape J
      ((linearExtFunctor.{t} k 𝒜 n).flip.obj Y ⋙ ModuleCat.uliftFunctor.{v} k) :=
    (ObjectProperty.preservesLimitsOfShape J).prop_of_retract (retractHomLeftDerived r n)
      (inferInstanceAs (PreservesLimitsOfShape J _))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (ModuleCat.uliftFunctor.{v} k)

end CategoryTheory.Abelian.Ext
