/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Excision
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.ZariskiDescent
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Basic
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff.ClosedClass

/-!
# Raised Hodge classes

Hodge cohomology of a functor `N` from commutative `k`-algebras to abelian groups is `Ext` on
Hodge pairs from `sqZeroExt ⋙ N` to the exterior algebras. Statements that compare `N` with
functors built from larger universes need these classes with coefficients raised to
`AddCommGrpCat.{u + 1}`: `N.RaisedHodgeCohomology q`, with the raising map
`raiseHodgeCohomology` from `N.HodgeCohomology q` and the pull-back
`NatTrans.raisedHodgeCohomologyPullback`. Raised density
(`TauCeti.CommAlgCat.HodgePair.isExtEquivFor_uliftCoeff_whiskerRight_ι`) is the raised form of the
density theorem: restriction to a subfunctor that is Zariski-locally everything on the square-zero
extensions is bijective on raised classes. It is the case of Hodge pairs and the exterior
algebras of `CategoryTheory.isExtEquivFor_uliftCoeff_whiskerRight_ι`.

## Main declarations

* `CategoryTheory.Functor.RaisedHodgeCohomology N q`,
  `CategoryTheory.Functor.raiseHodgeCohomology`.
* `CategoryTheory.NatTrans.raisedHodgeCohomologyPullback`, additive and functorial
  (`CategoryTheory.NatTrans.raisedHodgeCohomologyPullback_add`,
  `CategoryTheory.NatTrans.raisedHodgeCohomologyPullback_comp`), compatible with raising
  (`CategoryTheory.NatTrans.raisedHodgeCohomologyPullback_raiseHodgeCohomology`) and exact on short
  exact sequences (`CategoryTheory.NatTrans.exact_raisedHodgeCohomologyPullback`).
* `CategoryTheory.Functor.raiseHodgeCohomology_bijective`: raising is bijective on the Hodge
  classes of a functor built from corepresentable ones.
* `CategoryTheory.NatTrans.raisedHodgeCohomologyPullback_free_bijective`: pull-back along `ℤ[α]`,
  for a monomorphism `α` whose range is Zariski-locally everything, is bijective on raised classes.
* `TauCeti.CommAlgCat.HodgePair.isExtEquivFor_uliftCoeff_whiskerRight_ι`: raised density.
-/

public section

open CategoryTheory Limits Opposite Abelian TauCeti.Abelian TauCeti.CommAlgCat

universe t t' u

namespace TauCeti.CommAlgCat.HodgePair

variable (k : Type u) [CommRing k]

/-- The action of `k` on the raised exterior algebra coefficients. -/
noncomputable abbrev raisedExteriorAction :
    k →+* End ((Functor.uliftCoeff.{u + 1, u} (HodgePair.{u} k)).obj exteriorAddCommGrp) :=
  (Functor.mapEndRingHom _ _).comp (exteriorAction (k := k))

variable {k}

/-- **Raised density.** If a subfunctor `U` of a functor `Y` on Hodge pairs is Zariski-locally
everything on the square-zero extensions, then `ℤ[U] ⟶ ℤ[Y]` with raised coefficients is an
`Ext`-equivalence for the raised exterior algebra coefficients. -/
theorem isExtEquivFor_uliftCoeff_whiskerRight_ι
    [HasExt.{t'} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})] {Y : HodgePair.{u} k ⥤ Type u}
    {U : Subfunctor Y}
    (hU : U.IsZariskiLocallyTop (sqZeroExt ⋙ forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u})) :
    IsExtEquivFor.{t'} ((Functor.uliftCoeff.{u + 1, u} _).obj exteriorAddCommGrp)
      ((Functor.uliftCoeff.{u + 1, u} _).map (Functor.whiskerRight U.ι AddCommGrpCat.free)) :=
  CategoryTheory.isExtEquivFor_uliftCoeff_whiskerRight_ι _
    hasZariskiDescent_uliftCoeff_exteriorAddCommGrp.{t', u + 1, u} hU

end TauCeti.CommAlgCat.HodgePair

namespace CategoryTheory

variable {k : Type u} [CommRing k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
  [HasExt.{t'} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]

namespace Functor

/-- Hodge cohomology with coefficients raised to `AddCommGrpCat.{u + 1}`. -/
abbrev RaisedHodgeCohomology (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    Type t' :=
  ExtWithAction (HodgePair.raisedExteriorAction k)
    ((uliftCoeff.{u + 1, u} _).obj (HodgePair.sqZeroExt ⋙ N)) q

/-- Raising the coefficients of a Hodge class. -/
noncomputable def raiseHodgeCohomology (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    N.HodgeCohomology.{t} q →ₗ[k] N.RaisedHodgeCohomology.{t'} q where
  toFun x := (ExtWithAction.toExt _).symm
    (Ext.mapExactFunctor.{t, t'} (uliftCoeff.{u + 1, u} _) (ExtWithAction.toExt _ x))
  map_add' x y := by simp
  map_smul' a x := by
    apply (ExtWithAction.toExt _).injective
    simp only [ExtWithAction.toExt_smul, AddEquiv.apply_symm_apply, RingHom.id_apply,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    rw [HodgePair.raisedExteriorAction, RingHom.comp_apply, Functor.mapEndRingHom_apply_asHom]

/-- The underlying `Ext` class of a raised Hodge class. Not a `simp` lemma:
`simp` first rewrites the raised functors in the type of `ExtWithAction.toExt` by
`Functor.whiskeringRight_obj_obj`, and the simpNF linter rejects the left-hand side. -/
lemma toExt_raiseHodgeCohomology (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    ExtWithAction.toExt _ (N.raiseHodgeCohomology.{t, t'} q x) =
      Ext.mapExactFunctor.{t, t'} (uliftCoeff.{u + 1, u} _) (ExtWithAction.toExt _ x) :=
  AddEquiv.apply_symm_apply _ _

/-- Raising the coefficients is bijective on the Hodge classes of a functor `N` whose restriction
to Hodge pairs lies in every closed class containing the free abelian functors `ℤ[h_c]`. -/
theorem raiseHodgeCohomology_bijective {N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    (hN : ∀ (P : ObjectProperty (HodgePair.{u} k ⥤ AddCommGrpCat.{u})) [P.IsClosedClass],
      (∀ c, P (coyoneda.obj (op c) ⋙ AddCommGrpCat.free)) → P (HodgePair.sqZeroExt ⋙ N))
    (q : ℕ) : Function.Bijective (N.raiseHodgeCohomology.{t, t'} q) := by
  have h := TotalExt.mapExactFunctor_bijective_of_map_bijective _
    (TotalExt.map_uliftCoeff_bijective.{t, t', u + 1} HodgePair.exteriorAddCommGrp
      fun P _ hP ↦ hN P fun c ↦ hP _ inferInstance) q
  have e : ⇑(N.raiseHodgeCohomology.{t, t'} q) = (ExtWithAction.toExt _).symm ∘
      Ext.mapExactFunctor.{t, t'} (uliftCoeff.{u + 1, u} _) ∘ ExtWithAction.toExt _ :=
    funext fun x ↦ (ExtWithAction.toExt _).eq_symm_apply.2 (toExt_raiseHodgeCohomology N q x)
  rw [e]
  exact (ExtWithAction.toExt _).symm.bijective.comp (h.comp (ExtWithAction.toExt _).bijective)

end Functor

namespace NatTrans

variable {N N' N'' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} {q : ℕ}

/-- Pull-back of raised Hodge classes along `α : N' ⟶ N`. -/
noncomputable def raisedHodgeCohomologyPullback (α : N' ⟶ N) (q : ℕ) :
    N.RaisedHodgeCohomology.{t'} q →ₗ[k] N'.RaisedHodgeCohomology.{t'} q :=
  ExtWithAction.precompLinearMap _
    (Ext.mk₀ ((Functor.uliftCoeff.{u + 1, u} _).map (Functor.whiskerLeft HodgePair.sqZeroExt α)))
    (zero_add q)

omit [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] in
/-- The underlying `Ext` class of a pulled-back raised Hodge class. Not a `simp` lemma:
`simp` first rewrites the raised functors in the type of `ExtWithAction.toExt` by
`Functor.whiskeringRight_obj_obj`, and the simpNF linter rejects the left-hand side. -/
lemma toExt_raisedHodgeCohomologyPullback (α : N' ⟶ N) (x : N.RaisedHodgeCohomology.{t'} q) :
    ExtWithAction.toExt _ (raisedHodgeCohomologyPullback.{t'} α q x) =
      (Ext.mk₀ ((Functor.uliftCoeff.{u + 1, u} _).map
        (Functor.whiskerLeft HodgePair.sqZeroExt α))).comp (ExtWithAction.toExt _ x)
        (zero_add q) := by
  simp [raisedHodgeCohomologyPullback]

/-- Raising commutes with pull-back. -/
lemma raisedHodgeCohomologyPullback_raiseHodgeCohomology (α : N' ⟶ N)
    (x : N.HodgeCohomology.{t} q) :
    raisedHodgeCohomologyPullback.{t'} α q (N.raiseHodgeCohomology.{t, t'} q x) =
      N'.raiseHodgeCohomology.{t, t'} q (hodgeCohomologyPullback α q x) := by
  apply (ExtWithAction.toExt _).injective
  rw [toExt_raisedHodgeCohomologyPullback, Functor.toExt_raiseHodgeCohomology,
    Functor.toExt_raiseHodgeCohomology, toExt_hodgeCohomologyPullback, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀]

omit [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] in
/-- Pull-back of raised classes is functorial. -/
lemma raisedHodgeCohomologyPullback_comp (α : N'' ⟶ N') (β : N' ⟶ N) (q : ℕ) :
    raisedHodgeCohomologyPullback.{t'} (α ≫ β) q =
      (raisedHodgeCohomologyPullback.{t'} α q).comp (raisedHodgeCohomologyPullback.{t'} β q) := by
  simp only [raisedHodgeCohomologyPullback, Functor.whiskerLeft_comp, Functor.map_comp]
  exact ExtWithAction.precompLinearMap_mk₀_comp _ _ _ q

omit [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] in
/-- Pull-back along `α` is bijective when the raised `α` is an `Ext`-equivalence. -/
lemma raisedHodgeCohomologyPullback_bijective {α : N' ⟶ N}
    (h : IsExtEquivFor.{t'} ((Functor.uliftCoeff.{u + 1, u} _).obj HodgePair.exteriorAddCommGrp)
      ((Functor.uliftCoeff.{u + 1, u} _).map (Functor.whiskerLeft HodgePair.sqZeroExt α))) :
    Function.Bijective (raisedHodgeCohomologyPullback.{t'} α q) := by
  have e : ⇑(raisedHodgeCohomologyPullback.{t'} α q) = (ExtWithAction.toExt _).symm ∘
      (Ext.mk₀ ((Functor.uliftCoeff.{u + 1, u} _).map
        (Functor.whiskerLeft HodgePair.sqZeroExt α))).precomp _ (zero_add q) ∘
        ExtWithAction.toExt _ := by
    funext x
    refine (ExtWithAction.toExt _).injective ?_
    rw [toExt_raisedHodgeCohomologyPullback]
    simp [Ext.precomp]
  rw [e]
  exact (ExtWithAction.toExt _).symm.bijective.comp ((h.bijective q).comp
    (ExtWithAction.toExt _).bijective)

end NatTrans

end CategoryTheory

namespace CategoryTheory.NatTrans

variable {k : Type u} [CommRing k]
variable [HasExt.{t'} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]
  {N N' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}

/-- Pull-back of raised Hodge classes along an isomorphism is bijective. -/
lemma raisedHodgeCohomologyPullback_bijective_of_isIso (α : N' ⟶ N) [IsIso α] (q : ℕ) :
    Function.Bijective (raisedHodgeCohomologyPullback.{t'} α q) :=
  raisedHodgeCohomologyPullback_bijective (isExtEquivFor_of_isIso _)

/-- If the range of a monomorphism `α : X' ⟶ X` of functors on commutative `k`-algebras is
Zariski-locally everything, then pull-back along `ℤ[α] : ℤ[X'] ⟶ ℤ[X]` is bijective on raised Hodge
classes. -/
theorem raisedHodgeCohomologyPullback_free_bijective {X' X : _root_.CommAlgCat.{u} k ⥤ Type u}
    (α : X' ⟶ X) [Mono α] (hα : (Subfunctor.range α).IsZariskiLocallyTop
      (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u})) (q : ℕ) :
    Function.Bijective
      (raisedHodgeCohomologyPullback.{t'} (Functor.whiskerRight α AddCommGrpCat.free) q) := by
  have : Mono (Functor.whiskerLeft HodgePair.sqZeroExt α) :=
    ((Functor.whiskeringLeft _ _ _).obj HodgePair.sqZeroExt).map_mono α
  have h := hα.whiskerLeft HodgePair.sqZeroExt
  rw [Subfunctor.whiskerLeft_range] at h
  exact raisedHodgeCohomologyPullback_bijective
    (isExtEquivFor_uliftCoeff_whiskerRight_of_range _
      HodgePair.hasZariskiDescent_uliftCoeff_exteriorAddCommGrp.{t', u + 1, u}
      (Functor.whiskerLeft HodgePair.sqZeroExt α) h)

/-- Pull-back of raised Hodge classes along `0` is `0`. -/
@[simp]
lemma raisedHodgeCohomologyPullback_zero (q : ℕ) :
    raisedHodgeCohomologyPullback.{t'} (0 : N' ⟶ N) q = 0 := by
  have hw : Functor.whiskerLeft HodgePair.sqZeroExt (0 : N' ⟶ N) = 0 := by
    ext
    simp
  ext x
  apply (ExtWithAction.toExt _).injective
  rw [toExt_raisedHodgeCohomologyPullback, hw, Functor.map_zero, Ext.mk₀_zero, Ext.zero_comp,
    LinearMap.zero_apply, map_zero]

/-- Pull-back of raised Hodge classes is additive in the natural transformation. -/
@[simp]
lemma raisedHodgeCohomologyPullback_add (α β : N' ⟶ N) (q : ℕ) :
    raisedHodgeCohomologyPullback.{t'} (α + β) q =
      raisedHodgeCohomologyPullback.{t'} α q + raisedHodgeCohomologyPullback.{t'} β q := by
  have hw : Functor.whiskerLeft HodgePair.sqZeroExt (α + β) =
      Functor.whiskerLeft HodgePair.sqZeroExt α + Functor.whiskerLeft HodgePair.sqZeroExt β := by
    ext
    simp
  ext x
  apply (ExtWithAction.toExt _).injective
  rw [LinearMap.add_apply, map_add, toExt_raisedHodgeCohomologyPullback,
    toExt_raisedHodgeCohomologyPullback, toExt_raisedHodgeCohomologyPullback, hw, Functor.map_add,
    Ext.mk₀_add, Ext.add_comp]

/-- Pull-back of raised Hodge classes along the identity is the identity. -/
@[simp]
lemma raisedHodgeCohomologyPullback_id (q : ℕ) :
    raisedHodgeCohomologyPullback.{t'} (𝟙 N) q = LinearMap.id := by
  simp only [raisedHodgeCohomologyPullback, Functor.whiskerLeft_id', Functor.map_id]
  exact ExtWithAction.precompLinearMap_mk₀_id _ q

/-- Pull-back of raised Hodge classes reverses composition, applied to a class. -/
lemma raisedHodgeCohomologyPullback_comp_apply {N'' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    (α : N'' ⟶ N') (β : N' ⟶ N) (q : ℕ) (x : N.RaisedHodgeCohomology.{t'} q) :
    raisedHodgeCohomologyPullback.{t'} (α ≫ β) q x =
      raisedHodgeCohomologyPullback.{t'} α q (raisedHodgeCohomologyPullback.{t'} β q x) := by
  rw [raisedHodgeCohomologyPullback_comp, LinearMap.comp_apply]

/-- The long exact sequence of raised Hodge cohomology is exact in the middle. -/
lemma exact_raisedHodgeCohomologyPullback
    {S : ShortComplex (_root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u})} (hS : S.ShortExact) (q : ℕ) :
    Function.Exact (raisedHodgeCohomologyPullback.{t'} S.g q)
      (raisedHodgeCohomologyPullback.{t'} S.f q) :=
  ExtWithAction.exact_precompLinearMap_mk₀_g_f _
    ((hS.map_of_exact ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj
      HodgePair.sqZeroExt)).map_of_exact (Functor.uliftCoeff.{u + 1, u} _)) q

/-- Pulling relative classes back along two maps of pairs is pulling back along the composite. -/
@[simp]
lemma raisedHodgeCohomologyPullback_relativeFreeMap_relativeFreeMap
    {Y'' Y' Y : _root_.CommAlgCat.{u} k ⥤ Type u} {U'' : Subfunctor Y''} {U' : Subfunctor Y'}
    {U : Subfunctor Y} (v : Y'' ⟶ Y') (u : Y' ⟶ Y) (h₁ : U'' ≤ U'.preimage v)
    (h₂ : U' ≤ U.preimage u) (q : ℕ)
    (x : (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free)).RaisedHodgeCohomology.{t'} q) :
    raisedHodgeCohomologyPullback.{t'} (U''.relativeFreeMap U' v h₁) q
        (raisedHodgeCohomologyPullback.{t'} (U'.relativeFreeMap U u h₂) q x) =
      raisedHodgeCohomologyPullback.{t'} (U''.relativeFreeMap U (v ≫ u)
        (by simpa only [Subfunctor.preimage_comp] using h₁.trans (U'.preimage_mono h₂ v))) q x := by
  rw [← raisedHodgeCohomologyPullback_comp_apply, Subfunctor.relativeFreeMap_comp]

/-- Replacing a subfunctor by an equal one does not change relative classes. -/
lemma raisedHodgeCohomologyPullback_relativeFreeMap_id_bijective
    {Y : _root_.CommAlgCat.{u} k ⥤ Type u} {U V : Subfunctor Y} (h : U = V) (q : ℕ) :
    Function.Bijective (raisedHodgeCohomologyPullback.{t'}
      (U.relativeFreeMap V (𝟙 Y) (h.le.trans V.preimage_id.ge)) q) := by
  subst h
  rw [Subfunctor.relativeFreeMap_id, raisedHodgeCohomologyPullback_id]
  exact Function.bijective_id

end CategoryTheory.NatTrans
