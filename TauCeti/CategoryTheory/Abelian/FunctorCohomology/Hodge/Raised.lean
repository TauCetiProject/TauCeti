/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.ZariskiDescent
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.CrossProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Raised Hodge classes

Hodge cohomology of a functor `N` from commutative `k`-algebras to abelian groups is `Ext` on
Hodge pairs from `sqZeroExt ⋙ N` to the exterior algebras. Statements that compare `N` with
functors built from larger universes need these classes with coefficients raised to
`AddCommGrpCat.{u + 1}`: `N.RaisedHodgeCohomology q`, with the raising map `raiseHodge` from
`N.HodgeCohomology q` and the pull-back `NatTrans.raisedHodgePullback`. Raised density
(`isExtEquivFor_uliftCoeff_whiskerRight_ι`) is the raised form of the density theorem: restriction
to a subfunctor that is Zariski-locally everything on the square-zero extensions is bijective on
raised classes.

## Main declarations

* `CategoryTheory.Functor.RaisedHodgeCohomology N q`, `CategoryTheory.Functor.raiseHodge`.
* `CategoryTheory.NatTrans.raisedHodgePullback`, functorial
  (`CategoryTheory.NatTrans.raisedHodgePullback_comp`), compatible with raising
  (`CategoryTheory.NatTrans.raisedHodgePullback_raiseHodge`) and exact on short exact sequences
  (`CategoryTheory.NatTrans.exact_raisedHodgePullback`).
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
      ((Functor.uliftCoeff.{u + 1, u} _).map (Functor.whiskerRight U.ι AddCommGrpCat.free)) := by
  have hZD := hasZariskiDescent_uliftCoeff_exteriorAddCommGrp.{t', u + 1, u} (k := k)
  rw [hasZariskiDescent_iff] at hZD
  have hd := hZD U.ulift.{u + 1} (Subfunctor.IsZariskiLocallyTop.ulift.{u + 1, u, u, u + 1, u} hU)
  have h := Subfunctor.IsDenseFor.isExtEquivFor.{t', u, u, u + 1} hd
  -- `ℤ[U] ⟶ ℤ[Y]` raised is `ℤ[U.ulift] ⟶ ℤ[Y ⋙ uliftFunctor]` up to isomorphisms
  have hsq : U.uliftToFunctorIso.{u + 1}.inv ≫ (U.ulift.{u + 1}).ι =
      Functor.whiskerRight U.ι uliftFunctor.{u + 1} := by
    rw [Iso.inv_comp_eq, Subfunctor.uliftToFunctorIso_hom_whiskerRight_ι]
  have hcomm := Functor.uliftCoeff_map_whiskerRight_free_comp_uliftCoeffFreeIso_hom.{u + 1} U.ι
  rw [← hsq, Functor.whiskerRight_comp] at hcomm
  rw [← IsExtEquivFor.comp_iff_left _
      (isExtEquivFor_of_isIso (Functor.uliftCoeffFreeIso.{u + 1} Y).hom), hcomm,
    (isExtEquivFor_of_isIso (Functor.uliftCoeffFreeIso.{u + 1} U.toFunctor).hom).comp_iff_right,
    (isExtEquivFor_of_isIso
      (Functor.whiskerRight U.uliftToFunctorIso.{u + 1}.inv AddCommGrpCat.free)).comp_iff_right]
  exact h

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
noncomputable def raiseHodge (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ) :
    N.HodgeCohomology.{t} q →ₗ[k] N.RaisedHodgeCohomology.{t'} q where
  toFun x := (ExtWithAction.toExt _).symm
    (Ext.mapExactFunctor.{t, t'} (uliftCoeff.{u + 1, u} _) (ExtWithAction.toExt _ x))
  map_add' x y := by simp
  map_smul' a x := by
    apply (ExtWithAction.toExt _).injective
    simp only [ExtWithAction.toExt_smul, AddEquiv.apply_symm_apply, RingHom.id_apply,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    rw [HodgePair.raisedExteriorAction, RingHom.comp_apply, Functor.mapEndRingHom_apply_asHom]

/-- The underlying `Ext` class of a raised Hodge class. -/
lemma toExt_raiseHodge (N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}) (q : ℕ)
    (x : N.HodgeCohomology.{t} q) :
    ExtWithAction.toExt _ (N.raiseHodge.{t, t'} q x) =
      Ext.mapExactFunctor.{t, t'} (uliftCoeff.{u + 1, u} _) (ExtWithAction.toExt _ x) :=
  AddEquiv.apply_symm_apply _ _

end Functor

namespace NatTrans

variable {N N' N'' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} {q : ℕ}

/-- Pull-back of raised Hodge classes along `α : N' ⟶ N`. -/
@[expose] noncomputable def raisedHodgePullback (α : N' ⟶ N) (q : ℕ) :
    N.RaisedHodgeCohomology.{t'} q →ₗ[k] N'.RaisedHodgeCohomology.{t'} q :=
  ExtWithAction.precompLinearMap _
    (Ext.mk₀ ((Functor.uliftCoeff.{u + 1, u} _).map (Functor.whiskerLeft HodgePair.sqZeroExt α)))
    (zero_add q)

omit [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] in
/-- The underlying `Ext` class of a pulled-back raised Hodge class. -/
lemma toExt_raisedHodgePullback (α : N' ⟶ N) (x : N.RaisedHodgeCohomology.{t'} q) :
    ExtWithAction.toExt _ (raisedHodgePullback.{t'} α q x) =
      (Ext.mk₀ ((Functor.uliftCoeff.{u + 1, u} _).map
        (Functor.whiskerLeft HodgePair.sqZeroExt α))).comp (ExtWithAction.toExt _ x)
        (zero_add q) := by
  simp [raisedHodgePullback]

/-- Raising commutes with pull-back. -/
lemma raisedHodgePullback_raiseHodge (α : N' ⟶ N) (x : N.HodgeCohomology.{t} q) :
    raisedHodgePullback.{t'} α q (N.raiseHodge.{t, t'} q x) =
      N'.raiseHodge.{t, t'} q (hodgeCohomologyPullback α q x) := by
  apply (ExtWithAction.toExt _).injective
  simp only [raisedHodgePullback, Functor.raiseHodge, ExtWithAction.toExt_precompLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.apply_symm_apply, toExt_hodgeCohomologyPullback,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

omit [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] in
/-- Pull-back of raised classes is functorial. -/
lemma raisedHodgePullback_comp (α : N'' ⟶ N') (β : N' ⟶ N) (q : ℕ) :
    raisedHodgePullback.{t'} (α ≫ β) q =
      (raisedHodgePullback.{t'} α q).comp (raisedHodgePullback.{t'} β q) := by
  simp only [raisedHodgePullback, Functor.whiskerLeft_comp, Functor.map_comp]
  exact ExtWithAction.precompLinearMap_mk₀_comp _ _ _ q

omit [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})] in
/-- Pull-back along `α` is bijective when the raised `α` is an `Ext`-equivalence. -/
lemma raisedHodgePullback_bijective {α : N' ⟶ N}
    (h : IsExtEquivFor.{t'} ((Functor.uliftCoeff.{u + 1, u} _).obj HodgePair.exteriorAddCommGrp)
      ((Functor.uliftCoeff.{u + 1, u} _).map (Functor.whiskerLeft HodgePair.sqZeroExt α))) :
    Function.Bijective (raisedHodgePullback.{t'} α q) := by
  have e : ⇑(raisedHodgePullback.{t'} α q) = (ExtWithAction.toExt _).symm ∘
      (Ext.mk₀ ((Functor.uliftCoeff.{u + 1, u} _).map
        (Functor.whiskerLeft HodgePair.sqZeroExt α))).precomp _ (zero_add q) ∘
        ExtWithAction.toExt _ := by
    funext x
    exact (ExtWithAction.toExt _).injective (by simp [raisedHodgePullback, Ext.precomp])
  rw [e]
  exact (ExtWithAction.toExt _).symm.bijective.comp ((h.bijective q).comp
    (ExtWithAction.toExt _).bijective)

end NatTrans

end CategoryTheory

namespace CategoryTheory.NatTrans

variable {k : Type u} [CommRing k]
variable [HasExt.{t'} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]
  {N N' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}

/-- Pull-back of raised Hodge classes along `0` is `0`. -/
@[simp]
lemma raisedHodgePullback_zero (q : ℕ) :
    raisedHodgePullback.{t'} (0 : N' ⟶ N) q = 0 := by
  have h0 : (Functor.uliftCoeff.{u + 1, u} _).map
      (Functor.whiskerLeft HodgePair.sqZeroExt (0 : N' ⟶ N)) = 0 := by
    ext
    -- each component of `uliftCoeff.map 0` is the zero map by definition
    rfl
  ext x
  apply (ExtWithAction.toExt _).injective
  rw [raisedHodgePullback, ExtWithAction.toExt_precompLinearMap, h0, Ext.mk₀_zero, Ext.zero_comp,
    LinearMap.zero_apply, map_zero]

/-- Pull-back of raised Hodge classes along the identity is the identity. -/
@[simp]
lemma raisedHodgePullback_id (q : ℕ) :
    raisedHodgePullback.{t'} (𝟙 N) q = LinearMap.id := by
  simp only [raisedHodgePullback, Functor.whiskerLeft_id', Functor.map_id]
  exact ExtWithAction.precompLinearMap_mk₀_id _ q

/-- Pull-back of raised Hodge classes reverses composition, applied to a class. -/
lemma raisedHodgePullback_comp_apply {N'' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    (α : N'' ⟶ N') (β : N' ⟶ N) (q : ℕ) (x : N.RaisedHodgeCohomology.{t'} q) :
    raisedHodgePullback.{t'} (α ≫ β) q x =
      raisedHodgePullback.{t'} α q (raisedHodgePullback.{t'} β q x) := by
  rw [raisedHodgePullback_comp, LinearMap.comp_apply]

/-- The long exact sequence of raised Hodge cohomology is exact in the middle. -/
lemma exact_raisedHodgePullback {S : ShortComplex (_root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u})}
    (hS : S.ShortExact) (q : ℕ) :
    Function.Exact (raisedHodgePullback.{t'} S.g q) (raisedHodgePullback.{t'} S.f q) :=
  ExtWithAction.exact_precompLinearMap_mk₀_g_f _
    ((hS.map_of_exact ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj
      HodgePair.sqZeroExt)).map_of_exact (Functor.uliftCoeff.{u + 1, u} _)) q

end CategoryTheory.NatTrans
