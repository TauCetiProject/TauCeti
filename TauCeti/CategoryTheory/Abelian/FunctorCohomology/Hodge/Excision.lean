/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.ZariskiDescent
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Excision
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Excision
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Covering

/-!
# Excision for Hodge cohomology

Hodge cohomology of functors on commutative `k`-algebras is computed on the category of Hodge pairs
`(A, A^ι)`, through the square-zero extensions `A ⊕ A^ι`, with coefficients in the exterior
algebras `⋀_A A^ι`. The category of Hodge pairs lives one universe above the algebras, and the
excision theorem `CategoryTheory.isExtEquivFor_relFreeMap_of_isZariskiLocallyTop` needs
coefficients in that universe. This file raises the coefficients along `Functor.uliftCoeff` and
proves excision there.

## Main results

* `TauCeti.CommAlgCat.HodgePair.isExtEquivFor_uliftCoeff_whiskerLeft_relativeFreeMap`
  (**excision**): for a monomorphism `u : V' ⟶ V` of functors on commutative `k`-algebras and a
  subfunctor `U` of `V` with `range u ⊔ U` Zariski-locally everything, the map
  `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U]`, restricted to the square-zero extensions and with raised
  coefficients, is an `Ext`-equivalence for the raised exterior algebra coefficients.
* `TauCeti.CommAlgCat.HodgePair.isExtEquivFor_uliftCoeff_whiskerLeft_relativeFreeMap_of_isField`:
  the same for a functor of points `X`, when `range u` contains an open subfunctor `W` and every
  point with values in a field off `W` lies in an open subfunctor contained in `U`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean` (declaration `New.Variety.hodge_excision`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statement and the reduction to Zariski descent are
  adapted from there, restated at the raised universe.
-/

public section

open CategoryTheory Limits Opposite Abelian TauCeti.CommAlgCat

universe t u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u + 1})]

/-- **Hodge excision at the raised universe.** Let `u : V' ⟶ V` be a monomorphism of functors on
commutative `k`-algebras and `U` a subfunctor of `V` such that `range u ⊔ U` is Zariski-locally
everything. Then `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[V] / ℤ[U]`, restricted to the square-zero extensions and with
coefficients raised to `AddCommGrpCat.{u + 1}`, is an `Ext`-equivalence for the raised exterior
algebra coefficients. -/
theorem isExtEquivFor_uliftCoeff_whiskerLeft_relativeFreeMap
    {V' V : _root_.CommAlgCat.{u} k ⥤ Type u} (u : V' ⟶ V) [Mono u] (U : Subfunctor V)
    (hZ : (Subfunctor.range u ⊔ U).IsZariskiLocallyTop
      (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u})) :
    IsExtEquivFor.{t} ((Functor.uliftCoeff.{u + 1} _).obj exteriorAddCommGrp)
      ((Functor.uliftCoeff.{u + 1} _).map (Functor.whiskerLeft sqZeroExt
        ((U.preimage u).relativeFreeMap U u le_rfl))) := by
  let G := sqZeroExt (k := k)
  let L := Functor.uliftCoeff.{u + 1} (HodgePair.{u} k)
  let F := L.obj exteriorAddCommGrp
  have hw := Subfunctor.whiskerLeft_relativeFreeMap G (U.preimage u) U u le_rfl
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at hw
  change IsExtEquivFor.{t} F (L.map (Functor.whiskerLeft G _))
  rw [hw, L.map_comp, L.map_comp,
    (isExtEquivFor_of_isIso (F := F) (L.map (U.whiskerLeftCokernelFreeIso G).inv)).comp_iff_left,
    (isExtEquivFor_of_isIso (F := F) (L.map ((U.preimage u).whiskerLeftCokernelFreeIso G).hom)
      ).comp_iff_right,
    Subfunctor.isExtEquivFor_uliftCoeff_map_relativeFreeMap_iff]
  -- the raised pair is `(uu⁻¹ UU, UU)` for `uu` the raise of `u`
  let uu := Functor.whiskerRight (Functor.whiskerLeft G u) uliftFunctor.{u + 1}
  let UU := (U.whiskerLeft G).ulift.{u + 1}
  have : ∀ X, Mono ((Functor.whiskerLeft G u).app X) := fun X ↦
    (inferInstance : Mono (u.app (G.obj X)))
  have : Mono (Functor.whiskerLeft G u) := NatTrans.mono_of_mono_app _
  have key := isExtEquivFor_relFreeMap_of_isZariskiLocallyTop.{t, 0, u, u, u + 1}
    (G ⋙ forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u})
    (hasZariskiDescent_uliftCoeff_exteriorAddCommGrp.{t, u + 1}) uu UU
    (by
      have h := (hZ.whiskerLeft G).ulift.{u + 1}
      rwa [Subfunctor.whiskerLeft_sup, Subfunctor.whiskerLeft_range, Subfunctor.ulift_sup,
        Subfunctor.ulift_range] at h)
    (by rw [Subfunctor.sameClassLocus_eq_top_of_mono]; exact Subfunctor.isZariskiLocallyTop_top)
  rw [← Subfunctor.relativeFreeMap_preimage_eq_relFreeMap] at key
  have e : ((U.preimage u).whiskerLeft G).ulift.{u + 1} = UU.preimage uu := by
    rw [Subfunctor.whiskerLeft_preimage, Subfunctor.ulift_preimage]
  have key' : ∀ (U₁ : Subfunctor (G ⋙ V' ⋙ uliftFunctor.{u + 1})) (_ : U₁ = UU.preimage uu)
      (h₁ : U₁ ≤ UU.preimage uu), IsExtEquivFor.{t} F (U₁.relativeFreeMap UU uu h₁) := by
    rintro _ rfl _
    exact key
  exact key' _ e _

open TauCeti.FunctorOfPoints in
/-- **Hodge excision at the raised universe**, for functors of points. Let `X` be a functor of
points, `W` an open subfunctor of `X` and `u : V' ⟶ X` a monomorphism, of functors on commutative
`k`-algebras, whose range contains `W`. Let every point of `X` with values in a field off `W` lie in
an open subfunctor contained in `U`. Then `ℤ[V'] / ℤ[u⁻¹ U] ⟶ ℤ[X] / ℤ[U]`, restricted to the
square-zero extensions and with coefficients raised to `AddCommGrpCat.{u + 1}`, is an
`Ext`-equivalence for the raised exterior algebra coefficients. For instance `u` is the inclusion
of an open subfunctor `W`, or the point of an étale chart with locus `W`. -/
theorem isExtEquivFor_uliftCoeff_whiskerLeft_relativeFreeMap_of_isField
    {V' : _root_.CommAlgCat.{u} k ⥤ Type u} {X : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u}
    (u : V' ⟶ opOp _ ⋙ X) [Mono u] (U : Subfunctor X) {W : Subfunctor X}
    (hW : IsOpenSubfunctor W) (hWu : W.whiskerLeft (opOp _) ≤ Subfunctor.range u)
    (hcover : ∀ K : _root_.CommAlgCat.{u} k, IsField K →
      ∀ x ∉ W.obj (op (op K)),
        ∃ O : Subfunctor X, IsOpenSubfunctor O ∧ x ∈ O.obj (op (op K)) ∧ O ≤ U) :
    IsExtEquivFor.{t} ((Functor.uliftCoeff.{u + 1} _).obj exteriorAddCommGrp)
      ((Functor.uliftCoeff.{u + 1} _).map (Functor.whiskerLeft sqZeroExt
        (((U.whiskerLeft (opOp _)).preimage u).relativeFreeMap (U.whiskerLeft (opOp _)) u
          le_rfl))) := by
  let O' := {O : Subfunctor X // IsOpenSubfunctor O ∧ O ≤ W ⊔ U}
  have hO := isZariskiLocallyTop_iSup_of_isField (U := fun O : O' ↦ O.val)
    (fun O ↦ O.property.1) fun K hK x ↦ by
      by_cases hx : x ∈ W.obj (op (op K))
      · exact ⟨⟨_, hW, le_sup_left⟩, hx⟩
      · obtain ⟨O, hO, hxO, hOU⟩ := hcover K hK x hx
        exact ⟨⟨O, hO, hOU.trans le_sup_right⟩, hxO⟩
  refine isExtEquivFor_uliftCoeff_whiskerLeft_relativeFreeMap _ _ (hO.mono fun A x hx ↦ ?_)
  obtain ⟨O, hx⟩ := (Subfunctor.mem_whiskerLeft_iSup_obj_iff _ _ x).1 hx
  rcases O.property.2 _ hx with hx | hx
  · exact Or.inl (hWu A ((W.mem_whiskerLeft_obj_iff _ x).2 hx))
  · exact Or.inr ((U.mem_whiskerLeft_obj_iff _ x).2 hx)

end TauCeti.CommAlgCat.HodgePair
