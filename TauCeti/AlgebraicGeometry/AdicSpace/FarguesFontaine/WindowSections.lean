/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.PreAdicSpace

/-!
# Sections of `𝒪_𝒳` over the image of a wandering open

Let `q : 𝒴 → 𝒳 = 𝒴 / φ^ℤ` be the projection onto the Frobenius orbit space, and let `𝒪_𝒳` be its
structure presheaf, whose sections over `U ⊆ 𝒳` are the Frobenius-invariant sections of `𝒪_𝒴`
over `q⁻¹U` (`TauCeti.FarguesFontaine.spaXPresheaf`). An open `V ⊆ 𝒴` *wanders* when it meets none
of its nontrivial integer Frobenius translates `φ⁻ᵏ V`; the Frobenius windows `U_n` and `V_n`, and
hence all their open subsets, wander. This file shows that over the image of a wandering open,
`𝒪_𝒳` is computed by `𝒪_𝒴`:

```text
𝒪_𝒳(q V) ≅ 𝒪_𝒴(V),
```

as complete separated topological rings, by restriction, provided `𝒪_𝒴` is a sheaf. Since `𝒳` is
the coequalizer of the identity and Frobenius on `𝒴`
(`TauCeti.FarguesFontaine.isColimitQuotientPresheafedCofork`), this is a case of the theorem for
quotients by an automorphism, `AlgebraicGeometry.PresheafedSpace.isIso_appLE_of_isWanderingOpen`.

In the same situation, for every unit `c` of `𝒪_𝒳(q V)` there is a unit `u` of `𝒪_𝒴(q⁻¹(q V))` with
`φ u = c * u`, by the theorem on eigenunits for quotients by an automorphism,
`AlgebraicGeometry.PresheafedSpace.exists_isUnit_appLE_eq_mul_of_isWanderingOpen`.

Together with the open embeddings of the windows into `𝒳`, this identifies the restriction of
`𝒪_𝒳` to the image of a window with the restriction of `𝒪_𝒴` to the window, on sections.

## Main definitions

* `TauCeti.FarguesFontaine.spaXPresheafRestrict` : the restriction `𝒪_𝒳(q V) → 𝒪_𝒴(V)`.
* `TauCeti.FarguesFontaine.spaXRingSheafRestrict` and
  `TauCeti.FarguesFontaine.pushforwardSpaYRingSheafRestrict` : the restrictions to `𝒪_𝒴(V)` from the
  sections over `q V` of the sheaves of rings `spaXRingSheaf` and `pushforwardSpaYRingSheaf`.

## Main results

* `TauCeti.FarguesFontaine.isIso_spaXPresheafRestrict` : for a wandering open `V`, restriction
  `𝒪_𝒳(q V) → 𝒪_𝒴(V)` is an isomorphism of complete separated topological rings when `𝒪_𝒴` is a
  sheaf.
* `TauCeti.FarguesFontaine.isIso_spaXPresheafRestrict_of_subset_windowU` and its `V` analogue :
  the same for every open subset of a Frobenius window.
* `TauCeti.FarguesFontaine.exists_isUnit_pushforwardSpaYPresheafFrobenius_eq_mul` : for a wandering
  open `V` and a unit `c` of `𝒪_𝒳(q V)` there is a unit `u` of `𝒪_𝒴(q⁻¹(q V))` with `φ u = c * u`
  that restricts to `1` on `V`, when `𝒪_𝒴` is a sheaf.

## References

* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017 notes, §3.1.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Chapter 1.
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.TopologicalSpace Topology
open TauCeti.Huber TauCeti.ValuationSpectrum _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] [TopologicalSpace (WittVector p R)]
  [CharP R p] [PerfectRing R p] {ϖ : R}

/-! ### The preimage of the image of an open -/

section Saturation

variable (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))

/-- The image `q V` of an open `V ⊆ 𝒴` in `𝒳`, an open since `q` is an open map. -/
private abbrev quotientImage (V : Opens (spaY p ϖ)) : Opens (spaX hI) :=
  (IsOpenMap.functor (f := quotientTopHom hI) (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V

/-- The open subset `q⁻¹(q V)` of `𝒴`, over which the sections of `𝒪_𝒳` on `q V` live. -/
private abbrev saturation (V : Opens (spaY p ϖ)) : Opens (spaY p ϖ) :=
  (Opens.map (quotientTopHom hI)).obj (quotientImage hI V)

private theorem le_saturation (V : Opens (spaY p ϖ)) : V ≤ saturation hI V :=
  fun v hv ↦ ⟨v, hv, rfl⟩

end Saturation

/-! ### Sections over a wandering open -/

section Wandering

variable [IsTopologicalRing (WittVector p R)] (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))

/-- **Eigenunits over the image of a wandering open.** Suppose that `𝒪_𝒴` is a sheaf, let `V ⊆ 𝒴` be
an open set meeting none of its nontrivial integer Frobenius translates, and let `c` be a unit of
`𝒪_𝒳(q V)`. Then there is a unit `u` of `𝒪_𝒴(q⁻¹(q V))` with `φ u = c * u` that restricts to `1` on
`V`: on the translate `φ⁻ᵏ V` it is `c⁻ᵏ`. -/
theorem exists_isUnit_pushforwardSpaYPresheafFrobenius_eq_mul (h : (spaYPresheaf P ϖ).IsSheaf)
    {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V)
    {c : ((spaXPresheaf P hI).obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))).obj} (hc : IsUnit c) :
    ∃ u : (((TopCat.Presheaf.pushforward _ (quotientTopHom hI)).obj (spaYPresheaf P ϖ)).obj
        (op ((IsOpenMap.functor (f := quotientTopHom hI)
          (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))).obj, IsUnit u ∧
      ((pushforwardSpaYPresheafFrobenius P hI).app _).hom.val u =
        ((spaXPresheafι P hI).app _).hom.val c * u ∧
      ((spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
        (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op).hom.val u = 1 := by
  -- forget the topology on sections, and use the theorem for quotients of ringed spaces
  obtain ⟨u, hu, hφ, hu1⟩ := PresheafedSpace.exists_isUnit_appLE_eq_mul_of_isWanderingOpen
    (PresheafedSpace.isColimitCoforkMapPresheaf (isColimitQuotientPresheafedCofork P hI)
      (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat))
    (Presheaf.isSheaf_comp_of_isSheaf _ _ _ h) (spaYFrobenius_base P hI)
    ((frobeniusHomeomorph hI).isWanderingOpen_iff_forall_disjoint_preimage_zpow.mpr ⟨V.isOpen, hV⟩)
    (le_saturation hI V) subset_rfl hc
  -- on sections, `spaYFrobenius` is `spaYPresheafFrobenius` by definition of `spaYFrobeniusHom`
  have hw := (Category.id_comp _).trans (spaYFrobenius_toHom_comp_quotientPresheafedHom P hI).symm
  have hF : (spaYFrobenius P hI).toHom.appLE _ _ (PresheafedSpace.map_base_obj_le_of_comp_eq hw _) =
      (pushforwardSpaYPresheafFrobenius P hI).app (op (quotientImage hI V)) :=
    (PresheafedSpace.Hom.congr_appLE (spaYFrobenius_toHom P hI) _
      (PresheafedSpace.map_base_obj_le_of_comp_eq (spaYFrobenius_toHom P hI ▸ hw) _)).trans <|
        (PresheafedSpace.Hom.appLE_def ..).trans (pushforwardSpaYPresheafFrobenius_app ..).symm
  have hφ' := congrArg (fun m ↦ m.hom u) (PresheafedSpace.Hom.mapPresheaf_map_appLE
    (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat)
    (spaYFrobenius P hI).toHom (PresheafedSpace.map_base_obj_le_of_comp_eq hw (quotientImage hI V)))
  have hq := congrArg (fun m ↦ m.hom c * u) (PresheafedSpace.Hom.appLE_eq_app
    ((TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).mapPresheaf.map
      (quotientPresheafedHom P hI)) (quotientImage hI V))
  -- a morphism of topological rings acts on sections as its underlying ring homomorphism
  exact ⟨u, hu, congr($(hF.symm).hom.val u).trans (hφ'.symm.trans (hφ.trans hq)), hu1⟩

/-- **Restriction from `𝒪_𝒳(q V)` to `𝒪_𝒴(V)`** for an open `V ⊆ 𝒴`: a section of `𝒪_𝒳` over
the open image `q V` is a Frobenius-invariant section of `𝒪_𝒴` over `q⁻¹(q V) ⊇ V`, and this map
restricts it to `V`. -/
def spaXPresheafRestrict (V : Opens (spaY p ϖ)) :
    (spaXPresheaf P hI).obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)) ⟶ (spaYPresheaf P ϖ).obj (op V) :=
  (spaXPresheafι P hI).app _ ≫
    (spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op

/-- `spaXPresheafRestrict` is the inclusion `𝒪_𝒳(q V) → 𝒪_𝒴(q⁻¹(q V))` followed by restriction
to `V`. -/
theorem spaXPresheafRestrict_def (V : Opens (spaY p ϖ)) :
    spaXPresheafRestrict P hI V = (spaXPresheafι P hI).app _ ≫
      (spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op := (rfl)

/-- **Sections of `𝒪_𝒳` over the image of a wandering open.** Let `V ⊆ 𝒴` be an open set meeting
none of its nontrivial integer Frobenius translates, and suppose that `𝒪_𝒴` is a sheaf. Then
restriction `𝒪_𝒳(q V) → 𝒪_𝒴(V)` is an isomorphism of complete separated topological rings.

This is the case of Frobenius on `𝒴` of the theorem for quotients by an automorphism,
`AlgebraicGeometry.PresheafedSpace.isIso_appLE_of_isWanderingOpen`. -/
theorem isIso_spaXPresheafRestrict (h : (spaYPresheaf P ϖ).IsSheaf) {V : Opens (spaY p ϖ)}
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (V : Set (spaY p ϖ))) V) :
    IsIso (spaXPresheafRestrict P hI V) := by
  -- the projection `quotientPresheafedHom` is `spaXPresheafι` on sections by definition
  have hr : spaXPresheafRestrict P hI V =
      (quotientPresheafedHom P hI).appLE (quotientImage hI V) V (le_saturation hI V) :=
    (spaXPresheafRestrict_def P hI V).trans (PresheafedSpace.Hom.appLE_def
      (quotientPresheafedHom P hI) (quotientImage hI V) V (le_saturation hI V)).symm
  rw [hr]
  exact PresheafedSpace.isIso_appLE_of_isWanderingOpen (isColimitQuotientPresheafedCofork P hI) h
    (spaYFrobenius_base P hI)
    ((frobeniusHomeomorph hI).isWanderingOpen_iff_forall_disjoint_preimage_zpow.mpr ⟨V.isOpen, hV⟩)
    (le_saturation hI V) subset_rfl

/-- **Sections of `𝒪_𝒳` over the image of an open inside a `U` window.** If `𝒪_𝒴` is a sheaf and
`V ⊆ U_n` is open, restriction `𝒪_𝒳(q V) → 𝒪_𝒴(V)` is an isomorphism of complete separated
topological rings. -/
theorem isIso_spaXPresheafRestrict_of_subset_windowU (h : (spaYPresheaf P ϖ).IsSheaf) (n : ℤ)
    {V : Opens (spaY p ϖ)} (hV : (V : Set (spaY p ϖ)) ⊆ Subtype.val ⁻¹' windowU p ϖ n) :
    IsIso (spaXPresheafRestrict P hI V) :=
  isIso_spaXPresheafRestrict P hI h fun _ hk ↦
    (disjoint_preimage_zpow_windowU hI n hk).mono (Set.preimage_mono hV) hV

/-- **Sections of `𝒪_𝒳` over the image of an open inside a `V` window.** If `𝒪_𝒴` is a sheaf and
`V ⊆ V_n` is open, restriction `𝒪_𝒳(q V) → 𝒪_𝒴(V)` is an isomorphism of complete separated
topological rings. -/
theorem isIso_spaXPresheafRestrict_of_subset_windowV (h : (spaYPresheaf P ϖ).IsSheaf) (n : ℤ)
    {V : Opens (spaY p ϖ)} (hV : (V : Set (spaY p ϖ)) ⊆ Subtype.val ⁻¹' windowV p ϖ n) :
    IsIso (spaXPresheafRestrict P hI V) :=
  isIso_spaXPresheafRestrict P hI h fun _ hk ↦
    (disjoint_preimage_zpow_windowV hI n hk).mono (Set.preimage_mono hV) hV

end Wandering

/-! ### Restriction on the sheaves of rings -/

section RingSheaf

variable [IsTopologicalRing (WittVector p R)] (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  (h : (spaYPresheaf P ϖ).IsSheaf)

/-- Restriction of functions from `q⁻¹(q V)` to `V`, for an open `V ⊆ 𝒴`: the restriction map of
`𝒪_𝒴`, on the sections of `q_* 𝒪_𝒴` over `q V`. -/
def pushforwardSpaYRingSheafRestrict (V : Opens (spaY p ϖ)) :
    (pushforwardSpaYRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)) →+*
      ((spaYPresheaf P ϖ).obj (op V)).obj :=
  ((spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
    (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op).hom.val

/-- `pushforwardSpaYRingSheafRestrict` is the restriction map of `𝒪_𝒴` from `q⁻¹(q V)` to `V`. -/
theorem pushforwardSpaYRingSheafRestrict_apply (V : Opens (spaY p ϖ))
    (s : (pushforwardSpaYRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    pushforwardSpaYRingSheafRestrict P hI h V s =
      ((spaYPresheaf P ϖ).map ((IsOpenMap.adjunction (f := quotientTopHom hI)
        (isOpenQuotientMap_quotientMap hI).isOpenMap).unit.app V).op).hom.val s :=
  (rfl)

/-- The restriction `spaXPresheafRestrict` from `𝒪_𝒳(q V)` to `𝒪_𝒴(V)`, as a ring homomorphism on
the sections of `spaXRingSheaf`. -/
-- It has a name because maps of modules over sections of `spaXRingSheaf`, such as `twistRestrict`,
-- cannot be semilinear over `(spaXPresheafRestrict P hI V).hom.val` itself: the domain of that map
-- is the same ring only after unfolding `spaXRingSheaf`, which instance search does not do.
def spaXRingSheafRestrict (V : Opens (spaY p ϖ)) :
    (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V)) →+*
      ((spaYPresheaf P ϖ).obj (op V)).obj :=
  (spaXPresheafRestrict P hI V).hom.val

/-- `spaXRingSheafRestrict` is `spaXPresheafRestrict` on sections. -/
theorem spaXRingSheafRestrict_apply (V : Opens (spaY p ϖ))
    (r : (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    spaXRingSheafRestrict P hI h V r = (spaXPresheafRestrict P hI V).hom.val r :=
  (rfl)

/-- `spaXRingSheafRestrict` is the inclusion of `𝒪_𝒳` into `q_* 𝒪_𝒴` followed by restriction to
`V`. -/
@[simp]
theorem pushforwardSpaYRingSheafRestrict_spaXRingSheafι (V : Opens (spaY p ϖ))
    (r : (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    pushforwardSpaYRingSheafRestrict P hI h V ((spaXRingSheafι P hI h).hom.app _ r) =
      spaXRingSheafRestrict P hI h V r := by
  rw [pushforwardSpaYRingSheafRestrict_apply, spaXRingSheafι_hom_app_apply,
    spaXRingSheafRestrict_apply, spaXPresheafRestrict_def]
  -- a composite of morphisms of topological rings is evaluated one morphism at a time
  rfl

/-- `pushforwardSpaYRingSheafRestrict` is compatible with shrinking `V`: restricting a function on
`q⁻¹(q V)` to `V` and then to `V' ⊆ V` is restricting it to `q⁻¹(q V')` and then to `V'`. -/
theorem map_pushforwardSpaYRingSheafRestrict {V V' : Opens (spaY p ϖ)} (i : V' ⟶ V)
    (s : (pushforwardSpaYRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    ((spaYPresheaf P ϖ).map i.op).hom.val (pushforwardSpaYRingSheafRestrict P hI h V s) =
      pushforwardSpaYRingSheafRestrict P hI h V' ((pushforwardSpaYRingSheaf P hI h).obj.map
        ((IsOpenMap.functor (f := quotientTopHom hI)
          (isOpenQuotientMap_quotientMap hI).isOpenMap).map i).op s) := by
  let W := IsOpenMap.functor (f := quotientTopHom hI) (isOpenQuotientMap_quotientMap hI).isOpenMap
  let adj := IsOpenMap.adjunction (f := quotientTopHom hI)
    (isOpenQuotientMap_quotientMap hI).isOpenMap
  rw [pushforwardSpaYRingSheafRestrict_apply, pushforwardSpaYRingSheafRestrict_apply,
    pushforwardSpaYRingSheaf_map_apply]
  -- both sides restrict a function on `q⁻¹(q V)` to `V'`
  have e : (spaYPresheaf P ϖ).map (adj.unit.app V).op ≫ (spaYPresheaf P ϖ).map i.op =
      (spaYPresheaf P ϖ).map ((Opens.map (quotientTopHom hI)).map (W.map i)).op ≫
        (spaYPresheaf P ϖ).map (adj.unit.app V').op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  -- a composite of morphisms of topological rings is evaluated one map at a time, by definition
  exact congrArg (fun m ↦ m.hom.val s) e

/-- `spaXRingSheafRestrict` is compatible with shrinking `V`: restricting a section of `𝒪_𝒳` over
`q V` to `V` and then to `V' ⊆ V` is restricting it to `q V'` and then to `V'`. -/
theorem map_spaXRingSheafRestrict {V V' : Opens (spaY p ϖ)} (i : V' ⟶ V)
    (r : (spaXRingSheaf P hI h).obj.obj (op ((IsOpenMap.functor (f := quotientTopHom hI)
      (isOpenQuotientMap_quotientMap hI).isOpenMap).obj V))) :
    ((spaYPresheaf P ϖ).map i.op).hom.val (spaXRingSheafRestrict P hI h V r) =
      spaXRingSheafRestrict P hI h V' ((spaXRingSheaf P hI h).obj.map
        ((IsOpenMap.functor (f := quotientTopHom hI)
          (isOpenQuotientMap_quotientMap hI).isOpenMap).map i).op r) := by
  rw [← pushforwardSpaYRingSheafRestrict_spaXRingSheafι, map_pushforwardSpaYRingSheafRestrict,
    ← NatTrans.naturality_apply, pushforwardSpaYRingSheafRestrict_spaXRingSheafι]

end RingSheaf

end TauCeti.FarguesFontaine
