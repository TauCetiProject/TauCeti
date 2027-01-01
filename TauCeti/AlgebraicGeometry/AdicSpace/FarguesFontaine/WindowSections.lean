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

Together with the open embeddings of the windows into `𝒳`, this identifies the restriction of
`𝒪_𝒳` to the image of a window with the restriction of `𝒪_𝒴` to the window, on sections.

## Main definitions

* `TauCeti.FarguesFontaine.spaXPresheafRestrict` : the restriction `𝒪_𝒳(q V) → 𝒪_𝒴(V)`.

## Main results

* `TauCeti.FarguesFontaine.isIso_spaXPresheafRestrict` : for a wandering open `V`, restriction
  `𝒪_𝒳(q V) → 𝒪_𝒴(V)` is an isomorphism of complete separated topological rings when `𝒪_𝒴` is a
  sheaf.
* `TauCeti.FarguesFontaine.isIso_spaXPresheafRestrict_of_subset_windowU` and its `V` analogue :
  the same for every open subset of a Frobenius window.

## References

* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017 notes, §3.1.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Chapter 1.
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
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

end TauCeti.FarguesFontaine
