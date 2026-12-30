/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.Scheme.ConstructibleStratification
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.Topology.Spectral.ConstructibleTopology

/-!
# Descent of constructible stratifications

Let `f : U ⟶ X` be a flat, locally quasi-finite surjection, locally of finite presentation, of
quasi-compact quasi-separated schemes; for instance an étale surjection. A constructible
stratification of `U` is in general not the pullback of one of `X`, but there is a constructible
stratification of `X` over each of whose strata some open subset of `U` is surjective and maps into
a single stratum of `U`.

Let `u` be a point of `U` in the stratum `Z`. The fibre of `f` through `u` is discrete and
generalizations lift along `f`, so near `u` every point over the closure of `f u` is a
specialization of `u`, and lies in `Z`. By compactness of the constructible topology, a
neighbourhood `O` of `u` meets the preimage of some constructible neighbourhood of `f u` in a subset
of `Z`. Finitely many of these constructible sets cover `X`, and a stratification of `X` adapted to
them has the required property.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.exists_isCompact_forall_mem_of_isLocallyClosed`: near a point `u` of
  a locally closed constructible subset `Z` of `U`, the points whose image is outside finitely many
  quasi-compact opens not containing `f u` lie in `Z`.
* `AlgebraicGeometry.Scheme.ConstructibleStratification.exists_isReduced_of_flat_of_surjective`:
  the descent statement for stratifications.
-/

public section

universe u

open CategoryTheory Topology

namespace AlgebraicGeometry.Scheme

variable {X U : Scheme.{u}} [QuasiSeparatedSpace X] [CompactSpace U] [QuasiSeparatedSpace U]
  (f : U ⟶ X) [Flat f] [LocallyQuasiFinite f]

/-- **Locally closed constructible sets near a point of a flat quasi-finite scheme.** Let
`f : U ⟶ X` be flat and locally quasi-finite, and let `Z` be a locally closed constructible subset
of `U` containing `u`. There are a quasi-compact open `O` of `U` containing `u` and finitely many
quasi-compact opens of `X` not containing `f u` such that a point of `O` whose image is outside
these opens lies in `Z`. -/
theorem Hom.exists_isCompact_forall_mem_of_isLocallyClosed {Z : Set U} (hZ : IsConstructible Z)
    (hZ' : IsLocallyClosed Z) {u : U} (hu : u ∈ Z) :
    ∃ (O : U.Opens) (t : Finset X.Opens), IsCompact (O : Set U) ∧ u ∈ O ∧
      (∀ W ∈ t, IsCompact (W : Set X) ∧ f u ∉ W) ∧ ∀ v ∈ O, (∀ W ∈ t, f v ∉ W) → v ∈ Z := by
  obtain ⟨V, K, hV, hK, rfl⟩ := hZ'
  -- As the fibre of `u` is discrete, `u` has a quasi-compact open neighbourhood `O ⊆ V` without
  -- other points of the fibre. Points of `O` over `closure {f u}` are specializations of `u`.
  obtain ⟨V', hV', hV'u⟩ :=
    isOpen_inter_eq_singleton_of_mem_discrete (f.isDiscrete_preimage_singleton (f u)) (x := u) rfl
  obtain ⟨O, hO, huO, hOV⟩ :=
    (PrespectralSpace.isTopologicalBasis (X := U)).exists_subset_of_mem_open
      (show u ∈ V ∩ V' from ⟨hu.1, ((Set.ext_iff.1 hV'u u).2 (Set.mem_singleton u)).1⟩)
      (hV.inter hV')
  have key (v : U) (hv : v ∈ O) (hvu : f u ⤳ f v) : v ∈ V ∩ K := by
    obtain ⟨w, hw, hwv⟩ := Flat.generalizingMap f hvu
    obtain rfl : w = u := by
      have : w ∈ V' ∩ f ⁻¹' {f u} := ⟨(hOV (hw.mem_open hO.1 hv)).2, hwv⟩
      rw [hV'u] at this
      exact Set.mem_singleton_iff.1 this
    exact ⟨(hOV hv).1, hw.mem_closed hK hu.2⟩
  -- Cover `U` by the constructible sets `(O \ Z)ᶜ` and `f ⁻¹ W`, for `W` a quasi-compact open of
  -- `X` not containing `f u`.
  let 𝒲 := {W : X.Opens // IsCompact (W : Set X) ∧ f u ∉ W}
  let T : Option 𝒲 → Set U
    | none => (O \ (V ∩ K))ᶜ
    | some W => f ⁻¹' W.val
  have hT (i) : IsConstructible (T i) := by
    match i with
    | none => exact ((hO.2.isConstructible hO.1).sdiff hZ).compl
    | some W =>
      exact ((QuasiCompact.isCompact_preimage (f := f) _ W.val.isOpen W.property.1)).isConstructible
        (W.val.isOpen.preimage f.continuous)
  have hcover : ⋃ i, T i = Set.univ := by
    refine Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.2 ?_
    by_cases hv : f u ⤳ f v
    · exact ⟨none, fun h ↦ h.2 (key v h.1 hv)⟩
    · obtain ⟨W, hW, hWc, hvW, huW⟩ :=
        PrespectralSpace.not_specializes_iff_exists_isOpen_isCompact.1 hv
      exact ⟨some ⟨⟨W, hW⟩, hWc, huW⟩, hvW⟩
  obtain ⟨t, ht⟩ := IsConstructible.exists_finset_iUnion_eq_univ hT hcover
  classical
  refine ⟨⟨O, hO.1⟩, t.eraseNone.image Subtype.val, hO.2, huO, fun W hW ↦ ?_, fun v hv hvt ↦ ?_⟩
  · obtain ⟨W, -, rfl⟩ := Finset.mem_image.1 hW
    exact W.property
  · obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.1 (ht ▸ Set.mem_univ v)
    match i with
    | none => exact by_contra fun h ↦ hvi ⟨hv, h⟩
    | some W => exact (hvt W.val (Finset.mem_image_of_mem _ (Finset.mem_eraseNone.2 hi)) hvi).elim

/-- **Descent of constructible stratifications.** Let `f : U ⟶ X` be a flat, locally quasi-finite
surjection, locally of finite presentation, and let `T` be a constructible stratification of `U`.
There is a constructible stratification of `X` with reduced strata such that, for every nonempty
stratum, the image of some open subset `O` of `U` contains the stratum and the points of `O` over
the stratum lie in a single stratum of `T`. -/
theorem ConstructibleStratification.exists_isReduced_of_flat_of_surjective
    [LocallyOfFinitePresentation f] [Surjective f]
    (T : U.ConstructibleStratification ⊤) :
    ∃ S : X.ConstructibleStratification ⊤, (∀ i, IsReduced (S.Z i)) ∧ ∀ i, Nonempty (S.Z i) →
      ∃ (O : U.Opens) (j : T.ι), Set.range (S.f i) ⊆ f '' O ∧
        ∀ v ∈ O, f v ∈ Set.range (S.f i) → v ∈ Set.range (T.f j) := by
  have : CompactSpace X := f.surjective.compactSpace f.continuous
  -- The neighbourhood of a point `u` of `U` in the stratum containing it.
  have h (u : U) : ∃ (O : U.Opens) (t : Finset X.Opens) (j : T.ι), IsCompact (O : Set U) ∧
      u ∈ O ∧ (∀ W ∈ t, IsCompact (W : Set X) ∧ f u ∉ W) ∧
      ∀ v ∈ O, (∀ W ∈ t, f v ∉ W) → v ∈ Set.range (T.f j) := by
    obtain ⟨j, hj⟩ := T.exists_mem_range_iff.2 (TopologicalSpace.Opens.mem_top u)
    obtain ⟨O, t, h⟩ := f.exists_isCompact_forall_mem_of_isLocallyClosed
      (T.isConstructible_range_of_top j) (T.f j).isLocallyClosed_range hj
    exact ⟨O, t, j, h⟩
  choose O t j hO huO ht hOt using h
  -- The images of these neighbourhoods are constructible and cover `X`.
  let D (u : U) : Set X := f '' O u ∩ ⋂ W ∈ t u, (W : Set X)ᶜ
  have hfO (u : U) : IsOpen (f '' O u) := f.isOpenMap _ (O u).isOpen
  have hfO' (u : U) : IsCompact (f '' O u) := (hO u).image f.continuous
  have hD (u : U) : IsConstructible (D u) :=
    ((hfO' u).isConstructible (hfO u)).inter
      (IsConstructible.biInter (t u).finite_toSet fun W hW ↦
        ((ht u W hW).1.isConstructible W.isOpen).compl)
  have hcover : ⋃ u, D u = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨u, rfl⟩ := f.surjective x
    exact Set.mem_iUnion.2 ⟨u, ⟨u, huO u, rfl⟩, Set.mem_iInter₂.2 fun W hW ↦ (ht u W hW).2⟩
  obtain ⟨s, hs⟩ := IsConstructible.exists_finset_iUnion_eq_univ hD hcover
  classical
  -- A stratification adapted to all the opens defining finitely many of them.
  obtain ⟨S, hred, hS⟩ := ConstructibleStratification.exists_isReduced_subset_or_disjoint
    (s.image (fun u ↦ (⟨f '' O u, hfO u⟩ : X.Opens)) ∪ s.biUnion t) (by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
      rintro W (⟨u, -, rfl⟩ | ⟨u, -, hW⟩)
      · exact hfO' u
      · exact (ht u W hW).1)
  refine ⟨S, hred, fun i ⟨z⟩ ↦ ?_⟩
  obtain ⟨u, hu, hzu⟩ := Set.mem_iUnion₂.1 (hs ▸ Set.mem_univ (S.f i z))
  refine ⟨O u, j u, ?_, ?_⟩
  · refine (hS i ⟨f '' O u, hfO u⟩
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))).resolve_right
        fun h ↦ Set.disjoint_left.1 h ⟨z, rfl⟩ hzu.1
  · rintro v hv hvi
    refine hOt u v hv fun W hW hvW ↦ ?_
    refine (hS i W (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, hW⟩))).elim
      (fun h ↦ Set.mem_iInter₂.1 hzu.2 W hW (h ⟨z, rfl⟩)) fun h ↦ Set.disjoint_left.1 h hvi hvW

end AlgebraicGeometry.Scheme
