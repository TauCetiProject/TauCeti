/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.Topology.Spectral.ConstructibleTopology

/-!
# Étale descent for constructible sheaves

Let `X` be a scheme and `Λ` a ring. An étale sheaf of `Λ`-modules on `X` is constructible if and
only if its pullbacks along a jointly surjective family of étale morphisms are constructible. There
is no finiteness hypothesis on `X`, on `Λ`, on the family or on its members.

The question is local, so it reduces to an étale surjection `f : U ⟶ X` of quasi-compact
quasi-separated schemes and a sheaf `F` on `X` such that `f^* F` is finite lisse on the strata of a
constructible stratification of `U`. Let `u` be a point of `U` in the stratum `Z`. The fibre of `f`
through `u` is discrete and generalizations lift along `f`, so near `u` every point over the closure
of `f u` is a specialization of `u`, and lies in `Z`. By compactness of the constructible topology,
a neighbourhood `O` of `u` meets the preimage of some constructible neighbourhood of `f u`
in a subset of `Z`. Finitely many of these constructible sets cover `X`, and a stratification of `X`
adapted to them has reduced strata, over each of which an étale surjection from a reduced scheme
factors through a stratum of `U`. So `F` is finite lisse on the strata by étale descent for finite
lisse sheaves.

## Main declarations

* `AlgebraicGeometry.Scheme.constructibleSheaf_iff_of_etaleCover`: constructibility can be checked
  on a jointly surjective family of étale morphisms.
* `AlgebraicGeometry.Scheme.constructibleSheaf_iff_of_etale_of_surjective`: the case of one
  surjective étale morphism.

The proof uses three general facts proved elsewhere:
`Topology.IsConstructible.exists_finset_iUnion_eq_univ` (finite subcovers by constructible sets),
`AlgebraicGeometry.Scheme.ConstructibleStratification.exists_isReduced_subset_or_disjoint`
(reduced stratifications adapted to finitely many quasi-compact opens) and
`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_isImmersion_of_range_subset` (factorization of a
morphism from a reduced scheme through an immersion).

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2.
* The Stacks Project, Section 59.71, Constructible sheaves.
-/

public section

universe u

open CategoryTheory Limits Topology Set.Notation AlgebraicGeometry Scheme

namespace AlgebraicGeometry.Scheme

variable {X U : Scheme.{u}}

section Etale

variable [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace U] [QuasiSeparatedSpace U]
  (f : U ⟶ X) [Etale f]

omit [CompactSpace X] in
/-- **Locally closed constructible sets near a point of an étale scheme.** Let
`f : U ⟶ X` be étale and let `Z` be a locally closed constructible subset of `U` containing `u`.
There are a quasi-compact open `O` of `U` containing `u` and finitely many quasi-compact opens of
`X` not containing `f u` such that a point of `O` whose image is outside these opens lies in `Z`. -/
private theorem exists_nhds_inter_preimage_subset {Z : Set U} (hZ : IsConstructible Z)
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

/-- **Trivializing neighbourhoods descend.** Let `f : U ⟶ X` be étale and surjective and let `T` be
a constructible stratification of `U`. There is a constructible stratification of `X` with reduced
strata such that the base change to `U` of every nonempty stratum has an open subset which lies in a
single stratum of `T` and surjects onto the stratum. -/
private theorem exists_stratification [Surjective f] (T : U.ConstructibleStratification ⊤) :
    ∃ S : X.ConstructibleStratification ⊤, (∀ i, IsReduced (S.Z i)) ∧ ∀ i, Nonempty (S.Z i) →
      ∃ (O : U.Opens) (j : T.ι), Set.range (S.f i) ⊆ f '' O ∧
        ∀ v ∈ O, f v ∈ Set.range (S.f i) → v ∈ Set.range (T.f j) := by
  -- The neighbourhood of a point `u` of `U` in the stratum containing it.
  have h (u : U) : ∃ (O : U.Opens) (t : Finset X.Opens) (j : T.ι), IsCompact (O : Set U) ∧
      u ∈ O ∧ (∀ W ∈ t, IsCompact (W : Set X) ∧ f u ∉ W) ∧
      ∀ v ∈ O, (∀ W ∈ t, f v ∉ W) → v ∈ Set.range (T.f j) := by
    obtain ⟨j, hj⟩ := T.exists_mem_range_iff.2 (TopologicalSpace.Opens.mem_top u)
    obtain ⟨O, t, h⟩ := exists_nhds_inter_preimage_subset f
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

variable {Λ : Type u} [Ring Λ] {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)}

/-- Étale descent of constructibility between quasi-compact quasi-separated schemes. -/
private theorem isConstructibleOn_top_of_etale_of_surjective [Surjective f]
    (hF : ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F).IsConstructibleOn ⊤) :
    F.IsConstructibleOn ⊤ := by
  obtain ⟨T, hT⟩ := Sheaf.isConstructibleOn_iff.1 hF
  obtain ⟨S, hred, hS⟩ := exists_stratification f T
  refine Sheaf.isConstructibleOn_iff.2 ⟨S, fun i ↦ ?_⟩
  obtain hi | hi := isEmpty_or_nonempty (S.Z i)
  · -- The empty family is an étale cover of an empty stratum.
    exact (Sheaf.isFiniteLisse_iff_of_etaleCover _ (U := fun _ : Empty ↦ S.Z i) (fun _ ↦ 𝟙 _)
      (Subsingleton.elim _ _)).2 fun k ↦ k.elim
  obtain ⟨O, j, hSO, hOj⟩ := hS i hi
  -- The étale cover of the stratum on which the pullback of `F` is finite lisse.
  let p : pullback (S.f i) (O.ι ≫ f) ⟶ S.Z i := pullback.fst _ _
  let q : pullback (S.f i) (O.ι ≫ f) ⟶ U := pullback.snd _ _ ≫ O.ι
  have hpq : p ≫ S.f i = q ≫ f := by simp [p, q, pullback.condition]
  have : Surjective p := by
    refine ⟨Set.range_eq_univ.1 ?_⟩
    rw [Pullback.range_fst, Set.eq_univ_iff_forall]
    intro z
    obtain ⟨v, hv, hvz⟩ := hSO ⟨z, rfl⟩
    exact ⟨⟨v, hv⟩, hvz⟩
  have : IsReduced (pullback (S.f i) (O.ι ≫ f)) := p.isReduced_of_smooth
  have hq : T.Factors q := by
    refine ConstructibleStratification.factors_iff.2
      ⟨j, q.exists_comp_eq_of_isImmersion_of_range_subset (T.f j) ?_⟩
    rintro _ ⟨y, rfl⟩
    refine hOj _ (pullback.snd (S.f i) (O.ι ≫ f) y).property ⟨p y, ?_⟩
    simpa [q] using congr($(hpq) y)
  refine (Sheaf.isFiniteLisse_iff_of_etale_of_surjective _ p).2 ?_
  exact (hq.isFiniteLisse hT).of_iso
    ((Hom.smallEtalePullbackSquareIso (S.f i) f q p _ hpq.symm).app F)

end Etale

section Descent

variable {Λ : Type u} [Ring Λ] {F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)}

/-- **Étale descent for constructible sheaves.** An étale sheaf of `Λ`-modules on `X` is
constructible if and only if its pullbacks along a jointly surjective family of étale morphisms
`u i : V i ⟶ X` are constructible. -/
theorem constructibleSheaf_iff_of_etaleCover {ι : Type*} {V : ι → Scheme.{u}}
    (u : ∀ i, V i ⟶ X) [∀ i, Etale (u i)] (hu : ⋃ i, Set.range (u i) = .univ) :
    X.constructibleSheaf Λ F ↔
      ∀ i, (V i).constructibleSheaf Λ (((u i).smallEtalePullback (ModuleCat.{u} Λ)).obj F) := by
  refine ⟨fun hF i ↦ constructibleSheaf_smallEtalePullback hF (u i),
    fun h ↦ constructibleSheaf_iff.2 fun W hW ↦ ?_⟩
  refine Sheaf.isConstructibleOn_of_isCompact hW.isCompact hW.isQuasiSeparated fun x hx ↦ ?_
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 (hu ▸ Set.mem_univ x)
  -- An affine open `V'` of `V i` around `y` which maps to `W`; its image is a quasi-compact open.
  obtain ⟨V', hV', hyV', hV'W⟩ :=
    exists_isAffineOpen_mem_and_subset (x := y) (U := u i ⁻¹ᵁ W) hx
  let W' : X.Opens := ⟨u i '' V', (u i).isOpenMap _ V'.isOpen⟩
  have hW'W : W' ≤ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hV'W hz
  refine ⟨W', ⟨y, hyV', rfl⟩, hW'W, ?_⟩
  have : IsAffine V' := hV'
  have : CompactSpace W' := isCompact_iff_compactSpace.1 (hV'.isCompact.image (u i).continuous)
  have : QuasiSeparatedSpace W' :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ W'.isOpen).1 (hW.isQuasiSeparated.of_subset hW'W)
  -- The étale surjection `V' ⟶ W'`.
  let g : (V' : Scheme) ⟶ W' := (u i).resLE W' V' fun z hz ↦ ⟨z, hz, rfl⟩
  have hg : g ≫ W'.ι = V'.ι ≫ u i := (u i).resLE_comp_ι _
  -- Instance search does not unfold the local definition `W'`, so the instance is applied by name.
  have : Etale g := Etale.instResLE (u i) V' W' _
  have : Surjective g := ⟨fun ⟨_, z, hz, hzx⟩ ↦ by
    let z' : V'.toScheme := ⟨z, hz⟩
    have h : W'.ι (g z') = u i z :=
      (Hom.comp_apply g W'.ι z').symm.trans <| (congrArg (fun φ ↦ φ z') hg).trans <|
        (Hom.comp_apply V'.ι (u i) z').trans (congrArg (u i) (Opens.ι_apply _ z'))
    exact ⟨z', Subtype.ext ((Opens.ι_apply _ (g z')).symm.trans (h.trans hzx))⟩⟩
  rw [show W' = W'.ι ''ᵁ ⊤ by simp, Sheaf.isConstructibleOn_image_iff]
  refine isConstructibleOn_top_of_etale_of_surjective g ?_
  exact (constructibleSheaf_iff_isConstructibleOn_top.1
    (constructibleSheaf_smallEtalePullback (h i) V'.ι)).of_iso
    ((Hom.smallEtalePullbackSquareIso W'.ι (u i) V'.ι g _ hg.symm).app F)

/-- An étale sheaf of `Λ`-modules on `X` is constructible if and only if its pullback along a
surjective étale morphism `u : V ⟶ X` is constructible. -/
theorem constructibleSheaf_iff_of_etale_of_surjective {V : Scheme.{u}} (u : V ⟶ X) [Etale u]
    [Surjective u] :
    X.constructibleSheaf Λ F ↔
      V.constructibleSheaf Λ ((u.smallEtalePullback (ModuleCat.{u} Λ)).obj F) :=
  (constructibleSheaf_iff_of_etaleCover (fun _ : Unit ↦ u)
    (by simp [Set.iUnion_const, u.surjective.range_eq])).trans (forall_const Unit)

end Descent

end AlgebraicGeometry.Scheme
