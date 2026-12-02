/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.MayerVietoris.Pair
public import TauCeti.Topology.MayerVietoris

/-!
# Mayer–Vietoris for local homology with local coefficients

Let `L` be a local coefficient system on a space `X`. For a subset `S ⊆ X`, the *local homology
of `X` along `S` with coefficients in `L`* is the relative twisted homology `Hₖ(X, X ∖ S; L)` of
the pair `(X, X ∖ S)` (`TopPair.ofSubset Sᶜ`). For closed sets `S` and `T` the open sets `X ∖ S`
and `X ∖ T` give the relative Mayer–Vietoris sequence of the pairs `(X, X ∖ S)` and `(X, X ∖ T)`
(`TauCeti.LocalCoefficientSystem.pairTwistedMayerVietoris_exact₁`), which contains the segment
`Hₖ₊₁(X, X ∖ (S ∩ T); L) ⟶ Hₖ(X, X ∖ (S ∪ T); L) ⟶ Hₖ(X, X ∖ S; L) ⊞ Hₖ(X, X ∖ T; L)`.
This file draws from it the vanishing statements along which local homology of compact subsets of
a manifold is computed, by induction on the number of pieces: this is the induction of
Hatcher's Lemma 3.27, now with coefficients in a local system that need not be constant. For
constant coefficients these are `TauCeti.isZero_localHomology_union`,
`TauCeti.isZero_localHomology_biUnion` and
`TauCeti.isZero_localHomology_of_isCompact_of_forall_mem_nhds`.

The Mayer–Vietoris sequence of two pairs is stated for pairs of subsets of `X`, with `L`
restricted to the ambient subset; here both ambient subsets are all of `X`. The restriction to
`Set.univ` is compared with `(X, X ∖ S)` itself by excision
(`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofInclusion_iff_of_eq_univ`).

## Main results

* `TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofInclusion_iff_of_eq_univ`: relative
  twisted homology of the pair of subsets `(Set.univ, C)` vanishes exactly when that of `(X, C)`
  does.
* `TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofInclusion_of_isEmpty`: relative twisted
  homology of a pair of subsets with empty ambient subset vanishes.
* `TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_union`: for closed `S`
  and `T`, if `Hₖ(X, X ∖ S; L)`, `Hₖ(X, X ∖ T; L)` and `Hₖ₊₁(X, X ∖ (S ∩ T); L)` vanish, then so
  does `Hₖ(X, X ∖ (S ∪ T); L)`.
* `TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_biUnion`: local homology
  with coefficients in `L` vanishes above a degree along finite unions of members of a family of
  closed sets that is closed under intersections and along which it vanishes above that degree.
* `LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_isCompact_of_forall_mem_nhds`:
  in a Hausdorff space, vanishing above a degree of local homology with coefficients in `L` along
  compact sets is a local property.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, Lemma 3.27 and its proof, and Section 3.H
  (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- **The pair `(Set.univ, C)` of subsets is the pair `(X, C)`.** Relative twisted homology of the
pair of subsets `(A, C)` with `L` restricted to `A`, for `A` all of `X`, vanishes exactly when
relative twisted homology of `(X, C')` with coefficients in `L` does, for `C'` equal to `C`. The
equalities `A = Set.univ` and `C = C'` are hypotheses because the pairs of subsets produced by the
Mayer–Vietoris sequence, such as `(Set.univ ∩ Set.univ, Cᶜ ∩ Dᶜ)`, agree with these only up to
propositional equality of sets. -/
theorem isZero_twistedHomology_ofInclusion_iff_of_eq_univ {A C C' : Set X} (hCA : C ⊆ A)
    (hA : A = univ) (hC : C = C') (k : ℕ) :
    IsZero ((TopPair.ofInclusion hCA).twistedHomology
        ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L) k) ↔
      IsZero ((TopPair.ofSubset C').twistedHomology L k) := by
  subst hA hC
  -- The inclusion of pairs `(Set.univ, C) ⟶ (X, C)`, whose subspaces are both `C`, is an
  -- isomorphism on relative twisted homology by excision.
  let f : TopPair.ofInclusion hCA ⟶ TopPair.ofSubset C :=
    TopPair.ofHom (TopCat.ofHom (ContinuousMap.subtypeVal univ)) (𝟙 _) rfl
  have hf : IsEmbedding (TopPair.Hom.fst f) := IsEmbedding.subtypeVal
  have hiso : IsIso (TopPair.twistedHomologyMap.{u, v, w} f L k) :=
    TopPair.isIso_twistedHomologyMap_of_open_cover f L hf
      (fun x hx ↦ by
        rw [TopPair.range_ofSubset_map] at hx
        rw [TopPair.range_ofInclusion_map]
        exact hx)
      (fun _ : Unit ↦ univ) (fun _ ↦ isOpen_univ) (iUnion_const univ)
      (fun _ ↦ Or.inr fun x _ ↦ ⟨⟨x, mem_univ x⟩, rfl⟩) k
  let e := @asIso _ _ _ _ (TopPair.twistedHomologyMap.{u, v, w} f L k) hiso
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- **Relative twisted homology of a pair of subsets with empty ambient subset vanishes.** If `A`
is empty, so is `C ⊆ A`, and `Hₖ(A, C; L) = 0`. -/
theorem isZero_twistedHomology_ofInclusion_of_isEmpty {A C : Set X} (hCA : C ⊆ A) [IsEmpty A]
    (k : ℕ) :
    IsZero ((TopPair.ofInclusion hCA).twistedHomology
      ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L) k) := by
  have : IsEmpty C := ⟨fun x ↦ isEmptyElim (⟨x.val, hCA x.property⟩ : A)⟩
  refine TopPair.isZero_twistedHomology_of_isIso _ _ (fun j ↦ ?_) k
  exact isIso_of_source_target_iso_zero _
    (isZero_twistedHomology_of_isEmpty.{u, v, w} (X := TopCat.of C) _ j).isoZero
    (isZero_twistedHomology_of_isEmpty.{u, v, w} (X := TopCat.of A) _ j).isoZero

/-- **Vanishing of local homology along a union, with local coefficients.** For closed sets `S`
and `T`, if `Hₖ(X, X ∖ S; L)`, `Hₖ(X, X ∖ T; L)` and `Hₖ₊₁(X, X ∖ (S ∩ T); L)` vanish, then so
does `Hₖ(X, X ∖ (S ∪ T); L)`, by the Mayer–Vietoris sequence of the pairs `(X, X ∖ S)` and
`(X, X ∖ T)`. -/
theorem isZero_twistedHomology_ofSubset_compl_union {S T : Set X} (hS : IsClosed S)
    (hT : IsClosed T) {k : ℕ} (hSk : IsZero ((TopPair.ofSubset Sᶜ).twistedHomology L k))
    (hTk : IsZero ((TopPair.ofSubset Tᶜ).twistedHomology L k))
    (h : IsZero ((TopPair.ofSubset (S ∩ T)ᶜ).twistedHomology L (k + 1))) :
    IsZero ((TopPair.ofSubset (S ∪ T)ᶜ).twistedHomology L k) := by
  have hCA : Sᶜ ⊆ (univ : Set X) := subset_univ _
  have hDB : Tᶜ ⊆ (univ : Set X) := subset_univ _
  have := mono_pairTwistedMayerVietorisToBiprod L hCA hDB
    (continuous_subtypeVal.isOpen_preimage _ isOpen_univ)
    (continuous_subtypeVal.isOpen_preimage _ isOpen_univ)
    (continuous_subtypeVal.isOpen_preimage _ hS.isOpen_compl)
    (continuous_subtypeVal.isOpen_preimage _ hT.isOpen_compl)
    ((isZero_twistedHomology_ofInclusion_iff_of_eq_univ L _ (union_self _)
      (compl_inter S T).symm (k + 1)).2 h)
  refine (isZero_twistedHomology_ofInclusion_iff_of_eq_univ L _ (inter_self _)
    (compl_union S T).symm k).1 (IsZero.of_mono (pairTwistedMayerVietorisToBiprod L hCA hDB k)
      ((biprod_isZero_iff _ _).2 ⟨?_, ?_⟩))
  · exact (isZero_twistedHomology_ofInclusion_iff_of_eq_univ L _ rfl rfl k).2 hSk
  · exact (isZero_twistedHomology_ofInclusion_iff_of_eq_univ L _ rfl rfl k).2 hTk

/-- Local homology along the empty set is the relative homology of `(X, X)`, which vanishes. -/
theorem isZero_twistedHomology_ofSubset_compl_empty (k : ℕ) :
    IsZero ((TopPair.ofSubset (∅ : Set X)ᶜ).twistedHomology L k) :=
  TopPair.isZero_twistedHomology_ofSubset_of_homotopy (ρ := 𝟙 X)
    (ContinuousMap.Homotopy.refl _) (fun _ _ hx ↦ hx) (fun _ ↦ notMem_empty _) L k

/-- **Vanishing of local homology along finite unions, with local coefficients.** Let `𝒢` be a
family of closed sets which is closed under binary intersections and along each of which local
homology with coefficients in `L` vanishes above degree `n`. Then local homology with coefficients
in `L` vanishes above degree `n` along every finite union of members of `𝒢`, by induction along
the Mayer–Vietoris sequence (`TauCeti.mayerVietoris_induction_biUnion`). -/
theorem isZero_twistedHomology_ofSubset_compl_biUnion {n : ℕ} {𝒢 : Set (Set X)}
    (hc : ∀ G ∈ 𝒢, IsClosed G) (hi : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ∩ G' ∈ 𝒢)
    (hz : ∀ G ∈ 𝒢, ∀ k, n < k → IsZero ((TopPair.ofSubset Gᶜ).twistedHomology L k))
    {ι : Type*} (s : Finset ι) {G : ι → Set X} (hG : ∀ i ∈ s, G i ∈ 𝒢) {k : ℕ} (hk : n < k) :
    IsZero ((TopPair.ofSubset (⋃ i ∈ s, G i)ᶜ).twistedHomology L k) :=
  mayerVietoris_induction_biUnion
    (P := fun S k ↦ IsZero ((TopPair.ofSubset Sᶜ).twistedHomology L k))
    (fun k _ ↦ isZero_twistedHomology_ofSubset_compl_empty L k)
    (fun _ _ hS hT _ _ ↦ isZero_twistedHomology_ofSubset_compl_union L hS hT) hc hi hz s hG hk

/-- **Vanishing of local homology along compact sets is local, with local coefficients.** In a
Hausdorff space, suppose every point has a neighbourhood `U` such that local homology with
coefficients in `L` along every compact subset of `U` vanishes above degree `n`. Then local
homology with coefficients in `L` along every compact set vanishes above degree `n`: a compact set
is a finite union of compact pieces, each in such a neighbourhood, and the intersection of two
pieces again lies in one (`TauCeti.mayerVietoris_induction_isCompact`). -/
theorem isZero_twistedHomology_ofSubset_compl_of_isCompact_of_forall_mem_nhds [T2Space X]
    {n : ℕ} (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ B ⊆ U, IsCompact B → ∀ k, n < k →
      IsZero ((TopPair.ofSubset Bᶜ).twistedHomology L k))
    {A : Set X} (hA : IsCompact A) {k : ℕ} (hk : n < k) :
    IsZero ((TopPair.ofSubset Aᶜ).twistedHomology L k) :=
  mayerVietoris_induction_isCompact
    (P := fun S k ↦ IsZero ((TopPair.ofSubset Sᶜ).twistedHomology L k))
    (fun k _ ↦ isZero_twistedHomology_ofSubset_compl_empty L k)
    (fun _ _ hS hT _ _ ↦ isZero_twistedHomology_ofSubset_compl_union L hS hT) h hA hk

end TauCeti.LocalCoefficientSystem
