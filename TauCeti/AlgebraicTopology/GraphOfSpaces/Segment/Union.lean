/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Pushout
import TauCeti.Topology.Category.TopCat.Pushout.Union
import TauCeti.Topology.Homotopy.Extension.Prod
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence.Prod

/-!
# Weak equivalences on a union of two closed subspaces

Let `A` be a closed subset of a space `X` and `j : W → X` a closed embedding such that `j⁻¹(A) ⊆ W`
has the homotopy extension property. Then `A ∪ j(W)` is the pushout of `A` and `W` along the
cofibration `j⁻¹(A)` (`TauCeti.isPushout_union_range`). So the gluing lemma
`CategoryTheory.IsPushout.isWeakHomotopyEquivalence_of_commSq` shows that a map of such unions is a
weak homotopy equivalence if it is one on `A`, on `W` and on `j⁻¹(A)`
(`ContinuousMap.isWeakHomotopyEquivalence_mapsToRestrict_union_range`). In this form one climbs a
finite union of closed subspaces one member at a time.

The union `A × Z ∪ S × K ⊆ S × Z` is of this kind. If `f : S → T` and its restriction `A → B` to
closed cofibrations are weak homotopy equivalences, then so is the restriction
`A × Z ∪ S × K → B × Z ∪ T × K` of `f × id`
(`ContinuousMap.isWeakHomotopyEquivalence_mapsToRestrict_prod_univ_union_univ_prod`).

## References

* R. Brown, *Topology and Groupoids*, 2006, Sections 7.4 and 7.5.
-/

public section

open CategoryTheory Set Topology

universe u

namespace ContinuousMap

open TauCeti

variable {W X W' X' : Type u} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace W']
  [TopologicalSpace X'] {A : Set X} {A' : Set X'} {j : C(W, X)} {j' : C(W', X')}

/-- **The gluing lemma for a union of two closed subspaces.** Let `A ⊆ X` and `A' ⊆ X'` be closed,
and let `j : W → X` and `j' : W' → X'` be closed embeddings such that `j⁻¹(A)` and `j'⁻¹(A')` have
the homotopy extension property. Let `f : X → X'` and `g : W → W'` satisfy `f ∘ j = j' ∘ g`, and
suppose that `f` maps `A` to `A'`. If `g`, the restriction `A → A'` of `f` and the restriction
`j⁻¹(A) → j'⁻¹(A')` of `g` are weak homotopy equivalences, then so is the restriction
`A ∪ j(W) → A' ∪ j'(W')` of `f`. -/
theorem isWeakHomotopyEquivalence_mapsToRestrict_union_range {f : C(X, X')} {g : C(W, W')}
    (hA : IsClosed A) (hA' : IsClosed A') (hj : IsClosedEmbedding j) (hj' : IsClosedEmbedding j')
    (hW : HasHomotopyExtensionProperty (j ⁻¹' A)) (hW' : HasHomotopyExtensionProperty (j' ⁻¹' A'))
    (hfg : f.comp j = j'.comp g) {hf : MapsTo f A A'} {hg : MapsTo g (j ⁻¹' A) (j' ⁻¹' A')}
    (wg : g.IsWeakHomotopyEquivalence) (wf : (f.mapsToRestrict hf).IsWeakHomotopyEquivalence)
    (wI : (g.mapsToRestrict hg).IsWeakHomotopyEquivalence)
    (h : MapsTo f (A ∪ range j) (A' ∪ range j')) :
    (f.mapsToRestrict h).IsWeakHomotopyEquivalence := by
  have hj₀ (w : W) : j w ∈ A ∪ range j := .inr (mem_range_self w)
  have hj₀' (w : W') : j' w ∈ A' ∪ range j' := .inr (mem_range_self w)
  have hsq : (f.mapsToRestrict h).comp (j.codRestrict _ hj₀) = (j'.codRestrict _ hj₀').comp g :=
    ext fun w ↦ Subtype.ext (by simpa using DFunLike.congr_fun hfg w)
  exact (isPushout_union_range hA hj).isWeakHomotopyEquivalence_of_commSq
    (isPushout_union_range hA' hj') .subtypeVal .subtypeVal (Subtype.range_coe.symm ▸ hW)
    (Subtype.range_coe.symm ▸ hW') (γ := TopCat.ofHom (g.mapsToRestrict hg))
    (α := TopCat.ofHom (f.mapsToRestrict hf)) (β := TopCat.ofHom g)
    (π := TopCat.ofHom (f.mapsToRestrict h))
    ⟨by ext w; simp⟩ ⟨by ext w; simpa using DFunLike.congr_fun hfg w.val⟩
    ⟨congrArg TopCat.ofHom hsq⟩ ⟨by ext a; simp⟩ wI wg wf

/-- The inclusion `S × K → S × Z` of a subspace of the second factor. -/
private def prodVal (S : Type u) [TopologicalSpace S] {Z : Type u} [TopologicalSpace Z]
    (K : Set Z) : C(S × K, S × Z) :=
  (ContinuousMap.id S).prodMap ⟨Subtype.val, continuous_subtypeVal⟩

private theorem isClosedEmbedding_prodVal (S : Type u) [TopologicalSpace S] {Z : Type u}
    [TopologicalSpace Z] {K : Set Z} (hK : IsClosed K) : IsClosedEmbedding (prodVal S K) :=
  IsClosedEmbedding.id.prodMap hK.isClosedEmbedding_subtypeVal

private theorem range_prodVal (S : Type u) [TopologicalSpace S] {Z : Type u} [TopologicalSpace Z]
    (K : Set Z) : range (prodVal S K) = univ ×ˢ K := by
  ext ⟨s, z⟩
  exact ⟨by rintro ⟨⟨s, k⟩, h⟩; exact ⟨trivial, congrArg Prod.snd h ▸ k.property⟩,
    fun h ↦ ⟨(s, ⟨z, h.2⟩), rfl⟩⟩

/-- **Weak equivalences on `A × Z ∪ S × K`.** Let `A ⊆ S` and `B ⊆ T` be closed subsets with the
homotopy extension property, and let `f : S → T` map `A` to `B`. If `f` and its restriction `A → B`
are weak homotopy equivalences, then so is the restriction
`A × Z ∪ S × K → B × Z ∪ T × K` of `f × id`, for every closed `K ⊆ Z`. -/
theorem isWeakHomotopyEquivalence_mapsToRestrict_prod_univ_union_univ_prod {S T Z : Type u}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {f : C(S, T)} {A : Set S}
    {B : Set T} {K : Set Z} (hA : IsClosed A) (hB : IsClosed B)
    (hA' : HasHomotopyExtensionProperty A) (hB' : HasHomotopyExtensionProperty B)
    (hK : IsClosed K) {hf : MapsTo f A B} (wf : f.IsWeakHomotopyEquivalence)
    (wA : (f.mapsToRestrict hf).IsWeakHomotopyEquivalence)
    (h : MapsTo (f.prodMap (.id Z)) (A ×ˢ univ ∪ univ ×ˢ K) (B ×ˢ univ ∪ univ ×ˢ K)) :
    ((f.prodMap (.id Z)).mapsToRestrict h).IsWeakHomotopyEquivalence := by
  have hpA := hA'.prod_univ_union_univ_prod hA
    (hasHomotopyExtensionProperty_empty (X := K)) isClosed_empty
  have hpB := hB'.prod_univ_union_univ_prod hB
    (hasHomotopyExtensionProperty_empty (X := K)) isClosed_empty
  rw [prod_empty, union_empty] at hpA hpB
  revert h
  rw [← range_prodVal S K, ← range_prodVal T K]
  exact fun h ↦ isWeakHomotopyEquivalence_mapsToRestrict_union_range
    (hA.prod isClosed_univ) (hB.prod isClosed_univ) (isClosedEmbedding_prodVal S hK)
    (isClosedEmbedding_prodVal T hK) hpA hpB rfl (wf.prodMap .id)
    (wA.mapsToRestrict_prod_univ Z fun _ hp ↦ ⟨hf hp.1, trivial⟩)
    (wA.mapsToRestrict_prod_univ K fun _ hp ↦ ⟨hf hp.1, trivial⟩) h

end ContinuousMap
