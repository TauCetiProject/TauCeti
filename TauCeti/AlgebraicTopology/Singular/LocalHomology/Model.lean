/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Union

/-!
# Local homology of subsets of a normed space

The local models of manifolds with boundary or corners are closed subsets `S` of a real normed
space `E` of finite dimension `n`, such as a half-space or a quadrant. Hatcher's vanishing of
local homology above the dimension (Lemma 3.27(b)) is proved for such a model by splitting compact
pieces `K ⊆ S` into two kinds.

* **Interior pieces.** If `K` lies in a subset `O ⊆ S` which is open in `E` and `K` is compact and
  convex in `E`, then `Hₖ(S, S ∖ K)` vanishes for `k > n`
  (`TauCeti.isZero_localHomology_subtype_of_isOpen`): excision along `O`, which is open in `S`
  and in `E`, computes the local homology in `E`.
* **Boundary pieces.** If `S` and `S ∖ K` are both contractible, `Hₖ(S, S ∖ K)` vanishes in every
  degree (`TauCeti.isZero_localHomology_of_contractibleSpace`), for any space in place of `S`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, Lemma 3.27.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Local homology along a set with contractible complement vanishes.** If a space `M` and the
complement `M ∖ K` of a subset `K` are both contractible, then `Hₖ(M, M ∖ K)` vanishes in every
degree. -/
theorem isZero_localHomology_of_contractibleSpace {M : Type w} [TopologicalSpace M]
    [ContractibleSpace M] {K : Set M} (hK : ContractibleSpace ↥Kᶜ) (k : ℕ) :
    IsZero (localHomology R K k) := by
  let P := TopPair.ofSubset (Kᶜ : Set (TopCat.of M))
  -- By construction of `TopPair.ofSubset`, the carriers `P.fst` and `P.snd` are `TopCat.of M`
  -- and `TopCat.of ↥Kᶜ`, which unfold definitionally to `M` and `↥Kᶜ`.
  have : ContractibleSpace P.fst := ‹ContractibleSpace M›
  have : ContractibleSpace P.snd := hK
  rcases k with _ | k
  · exact TopPair.isZero_singularHomology_zero P R
  · exact (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R P.snd k).of_iso
      (asIso (P.reducedSingularHomologyδ R k))

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- **Local homology of a subspace along an interior convex piece vanishes above the dimension.**
Let `S` be a subset of a real normed space `E` of finite dimension `n`, and let `O ⊆ S` be open in
`E`. For a compact subset `K` of `S` which lies in `O` and is convex in `E`, `Hₖ(S, S ∖ K)`
vanishes for `k > n`: `O` is open both in `S` and in `E`, so excision computes the local homology
in `E`. -/
theorem isZero_localHomology_subtype_of_isOpen (hn : finrank ℝ E = n) {S O : Set E}
    (hO : IsOpen O) (hOS : O ⊆ S) {K : Set S} (hKv : Convex ℝ (Subtype.val '' K))
    (hKc : IsCompact K) (hKO : ∀ x ∈ K, (x : E) ∈ O) {k : ℕ} (hk : n < k) :
    IsZero (localHomology R K k) := by
  -- The inclusions of `O` into `S` and into `E`.
  let O' : Set S := Subtype.val ⁻¹' O
  let j : C(O', S) := ⟨Subtype.val, continuous_subtypeVal⟩
  let j' : C(O', E) := ⟨fun z ↦ z.val.val, continuous_subtypeVal.comp continuous_subtypeVal⟩
  have hj : IsOpenEmbedding j :=
    (hO.preimage continuous_subtypeVal).isOpenEmbedding_subtypeVal
  have hj' : IsOpenEmbedding j' := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have : range j' = O := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨⟨⟨y, hOS hy⟩, hy⟩, rfl⟩⟩
      rintro ⟨z, rfl⟩
      exact z.property
    rw [this]
    exact hO
  have hKj : j ⁻¹' K = j' ⁻¹' (Subtype.val '' K) := by
    ext z
    exact (Subtype.val_injective.mem_set_image (a := z.val) (s := K)).symm
  have hKE : IsZero (localHomology R (Subtype.val '' K) k) := by
    have := isZero_localHomology_symm_image_iUnion R (OpenPartialHomeomorph.refl E) hn
      (K := fun _ : Unit ↦ Subtype.val '' K) (fun _ ↦ hKv)
      (fun _ ↦ hKc.image continuous_subtypeVal) (fun _ ↦ subset_univ _) hk
    simpa [iUnion_const] using this
  refine (isZero_localHomology_iff_of_isOpenEmbedding R j hj rfl hKc.isClosed
    (fun x hx ↦ ⟨⟨x, hKO x hx⟩, rfl⟩) k).1 ?_
  exact (isZero_localHomology_iff_of_isOpenEmbedding R j' hj' hKj.symm
    (hKc.image continuous_subtypeVal).isClosed
    (fun y ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hKO x hx⟩, hxy⟩) k).2 hKE

end TauCeti
