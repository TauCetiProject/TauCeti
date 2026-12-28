/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Shelling.Basic
public import TauCeti.Combinatorics.SimpleGraph.FacetGraph

/-!
# Links and strong connectivity of shellable complexes

The facets of a shelling that contain a fixed vertex set `σ`, taken in the order of the shelling
and with `σ` removed, form a shelling of the link of `σ`. So every link of a shellable complex is
shellable, in the complementary dimension.

The same argument shows that the facets containing `σ` are connected to one another through ridges
that contain `σ`. In the language of `Finset.IsNormalComplex`, the facets of a shellable complex
form a normal family; for `σ = ∅` this says that a shellable complex is strongly connected. It is a
convenient obstruction to shellability.

## Main statements

* `PreAbstractSimplicialComplex.IsShelling.link`, `PreAbstractSimplicialComplex.IsShellable.link`:
  links of shellable complexes are shellable.
* `PreAbstractSimplicialComplex.IsShellable.isNormalComplex`: any two facets of a shellable complex
  are joined by a sequence of facets that contain their common vertices, consecutive ones sharing
  a ridge.

## References

* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226v2, Theorem 3.1.5.
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι κ : Type*} [DecidableEq ι] [LinearOrder κ]
  {K : PreAbstractSimplicialComplex ι} {d : ℕ} {F : κ → Finset ι}

/-- The facets of a shelling that contain `σ`, with `σ` removed, form a shelling of the link of `σ`.
The bound on `σ` excludes the facets, whose link is void. -/
theorem IsShelling.link (h : IsShelling K d F) {σ : Finset ι} (hσ : #σ ≤ d) :
    IsShelling (link K σ) (d - #σ) fun j : {j // σ ⊆ F j} => F j \ σ where
  mem j := by
    refine mem_link_nonempty.mpr ⟨card_pos.mp ?_, sdiff_disjoint, ?_⟩
    · rw [card_sdiff_of_subset j.property, h.card_eq]
      omega
    · rw [sdiff_union_of_subset j.property]
      exact h.mem j
  card_eq j := by
    rw [card_sdiff_of_subset j.property, h.card_eq]
    omega
  exists_subset ρ hρ := by
    obtain ⟨-, hdis, hρσ⟩ := mem_link_nonempty.mp hρ
    obtain ⟨j, hj⟩ := h.exists_subset _ hρσ
    exact ⟨⟨j, subset_union_right.trans hj⟩, subset_sdiff.mpr ⟨subset_union_left.trans hj, hdis⟩⟩
  exists_card_inter_eq i j hij := by
    obtain ⟨k, hk, hsub, hcard⟩ := h.exists_card_inter_eq hij
    have hσk : σ ⊆ F k := (subset_inter i.property j.property).trans hsub
    have hinter (s t : Finset ι) : s \ σ ∩ (t \ σ) = (s ∩ t) \ σ := by
      rw [sdiff_inter_right_comm, ← inter_sdiff_assoc, Finset.sdiff_idem]
    refine ⟨⟨k, hσk⟩, hk, ?_, ?_⟩
    · rw [hinter]
      exact sdiff_subset_sdiff hsub Subset.rfl
    · rw [hinter, card_sdiff_of_subset (subset_inter hσk j.property), hcard]

/-- **Links of shellable complexes are shellable.** The link of a facet is void. -/
theorem IsShellable.link (h : IsShellable K d) (σ : Finset ι) :
    IsShellable (link K σ) (d - #σ) := by
  rcases le_or_gt #σ d with hσ | hσ
  · obtain ⟨t, F, hF⟩ := isShellable_iff.mp h
    exact (hF.link hσ).isShellable
  · have hbot : PreAbstractSimplicialComplex.link K σ = ⊥ := by
      by_contra hne
      exact hσ.not_ge (h.isPure.card_le_of_link_ne_bot hne)
    exact hbot ▸ isShellable_bot

/-- **Shellable complexes are strongly connected**, and so are the stars of their faces: the facets
of a shellable complex form a normal family. That is, any two facets that contain a set `S` are
joined by a sequence of facets that contain `S`, in which consecutive ones share a ridge. -/
theorem IsShellable.isNormalComplex (h : IsShellable K d) {C : Finset (Finset ι)}
    (hC : ∀ σ, σ ∈ C ↔ σ ∈ K ∧ #σ = d + 1) : C.IsNormalComplex := by
  obtain ⟨t, F, hF⟩ := isShellable_iff.mp h
  refine isNormalComplex_def.mpr fun S => ?_
  have hFC (j : Fin t) : F j ∈ C := (hC _).mpr ⟨hF.mem j, hF.card_eq j⟩
  let v (j : Fin t) (hj : S ⊆ F j) : C.facetStar S := ⟨⟨F j, hFC j⟩, mem_facetStar.mpr hj⟩
  -- By induction along the shelling, `F j` is joined to every earlier facet containing `S`.
  have key (j : Fin t) : ∀ i ≤ j, ∀ (hi : S ⊆ F i) (hj : S ⊆ F j),
      (C.facetGraph.induce (C.facetStar S)).Reachable (v i hi) (v j hj) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro i hij hi hj
      rcases hij.eq_or_lt with rfl | hlt
      · exact .refl _
      obtain ⟨k, hk, hsub, hcard⟩ := hF.exists_card_inter_eq hlt
      have hSk : S ⊆ F k := (subset_inter hi hj).trans hsub
      have hadj : (C.facetGraph.induce (C.facetStar S)).Adj (v k hSk) (v j hj) := by
        rw [SimpleGraph.induce_adj, facetGraph_adj_iff_of_card_eq (hF.card_eq k) (hF.card_eq j)]
        exact ⟨fun heq => hk.ne (hF.injective (congrArg Subtype.val heq)), by simp [v, hcard]⟩
      refine .trans ?_ hadj.reachable
      rcases le_total i k with hik | hki
      · exact ih k hk i hik hi hSk
      · exact (ih i hlt k hki hSk hi).symm
  have hv (X : C.facetStar S) : ∃ j, ∃ hj : S ⊆ F j, v j hj = X := by
    obtain ⟨j, hj⟩ := hF.mem_range_iff.mpr ((hC _).mp X.val.property)
    exact ⟨j, hj ▸ mem_facetStar.mp X.property, Subtype.ext (Subtype.ext hj)⟩
  intro X Y
  obtain ⟨i, hi, rfl⟩ := hv X
  obtain ⟨j, hj, rfl⟩ := hv Y
  rcases le_total i j with hij | hji
  · exact key j i hij hi hj
  · exact (key i j hji hj hi).symm

end PreAbstractSimplicialComplex
