/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic

/-!
# Removing a vertex with collapsible link

The faces of a complex `K` containing a vertex `v` are the cone `v * link K {v}` on its link.
Every elementary collapse of the link lifts to an elementary collapse of `K`: if `(σ, τ)` is a
free pair of the link, then `(insert v σ, insert v τ)` is a free pair of `K`, and deleting it
replaces the link of `v` by the corresponding deletion of the link. Following a collapse of the
link onto a single vertex `w` in this way leaves only the edge `{v, w}` and the vertex `v` among
the faces containing `v`, and this last free pair removes `v`.

Hence, if the link of `v` is collapsible, then `K` collapses onto the deletion of `v`
(`PreAbstractSimplicialComplex.collapsesTo_deletion_vertex_of_collapsible_link`). This
generalizes `PreAbstractSimplicialComplex.collapsesTo_deletion_vertex_of_dominated`, whose
hypothesis says that the link of `v` is a cone. No finiteness of `K` is needed: collapsibility of
the link already makes the faces containing `v` finite in number.

## Main results

* `PreAbstractSimplicialComplex.IsFreePair.insert_of_link`: a free pair of the link of `v`
  lifts to a free pair of `K` by adjoining `v`.
* `PreAbstractSimplicialComplex.link_deletion_insert`: deleting the lifted face from `K` deletes
  the original face from the link of `v`.
* `PreAbstractSimplicialComplex.collapsesTo_deletion_vertex_of_collapsible_link`: a vertex with
  collapsible link can be removed by a finite sequence of elementary collapses.

## References

* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972),
  Chapter 3 (collapsing a cone on a collapsible link).
-/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v : ι}

/-- A free pair `(σ, τ)` of the link of a vertex `v` lifts to the free pair
`(insert v σ, insert v τ)` of the complex. -/
theorem IsFreePair.insert_of_link {σ τ : Finset ι} (h : IsFreePair (link K {v}) σ τ) :
    IsFreePair K (insert v σ) (insert v τ) := by
  obtain ⟨_, hvσ, hσK⟩ := mem_link.mp h.lower_mem
  obtain ⟨_, hvτ, hτK⟩ := mem_link.mp h.upper_mem
  rw [Finset.disjoint_singleton_right] at hvσ hvτ
  rw [Finset.union_singleton] at hσK hτK
  refine ⟨hσK, hτK, ?_, fun ω hω hσω => ?_⟩
  · refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.insert_subset_insert v h.lower_ssubset_upper.subset, fun heq => ?_⟩
    apply h.lower_ssubset_upper.ne
    rw [← Finset.erase_insert hvσ, heq, Finset.erase_insert hvτ]
  · -- Erasing `v` from a face containing `insert v σ` gives a face of the link containing `σ`.
    have hvω : v ∈ ω := Finset.insert_subset_iff.mp hσω |>.1
    have hσω' : σ ⊆ ω.erase v :=
      Finset.subset_erase.mpr ⟨(Finset.insert_subset_iff.mp hσω).2, hvσ⟩
    have hne : (ω.erase v).Nonempty :=
      (K.isRelLowerSet_faces (mem_link.mp h.lower_mem).1).1.mono hσω'
    have hlink : ω.erase v ∈ link K {v} :=
      mem_link.mpr ⟨(K.isRelLowerSet_faces hω).2 (Finset.erase_subset v ω) hne,
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v ω), by
          rwa [Finset.union_singleton, Finset.insert_erase hvω]⟩
    rcases h.eq_lower_or_eq_upper hlink hσω' with heq | heq
    · exact Or.inl (by rw [← heq, Finset.insert_erase hvω])
    · exact Or.inr (by rw [← heq, Finset.insert_erase hvω])

/-- Deleting the face `insert v σ` from `K`, for `v ∉ σ`, deletes `σ` from the link of `v`. -/
theorem link_deletion_insert {σ : Finset ι} (hvσ : v ∉ σ) :
    link (deletion K (insert v σ)) {v} = deletion (link K {v}) σ := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_link, mem_deletion, Finset.disjoint_singleton_right, Finset.union_singleton,
    Finset.insert_subset_iff, Finset.mem_insert_self, true_and,
    Finset.subset_insert_iff_of_notMem hvσ]
  constructor
  · rintro ⟨⟨hρ, -⟩, hvρ, hρv, hσρ⟩
    exact ⟨⟨hρ, hvρ, hρv⟩, hσρ⟩
  · rintro ⟨⟨hρ, hvρ, hρv⟩, hσρ⟩
    exact ⟨⟨hρ, fun h => hvρ h.1⟩, hvρ, hρv, hσρ⟩

/-- If the link of `v` is the single vertex `w`, then `({v}, {v, w})` is a free pair. -/
private theorem isFreePair_singleton_of_link_eq_point {w : ι} (h : link K {v} = point w) :
    IsFreePair K {v} (insert v {w}) := by
  have hw : ({w} : Finset ι) ∈ link K {v} := h ▸ mem_point.mpr rfl
  obtain ⟨-, hwv, hvwK⟩ := mem_link.mp hw
  rw [Finset.union_singleton] at hvwK
  have hwv : w ≠ v := Finset.disjoint_singleton.mp hwv
  refine ⟨(K.isRelLowerSet_faces hvwK).2
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {w})) (Finset.singleton_nonempty v),
    hvwK, ?_,
    fun ω hω hvω => ?_⟩
  · rw [Finset.ssubset_iff]
    exact ⟨w, by simpa using hwv, (Finset.pair_comm w v).subset⟩
  · have hvω : v ∈ ω := Finset.singleton_subset_iff.mp hvω
    rcases (ω.erase v).eq_empty_or_nonempty with he | hne
    · left
      rw [← Finset.insert_erase hvω, he]
      rfl
    · right
      have hlink : ω.erase v ∈ link K {v} :=
        mem_link.mpr ⟨(K.isRelLowerSet_faces hω).2 (Finset.erase_subset v ω) hne,
          Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v ω), by
            rwa [Finset.union_singleton, Finset.insert_erase hvω]⟩
      rw [h, mem_point] at hlink
      rw [← Finset.insert_erase hvω, hlink]

/-- A collapse of the link of `v` lifts to a collapse of `K` that does not touch the faces
avoiding `v`: the resulting complex has the collapsed link and the same deletion of `v`. -/
private theorem exists_collapsesTo_link_eq {L L' : PreAbstractSimplicialComplex ι}
    (h : CollapsesTo L L') (K : PreAbstractSimplicialComplex ι) (hK : link K {v} = L) :
    ∃ K', CollapsesTo K K' ∧ link K' {v} = L' ∧ deletion K' {v} = deletion K {v} := by
  induction h using CollapsesTo.trans_induction_on generalizing K with
  | refl => exact ⟨K, CollapsesTo.refl K, hK, rfl⟩
  | @single L L' hstep =>
    obtain ⟨σ, τ, hfree, -, hmem⟩ := hstep.exists_pair
    have hL' : L' = deletion L σ := SetLike.ext fun ω =>
      (hmem ω).trans ((mem_deletion_of_isFreePair L hfree).symm.trans mem_deletion.symm)
    subst hL' hK
    have hvσ : v ∉ σ :=
      Finset.disjoint_singleton_right.mp (mem_link.mp hfree.lower_mem).2.1
    exact ⟨deletion K (insert v σ),
      CollapsesTo.single (ElementaryCollapsesTo.of_isFreePair hfree.insert_of_link rfl),
      link_deletion_insert hvσ,
      deletion_deletion_singleton_of_mem (Finset.mem_insert_self v σ)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨K₁, h₁, hK₁, hd₁⟩ := ih₁ K hK
    obtain ⟨K₂, h₂, hK₂, hd₂⟩ := ih₂ K₁ hK₁
    exact ⟨K₂, h₁.trans h₂, hK₂, hd₂.trans hd₁⟩

/-- **A vertex with collapsible link can be collapsed away.** If the link of `v` in `K` is
collapsible, then `K` collapses onto the deletion of `v`; every face avoiding `v` is retained. -/
theorem collapsesTo_deletion_vertex_of_collapsible_link (h : Collapsible (link K {v})) :
    CollapsesTo K (deletion K {v}) := by
  obtain ⟨w, hw⟩ := collapsible_iff.mp h
  -- Collapse the link onto the vertex `w`; then `({v}, {v, w})` is a free pair.
  obtain ⟨K', hKK', hK', hd⟩ := exists_collapsesTo_link_eq hw K rfl
  rw [← hd]
  exact hKK'.tail
    (ElementaryCollapsesTo.of_isFreePair (isFreePair_singleton_of_link_eq_point hK') rfl)

end PreAbstractSimplicialComplex
