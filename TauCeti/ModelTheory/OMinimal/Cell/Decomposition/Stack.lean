/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Basic
import TauCeti.Data.Fintype.Sort
import TauCeti.Data.Set.Pairwise
import TauCeti.Geometry.RealAlgebraic.Stack.Band
import TauCeti.ModelTheory.OMinimal.Cell.Connected

/-!
# Cell decompositions are cylindrical

Let `S` be an o-minimal structure on a dense linear order `R` without endpoints. In the
definition of a cell decomposition of `Rⁿ⁺¹` each cell is a graph or a band over its own projection,
and the bounds of different bands are not related to each other. This file shows that the cells over
one cell `C` of the induced decomposition of `Rⁿ` fit together: they are the graphs of finitely many
continuous definable functions `θ₀ < ⋯ < θₖ₋₁` on `C` and the `k + 1` bands that these graphs cut
out of the cylinder over `C`.

Consequently a decomposition of `Rⁿ⁺¹` is the same as a decomposition of `Rⁿ` with a definable stack
over each of its cells.

The graphs among the cells over `C` are disjoint, so the functions they belong to have different
values at each point of `C`. As `C` is definably connected, these functions are ordered in the same
way at every point. A band among the cells is definably connected and misses the graphs, so it lies
in a single sector of the stack they form: between two consecutive graphs, below the lowest or above
the highest one, or, if there are no graphs, in the whole cylinder over `C`. Conversely each sector
is definably connected and covered by the bands, which are open in the cylinder, so it lies in one
of them.

For partitions of `X × ℝ` over a preconnected space `X`, this is
`TauCeti.exists_eq_range_sectionSet_union_range_sectorSet`, with
`IsPreconnected.exists_subset_sectorSet` in place of
`TauCeti.OMinimalStructure.IsCell.exists_subset_image_cylinder_sectorSet`. The proofs here adapt
that argument, with definable connectedness of cells instead of connectedness.

## Main results

* `TauCeti.OMinimalStructure.IsCellDecomposition.exists_isDefinableStack`: the cells of a
  decomposition of `Rⁿ⁺¹` over a cell `C` of `Rⁿ` are the graphs and bands of a definable stack over
  `C`.
* `TauCeti.OMinimalStructure.isCellDecomposition_succ_iff_exists_isDefinableStack`: this property,
  together with the projections being a decomposition of `Rⁿ`, characterizes cell decompositions.
* `TauCeti.OMinimalStructure.IsCell.exists_subset_image_cylinder_sectorSet`: a cell over `C` that
  misses the graphs of continuous definable functions `θ₀ ≤ ⋯ ≤ θₖ₋₁` on `C` lies in a single sector
  of their stack.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 3, §2.
-/

public section

open Function Set

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [DenselyOrdered R]
  [NoMinOrder R] [NoMaxOrder R] {S : OMinimalStructure R} {n : ℕ}
  {𝒟 : Set (Set (Fin (n + 1) → R))} {C : Set (Fin n → R)}

/-- The functions whose graphs over `C` are cells of a decomposition can be listed as a definable
stack over `C`. -/
private theorem IsCellDecomposition.exists_isDefinableStack_graph_mem_iff
    (h : S.IsCellDecomposition (n + 1) 𝒟) (hC : C ∈ image Fin.tail '' 𝒟) :
    ∃ (k : ℕ) (θ : Fin k → (Fin n → R) → R), S.IsDefinableStack C θ ∧
      ∀ f, S.DefinableFunOn f C → ContinuousOn f C →
        ({x : Fin (n + 1) → R | Fin.tail x ∈ C ∧ x 0 = f (Fin.tail x)} ∈ 𝒟 ↔
          ∃ i, EqOn (θ i) f C) := by
  have : Nonempty R := ⟨(h.nonempty hC.choose_spec.1).some 0⟩
  obtain ⟨d, hd⟩ := h.image_tail.exists_isCell hC
  -- A function on `C` is determined by its graph, as a subset of `Rⁿ⁺¹`.
  let Γ (g : C → R) : Set (Fin (n + 1) → R) := cylinder C '' g.graph
  have hΓ : Injective Γ := cylinder_injective.image_injective.comp graph_injective
  have hΓf (f : (Fin n → R) → R) :
      Γ (C.domRestrict f) = {x : Fin (n + 1) → R | Fin.tail x ∈ C ∧ x 0 = f (Fin.tail x)} := by
    simpa only [sectionSet_eq_graph] using
      image_cylinder_sectionSet_domRestrict C (fun _ : Fin 1 => f) 0
  let F := {f | S.DefinableFunOn f C ∧ ContinuousOn f C ∧ Γ (C.domRestrict f) ∈ 𝒟}
  have hfin : (C.domRestrict '' F).Finite :=
    .of_injOn (mapsTo_image_iff.2 fun f hf => hf.2.2) hΓ.injOn h.finite
  -- Distinct graphs are disjoint, so the functions are ordered in the same way everywhere on `C`.
  have hpair : (C.domRestrict '' F).Pairwise fun f g => (∀ x, f x < g x) ∨ ∀ x, g x < f x := by
    rintro _ ⟨f, ⟨hf, hfc, hf𝒟⟩, rfl⟩ _ ⟨g, ⟨hg, hgc, hg𝒟⟩, rfl⟩ hne
    simpa using hd.forall_lt_or_forall_lt hf hfc hg hgc fun x hx hfg => hne <| hΓ <|
      h.isPartition.pairwiseDisjoint.elim_set hf𝒟 hg𝒟 (cylinder C (⟨x, hx⟩, f x))
        (mem_image_of_mem _ (by simp)) (mem_image_of_mem _ (by simp [hfg]))
  obtain ⟨k, θ', hθ', hmono⟩ := hfin.exists_strictMono_range_eq_of_pairwise hpair
  choose θ hθF hθ using fun i => hθ'.subset (mem_range_self i)
  refine ⟨k, θ, ⟨fun i => (hθF i).1, fun i => (hθF i).2.1, fun x hx => ?_⟩, fun f hf hfc => ?_⟩
  · simpa [← hθ] using hmono ⟨x, hx⟩
  simp_rw [← hΓf f, ← domRestrict_eq_domRestrict_iff, hθ]
  refine ⟨fun hf𝒟 => hθ'.superset ⟨f, ⟨hf, hfc, hf𝒟⟩, rfl⟩, fun ⟨i, hi⟩ => ?_⟩
  rw [← hi, ← hθ]
  exact (hθF i).2.2

/-- Over each cell `C` of the projection of a decomposition there is a definable stack whose graphs
are cells of the decomposition, such that all other cells over `C` are open in the cylinder over
`C`. -/
private theorem IsCellDecomposition.exists_isDefinableStack_section_mem
    (h : S.IsCellDecomposition (n + 1) 𝒟) (hC : C ∈ image Fin.tail '' 𝒟) :
    ∃ (k : ℕ) (θ : Fin k → (Fin n → R) → R), S.IsDefinableStack C θ ∧
      (∀ i, cylinder C '' sectionSet (fun i => C.domRestrict (θ i)) i ∈ 𝒟) ∧
      ∀ E ∈ 𝒟, Fin.tail '' E = C →
        (∃ i, cylinder C '' sectionSet (fun i => C.domRestrict (θ i)) i = E) ∨
          ∃ A : Set (C × R), IsOpen A ∧ E = cylinder C '' A := by
  obtain ⟨k, θ, hθ, hgraph⟩ := h.exists_isDefinableStack_graph_mem_iff hC
  refine ⟨k, θ, hθ, fun i => ?_, fun E hE hEC => ?_⟩
  · rw [image_cylinder_sectionSet_domRestrict]
    exact (hgraph _ (hθ.definableFunOn i) (hθ.continuousOn i)).2 ⟨i, eqOn_refl _ _⟩
  · obtain ⟨e, he⟩ := h.exists_isCell hE
    have hE' := he.exists_eq_graph_or_exists_isOpen
    rw [hEC] at hE'
    refine hE'.imp_left ?_
    rintro ⟨f, hf, hfc, rfl⟩
    obtain ⟨i, hi⟩ := (hgraph f hf hfc).1 hE
    refine ⟨i, ?_⟩
    rw [image_cylinder_sectionSet_domRestrict]
    ext x
    exact and_congr_right fun hx => by rw [hi hx]

/-- A cell of `Rⁿ⁺¹` lying over a set `C` and missing the graphs of finitely many continuous
definable functions `θ₀ ≤ ⋯ ≤ θₖ₋₁` on `C` lies in a single sector of the stack they define. -/
theorem IsCell.exists_subset_image_cylinder_sectorSet {d k : ℕ} {E : Set (Fin (n + 1) → R)}
    (hE : S.IsCell (n + 1) d E) {θ : Fin k → (Fin n → R) → R} (hθ : ∀ i, S.DefinableFunOn (θ i) C)
    (hθc : ∀ i, ContinuousOn (θ i) C) (hmono : ∀ x ∈ C, Monotone fun i => θ i x)
    (hEC : E ⊆ Fin.tail ⁻¹' C)
    (hdisj : ∀ i, Disjoint (cylinder C '' sectionSet (fun i => C.domRestrict (θ i)) i) E) :
    ∃ j, E ⊆ cylinder C '' sectorSet (fun i => C.domRestrict (θ i)) j := by
  obtain rfl | ⟨x, hx⟩ := E.eq_empty_or_nonempty
  · exact ⟨0, empty_subset _⟩
  -- The cell lies on one side of each graph.
  have hside (i) : (∀ y ∈ E, θ i (Fin.tail y) < y 0) ∨ ∀ y ∈ E, y 0 < θ i (Fin.tail y) :=
    hE.forall_lt_or_forall_lt ((hθ i).comp_tail.mono hE.definable hEC)
      ((hθc i).comp (by fun_prop) hEC) (definableFunOn_apply hE.definable 0) (by fun_prop)
      fun y hy hyi => disjoint_left.1 (hdisj i)
        (mem_image_cylinder.2 ⟨hEC hy, mem_sectionSet.2 hyi⟩) hy
  -- So it lies in the sector that contains one of its points.
  obtain ⟨B, hB, hxB⟩ := (sUnion_stackCells fun x : C => hmono x x.property).superset (hEC hx)
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := mem_stackCells.1 hB
  · exact (disjoint_left.1 (hdisj i) hxB hx).elim
  obtain ⟨_, hxj⟩ := mem_image_cylinder.1 hxB
  rw [mem_sectorSet] at hxj
  exact ⟨j, fun y hy => mem_image_cylinder.2 ⟨hEC hy, mem_sectorSet.2
    ⟨fun i hi => (hside i).resolve_right (fun h => (h x hx).asymm (hxj.1 i hi)) y hy,
      fun i hi => (hside i).resolve_left (fun h => (h x hx).asymm (hxj.2 i hi)) y hy⟩⟩⟩

/-- **The cells of a decomposition over a cell of the base form a stack** (van den Dries, Chapter 3,
(2.10)). For a cell decomposition of `Rⁿ⁺¹` and a cell `C` of the induced decomposition of `Rⁿ`, the
cells lying over `C` are the graphs of finitely many continuous definable functions
`θ₀ < ⋯ < θₖ₋₁` on `C` together with the `k + 1` bands that these graphs cut out. -/
theorem IsCellDecomposition.exists_isDefinableStack (h : S.IsCellDecomposition (n + 1) 𝒟)
    (hC : C ∈ image Fin.tail '' 𝒟) :
    ∃ (k : ℕ) (θ : Fin k → (Fin n → R) → R), S.IsDefinableStack C θ ∧
      {E ∈ 𝒟 | Fin.tail '' E = C} = stackCells C fun i => C.domRestrict (θ i) := by
  have : Nonempty R := ⟨(h.nonempty hC.choose_spec.1).some 0⟩
  obtain ⟨k, θ, hθ, hsec, hopen⟩ := h.exists_isDefinableStack_section_mem hC
  refine ⟨k, θ, hθ, ?_⟩
  obtain ⟨d, hd⟩ := h.image_tail.exists_isCell hC
  set σ := fun i => C.domRestrict (θ i)
  have hσ (x : C) : StrictMono fun i => σ i x := hθ.strictMono x x.property
  have htail {B} (hB : B ∈ stackCells C σ) : Fin.tail '' B = C := image_tail_of_mem_stackCells hσ hB
  have hdisj := h.isPartition.pairwiseDisjoint
  -- A cell over `C` that is not a graph of the stack lies in a band of the stack.
  have hst (E) (hE : E ∈ {E ∈ 𝒟 | Fin.tail '' E = C}) : ∃ B ∈ stackCells C σ, E ⊆ B := by
    by_cases hES : ∃ i, cylinder C '' sectionSet σ i = E
    · exact ⟨E, mem_stackCells.2 (.inl hES), Subset.rfl⟩
    obtain ⟨e, he⟩ := h.exists_isCell hE.1
    obtain ⟨j, hj⟩ := he.exists_subset_image_cylinder_sectorSet hθ.definableFunOn
      hθ.continuousOn (fun x hx => (hθ.strictMono x hx).monotone) (image_subset_iff.1 hE.2.subset)
      fun i => hdisj (hsec i) hE.1 fun hi => hES ⟨i, hi⟩
    exact ⟨_, image_cylinder_sectorSet_mem_stackCells j, hj⟩
  -- A band of the stack is definably connected, so it lies in a cell over `C` that is not a graph.
  have hts (B) (hB : B ∈ stackCells C σ) : ∃ E ∈ {E ∈ 𝒟 | Fin.tail '' E = C}, B ⊆ E := by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := mem_stackCells.1 hB
    · exact ⟨_, ⟨hsec i, htail hB⟩, Subset.rfl⟩
    have hj := hθ.isCell_image_cylinder_sectorSet hd j
    have hjC := image_subset_iff.1 (htail hB).subset
    let 𝒪 := {E ∈ 𝒟 | Fin.tail '' E = C ∧ ¬ ∃ i, cylinder C '' sectionSet σ i = E}
    have hcov : cylinder C '' sectorSet σ j ⊆ ⋃ E : 𝒪, E.val := fun x hx => by
      obtain ⟨E, hE, hxE, hEC⟩ := h.exists_mem_and_image_tail_eq hC (hjC hx)
      refine mem_iUnion.2 ⟨⟨E, hE, hEC, ?_⟩, hxE⟩
      rintro ⟨i, rfl⟩
      exact disjoint_left.1 ((disjoint_image_iff cylinder_injective).2
        (disjoint_sectionSet_sectorSet σ i j)) hxE hx
    obtain ⟨x, hx⟩ := hj.nonempty
    obtain ⟨E, hxE⟩ := mem_iUnion.1 (hcov hx)
    refine ⟨E, ⟨E.property.1, E.property.2.1⟩, hj.subset_of_subset_iUnion
      (U := fun E : 𝒪 => E.val) (fun E => ?_)
      hcov (h.definable E.property.1)
      (fun E' hE => (hdisj E.property.1 E'.property.1 (Subtype.coe_injective.ne hE.symm)).mono
        inter_subset_right inter_subset_right) ⟨x, hx, hxE⟩⟩
    obtain ⟨A, hA, hEA⟩ := (hopen E E.property.1 E.property.2.1).resolve_left E.property.2.2
    rw [hEA]
    exact hA.preimage_val_image_cylinder hjC
  exact ((hdisj.subset (sep_subset _ _)).subset_of_forall_exists_le
    (fun h₀ => (h.nonempty h₀.1).ne_empty rfl) hst hts).antisymm
    ((pairwiseDisjoint_stackCells fun x => (hσ x).injective).subset_of_forall_exists_le
      (fun h₀ => hd.nonempty.ne_empty ((htail h₀).symm.trans (image_empty _))) hts hst)

/-- **Cell decompositions of `Rⁿ⁺¹` as families of stacks.** A set `𝒟` of subsets of `Rⁿ⁺¹` is a
cell decomposition exactly when the projections of its members, forgetting coordinate `0`, form a
cell decomposition of `Rⁿ`, and over each projection `C` the members of `𝒟` lying over `C` are the
graphs and bands of a definable stack over `C`. -/
theorem isCellDecomposition_succ_iff_exists_isDefinableStack :
    S.IsCellDecomposition (n + 1) 𝒟 ↔ S.IsCellDecomposition n (image Fin.tail '' 𝒟) ∧
      ∀ C ∈ image Fin.tail '' 𝒟, ∃ (k : ℕ) (θ : Fin k → (Fin n → R) → R),
        S.IsDefinableStack C θ ∧
          {E ∈ 𝒟 | Fin.tail '' E = C} = stackCells C fun i => C.domRestrict (θ i) := by
  refine ⟨fun h => ⟨h.image_tail, fun C => h.exists_isDefinableStack⟩, fun ⟨h, hstack⟩ => ?_⟩
  -- If `R` is empty, then so is `𝒟`, and `n` is positive.
  rcases isEmpty_or_nonempty R with hR | hR
  · have h𝒟 : 𝒟 = ∅ := eq_empty_of_forall_notMem fun E hE =>
      (h.nonempty (mem_image_of_mem _ hE)).of_image.elim fun x _ => hR.false (x 0)
    subst h𝒟
    exact isCellDecomposition_succ_iff.2 ⟨finite_empty,
      ⟨notMem_empty _, fun x => (hR.false (x 0)).elim⟩, fun E hE => hE.elim, h⟩
  choose! k θ hθ h𝒟 using hstack
  convert h.biUnion_stackCells hθ using 1
  rw [← iUnion₂_congr h𝒟]
  ext E
  simp only [mem_iUnion₂, mem_ofPred_eq, exists_prop]
  exact ⟨fun hE => ⟨_, mem_image_of_mem _ hE, hE, rfl⟩, fun ⟨_, _, hE, _⟩ => hE⟩

end TauCeti.OMinimalStructure
