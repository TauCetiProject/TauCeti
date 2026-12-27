/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic
public import TauCeti.ModelTheory.OMinimal.Cell.Decomposition.Basic
import TauCeti.Data.Set.Pairwise
import TauCeti.Geometry.RealAlgebraic.Stack.Band
import TauCeti.ModelTheory.OMinimal.Cell.Connected
import TauCeti.Topology.Order.FiniteFamily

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
between two consecutive ones. Conversely the region between two consecutive graphs is definably
connected and covered by the bands, which are open in the cylinder, so it lies in one of them.

## Main results

* `TauCeti.OMinimalStructure.IsCellDecomposition.exists_isDefinableStack`: the cells of a
  decomposition of `Rⁿ⁺¹` over a cell `C` of `Rⁿ` are the graphs and bands of a definable stack over
  `C`.
* `TauCeti.OMinimalStructure.isCellDecomposition_succ_iff_exists_isDefinableStack`: this property,
  together with the projections being a decomposition of `Rⁿ`, characterizes cell decompositions.
* `TauCeti.OMinimalStructure.IsCell.exists_subset_image_cylinder_sectorSet`: a cell over `C` that
  misses the graphs of a definable stack over `C` lies in one of its bands.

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
  let Γ (f : (Fin n → R) → R) := {x : Fin (n + 1) → R | Fin.tail x ∈ C ∧ x 0 = f (Fin.tail x)}
  let F := {f | S.DefinableFunOn f C ∧ ContinuousOn f C ∧ Γ f ∈ 𝒟}
  have hΓ {f g} (hfg : EqOn f g C) : Γ f = Γ g := by
    ext x
    exact and_congr_right fun hx => by rw [hfg hx]
  -- There are finitely many such functions, since a graph over `C` determines its function on `C`.
  have hfin : (C.domRestrict '' F).Finite := by
    refine h.finite.of_surjOn (fun E x => Classical.epsilon fun t => Fin.cons t x.val ∈ E) ?_
    rintro _ ⟨f, ⟨-, -, hf⟩, rfl⟩
    refine ⟨Γ f, hf, funext fun x => ?_⟩
    have hx := Classical.epsilon_spec (p := fun t => (Fin.cons t x.val : Fin (n + 1) → R) ∈ Γ f)
      ⟨f x, by simp [Γ]⟩
    simpa [Γ] using hx.2
  -- Distinct graphs are disjoint, so the functions are ordered in the same way everywhere on `C`.
  have hpair : (C.domRestrict '' F).Pairwise fun f g => (∀ x, f x < g x) ∨ ∀ x, g x < f x := by
    rintro _ ⟨f, ⟨hf, hfc, hf𝒟⟩, rfl⟩ _ ⟨g, ⟨hg, hgc, hg𝒟⟩, rfl⟩ hne
    have hlt := hd.forall_lt_or_forall_lt hf hfc hg hgc fun x hx hfg => hne <| by
      have hΓfg : Γ f = Γ g := h.isPartition.pairwiseDisjoint.elim hf𝒟 hg𝒟 <|
        not_disjoint_iff.2 ⟨Fin.cons (f x) x, by simp [Γ, hx], by simp [Γ, hx, hfg]⟩
      funext y
      have hy : (Fin.cons (f y) y.val : Fin (n + 1) → R) ∈ Γ g := hΓfg ▸ by simp [Γ]
      simpa [Γ] using hy
    simpa using hlt
  obtain ⟨k, θ', hθ', hmono⟩ := exists_strictMono_range_eq_of_pairwise hfin hpair
  choose θ hθF hθ using fun i => hθ'.subset (mem_range_self i)
  refine ⟨k, θ, ⟨fun i => (hθF i).1, fun i => (hθF i).2.1, fun x hx => ?_⟩, fun f hf hfc =>
    ⟨fun hf𝒟 => ?_, fun ⟨i, hi⟩ => (hΓ hi).subst (motive := (· ∈ 𝒟)) (hθF i).2.2⟩⟩
  · simpa [← hθ] using hmono ⟨x, hx⟩
  · obtain ⟨i, hi⟩ := hθ'.superset ⟨f, ⟨hf, hfc, hf𝒟⟩, rfl⟩
    exact ⟨i, fun x hx => congrFun ((hθ i).trans hi) ⟨x, hx⟩⟩

/-- A cell of `Rⁿ⁺¹` is a graph over its projection or the image of an open subset of the cylinder
over its projection. -/
private theorem IsCell.exists_eq_graph_or_exists_isOpen {d : ℕ} {E : Set (Fin (n + 1) → R)}
    (hE : S.IsCell (n + 1) d E) (hEC : Fin.tail '' E = C) :
    (∃ f, S.DefinableFunOn f C ∧ ContinuousOn f C ∧
      E = {x : Fin (n + 1) → R | Fin.tail x ∈ C ∧ x 0 = f (Fin.tail x)}) ∨
      ∃ A : Set (C × R), IsOpen A ∧ E = cylinder C '' A := by
  obtain rfl | ⟨x, -⟩ := E.eq_empty_or_nonempty
  · exact .inr ⟨∅, isOpen_empty, (image_empty _).symm⟩
  have : Nonempty R := ⟨x 0⟩
  obtain ⟨D, f, -, hf, hfc, rfl⟩ | ⟨e, D, l, u, -, -, hl, hu, hlu, rfl⟩ := isCell_succ_iff.1 hE
  · rw [image_tail_graph] at hEC
    subst hEC
    exact .inl ⟨f, hf, hfc, rfl⟩
  · rw [image_tail_band _ hlu] at hEC
    subst hEC
    obtain ⟨k, θ, j, hθ, -, h⟩ := exists_continuous_setOf_band_eq_image_cylinder_sectorSet _
      (fun f hf => (hl f hf).2) (fun g hg => (hu g hg).2) hlu
    exact .inr ⟨_, isOpen_sectorSet hθ j, h⟩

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
    refine (he.exists_eq_graph_or_exists_isOpen hEC).imp_left ?_
    rintro ⟨f, hf, hfc, rfl⟩
    obtain ⟨i, hi⟩ := (hgraph f hf hfc).1 hE
    refine ⟨i, ?_⟩
    rw [image_cylinder_sectionSet_domRestrict]
    ext x
    exact and_congr_right fun hx => by rw [hi hx]

/-- A cell of `Rⁿ⁺¹` lying over a set `C` and missing every graph of a definable stack over `C` lies
in a single band of the stack. -/
theorem IsCell.exists_subset_image_cylinder_sectorSet {d k : ℕ} {E : Set (Fin (n + 1) → R)}
    (hE : S.IsCell (n + 1) d E) {θ : Fin k → (Fin n → R) → R} (hθ : S.IsDefinableStack C θ)
    (hEC : E ⊆ Fin.tail ⁻¹' C)
    (hdisj : ∀ i, Disjoint (cylinder C '' sectionSet (fun i => C.domRestrict (θ i)) i) E) :
    ∃ j, E ⊆ cylinder C '' sectorSet (fun i => C.domRestrict (θ i)) j := by
  obtain rfl | ⟨x, hx⟩ := E.eq_empty_or_nonempty
  · exact ⟨0, empty_subset _⟩
  have : Nonempty R := ⟨x 0⟩
  -- Over the projection `D` of `E`, which is a cell, the bands of the stack are cells.
  obtain ⟨e, hD, -⟩ := hE.exists_image_tail
  have hDC : Fin.tail '' E ⊆ C := image_subset_iff.2 hEC
  have hED : E ⊆ Fin.tail ⁻¹' (Fin.tail '' E) := subset_preimage_image _ _
  have hθD := hθ.mono hD.definable hDC
  have hcov : E ⊆ ⋃ j, cylinder (Fin.tail '' E) ''
      sectorSet (fun i => (Fin.tail '' E).domRestrict (θ i)) j := fun x hx => by
    obtain ⟨B, hB, hxB⟩ :=
      (sUnion_stackCells fun x : C => (hθ.strictMono x x.property).monotone).superset (hEC hx)
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := mem_stackCells.1 hB
    · exact (disjoint_left.1 (hdisj i) hxB hx).elim
    · exact mem_iUnion.2 ⟨j, (image_cylinder_sectorSet_inclusion hDC _ j).superset ⟨hxB, hED hx⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
  refine ⟨j, (hE.subset_of_subset_iUnion (fun j => ?_) (fun j j' hj => ?_) hcov
    (hθD.isCell_image_cylinder_sectorSet hD j).definable ⟨x, hx, hj⟩).trans
    ((image_cylinder_sectorSet_inclusion hDC (fun i => C.domRestrict (θ i)) j).trans_subset
      inter_subset_left)⟩
  · exact isOpen_preimage_val_image_cylinder
      (isOpen_sectorSet (fun i => (hθD.continuousOn i).domRestrict) j) hED
  · exact (disjoint_image_iff cylinder_injective).2 (pairwise_disjoint_sectorSet _ hj)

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
    obtain ⟨j, hj⟩ := he.exists_subset_image_cylinder_sectorSet hθ
      (image_subset_iff.1 hE.2.subset) fun i => hdisj (hsec i) hE.1 fun hi => hES ⟨i, hi⟩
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
      (fun E E' hE => hdisj E.property.1 E'.property.1 (Subtype.coe_injective.ne hE))
      hcov (h.definable E.property.1) ⟨x, hx, hxE⟩⟩
    obtain ⟨A, hA, hEA⟩ := (hopen E E.property.1 E.property.2.1).resolve_left E.property.2.2
    rw [hEA]
    exact isOpen_preimage_val_image_cylinder hA hjC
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
