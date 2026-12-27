/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Setoid.Partition
public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.ModelTheory.OMinimal.Cell.Basic
import Mathlib.Order.Fin.Tuple
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Set.Lattice
import TauCeti.Geometry.RealAlgebraic.Stack.Band
import TauCeti.Topology.LocallyClosed

/-!
# Cell decompositions of an o-minimal structure

Let `S` be an o-minimal structure on `R`. A *cell decomposition* of `Rⁿ⁺¹` is a finite partition of
`Rⁿ⁺¹` into cells of `S` whose projections, forgetting coordinate `0`, form a cell decomposition of
`Rⁿ`; the decomposition of `R⁰` is `{R⁰}`. So the cells of a decomposition are arranged in cylinders
over the cells of the decomposition one dimension below.

A *definable stack* over `C ⊆ Rⁿ` consists of finitely many continuous definable functions
`θ₀ < ⋯ < θₖ₋₁` on `C`. Its `k` graphs cut the cylinder over `C` into `k + 1` bands: those between
consecutive graphs, the one below `θ₀` and the one above `θₖ₋₁`. For `k = 0` the only band is the
whole cylinder. If `R` is a nonempty dense linear order without endpoints, then the graphs and bands
of definable stacks, one over each cell of a decomposition of `Rⁿ`, form a decomposition of `Rⁿ⁺¹`
(`TauCeti.OMinimalStructure.IsCellDecomposition.biUnion_stackCells`). The cell decomposition
theorem is proved by constructing decompositions in this way.

## Main definitions

* `TauCeti.OMinimalStructure.IsCellDecomposition`: cell decompositions of `Rⁿ`.
* `TauCeti.OMinimalStructure.IsDefinableStack`: finitely many continuous definable functions on a
  subset of `Rⁿ`, strictly ordered at each point.

## Main results

* `TauCeti.OMinimalStructure.IsCellDecomposition.finite`,
  `TauCeti.OMinimalStructure.IsCellDecomposition.isPartition`,
  `TauCeti.OMinimalStructure.IsCellDecomposition.exists_isCell`: a cell decomposition is a finite
  partition into cells.
* `TauCeti.OMinimalStructure.IsCellDecomposition.sUnion_sep_subset`: a set that contains or misses
  each cell of a decomposition is the union of the cells it contains. So it is definable
  (`TauCeti.OMinimalStructure.IsCellDecomposition.definable_of_subset_or_disjoint`).
* `TauCeti.OMinimalStructure.IsCellDecomposition.exists_mem_and_image_tail_eq`: each point over a
  cell `C` of the projected decomposition lies in a cell whose projection is `C`.
* `TauCeti.OMinimalStructure.IsCellDecomposition.image_comp_addNat`: the projections of the cells of
  a decomposition of `Rᵐ⁺ⁿ` to the last `m` coordinates form a decomposition of `Rᵐ`.
* `TauCeti.OMinimalStructure.IsCellDecomposition.exists_isCell_inter_nonempty`: a nonempty open
  subset of `Rⁿ` meets a cell of dimension `n` of each decomposition.
* `TauCeti.OMinimalStructure.IsDefinableStack.isCell_image_cylinder_sectionSet`,
  `TauCeti.OMinimalStructure.IsDefinableStack.isCell_image_cylinder_sectorSet`: over a cell of
  dimension `d`, the graphs of a definable stack are cells of dimension `d` and its bands are cells
  of dimension `d + 1`.
* `TauCeti.OMinimalStructure.IsCellDecomposition.biUnion_stackCells`: the graphs and bands of
  definable stacks over the cells of a decomposition of `Rⁿ` form a decomposition of `Rⁿ⁺¹`.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 3, §2.
-/

public section

open Set

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] {S : OMinimalStructure R} {n d k : ℕ}

/-- `S.IsCellDecomposition n 𝒟` says that the set `𝒟` of subsets of `Rⁿ` is a **cell decomposition**
of `Rⁿ` (van den Dries, Chapter 3, (2.10)). -/
inductive IsCellDecomposition (S : OMinimalStructure R) :
    (n : ℕ) → Set (Set (Fin n → R)) → Prop
  /-- The one-point space `R⁰` has the cell decomposition `{R⁰}`. -/
  | zero : IsCellDecomposition S 0 {univ}
  /-- A finite partition of `Rⁿ⁺¹` into cells whose images under `Fin.tail` form a cell
  decomposition of `Rⁿ` is a cell decomposition. -/
  | succ {n : ℕ} {𝒟 : Set (Set (Fin (n + 1) → R))} :
      𝒟.Finite → Setoid.IsPartition 𝒟 → (∀ C ∈ 𝒟, ∃ d, IsCell S (n + 1) d C) →
      IsCellDecomposition S n (image Fin.tail '' 𝒟) → IsCellDecomposition S (n + 1) 𝒟

/-- The only cell decomposition of `R⁰` is `{R⁰}`. -/
@[simp]
theorem isCellDecomposition_zero_iff {𝒟 : Set (Set (Fin 0 → R))} :
    S.IsCellDecomposition 0 𝒟 ↔ 𝒟 = {univ} :=
  ⟨by rintro ⟨⟩; rfl, by rintro rfl; exact .zero⟩

/-- A cell decomposition of `Rⁿ⁺¹` is a finite partition into cells whose projections form a cell
decomposition of `Rⁿ`. -/
theorem isCellDecomposition_succ_iff {𝒟 : Set (Set (Fin (n + 1) → R))} :
    S.IsCellDecomposition (n + 1) 𝒟 ↔ 𝒟.Finite ∧ Setoid.IsPartition 𝒟 ∧
      (∀ C ∈ 𝒟, ∃ d, S.IsCell (n + 1) d C) ∧ S.IsCellDecomposition n (image Fin.tail '' 𝒟) :=
  ⟨by rintro ⟨⟩; exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩, fun h => .succ h.1 h.2.1 h.2.2.1 h.2.2.2⟩

namespace IsCellDecomposition

variable {𝒟 : Set (Set (Fin n → R))}

/-- A cell decomposition has finitely many cells. -/
theorem finite (h : S.IsCellDecomposition n 𝒟) : 𝒟.Finite := by
  cases h with
  | zero => exact finite_singleton _
  | succ h => exact h

/-- The cells of a cell decomposition of `Rⁿ` partition `Rⁿ`. -/
theorem isPartition (h : S.IsCellDecomposition n 𝒟) : Setoid.IsPartition 𝒟 := by
  cases h with
  | zero =>
    exact ⟨fun h => empty_ne_univ (mem_singleton_iff.1 h), fun a => ⟨univ, by simp, by simp⟩⟩
  | succ _ h => exact h

/-- The members of a cell decomposition are cells. -/
theorem exists_isCell (h : S.IsCellDecomposition n 𝒟) {C : Set (Fin n → R)} (hC : C ∈ 𝒟) :
    ∃ d, S.IsCell n d C := by
  cases h with
  | zero => exact ⟨0, mem_singleton_iff.1 hC ▸ .zero⟩
  | succ _ _ h => exact h C hC

/-- The members of a cell decomposition are definable. -/
theorem definable (h : S.IsCellDecomposition n 𝒟) {C : Set (Fin n → R)} (hC : C ∈ 𝒟) :
    S.Definable n C :=
  (h.exists_isCell hC).elim fun _ => IsCell.definable

/-- The members of a cell decomposition are nonempty. -/
theorem nonempty (h : S.IsCellDecomposition n 𝒟) {C : Set (Fin n → R)} (hC : C ∈ 𝒟) :
    C.Nonempty :=
  Setoid.nonempty_of_mem_partition h.isPartition hC

/-- Every point lies in a member of a cell decomposition. -/
theorem exists_mem (h : S.IsCellDecomposition n 𝒟) (x : Fin n → R) : ∃ C ∈ 𝒟, x ∈ C :=
  mem_sUnion.1 (h.isPartition.sUnion_eq_univ ▸ mem_univ x)

/-- A set that contains or misses each cell of a cell decomposition is the union of the cells it
contains. -/
theorem sUnion_sep_subset (h : S.IsCellDecomposition n 𝒟) {s : Set (Fin n → R)}
    (hs : ∀ C ∈ 𝒟, C ⊆ s ∨ Disjoint C s) : ⋃₀ {C ∈ 𝒟 | C ⊆ s} = s := by
  rw [sUnion_sep_subset_eq_inter hs, h.isPartition.sUnion_eq_univ, inter_univ]

/-- A set that contains or misses each cell of a cell decomposition is definable. -/
theorem definable_of_subset_or_disjoint (h : S.IsCellDecomposition n 𝒟) {s : Set (Fin n → R)}
    (hs : ∀ C ∈ 𝒟, C ⊆ s ∨ Disjoint C s) : S.Definable n s := by
  rw [← h.sUnion_sep_subset hs, sUnion_eq_biUnion]
  exact Definable.biUnion (h.finite.subset (sep_subset _ _)) fun C hC => h.definable hC.1

/-- The projections of the cells of a cell decomposition of `Rⁿ⁺¹` form a cell decomposition of
`Rⁿ`. -/
theorem image_tail {𝒟 : Set (Set (Fin (n + 1) → R))} (h : S.IsCellDecomposition (n + 1) 𝒟) :
    S.IsCellDecomposition n (image Fin.tail '' 𝒟) :=
  (isCellDecomposition_succ_iff.1 h).2.2.2

/-- Each point over a cell `C` of the projected decomposition lies in a cell whose projection is
`C`. -/
theorem exists_mem_and_image_tail_eq {𝒟 : Set (Set (Fin (n + 1) → R))}
    (h : S.IsCellDecomposition (n + 1) 𝒟) {C : Set (Fin n → R)} (hC : C ∈ image Fin.tail '' 𝒟)
    {x : Fin (n + 1) → R} (hx : Fin.tail x ∈ C) : ∃ E ∈ 𝒟, x ∈ E ∧ Fin.tail '' E = C := by
  obtain ⟨E, hE, hxE⟩ := h.exists_mem x
  exact ⟨E, hE, hxE, h.image_tail.isPartition.pairwiseDisjoint.elim (mem_image_of_mem _ hE) hC
    (not_disjoint_iff.2 ⟨_, mem_image_of_mem _ hxE, hx⟩)⟩

/-- The projections of the cells of a cell decomposition of `Rᵐ⁺ⁿ` to the last `m` coordinates form
a cell decomposition of `Rᵐ`. -/
theorem image_comp_addNat {m n : ℕ} {𝒟 : Set (Set (Fin (m + n) → R))}
    (h : S.IsCellDecomposition (m + n) 𝒟) :
    S.IsCellDecomposition m (image (fun x => x ∘ (Fin.addNat · n)) '' 𝒟) := by
  induction n with
  | zero => simpa [Function.comp_def] using h
  | succ n ih =>
    convert ih (image_tail h) using 1
    rw [image_image]
    exact image_congr fun C _ => image_comp_addNat_succ C

/-- A nonempty open subset of `Rⁿ` meets a cell of dimension `n` of each cell decomposition. -/
theorem exists_isCell_inter_nonempty [DenselyOrdered R] [NoMinOrder R] [OrderTopology R]
    (h : S.IsCellDecomposition n 𝒟) {U : Set (Fin n → R)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ C ∈ 𝒟, S.IsCell n n C ∧ (U ∩ C).Nonempty := by
  -- The other cells are nowhere dense, so their union does not contain `U`.
  have hN : IsNowhereDense (⋃ C ∈ {C ∈ 𝒟 | ¬ S.IsCell n n C}, C) := by
    rw [← (h.finite.subset (sep_subset _ _)).coe_toFinset]
    refine IsNowhereDense.biUnion fun C hC => ?_
    obtain ⟨hC, hCn⟩ := (Set.Finite.mem_toFinset _).1 hC
    obtain ⟨d, hd⟩ := h.exists_isCell hC
    have hdn : d < n := hd.dim_le.lt_of_ne fun hdn => hCn (hdn ▸ hd)
    have : Nonempty R := ⟨hne.some ⟨0, d.zero_le.trans_lt hdn⟩⟩
    exact hd.isNowhereDense hdn
  obtain ⟨x, hxU, hx⟩ := hN.exists_mem_notMem hU hne
  obtain ⟨C, hC, hxC⟩ := h.exists_mem x
  exact ⟨C, hC, by_contra fun hCn => hx (mem_biUnion (x := C) ⟨hC, hCn⟩ hxC), x, hxU, hxC⟩

end IsCellDecomposition

/-- `S.IsDefinableStack C θ` says that `θ₀, …, θₖ₋₁` are continuous definable functions on `C ⊆ Rⁿ`
with `θ₀ < ⋯ < θₖ₋₁` at each point of `C`. The members of `TauCeti.stackCells` over `C` are their
`k` graphs and the `k + 1` bands these cut out: those between consecutive graphs, the one below `θ₀`
and the one above `θₖ₋₁` (the whole cylinder over `C` when `k = 0`). -/
structure IsDefinableStack (S : OMinimalStructure R) (C : Set (Fin n → R))
    (θ : Fin k → (Fin n → R) → R) : Prop where
  /-- Each function of the stack is definable on `C`. -/
  definableFunOn : ∀ i, S.DefinableFunOn (θ i) C
  /-- Each function of the stack is continuous on `C`. -/
  continuousOn : ∀ i, ContinuousOn (θ i) C
  /-- The functions of the stack are strictly ordered at each point of `C`. -/
  strictMono : ∀ x ∈ C, StrictMono fun i => θ i x

namespace IsDefinableStack

variable {C D : Set (Fin n → R)} {θ : Fin k → (Fin n → R) → R}

/-- A definable stack over `C` restricts to a definable stack over each definable subset. -/
theorem mono (h : S.IsDefinableStack C θ) (hD : S.Definable n D) (hDC : D ⊆ C) :
    S.IsDefinableStack D θ :=
  ⟨fun i => (h.definableFunOn i).mono hD hDC, fun i => (h.continuousOn i).mono hDC,
    fun x hx => h.strictMono x (hDC hx)⟩

/-- The stack with no functions is a definable stack. -/
theorem of_fin_zero (θ : Fin 0 → (Fin n → R) → R) : S.IsDefinableStack C θ :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩

/-- A continuous definable function below all functions of a definable stack extends the stack. -/
theorem finCons (h : S.IsDefinableStack C θ) {f : (Fin n → R) → R} (hf : S.DefinableFunOn f C)
    (hfc : ContinuousOn f C) (hlt : ∀ x ∈ C, ∀ i, f x < θ i x) :
    S.IsDefinableStack C (Fin.cons f θ : Fin (k + 1) → (Fin n → R) → R) where
  definableFunOn := by simpa [Fin.forall_fin_succ] using ⟨hf, h.definableFunOn⟩
  continuousOn := by simpa [Fin.forall_fin_succ] using ⟨hfc, h.continuousOn⟩
  strictMono x hx := by
    rw [← Function.comp_def fun g : (Fin n → R) → R => g x, Fin.comp_cons]
    exact Fin.strictMono_cons.2 ⟨hlt x hx, h.strictMono x hx⟩

/-- The graphs of a definable stack over a cell of dimension `d` are cells of dimension `d`. -/
theorem isCell_image_cylinder_sectionSet (h : S.IsDefinableStack C θ) (hC : S.IsCell n d C)
    (i : Fin k) :
    S.IsCell (n + 1) d (cylinder C '' sectionSet (fun i => C.domRestrict (θ i)) i) := by
  rw [image_cylinder_sectionSet_domRestrict]
  exact hC.graph _ (h.definableFunOn i) (h.continuousOn i)

/-- The bands of a definable stack over a cell of dimension `d` are cells of dimension `d + 1`. -/
theorem isCell_image_cylinder_sectorSet (h : S.IsDefinableStack C θ) (hC : S.IsCell n d C)
    (j : Fin (k + 1)) :
    S.IsCell (n + 1) (d + 1) (cylinder C '' sectorSet (fun i => C.domRestrict (θ i)) j) := by
  obtain ⟨l, hl⟩ : ∃ l : Option ((Fin n → R) → R), ∀ f, f ∈ l ↔ ∃ i, i.succ = j ∧ θ i = f := by
    cases j using Fin.cases with
    | zero => exact ⟨none, by simp⟩
    | succ i => exact ⟨some (θ i), by simp⟩
  obtain ⟨u, hu⟩ : ∃ u : Option ((Fin n → R) → R),
      ∀ f, f ∈ u ↔ ∃ i, i.castSucc = j ∧ θ i = f := by
    cases j using Fin.lastCases with
    | last => exact ⟨none, by simp⟩
    | cast i => exact ⟨some (θ i), by simp⟩
  convert hC.band l u ?_ ?_ ?_ using 1
  · ext x
    rw [mem_image_cylinder]
    have hm (x : C) : Monotone fun i => C.domRestrict (θ i) x :=
      (h.strictMono x x.property).monotone
    simp only [hl, hu]
    refine ⟨fun ⟨hx, hz⟩ => ?_, fun ⟨hx, h₁, h₂⟩ =>
      ⟨hx, (mem_sectorSet_iff_of_monotone hm).2 ⟨by simpa using h₁, by simpa using h₂⟩⟩⟩
    rw [mem_sectorSet_iff_of_monotone hm] at hz
    exact ⟨hx, by simpa using hz.1, by simpa using hz.2⟩
  · simp only [hl]
    rintro _ ⟨i, -, rfl⟩
    exact ⟨h.definableFunOn i, h.continuousOn i⟩
  · simp only [hu]
    rintro _ ⟨i, -, rfl⟩
    exact ⟨h.definableFunOn i, h.continuousOn i⟩
  · simp only [hl, hu]
    rintro _ ⟨i, rfl, rfl⟩ _ ⟨i', hi', rfl⟩ y hy
    exact h.strictMono y hy (Fin.castSucc_lt_castSucc_iff.1 (hi' ▸ i.castSucc_lt_succ))

/-- The graphs and bands of a definable stack over a cell are cells. -/
theorem exists_isCell (h : S.IsDefinableStack C θ) (hC : S.IsCell n d C)
    {E : Set (Fin (n + 1) → R)} (hE : E ∈ stackCells C fun i => C.domRestrict (θ i)) :
    ∃ e, S.IsCell (n + 1) e E := by
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := mem_stackCells.1 hE
  exacts [⟨d, h.isCell_image_cylinder_sectionSet hC i⟩,
    ⟨d + 1, h.isCell_image_cylinder_sectorSet hC j⟩]

end IsDefinableStack

/-- The graphs and bands of definable stacks over the cells of a cell decomposition of `Rⁿ` form a
cell decomposition of `Rⁿ⁺¹`. -/
theorem IsCellDecomposition.biUnion_stackCells [Nonempty R] [DenselyOrdered R] [NoMinOrder R]
    [NoMaxOrder R] {𝒟 : Set (Set (Fin n → R))} (h : S.IsCellDecomposition n 𝒟)
    {k : Set (Fin n → R) → ℕ} {θ : ∀ C : Set (Fin n → R), Fin (k C) → (Fin n → R) → R}
    (hθ : ∀ C ∈ 𝒟, S.IsDefinableStack C (θ C)) :
    S.IsCellDecomposition (n + 1) (⋃ C ∈ 𝒟, stackCells C fun i => C.domRestrict (θ C i)) := by
  have hmono (C) (hC : C ∈ 𝒟) (x : C) : StrictMono fun i => C.domRestrict (θ C i) x :=
    (hθ C hC).strictMono x x.property
  refine .succ (h.finite.biUnion fun C _ => finite_stackCells _ _)
    (isPartition_biUnion_stackCells h.isPartition hmono) (fun E hE => ?_) ?_
  · obtain ⟨C, hC, hE⟩ := mem_iUnion₂.1 hE
    obtain ⟨d, hd⟩ := h.exists_isCell hC
    exact (hθ C hC).exists_isCell hd hE
  · rwa [image_image_tail_iUnion_stackCells hmono]

end TauCeti.OMinimalStructure
