/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.Triadic.Basic
public import TauCeti.Combinatorics.Hypergraph.Colored.Counting
public import TauCeti.Combinatorics.Hypergraph.PairColor.Density
public import TauCeti.Combinatorics.Hypergraph.Polyad.Density
public import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Order.Partition.Pi
import TauCeti.Order.Hom.PowersetCard
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Placements of colored patterns into triadic complexes

Fix a triadic complex `C` on `V` and a colored three-uniform pattern `F` on `Fin F.k`. To predict
the number of induced copies of `F` in a coloring of the triples of `V`, an induced copy is
recorded by the data it determines in `C`:

* a placement `φ : PatternPlacement3 C F`, assigning to each pattern vertex a vertex cell of `C`
  (cells may repeat);
* a route `ψ : PairColorPlacement3 φ`, assigning to each canonically oriented pattern pair
  `i < j` a pair color of `C`, such that for every pattern triple `i < j < l` the induced polyad
  `ψ.polyad i j l` is one of the selected polyads of `C`.

`placementInjectionCount φ` counts the injections of the pattern vertices respecting the assigned
cells. Since vertex cells are disjoint, it is the product over the cells `A` of the falling
factorials `(#A).descFactorial m_A`, where `m_A` is the number of pattern vertices assigned to
`A`; for a transversal placement, with pairwise distinct cells, it is the product of the cell
sizes.

`H.placedInducedCopyCount φ ψ` counts the labelled induced copies of `F` in `H` that realize the
placement `φ` and the route `ψ`. When the selected polyads of `C` decompose the injective triples,
every induced copy realizes exactly one placement and route, so these placed counts sum to the
induced count `H.inducedCopyCount F`.

`H.expectedInducedCountAt φ ψ` is the corresponding prediction: the injection count, times the
pair-color density of every canonical pattern pair over its assigned cells, times the relative
density over the induced polyad of the pattern color of every canonical pattern triple. Its sum
over all placements and routes is the prediction `H.expectedInducedCount C F` of the induced
count which an induced counting lemma compares with `H.inducedCopyCount F`.

## Main definitions

* `TauCeti.PatternPlacement3`: an assignment of the pattern vertices to vertex cells.
* `TauCeti.PatternPlacement3.equivFun`: placements are the maps from the pattern vertices to the
  vertex cells.
* `TauCeti.PairColorPlacement3`: a route, assigning pair colors to canonical pattern pairs.
* `TauCeti.placementInjectionCount`: the number of cell-respecting injections of a placement.
* `TauCeti.Colored3Graph.placedInducedCopyCount`: the induced copies realizing a placement and a
  route.
* `TauCeti.Colored3Graph.expectedInducedCountAt`, `TauCeti.Colored3Graph.expectedInducedCount`:
  the local and global predictions of the induced count.

## Main results

* `TauCeti.placementInjectionCount_eq_prod_descFactorial`: the injection count is a product of
  falling factorials of the cell sizes.
* `TauCeti.placementInjectionCount_eq_prod_of_transversal`: at a transversal placement it is the
  product of the cell sizes.
* `TauCeti.PatternPlacement3.sum_prod_card_vertexCell`: the cell-size products of all placements
  add up to `|V| ^ F.k`.
* `TauCeti.sum_placementInjectionCount`: the injection counts of all placements add up to
  `(|V|)_k`.
* `TauCeti.PairColorPlacement3.card_le_pairColorCount_pow`: a placement has at most
  `m ^ (F.k.choose 2)` routes, where `m` is the number of pair colors.
* `TauCeti.PairColorPlacement3.sigma_ext`: a placement with a route is determined by its cells
  and its pair colors.
* `TauCeti.Colored3Graph.pairwiseDisjoint_placedInducedCopies`: distinct placements and routes
  are realized by disjoint sets of induced copies.
* `TauCeti.Colored3Graph.inducedCopyCount_eq_sum_placedInducedCopyCount`: over a polyad
  decomposition, the induced count is the sum of the placed counts.
* `TauCeti.Colored3Graph.expectedInducedCountAt_nonneg`,
  `TauCeti.Colored3Graph.expectedInducedCountAt_le_placementInjectionCount`: the local prediction
  lies between zero and the injection count.
* `TauCeti.Colored3Graph.sum_expectedInducedCountAt_le_placementInjectionCount`: the predictions
  over the routes of a placement add up to at most its injection count.
* `TauCeti.Colored3Graph.expectedInducedCount_le_pow_mul_descFactorial`: if the pattern colors
  have relative density at most `ρ` over every selected polyad, the prediction is at most
  `ρ ^ k.choose 3 * (|V|)_k`.

## References

* B. Nagle, V. Rödl and M. Schacht, *The counting lemma for regular k-uniform hypergraphs*,
  Random Structures Algorithms 28 (2006).
* V. Rödl and M. Schacht, *Regular partitions of hypergraphs: counting lemmas*,
  Combin. Probab. Comput. 16 (2007).
-/

public section

open Finset Function

namespace TauCeti

variable {κ V : Type*} [Fintype V] [DecidableEq V]

/-! ### Placements -/

/-- A placement of the vertices of a pattern `F` into the vertex cells of a triadic complex `C`.
Distinct pattern vertices may be assigned the same cell. -/
@[ext]
structure PatternPlacement3 (C : TriadicComplex3 V) (F : FiniteColored3Pattern κ) where
  /-- The vertex cell assigned to each pattern vertex. -/
  vertexCell : Fin F.k → Finset V
  /-- Every assigned cell is a vertex cell of the complex. -/
  vertexCell_mem : ∀ i, vertexCell i ∈ C.skeleton.vertexPart.parts

namespace PatternPlacement3

variable {C : TriadicComplex3 V} {F : FiniteColored3Pattern κ}

/-- There are finitely many placements of a pattern, as they are determined by their cell
assignments. -/
instance : Fintype (PatternPlacement3 C F) :=
  Fintype.ofEquiv {c : Fin F.k → Finset V // ∀ i, c i ∈ C.skeleton.vertexPart.parts}
    { toFun c := ⟨c.val, c.property⟩
      invFun φ := ⟨φ.vertexCell, φ.vertexCell_mem⟩ }

/-- A placement is transversal when it assigns pairwise distinct cells. -/
def Transversal (φ : PatternPlacement3 C F) : Prop :=
  Injective φ.vertexCell

/-- Unfolded form of `PatternPlacement3.Transversal`. -/
theorem transversal_iff (φ : PatternPlacement3 C F) : φ.Transversal ↔ Injective φ.vertexCell :=
  Iff.rfl

/-- A map sending every pattern vertex into its assigned cell determines the placement, since
the vertex cells are disjoint. -/
theorem eq_of_forall_mem {φ φ' : PatternPlacement3 C F} {g : Fin F.k → V}
    (h : ∀ i, g i ∈ φ.vertexCell i) (h' : ∀ i, g i ∈ φ'.vertexCell i) : φ = φ' :=
  PatternPlacement3.ext <| funext fun i ↦
    C.skeleton.vertexPart.eq_of_mem_parts (φ.vertexCell_mem i) (φ'.vertexCell_mem i) (h i) (h' i)

/-- A placement is the same as a map from the pattern vertices to the vertex cells. -/
def equivFun : PatternPlacement3 C F ≃ (Fin F.k → C.skeleton.vertexPart.parts) where
  toFun φ i := ⟨φ.vertexCell i, φ.vertexCell_mem i⟩
  invFun c := ⟨fun i ↦ c i, fun i ↦ (c i).property⟩

/-- The cell of a pattern vertex under `PatternPlacement3.equivFun` is its assigned cell. -/
@[simp]
theorem coe_equivFun_apply (φ : PatternPlacement3 C F) (i : Fin F.k) :
    (equivFun φ i : Finset V) = φ.vertexCell i :=
  (rfl)

/-- The placement of a map to the vertex cells assigns to each pattern vertex its image. -/
@[simp]
theorem equivFun_symm_apply_vertexCell (c : Fin F.k → C.skeleton.vertexPart.parts)
    (i : Fin F.k) : (equivFun.symm c).vertexCell i = c i :=
  (rfl)

/-- A placement is transversal exactly when its map to the vertex cells is injective. -/
@[simp]
theorem injective_equivFun_iff (φ : PatternPlacement3 C F) :
    Injective (equivFun φ) ↔ φ.Transversal := by
  rw [transversal_iff]
  exact ⟨fun h _ _ hij ↦ h (Subtype.ext hij), fun h _ _ hij ↦ h (congrArg Subtype.val hij)⟩

/-- The boxes of cells of the placements partition the maps `Fin F.k → V`, so their sizes add up
to `|V| ^ F.k`. -/
theorem sum_prod_card_vertexCell :
    ∑ φ : PatternPlacement3 C F, ∏ i, #(φ.vertexCell i) = Fintype.card V ^ F.k := by
  classical
  have h := C.skeleton.vertexPart.sum_card_filter_piFinset_parts (ι := Fin F.k) fun _ ↦ True
  simp only [filter_true, Fintype.card_piFinset, card_univ, prod_const, Fintype.card_fin] at h
  exact (Fintype.sum_equiv equivFun _ _ fun _ ↦ rfl).trans h

end PatternPlacement3

variable {C : TriadicComplex3 V} {F : FiniteColored3Pattern κ}

/-- The number of injections of the pattern vertices into `V` sending every pattern vertex into
its assigned cell. -/
noncomputable def placementInjectionCount (φ : PatternPlacement3 C F) : ℕ :=
  Nat.card {f : Fin F.k ↪ V // ∀ i, f i ∈ φ.vertexCell i}

/-- The injection count of a placement counts the cell-respecting injections. -/
theorem placementInjectionCount_def (φ : PatternPlacement3 C F) :
    placementInjectionCount φ = Nat.card {f : Fin F.k ↪ V // ∀ i, f i ∈ φ.vertexCell i} :=
  (rfl)

/-- **The falling-factorial formula.** The cell-respecting injections of a placement are counted
cell by cell: a cell `A` to which `m` pattern vertices are assigned contributes
`(#A).descFactorial m`, which vanishes when `A` has fewer than `m` vertices. Unused cells
contribute one. -/
theorem placementInjectionCount_eq_prod_descFactorial (φ : PatternPlacement3 C F) :
    placementInjectionCount φ = ∏ A ∈ C.skeleton.vertexPart.parts,
      (#A).descFactorial (occCount φ.vertexCell A) := by
  rw [placementInjectionCount_def]
  exact Nat.card_embedding_mem_eq_prod_descFactorial _ φ.vertexCell_mem
    C.skeleton.vertexPart.disjoint

/-- At a transversal placement, the injection count is the product of the assigned cell sizes. -/
theorem placementInjectionCount_eq_prod_of_transversal {φ : PatternPlacement3 C F}
    (hφ : φ.Transversal) : placementInjectionCount φ = ∏ i, #(φ.vertexCell i) := by
  rw [placementInjectionCount_def]
  exact Nat.card_embedding_mem_eq_prod_of_injective hφ φ.vertexCell_mem
    C.skeleton.vertexPart.disjoint

/-- The injection count never exceeds the product of the assigned cell sizes. -/
theorem placementInjectionCount_le_prod (φ : PatternPlacement3 C F) :
    placementInjectionCount φ ≤ ∏ i, #(φ.vertexCell i) := by
  rw [placementInjectionCount_def]
  exact Nat.card_embedding_mem_le_prod _

variable (C F) in
/-- The injection counts of all placements add up to the number `(|V|)_k` of injections of the
pattern vertices into `V`, since every injection sends each pattern vertex into exactly one
vertex cell. -/
theorem sum_placementInjectionCount :
    ∑ φ : PatternPlacement3 C F, placementInjectionCount φ =
      (Fintype.card V).descFactorial F.k := by
  classical
  -- The placement of an injection assigns to each pattern vertex the cell of its image.
  let cells (f : Fin F.k ↪ V) : PatternPlacement3 C F :=
    ⟨fun i ↦ C.skeleton.vertexPart.part (f i),
      fun _ ↦ C.skeleton.vertexPart.part_mem.2 (mem_univ _)⟩
  rw [← Fintype.card_fin F.k, ← Fintype.card_embedding_eq, ← card_univ,
    card_eq_sum_card_fiberwise (f := cells) (t := univ) fun _ _ ↦ mem_univ _]
  refine sum_congr rfl fun φ _ ↦ ?_
  rw [placementInjectionCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg card (filter_congr fun f _ ↦ ?_)
  rw [PatternPlacement3.ext_iff, funext_iff]
  exact forall_congr' fun i ↦ (C.skeleton.vertexPart.part_eq_iff_mem (φ.vertexCell_mem i)).symm

/-! ### Routes -/

/-- A route over a placement `φ`: a pair color of the complex for each canonically oriented
pattern pair `i < j`, such that for every pattern triple `i < j < l` the polyad formed by the
assigned cells and pair colors is a selected polyad of the complex. -/
@[ext]
structure PairColorPlacement3 (φ : PatternPlacement3 C F) where
  /-- The pair color assigned to each canonically oriented pattern pair. -/
  pairColor : {p : Fin F.k × Fin F.k // p.1 < p.2} → Fin C.pairColorCount
  /-- The polyad of every canonically ordered pattern triple is selected by the complex. -/
  ofData_mem : ∀ (i j l : Fin F.k) (hij : i < j) (hjl : j < l),
    Polyad3.ofData (φ.vertexCell i) (φ.vertexCell j) (φ.vertexCell l)
      (φ.vertexCell_mem i) (φ.vertexCell_mem j) (φ.vertexCell_mem l)
      (pairColor ⟨(i, j), hij⟩) (pairColor ⟨(i, l), hij.trans hjl⟩) (pairColor ⟨(j, l), hjl⟩)
      ∈ C.polyads

namespace PairColorPlacement3

variable {φ : PatternPlacement3 C F}

/-- There are finitely many routes over a placement. -/
noncomputable instance : Fintype (PairColorPlacement3 φ) :=
  Fintype.ofInjective _ fun _ _ ↦ PairColorPlacement3.ext

/-- A placement of a pattern on `k` vertices has at most `m ^ (k.choose 2)` routes, where `m` is
the number of pair colors, since a route is determined by its pair colors. -/
theorem card_le_pairColorCount_pow :
    Fintype.card (PairColorPlacement3 φ) ≤ C.pairColorCount ^ F.k.choose 2 := by
  classical
  calc Fintype.card (PairColorPlacement3 φ)
      ≤ Fintype.card ({p : Fin F.k × Fin F.k // p.1 < p.2} → Fin C.pairColorCount) :=
        Fintype.card_le_of_injective _ fun _ _ ↦ PairColorPlacement3.ext
    _ = C.pairColorCount ^ F.k.choose 2 := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype,
          Fintype.card_product_filter_lt, Fintype.card_fin]

/-- A map realizing the pair colors of two routes over the same placement determines the
route. -/
theorem eq_of_forall_colorOfPair_eq_some {ψ ψ' : PairColorPlacement3 φ} {g : Fin F.k → V}
    (h : ∀ p : {p : Fin F.k × Fin F.k // p.1 < p.2},
      C.skeleton.pairColors.colorOfPair (g p.val.1) (g p.val.2) = some (ψ.pairColor p))
    (h' : ∀ p : {p : Fin F.k × Fin F.k // p.1 < p.2},
      C.skeleton.pairColors.colorOfPair (g p.val.1) (g p.val.2) = some (ψ'.pairColor p)) :
    ψ = ψ' :=
  PairColorPlacement3.ext <| funext fun p ↦ Option.some_injective _ ((h p).symm.trans (h' p))

/-- A placement together with a route over it is determined by its cells and its pair
colors. -/
theorem sigma_ext {σ τ : Σ φ : PatternPlacement3 C F, PairColorPlacement3 φ}
    (h₁ : σ.1.vertexCell = τ.1.vertexCell) (h₂ : σ.2.pairColor = τ.2.pairColor) : σ = τ := by
  obtain ⟨⟨A, hA⟩, ⟨k, hk⟩⟩ := σ
  obtain ⟨⟨A', hA'⟩, ⟨k', hk'⟩⟩ := τ
  subst h₁ h₂
  rfl

/-- The polyad that a route induces on the canonically ordered pattern triple `i < j < l`. -/
def polyad (ψ : PairColorPlacement3 φ) (i j l : Fin F.k) (hij : i < j) (hjl : j < l) :
    Polyad3 C.skeleton :=
  Polyad3.ofData (φ.vertexCell i) (φ.vertexCell j) (φ.vertexCell l)
    (φ.vertexCell_mem i) (φ.vertexCell_mem j) (φ.vertexCell_mem l)
    (ψ.pairColor ⟨(i, j), hij⟩) (ψ.pairColor ⟨(i, l), hij.trans hjl⟩)
    (ψ.pairColor ⟨(j, l), hjl⟩)

/-- Every polyad induced by a route is selected by the complex. -/
theorem polyad_mem (ψ : PairColorPlacement3 φ) (i j l : Fin F.k) (hij : i < j) (hjl : j < l) :
    ψ.polyad i j l hij hjl ∈ C.polyads :=
  ψ.ofData_mem i j l hij hjl

variable (ψ : PairColorPlacement3 φ) (i j l : Fin F.k) (hij : i < j) (hjl : j < l)

@[simp]
theorem polyad_c₀ : (ψ.polyad i j l hij hjl).c₀ = φ.vertexCell i :=
  Polyad3.ofData_c₀ ..

@[simp]
theorem polyad_c₁ : (ψ.polyad i j l hij hjl).c₁ = φ.vertexCell j :=
  Polyad3.ofData_c₁ ..

@[simp]
theorem polyad_c₂ : (ψ.polyad i j l hij hjl).c₂ = φ.vertexCell l :=
  Polyad3.ofData_c₂ ..

@[simp]
theorem polyad_color₀₁ : (ψ.polyad i j l hij hjl).color₀₁ = ψ.pairColor ⟨(i, j), hij⟩ :=
  Polyad3.ofData_color₀₁ ..

@[simp]
theorem polyad_color₀₂ :
    (ψ.polyad i j l hij hjl).color₀₂ = ψ.pairColor ⟨(i, l), hij.trans hjl⟩ :=
  Polyad3.ofData_color₀₂ ..

@[simp]
theorem polyad_color₁₂ : (ψ.polyad i j l hij hjl).color₁₂ = ψ.pairColor ⟨(j, l), hjl⟩ :=
  Polyad3.ofData_color₁₂ ..

/-- The support of the polyad of a triple of vertices has at most as many elements as the product
of the sizes of the vertex cells at the three vertices. -/
theorem card_support_polyad_le :
    #(ψ.polyad i j l hij hjl).support ≤
      #(φ.vertexCell i) * #(φ.vertexCell j) * #(φ.vertexCell l) := by
  simpa only [polyad_c₀, polyad_c₁, polyad_c₂] using (ψ.polyad i j l hij hjl).card_support_le

end PairColorPlacement3

/-! ### Placed induced copies -/

namespace Colored3Graph

variable (H : Colored3Graph κ V)

/-- The induced copies of the pattern `F` in `H` that realize the placement `φ` and the route
`ψ`: every pattern vertex lands in its assigned cell, and every canonically oriented pattern pair
lands on a pair of its assigned color. -/
noncomputable def placedInducedCopies (φ : PatternPlacement3 C F) (ψ : PairColorPlacement3 φ) :
    Finset (Fin F.k ↪ V) := by
  classical
  exact (H.inducedCopies F).filter fun f ↦ (∀ i, f i ∈ φ.vertexCell i) ∧
    ∀ p : {p : Fin F.k × Fin F.k // p.1 < p.2},
      C.skeleton.pairColors.colorOfPair (f p.val.1) (f p.val.2) = some (ψ.pairColor p)

variable {H} in
/-- Membership in the placed induced copies. -/
@[simp]
theorem mem_placedInducedCopies {φ : PatternPlacement3 C F} {ψ : PairColorPlacement3 φ}
    {f : Fin F.k ↪ V} :
    f ∈ H.placedInducedCopies φ ψ ↔ H.IsInducedCopy F f ∧ (∀ i, f i ∈ φ.vertexCell i) ∧
      ∀ p : {p : Fin F.k × Fin F.k // p.1 < p.2},
        C.skeleton.pairColors.colorOfPair (f p.val.1) (f p.val.2) = some (ψ.pairColor p) := by
  classical
  simp [placedInducedCopies]

/-- The number of labelled induced copies of `F` in `H` realizing the placement `φ` and the
route `ψ`. -/
noncomputable def placedInducedCopyCount (φ : PatternPlacement3 C F)
    (ψ : PairColorPlacement3 φ) : ℕ :=
  #(H.placedInducedCopies φ ψ)

theorem placedInducedCopyCount_def (φ : PatternPlacement3 C F) (ψ : PairColorPlacement3 φ) :
    H.placedInducedCopyCount φ ψ = #(H.placedInducedCopies φ ψ) :=
  (rfl)

/-- A placed count is at most the injection count of its placement. -/
theorem placedInducedCopyCount_le_placementInjectionCount (φ : PatternPlacement3 C F)
    (ψ : PairColorPlacement3 φ) : H.placedInducedCopyCount φ ψ ≤ placementInjectionCount φ := by
  classical
  rw [placedInducedCopyCount_def, placementInjectionCount_def, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact card_le_card fun f hf ↦ mem_filter.2 ⟨mem_univ _, (mem_placedInducedCopies.1 hf).2.1⟩

variable (C F) in
/-- Distinct placements and routes are realized by disjoint sets of induced copies, since an
embedding determines the cells and the pair colors it realizes. -/
theorem pairwiseDisjoint_placedInducedCopies :
    (Set.univ : Set (Σ φ : PatternPlacement3 C F, PairColorPlacement3 φ)).PairwiseDisjoint
      fun σ ↦ H.placedInducedCopies σ.1 σ.2 := by
  rintro ⟨φ, ψ⟩ - ⟨φ', ψ'⟩ - hne
  refine disjoint_left.2 fun f hf hf' ↦ hne ?_
  obtain ⟨-, hφ, hψ⟩ := mem_placedInducedCopies.1 hf
  obtain ⟨-, hφ', hψ'⟩ := mem_placedInducedCopies.1 hf'
  obtain rfl := PatternPlacement3.eq_of_forall_mem hφ hφ'
  obtain rfl := PairColorPlacement3.eq_of_forall_colorOfPair_eq_some hψ hψ'
  rfl

/-- The placement whose cells are the vertex cells containing the images of an embedding. -/
private noncomputable def placementOf (f : Fin F.k ↪ V) : PatternPlacement3 C F where
  vertexCell i := C.skeleton.vertexPart.part (f i)
  vertexCell_mem _ := C.skeleton.vertexPart.part_mem.2 (mem_univ _)

/-- Over a polyad decomposition, the route recording the pair colors of an embedding. Its polyads
are the polyads of the images of the pattern triples. -/
private noncomputable def routeOf (hC : C.IsPolyadDecomposition) (f : Fin F.k ↪ V) :
    PairColorPlacement3 (placementOf (C := C) f) where
  pairColor p := C.skeleton.pairColors.color ⟨(f p.val.1, f p.val.2), f.injective.ne p.property.ne⟩
  ofData_mem i j l hij hjl := by
    have hinj : Injective ![i, j, l] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp_all [hij.ne, hjl.ne, (hij.trans hjl).ne, hij.ne', hjl.ne', (hij.trans hjl).ne']
    -- The polyad formed by the cells and colors of `f` is the polyad of the image triple.
    convert (C.isPolyadDecomposition_iff_ofTriple_mem.1 hC) ⟨f ∘ ![i, j, l], f.injective.comp hinj⟩
      using 1
    -- The cells agree by `simp`; each pair color is the color of the same image pair.
    refine Polyad3.ext_data ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first
      | simp only [Polyad3.ofData_color₀₁, Polyad3.ofTriple_color₀₁, Polyad3.ofData_color₀₂,
          Polyad3.ofTriple_color₀₂, Polyad3.ofData_color₁₂, Polyad3.ofTriple_color₁₂]
        exact congrArg _ (Subtype.ext (by simp))
      | simp [placementOf]

/-- **Placed counts decompose the induced count.** When the selected polyads of `C` decompose the
injective triples, every induced copy of `F` in `H` realizes exactly one placement and route, so
the induced count is the sum of the placed counts. -/
theorem inducedCopyCount_eq_sum_placedInducedCopyCount (hC : C.IsPolyadDecomposition) :
    H.inducedCopyCount F =
      ∑ φ : PatternPlacement3 C F, ∑ ψ : PairColorPlacement3 φ, H.placedInducedCopyCount φ ψ := by
  classical
  have hcover : H.inducedCopies F = (univ : Finset (Σ φ : PatternPlacement3 C F,
      PairColorPlacement3 φ)).biUnion fun σ ↦ H.placedInducedCopies σ.1 σ.2 := by
    ext f
    simp only [mem_biUnion, mem_univ, true_and, mem_placedInducedCopies, mem_inducedCopies]
    refine ⟨fun hf ↦ ⟨⟨placementOf f, routeOf hC f⟩, hf, fun i ↦ ?_, fun p ↦ ?_⟩,
      fun ⟨_, hf, _⟩ ↦ hf⟩
    · exact C.skeleton.vertexPart.mem_part (mem_univ _)
    · exact C.skeleton.pairColors.colorOfPair_of_ne _
  simp only [inducedCopyCount_def, placedInducedCopyCount_def]
  rw [hcover, card_biUnion (by simpa using H.pairwiseDisjoint_placedInducedCopies C F),
    Fintype.sum_sigma]

/-! ### The prediction -/

variable [DecidableEq κ]

/-- The predicted number of induced copies of `F` realizing the placement `φ` and the route `ψ`:
the number of cell-respecting injections, times the density of the assigned pair color over the
assigned cells for every canonically oriented pattern pair, times the relative density in `H` of
the pattern color over the induced polyad for every canonically ordered pattern triple. -/
noncomputable def expectedInducedCountAt (φ : PatternPlacement3 C F)
    (ψ : PairColorPlacement3 φ) : ℝ :=
  (placementInjectionCount φ : ℝ) *
    (∏ p : {p : Fin F.k × Fin F.k // p.1 < p.2},
      (pairColorDensity C.skeleton.pairColors (ψ.pairColor p)
        (φ.vertexCell p.val.1) (φ.vertexCell p.val.2) : ℝ)) *
    ∏ t : {t : Fin F.k × Fin F.k × Fin F.k // t.1 < t.2.1 ∧ t.2.1 < t.2.2},
      (H.relativeDensity (F.tripleColor t.val.1 t.val.2.1 t.val.2.2 t.property.1 t.property.2)
        (ψ.polyad t.val.1 t.val.2.1 t.val.2.2 t.property.1 t.property.2) : ℝ)

theorem expectedInducedCountAt_def (φ : PatternPlacement3 C F) (ψ : PairColorPlacement3 φ) :
    H.expectedInducedCountAt φ ψ = (placementInjectionCount φ : ℝ) *
      (∏ p : {p : Fin F.k × Fin F.k // p.1 < p.2},
        (pairColorDensity C.skeleton.pairColors (ψ.pairColor p)
          (φ.vertexCell p.val.1) (φ.vertexCell p.val.2) : ℝ)) *
      ∏ t : {t : Fin F.k × Fin F.k × Fin F.k // t.1 < t.2.1 ∧ t.2.1 < t.2.2},
        (H.relativeDensity (F.tripleColor t.val.1 t.val.2.1 t.val.2.2 t.property.1 t.property.2)
          (ψ.polyad t.val.1 t.val.2.1 t.val.2.2 t.property.1 t.property.2) : ℝ) :=
  (rfl)

/-- Local predictions are nonnegative. -/
theorem expectedInducedCountAt_nonneg (φ : PatternPlacement3 C F) (ψ : PairColorPlacement3 φ) :
    0 ≤ H.expectedInducedCountAt φ ψ := by
  rw [expectedInducedCountAt_def]
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun p _ ↦ ?_))
    (prod_nonneg fun t _ ↦ ?_)
  · exact_mod_cast pairColorDensity_nonneg _ _ _ _
  · exact_mod_cast H.relativeDensity_nonneg _ _

/-- A local prediction is at most the injection count of its placement, since every density
factor is at most one. -/
theorem expectedInducedCountAt_le_placementInjectionCount (φ : PatternPlacement3 C F)
    (ψ : PairColorPlacement3 φ) : H.expectedInducedCountAt φ ψ ≤ placementInjectionCount φ := by
  rw [expectedInducedCountAt_def, mul_assoc]
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ((mul_le_of_le_one_left
    (prod_nonneg fun t _ ↦ ?_) (prod_le_one₀ (fun p _ ↦ ?_) fun p _ ↦ ?_)).trans
    (prod_le_one₀ (fun t _ ↦ ?_) fun t _ ↦ ?_))
  · exact_mod_cast H.relativeDensity_nonneg _ _
  · exact_mod_cast pairColorDensity_nonneg _ _ _ _
  · exact_mod_cast pairColorDensity_le_one _ _ _ _
  · exact_mod_cast H.relativeDensity_nonneg _ _
  · exact_mod_cast H.relativeDensity_le_one _ _

/-- **Capped relative densities.** If the relative density in `H` of the pattern color of every
pattern triple is at most `ρ` over every selected polyad of `C`, the local predictions over all
routes of a placement add up to at most `ρ ^ F.k.choose 3` times its injection count: the
pair-color densities of the routes multiply out to a product of palette sums, each at most one. -/
theorem sum_expectedInducedCountAt_le_pow_mul_placementInjectionCount
    (φ : PatternPlacement3 C F) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ Q ∈ C.polyads, ∀ (i j l : Fin F.k) (hij : i < j) (hjl : j < l),
      (H.relativeDensity (F.tripleColor i j l hij hjl) Q : ℝ) ≤ ρ) :
    ∑ ψ : PairColorPlacement3 φ, H.expectedInducedCountAt φ ψ ≤
      ρ ^ F.k.choose 3 * placementInjectionCount φ := by
  classical
  set d : {p : Fin F.k × Fin F.k // p.1 < p.2} → Fin C.pairColorCount → ℝ := fun p c ↦
    (pairColorDensity C.skeleton.pairColors c (φ.vertexCell p.val.1) (φ.vertexCell p.val.2) : ℝ)
  have hd (p c) : 0 ≤ d p c := Rat.cast_nonneg.2 (pairColorDensity_nonneg _ _ _ _)
  have hinj : 0 ≤ (placementInjectionCount φ : ℝ) := Nat.cast_nonneg _
  have hρk : 0 ≤ ρ ^ F.k.choose 3 := pow_nonneg hρ _
  calc ∑ ψ : PairColorPlacement3 φ, H.expectedInducedCountAt φ ψ
      ≤ ∑ ψ : PairColorPlacement3 φ,
          ρ ^ F.k.choose 3 * ((placementInjectionCount φ : ℝ) * ∏ p, d p (ψ.pairColor p)) := by
        refine sum_le_sum fun ψ _ ↦ ?_
        -- Each of the `F.k.choose 3` relative densities of the pattern triples is at most `ρ`.
        rw [expectedInducedCountAt_def, mul_comm (ρ ^ _)]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hinj (prod_nonneg fun p _ ↦ hd _ _))
        calc _ ≤ ∏ _t : {t : Fin F.k × Fin F.k × Fin F.k // t.1 < t.2.1 ∧ t.2.1 < t.2.2}, ρ :=
              prod_le_prod₀ (fun t _ ↦ by exact_mod_cast H.relativeDensity_nonneg _ _)
                fun t _ ↦ h _ (ψ.polyad_mem _ _ _ _ _) _ _ _ _ _
          _ = ρ ^ F.k.choose 3 := by
              rw [prod_const, card_univ, Set.powersetCard.card_lt_triple, Fintype.card_fin]
    _ ≤ ∑ c : {p : Fin F.k × Fin F.k // p.1 < p.2} → Fin C.pairColorCount,
          ρ ^ F.k.choose 3 * ((placementInjectionCount φ : ℝ) * ∏ p, d p (c p)) :=
        -- A route is determined by its pair colors.
        sum_le_sum_of_injOn PairColorPlacement3.pairColor
          (fun _ _ _ _ h ↦ PairColorPlacement3.ext h) (subset_univ _) (fun _ _ ↦ le_rfl)
          fun _ _ _ ↦ mul_nonneg hρk (mul_nonneg hinj (prod_nonneg fun p _ ↦ hd _ _))
    _ = ρ ^ F.k.choose 3 * ((placementInjectionCount φ : ℝ) * ∏ p, ∑ c, d p c) := by
        rw [← mul_sum, ← mul_sum, Fintype.prod_sum]
    _ ≤ ρ ^ F.k.choose 3 * placementInjectionCount φ := by
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hinj
          (prod_le_one₀ (fun p _ ↦ sum_nonneg fun c _ ↦ hd p c) fun p _ ↦ ?_)) hρk
        calc ∑ c, d p c = ((∑ c, pairColorDensity C.skeleton.pairColors c
              (φ.vertexCell p.val.1) (φ.vertexCell p.val.2) : ℚ) : ℝ) := (Rat.cast_sum _ _).symm
          _ ≤ 1 := by exact_mod_cast sum_pairColorDensity_le_one C.skeleton.pairColors _ _

/-- The local predictions over all routes of a placement add up to at most the injection count of
the placement: the pair-color densities of the routes multiply out to a product of palette sums,
each at most one. -/
theorem sum_expectedInducedCountAt_le_placementInjectionCount (φ : PatternPlacement3 C F) :
    ∑ ψ : PairColorPlacement3 φ, H.expectedInducedCountAt φ ψ ≤ placementInjectionCount φ := by
  simpa using H.sum_expectedInducedCountAt_le_pow_mul_placementInjectionCount φ zero_le_one
    fun _ _ _ _ _ _ _ ↦ by exact_mod_cast H.relativeDensity_le_one _ _

variable (C F) in
/-- The predicted number of induced copies of `F` in `H` over the triadic complex `C`: the sum of
the local predictions over all placements and routes. -/
noncomputable def expectedInducedCount : ℝ :=
  ∑ φ : PatternPlacement3 C F, ∑ ψ : PairColorPlacement3 φ, H.expectedInducedCountAt φ ψ

variable (C F) in
theorem expectedInducedCount_def :
    H.expectedInducedCount C F =
      ∑ φ : PatternPlacement3 C F, ∑ ψ : PairColorPlacement3 φ, H.expectedInducedCountAt φ ψ :=
  (rfl)

variable (C F) in
/-- The predicted induced count is nonnegative. -/
theorem expectedInducedCount_nonneg : 0 ≤ H.expectedInducedCount C F :=
  sum_nonneg fun φ _ ↦ sum_nonneg fun ψ _ ↦ H.expectedInducedCountAt_nonneg φ ψ

/-- **Capped relative densities.** If the relative density in `H` of the pattern color of every
pattern triple is at most `ρ` over every selected polyad of `C`, the predicted induced count of a
pattern on `k` vertices is at most `ρ ^ k.choose 3 * (|V|)_k`. -/
theorem expectedInducedCount_le_pow_mul_descFactorial {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ Q ∈ C.polyads, ∀ (i j l : Fin F.k) (hij : i < j) (hjl : j < l),
      (H.relativeDensity (F.tripleColor i j l hij hjl) Q : ℝ) ≤ ρ) :
    H.expectedInducedCount C F ≤ ρ ^ F.k.choose 3 * (Fintype.card V).descFactorial F.k := by
  rw [expectedInducedCount_def, ← sum_placementInjectionCount (C := C) (F := F), Nat.cast_sum,
    mul_sum]
  exact sum_le_sum fun φ _ ↦ H.sum_expectedInducedCountAt_le_pow_mul_placementInjectionCount φ hρ h

end Colored3Graph

end TauCeti
