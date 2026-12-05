/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.CAD.Partition

/-!
# Projections of cylindrical algebraic decompositions to every lower dimension

Dropping the first `k` coordinates of a cylindrical algebraic decomposition of `ℝ ^ (n + k)`
gives a cylindrical algebraic decomposition of `ℝ ^ n`. The projection is precomposition with
`fun i : Fin n ↦ i.addNat k`, so it agrees with `Fin.tail` when `k = 1` and with the identity
when `k = 0`.

The projected cells are equal or disjoint at every lower dimension. In particular, whenever
two cells have a point in common after projection, both cover the same entire lower cell.
This is the cylindricity property used when eliminating successive blocks of variables.

A cell also stays preconnected when its base is replaced by any preconnected set mapping
continuously into its projection: if `E` is a cell of a CAD of `ℝ ^ (n + k)`, `B` is a
preconnected subset of a topological space and `a` is continuous on `B` with values in the
projection of `E` to `ℝ ^ n`, then the pairs `(x, y)` with `x ∈ B`, `y ∈ E` and `y` lying over
`a x` form a preconnected set (`TauCeti.IsCAD.isPreconnected_setOf_mem_comp_addNat_eq`). For
`B` a point this says that every fibre of the projection of a cell is preconnected. The proof
lifts the base one stack at a time (`TauCeti.isPreconnected_setOf_mem_of_mem_stackCells`).

## References

S. Basu, R. Pollack, and M.-F. Roy,
*Algorithms in Real Algebraic Geometry*, second edition, Section 5.1.
-/

public section

open Function Set

namespace TauCeti.IsCAD

variable {n k : ℕ} {𝒞 : Set (Set (Fin (n + k) → ℝ))}

/-- Dropping any initial block of coordinates from a CAD gives a CAD of the remaining
coordinates. This includes projection to dimension zero and the identity projection. -/
theorem image_comp_addNat (h : IsCAD (n + k) 𝒞) :
    IsCAD n ((image fun x ↦ x ∘ fun i : Fin n ↦ i.addNat k) '' 𝒞) := by
  induction k with
  | zero => simpa [comp_def] using h
  | succ k ih =>
    have hi (i : Fin n) : i.addNat (k + 1) = (i.addNat k).succ := by
      ext
      simp [Nat.add_assoc]
    have hp : (fun x : Fin (n + (k + 1)) → ℝ ↦ x ∘ fun i : Fin n ↦ i.addNat (k + 1)) =
        (fun x ↦ Fin.tail x ∘ fun i : Fin n ↦ i.addNat k) := by
      funext x i
      exact congrArg x (hi i)
    rw [hp]
    have ih' := ih h.image_tail
    rw [← image_comp, ← image_comp_eq] at ih'
    exact ih'

/-- At every lower dimension, the projections of two CAD cells are equal or disjoint.
Equality is equality of the whole projected cells, rather than merely an intersection at
a sample point. -/
theorem image_comp_addNat_eq_or_disjoint (h : IsCAD (n + k) 𝒞)
    {E E' : Set (Fin (n + k) → ℝ)} (hE : E ∈ 𝒞) (hE' : E' ∈ 𝒞) :
    (fun x ↦ x ∘ fun i : Fin n ↦ i.addNat k) '' E =
        (fun x ↦ x ∘ fun i : Fin n ↦ i.addNat k) '' E' ∨
      Disjoint ((fun x ↦ x ∘ fun i : Fin n ↦ i.addNat k) '' E)
        ((fun x ↦ x ∘ fun i : Fin n ↦ i.addNat k) '' E') :=
  h.image_comp_addNat.isPartition.pairwiseDisjoint.eq_or_disjoint
    (mem_image_of_mem _ hE) (mem_image_of_mem _ hE')

/-- **Pulling a cell back over a preconnected set.** Let `E` be a cell of a cylindrical algebraic
decomposition of `ℝ ^ (n + k)`, let `B` be a preconnected subset of a topological space `X`, and let
`a : X → ℝ ^ n` be continuous on `B` with values in the projection of `E` dropping the first `k`
coordinates. Then the set of pairs `(x, y)` with `x ∈ B` and `y` a point of `E` lying over `a x` is
preconnected. -/
theorem isPreconnected_setOf_mem_comp_addNat_eq (h : IsCAD (n + k) 𝒞)
    {E : Set (Fin (n + k) → ℝ)} (hE : E ∈ 𝒞) {X : Type*} [TopologicalSpace X] {B : Set X}
    (hB : IsPreconnected B) {a : X → Fin n → ℝ} (ha : ContinuousOn a B)
    (haB : MapsTo a B ((fun y ↦ y ∘ fun i : Fin n ↦ i.addNat k) '' E)) :
    IsPreconnected {q : X × (Fin (n + k) → ℝ) |
      q.1 ∈ B ∧ q.2 ∈ E ∧ q.2 ∘ (fun i : Fin n ↦ i.addNat k) = a q.1} := by
  induction k with
  | zero =>
    -- Dropping no coordinates is the identity, so the set is the graph of `a` over `B`.
    have h0 (y : Fin (n + 0) → ℝ) : y ∘ (fun i : Fin n ↦ i.addNat 0) = y := by
      funext i
      simp
    simp only [h0] at haB ⊢
    convert hB.image (fun x ↦ (x, a x)) (continuousOn_id.prodMk ha) using 1
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, -, rfl⟩
      exact ⟨x, hx, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      obtain ⟨y, hy, hya⟩ := haB hx
      exact ⟨hx, hya ▸ hy, rfl⟩
  | succ k ih =>
    obtain ⟨-, -, -, h𝒟, hcell⟩ := (isCAD_succ_iff (n := n + k)).1 h
    obtain ⟨l, θ, hθc, hθ, hEC⟩ := hcell E hE
    -- Dropping the first `k + 1` coordinates is dropping coordinate `0`, then `k` more.
    have hp (y : Fin (n + (k + 1)) → ℝ) : y ∘ (fun i : Fin n ↦ i.addNat (k + 1)) =
        Fin.tail y ∘ fun i : Fin n ↦ i.addNat k := by
      funext i
      exact congrArg y (Fin.ext (by simp [Nat.add_assoc]))
    simp only [hp] at haB ⊢
    -- By induction the cell `Fin.tail '' E` below `E` pulls back to a preconnected set, over
    -- which `E` is a cell of a stack.
    convert isPreconnected_setOf_mem_of_mem_stackCells hθc hθ hEC
      (ih h𝒟 (mem_image_of_mem _ hE) (by rwa [image_image])) (fun q hq ↦ hq.2.1) using 1
    ext ⟨x, y⟩
    exact ⟨fun ⟨hx, hy, hya⟩ ↦ ⟨⟨hx, mem_image_of_mem _ hy, hya⟩, hy⟩,
      fun ⟨⟨hx, _, hya⟩, hy⟩ ↦ ⟨hx, hy, hya⟩⟩

end TauCeti.IsCAD
