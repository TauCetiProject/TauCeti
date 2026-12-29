/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.AlgebraicTopology.JamesReducedProduct.CWComplex
public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesMap
public import TauCeti.Topology.CWComplex.Classical.Sphere.Subtype
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConnectedMap
import TauCeti.AlgebraicTopology.Homotopy.Relative.CellDimension
import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesTheorem
import TauCeti.Topology.CWComplex.Classical.Normal
import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# Connectivity of the stages of the James reduced product

Let `W` be a Hausdorff CW complex with basepoint `w₀`, all of whose cells other than the basepoint
have dimension at least `c ≥ 1`. The cells of the James reduced product `J W` are the sequences
`(e₁, …, e_k)` of cells of `W` other than the basepoint, of dimension the sum of the dimensions of
the `eᵢ` (`TauCeti.JamesReducedProduct.cwComplex`), so a cell with `k` letters has dimension at
least `k c` (`TauCeti.JamesReducedProduct.Cell.length_mul_le`). The stage `J_r W` of the
word-length filtration is the subcomplex of the cells with at most `r` letters, so every cell of
`J W` outside `J_r W` has dimension at least `(r + 1) c`
(`TauCeti.JamesReducedProduct.add_one_mul_le_of_notMem_filtrationSubcomplex_I`). By cellular
approximation (Hatcher, Corollary 4.12), the inclusion `J_r W → J W` is then a
`((r + 1) c - 1)`-connected map (`TauCeti.JamesReducedProduct.isNConnected_subtypeVal_filtration`):
it induces isomorphisms on `π_i` for `i < (r + 1) c - 1` and a surjection on `π_{(r+1)c-1}`. In
particular `π_i(J W)` is already computed by the stage `J_r W` as soon as `i + 2 ≤ (r + 1) c`.

For the sphere `Sⁿ`, `n ≥ 1`, with one `0`-cell at the pole and one `n`-cell, the inclusion
`J_r Sⁿ → J Sⁿ` is `((r + 1) n - 1)`-connected
(`TauCeti.JamesReducedProduct.isNConnected_subtypeVal_filtration_sphere`); for `S²` it is
`(2 r + 1)`-connected.

Such a complex `W` is connected, so the James map `J W → Ωᴹ(ΣW)` is a weak homotopy equivalence and
its restriction to `J_r W` is `((r + 1) c - 1)`-connected as well
(`TauCeti.JamesReducedProduct.isNConnected_jamesMap_comp_subtypeVal`), and the Moore loop map of
this restriction is `((r + 1) c - 2)`-connected
(`TauCeti.JamesReducedProduct.isNConnected_mooreLoopSpaceMap_jamesMap_comp_subtypeVal`). For `S²`
the two maps `J_r S² → Ωᴹ(ΣS²)` and `Ωᴹ(J_r S²) → Ωᴹ(Ωᴹ(ΣS²))` are `(2 r + 1)`-connected and
`2 r`-connected.

The hypothesis `c ≥ 1` cannot be dropped: for `W = S⁰`, whose cells other than the basepoint are
`0`-cells, `J W` is the discrete space of the words `a^k`, and no stage `J_r W` meets every path
component of `J W`.

## Main results

* `TauCeti.JamesReducedProduct.Cell.length_mul_le`: a cell of `J W` with `k` letters has dimension
  at least `k c`.
* `TauCeti.JamesReducedProduct.add_one_mul_le_of_notMem_filtrationSubcomplex_I`: the cells of
  `J W` outside `J_r W` have dimension at least `(r + 1) c`.
* `TauCeti.JamesReducedProduct.isNConnected_subtypeVal_filtration`: the inclusion `J_r W → J W`
  is `((r + 1) c - 1)`-connected.
* `TauCeti.JamesReducedProduct.isNConnected_subtypeVal_filtration_sphere`: the inclusion
  `J_r Sⁿ → J Sⁿ` is `((r + 1) n - 1)`-connected.
* `TauCeti.JamesReducedProduct.isNConnected_jamesMap_comp_subtypeVal`,
  `TauCeti.JamesReducedProduct.isNConnected_mooreLoopSpaceMap_jamesMap_comp_subtypeVal`: the
  connectivity of `J_r W → Ωᴹ(ΣW)` and of its Moore loop map, with the cases
  `TauCeti.JamesReducedProduct.isNConnected_jamesMap_comp_subtypeVal_sphere` and
  `TauCeti.JamesReducedProduct.isNConnected_mooreLoopSpaceMap_jamesMap_comp_subtypeVal_sphere` of
  the sphere.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, p. 224, for the CW structure of `J(X)`, and Section 4.1, Corollary 4.12.
* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex
open scoped NNReal

universe u

namespace TauCeti.JamesReducedProduct

variable {W : Type u} [TopologicalSpace W] [CWComplex (univ : Set W)] {w₀ : W} {c : ℕ}

/-- **A cell of the James reduced product with `k` letters has dimension at least `k c`** when
every cell of `W` whose open cell misses the basepoint has dimension at least `c`. -/
theorem Cell.length_mul_le (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m)
    {n : ℕ} (e : Cell W w₀ n) : e.length * c ≤ n := by
  calc e.length * c = ∑ _j : Fin e.length, c := by simp
    _ ≤ ∑ j, (e.letters j).1 := Finset.sum_le_sum fun j _ ↦ hc _ _ (e.basepoint_notMem j)
    _ = n := e.sum_dim

variable [T2Space W]

/-- **The cells of `J W` outside the stage `J_r W` have dimension at least `(r + 1) c`** when every
cell of `W` whose open cell misses the basepoint has dimension at least `c`. -/
theorem add_one_mul_le_of_notMem_filtrationSubcomplex_I
    (hw₀ : ∃ i : cell (univ : Set W) 0, RelCWComplex.map 0 i 0 = w₀)
    (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m) {r n : ℕ}
    (e : letI := cwComplex hw₀; cell (univ : Set (JamesReducedProduct W w₀)) n)
    (he : letI := cwComplex hw₀; e ∉ (filtrationSubcomplex hw₀ r).I n) :
    (r + 1) * c ≤ n := by
  rw [mem_filtrationSubcomplex_I, not_le] at he
  exact (Nat.mul_le_mul_right c he).trans ((cellEquiv hw₀ n e).length_mul_le hc)

omit [T2Space W] in
/-- If all cells of `W` other than the basepoint have positive dimension, then every `0`-cell of `W`
is the basepoint. -/
private theorem map_zero_eq_basepoint
    (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m) (hc₁ : 1 ≤ c)
    (e : cell (univ : Set W) 0) : RelCWComplex.map 0 e ![] = w₀ := by
  have he : w₀ ∈ openCell 0 e := by_contra fun h ↦ absurd (hc 0 e h) (by omega)
  rw [openCell_zero_eq_singleton, mem_singleton_iff] at he
  exact he.symm

/-- **The inclusion of a stage of the James reduced product is highly connected.** Let `W` be a
Hausdorff CW complex all of whose cells other than the basepoint have dimension at least `c ≥ 1`.
Then the inclusion `J_r W → J W` of the `r`-th stage of the word-length filtration is a
`((r + 1) c - 1)`-connected map: every cell of `J W` outside `J_r W` has dimension at least
`(r + 1) c`. -/
theorem isNConnected_subtypeVal_filtration
    (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m) (hc₁ : 1 ≤ c) (r : ℕ) :
    (ContinuousMap.subtypeVal (filtration W w₀ r)).IsNConnected ((r + 1) * c - 1) := by
  -- The basepoint is a `0`-cell: `W` has a `0`-cell, which cannot miss the basepoint.
  have hw₀ : ∃ i : cell (univ : Set W) 0, RelCWComplex.map 0 i 0 = w₀ := by
    obtain ⟨i⟩ := nonempty_cell_zero (K := (univ : Set W)) ⟨w₀, mem_univ _⟩
    exact ⟨i, by rw [Subsingleton.elim (0 : Fin 0 → ℝ) ![], map_zero_eq_basepoint hc hc₁ i]⟩
  let _ := cwComplex hw₀
  -- `J W` is a CW complex relative to `J_r W`, with no cells of dimension below `(r + 1) c`, so
  -- `J_r W` is its `((r + 1) c - 1)`-skeleton.
  let E := filtrationSubcomplex hw₀ r
  have hcell : ∀ m < (r + 1) * c,
      IsEmpty (@cell _ _ (univ : Set (JamesReducedProduct W w₀)) E E.relCWComplex m) :=
    fun m hm ↦ ⟨fun e ↦ hm.not_ge (add_one_mul_le_of_notMem_filtrationSubcomplex_I hw₀ hc _
      (E.relCWComplexCellEquiv m e).property)⟩
  let _ := E.relCWComplex
  have hsk : (skeletonLT (univ : Set (JamesReducedProduct W w₀)) ((r + 1) * c : ℕ) :
      Set (JamesReducedProduct W w₀)) = E :=
    skeletonLT_eq_base_of_isEmpty_cell _ _ hcell
  have hn : (((r + 1) * c - 1 : ℕ) : ℕ∞) + 1 = ((r + 1) * c : ℕ) := by
    have : 1 ≤ (r + 1) * c := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast Nat.sub_add_cancel this
  refine isNConnected_of_range_eq_skeletonLT IsEmbedding.subtypeVal rfl ?_
  rw [hn, hsk, coe_filtrationSubcomplex]
  exact Subtype.range_coe

/-- In the CW structure of the sphere `Sⁿ` with one `0`-cell at the pole and one `n`-cell, every
cell whose open cell misses the pole has dimension at least `n`. -/
private theorem le_of_spherePolePoint_notMem_openCell {ι : Type u} [Fintype ι] {n : ℕ}
    (h : Fintype.card ι = n + 1) {m : ℕ} :
    letI := sphereSpaceCWComplex h
    ∀ {e : cell (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) m},
      spherePolePoint h ∉ openCell m e → n ≤ m := by
  let _ := sphereSpaceCWComplex h
  intro e he
  -- An open cell of dimension `m < n` lies in the `m`-skeleton, which is the pole.
  by_contra! hm
  have hsub := openCell_subset_skeletonLT (C := (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)))
    m e
  rw [skeletonLT_sphereSpaceCWComplex h (by simp) (by exact_mod_cast hm)] at hsub
  obtain ⟨x, hx⟩ := openCell_nonempty m e
  exact he (mem_singleton_iff.1 (hsub hx) ▸ hx)

/-- **The inclusion of a stage of the James reduced product of a sphere is highly connected.**
For the sphere `Sⁿ`, `n ≥ 1`, with one `0`-cell at the pole and one `n`-cell, the inclusion
`J_r Sⁿ → J Sⁿ` of the `r`-th stage of the word-length filtration is a `((r + 1) n - 1)`-connected
map. For `S²` it is `(2 r + 1)`-connected. -/
theorem isNConnected_subtypeVal_filtration_sphere {ι : Type u} [Fintype ι] {n : ℕ}
    (h : Fintype.card ι = n + 1) (hn : 1 ≤ n) (r : ℕ) :
    (ContinuousMap.subtypeVal
      (filtration (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) r)).IsNConnected
      ((r + 1) * n - 1) := by
  let _ := sphereSpaceCWComplex h
  exact isNConnected_subtypeVal_filtration (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) hn r

/-! ### The James filtration of the loop space of a suspension -/

/-- A CW complex all of whose cells other than the basepoint have positive dimension is connected:
the basepoint is its only `0`-cell. -/
private theorem connectedSpace_of_le_dim
    (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m) (hc₁ : 1 ≤ c) :
    ConnectedSpace W := by
  obtain ⟨i⟩ := nonempty_cell_zero (K := (univ : Set W)) ⟨w₀, mem_univ _⟩
  let _ : Unique (cell (univ : Set W) 0) := ⟨⟨i⟩, fun e ↦ injective_map_zero (univ : Set W) <|
    (map_zero_eq_basepoint hc hc₁ e).trans (map_zero_eq_basepoint hc hc₁ i).symm⟩
  have := pathConnectedSpace_of_unique_cell_zero (univ : Set W)
  exact (Homeomorph.Set.univ W).surjective.connectedSpace (Homeomorph.Set.univ W).continuous

section JamesMap

variable (u : C(W, ℝ≥0)) (hu : ∀ w, u w = 0 ↔ w = w₀)

/-- **The stages of the James reduced product approximate `ΩΣW`.** Let `W` be a Hausdorff CW
complex all of whose cells other than the basepoint have dimension at least `c ≥ 1`. Then the
restriction `J_r W → Ωᴹ(ΣW)` of the James map to the `r`-th stage of the word-length filtration is
a `((r + 1) c - 1)`-connected map. -/
theorem isNConnected_jamesMap_comp_subtypeVal
    (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m) (hc₁ : 1 ≤ c) (r : ℕ) :
    ((jamesMap u hu).toContinuousMap.comp
      (.subtypeVal (filtration W w₀ r))).IsNConnected ((r + 1) * c - 1) :=
  have := connectedSpace_of_le_dim hc hc₁
  (isWeakHomotopyEquivalence_jamesMap_of_cwComplex u hu).isNConnected_comp_iff.2
    (isNConnected_subtypeVal_filtration hc hc₁ r)

/-- **The looped stages of the James reduced product approximate `Ω²ΣW`.** Under the hypotheses of
`TauCeti.JamesReducedProduct.isNConnected_jamesMap_comp_subtypeVal`, the Moore loop map
`Ωᴹ(J_r W) → Ωᴹ(Ωᴹ(ΣW))` of the restricted James map, based at the empty word, is
`((r + 1) c - 2)`-connected as soon as `(r + 1) c ≥ 2`. -/
theorem isNConnected_mooreLoopSpaceMap_jamesMap_comp_subtypeVal
    (hc : ∀ m (e : cell (univ : Set W) m), w₀ ∉ openCell m e → c ≤ m) (hc₁ : 1 ≤ c) {r : ℕ}
    (hr : 2 ≤ (r + 1) * c) :
    (MooreLoopSpace.map (x := ⟨1, one_mem_filtration r⟩) (y := 1)
      ((jamesMap u hu).toContinuousMap.comp (.subtypeVal (filtration W w₀ r)))
      (map_one (jamesMap u hu))).toContinuousMap.IsNConnected ((r + 1) * c - 2) := by
  have h := isNConnected_jamesMap_comp_subtypeVal u hu hc hc₁ r
  rw [show (r + 1) * c - 1 = (r + 1) * c - 2 + 1 by omega] at h
  exact h.mooreLoopSpaceMap _

end JamesMap

section Sphere

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1)
  (u : C(sphere (0 : EuclideanSpace ℝ ι) 1, ℝ≥0)) (hu : ∀ w, u w = 0 ↔ w = spherePolePoint h)

/-- **The James filtration of `ΩΣSⁿ`.** For `n ≥ 1` the map `J_r Sⁿ → Ωᴹ(ΣSⁿ)` is
`((r + 1) n - 1)`-connected. For `S²` it is `(2 r + 1)`-connected. -/
theorem isNConnected_jamesMap_comp_subtypeVal_sphere (hn : 1 ≤ n) (r : ℕ) :
    ((jamesMap u hu).toContinuousMap.comp
      (.subtypeVal (filtration _ (spherePolePoint h) r))).IsNConnected ((r + 1) * n - 1) := by
  let _ := sphereSpaceCWComplex h
  exact isNConnected_jamesMap_comp_subtypeVal u hu
    (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) hn r

/-- **The looped James filtration of `Ω²ΣSⁿ`.** For `n ≥ 1` and `(r + 1) n ≥ 2` the map
`Ωᴹ(J_r Sⁿ) → Ωᴹ(Ωᴹ(ΣSⁿ))` is `((r + 1) n - 2)`-connected. For `S²` it is `2 r`-connected. -/
theorem isNConnected_mooreLoopSpaceMap_jamesMap_comp_subtypeVal_sphere (hn : 1 ≤ n) {r : ℕ}
    (hr : 2 ≤ (r + 1) * n) :
    (MooreLoopSpace.map (x := ⟨1, one_mem_filtration r⟩) (y := 1)
      ((jamesMap u hu).toContinuousMap.comp (.subtypeVal (filtration _ (spherePolePoint h) r)))
      (map_one (jamesMap u hu))).toContinuousMap.IsNConnected ((r + 1) * n - 2) := by
  let _ := sphereSpaceCWComplex h
  exact isNConnected_mooreLoopSpaceMap_jamesMap_comp_subtypeVal u hu
    (fun _ _ ↦ le_of_spherePolePoint_notMem_openCell h) hn hr

end Sphere

end TauCeti.JamesReducedProduct
