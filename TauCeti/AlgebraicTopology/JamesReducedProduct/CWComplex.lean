/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import TauCeti.AlgebraicTopology.JamesReducedProduct.Hausdorff
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.CWComplex.Classical.Normal
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.MetricSpace.Isometry.Basic
import TauCeti.AlgebraicTopology.Homotopy.CWType.Pointed
import TauCeti.AlgebraicTopology.JamesReducedProduct.Homotopy
import TauCeti.Topology.CWComplex.Classical.CompactSupport
import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.CWComplex.Classical.Zero
import TauCeti.Topology.Separation.InvFunOn

/-!
# The CW structure of the James reduced product

Let `W` be a Hausdorff CW complex whose basepoint `w₀` is a `0`-cell. The James reduced product
`J W` is then a CW complex (`TauCeti.JamesReducedProduct.cwComplex`). Its cells
(`TauCeti.JamesReducedProduct.Cell`) are the finite sequences `(e₁, …, e_k)`, `k ≥ 0`, of cells of
`W` other than the basepoint, and the dimension of such a cell is the sum of the dimensions of the
`eᵢ`. The characteristic map of `(e₁, …, e_k)` (`TauCeti.JamesReducedProduct.cellFun`) splits a
point of the cube into blocks along these dimensions
(`Fin.blockIsometryOfEq`), maps the blocks by the characteristic maps of the `eᵢ` and takes the
reduced word of the result. So its open cell is the set of reduced words `x₁ ⋯ x_k` with `xᵢ` in
the open cell of `eᵢ`, and its closed cell is the set of reduced words of the words `x₁ ⋯ x_k` with
`xᵢ` in the closed cell of `eᵢ` (`TauCeti.JamesReducedProduct.openCell_cellEquiv_symm`,
`TauCeti.JamesReducedProduct.closedCell_cellEquiv_symm`). The empty sequence is the `0`-cell of
the unit.
Every stage `J_r W` of the word-length filtration is the subcomplex of the cells with at most `r`
letters (`TauCeti.JamesReducedProduct.filtrationSubcomplex`), which is the form in which the stages
enter cellular homology and connectivity estimates.

The cells of the basepoint are excluded and every other cell of `W`, including the other
`0`-cells, is a letter. For `W = S⁰` this makes `J W` the discrete space of words `a^k`, with one
`0`-cell for each `k`.

The proofs of the axioms:

* A word of letters in the closed cells of `e₁, …, e_k` is a word in the closed cell of the
  sequence obtained by deleting the `eᵢ` equal to the cell of the basepoint, whose closed cell is
  the basepoint. This has the same dimension, since the basepoint is a `0`-cell. It gives the
  boundary condition: a point of the boundary sphere has a block on the sphere, whose image lies in
  finitely many closed cells of `W` of smaller dimension.
* A word on the boundary of the cell of `(e₁, …, e_k)` either has fewer than `k` letters, or has a
  letter on the boundary of some `eᵢ`. Neither happens in the open cell, so the characteristic map,
  continuous on the compact closed ball with values in the Hausdorff space `J W`, restricts to a
  homeomorphism of the open ball onto the open cell
  (`ContinuousOn.continuousOn_invFunOn_image_of_isCompact`).
* The topology of `J W` is the final topology of the maps `S → Wⁿ → J W` for compact Hausdorff
  `S` (`TauCeti.JamesReducedProduct.isClosed_iff`). The image of such a map in `Wⁿ` has
  coordinates in finitely many closed cells of `W`, so `S` is covered by finitely many closed sets
  each mapped into a single closed cell of `J W`. This is the weak topology.

## Main definitions

* `TauCeti.JamesReducedProduct.Cell`: the cells of `J W`.
* `TauCeti.JamesReducedProduct.cellFun`: their characteristic maps.
* `TauCeti.JamesReducedProduct.cwComplex`: the CW structure on `J W`.
* `TauCeti.JamesReducedProduct.filtrationSubcomplex`: the stage `J_r W` as a subcomplex.

## Main results

* `TauCeti.JamesReducedProduct.openCell_cellEquiv_symm`,
  `TauCeti.JamesReducedProduct.closedCell_cellEquiv_symm`: the open and closed cells of `J W`.
* `TauCeti.JamesReducedProduct.one_mem_skeletonLT_one`: the empty word is a `0`-cell.
* `TauCeti.JamesReducedProduct.exists_cwComplex`: `J W` is a Hausdorff CW complex in which every
  stage of the word-length filtration is a subcomplex.
* `TauCeti.JamesReducedProduct.cwType`: if `W` has CW type and its basepoint has the homotopy
  extension property, then `J W` has CW type.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, p. 224, the CW structure of `J(X)`.
* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
-/

public section

noncomputable section

open Function Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti.JamesReducedProduct

variable {W : Type u} [TopologicalSpace W] [CWComplex (univ : Set W)] {w₀ : W}

/-! ### The cells and their characteristic maps -/

variable (W w₀) in
/-- The `n`-cells of the James reduced product `J W` of a CW complex: the finite sequences
`(e₁, …, e_k)` of cells of `W` whose open cells do not contain the basepoint, of total
dimension `n`. -/
@[ext]
structure Cell (n : ℕ) : Type u where
  /-- The number `k` of letters. -/
  length : ℕ
  /-- The letters `e₁, …, e_k`, cells of `W`. -/
  letters : Fin length → Σ m, cell (univ : Set W) m
  /-- No letter is the cell of the basepoint. -/
  basepoint_notMem (j : Fin length) : w₀ ∉ openCell (letters j).1 (letters j).2
  /-- The dimension of the cell is the sum of the dimensions of its letters. -/
  sum_dim (n) : ∑ j, (letters j).1 = n

/-- The characteristic map of the cell `c = (e₁, …, e_k)` of `J W`: a point of the cube is split
into blocks along the dimensions of the `eᵢ`, and goes to the reduced word of the images of the
blocks under the characteristic maps of the `eᵢ`. -/
def cellFun {n : ℕ} (c : Cell W w₀ n) (y : Fin n → ℝ) : JamesReducedProduct W w₀ :=
  mk fun j ↦
    RelCWComplex.map (c.letters j).1 (c.letters j).2 (Fin.blockIsometryOfEq c.sum_dim y j)

theorem cellFun_apply {n : ℕ} (c : Cell W w₀ n) (y : Fin n → ℝ) :
    cellFun c y = mk fun j ↦
      RelCWComplex.map (c.letters j).1 (c.letters j).2 (Fin.blockIsometryOfEq c.sum_dim y j) :=
  (rfl)

/-- The image of a set of the cube under the characteristic map of a cell of `J W`. -/
private theorem image_cellFun {n : ℕ} (c : Cell W w₀ n) (s : Set (Fin n → ℝ)) :
    cellFun c '' s =
      mk '' (Pi.map (fun j ↦ ⇑(RelCWComplex.map (c.letters j).1 (c.letters j).2)) ''
        (Fin.blockIsometryOfEq c.sum_dim '' s)) := by
  rw [image_image, image_image]
  -- `cellFun c` is by definition `mk ∘ Pi.map _ ∘ Fin.blockIsometryOfEq c.sum_dim`.
  rfl

/-- The image of the open ball under the characteristic map of the cell `(e₁, …, e_k)` is the set
of reduced words `x₁ ⋯ x_k` with `xᵢ` in the open cell of `eᵢ`. -/
theorem image_ball_cellFun {n : ℕ} (c : Cell W w₀ n) :
    cellFun c '' ball 0 1 = mk '' univ.pi fun j ↦ openCell (c.letters j).1 (c.letters j).2 := by
  rw [image_cellFun, Fin.image_ball_blockIsometryOfEq _ one_pos, piMap_image_univ_pi]
  simp only [openCell]

/-- The image of the closed ball under the characteristic map of the cell `(e₁, …, e_k)` is the set
of reduced words of the words `x₁ ⋯ x_k` with `xᵢ` in the closed cell of `eᵢ`. -/
theorem image_closedBall_cellFun {n : ℕ} (c : Cell W w₀ n) :
    cellFun c '' closedBall 0 1 =
      mk '' univ.pi fun j ↦ closedCell (c.letters j).1 (c.letters j).2 := by
  rw [image_cellFun, Fin.image_closedBall_blockIsometryOfEq _ zero_le_one, piMap_image_univ_pi]
  simp only [closedCell]

/-- A letter in the open cell of a letter of a cell of `J W` is not the basepoint. -/
private theorem ne_of_mem_openCell {n : ℕ} (c : Cell W w₀ n) {j : Fin c.length} {x : W}
    (hx : x ∈ openCell (c.letters j).1 (c.letters j).2) : x ≠ w₀ :=
  fun h ↦ c.basepoint_notMem j (h ▸ hx)

/-- The reduced word of a word whose letters lie in the open cells of the letters of a cell of
`J W` has as many letters as the cell. -/
private theorem length_mk_of_mem_pi_openCell {n : ℕ} (c : Cell W w₀ n) {v : Fin c.length → W}
    (hv : v ∈ univ.pi fun j ↦ openCell (c.letters j).1 (c.letters j).2) :
    length (mk v : JamesReducedProduct W w₀) = c.length :=
  length_mk_eq_iff.2 fun j ↦ ne_of_mem_openCell c (hv j (mem_univ j))

/-- The characteristic map of a cell of `J W` is injective on the open ball. -/
theorem injOn_cellFun {n : ℕ} (c : Cell W w₀ n) : InjOn (cellFun c) (ball 0 1) := by
  intro y hy y' hy' h
  have hball {y : Fin n → ℝ} (hy : y ∈ ball 0 1) (j : Fin c.length) :
      Fin.blockIsometryOfEq c.sum_dim y j ∈
        (RelCWComplex.map (c.letters j).1 (c.letters j).2).source := by
    rw [source_eq]
    exact (Fin.mem_ball_iff_blockIsometryOfEq one_pos).1 hy j
  have hne {y : Fin n → ℝ} (hy : y ∈ ball 0 1) (j : Fin c.length) :
      RelCWComplex.map (c.letters j).1 (c.letters j).2 (Fin.blockIsometryOfEq c.sum_dim y j) ≠
        w₀ :=
    ne_of_mem_openCell c (mem_image_of_mem _ ((Fin.mem_ball_iff_blockIsometryOfEq one_pos).1 hy j))
  have hletters := mk_injOn (hne hy) (hne hy') h
  exact (Fin.blockIsometryOfEq c.sum_dim).injective <| funext fun j ↦
    (RelCWComplex.map _ _).injOn (hball hy j) (hball hy' j) (congrFun hletters j)

/-- The characteristic map of a cell of `J W`, as a partial equivalence defined on the open ball. -/
def cellMap {n : ℕ} (c : Cell W w₀ n) : PartialEquiv (Fin n → ℝ) (JamesReducedProduct W w₀) :=
  (injOn_cellFun c).toPartialEquiv _ _

@[simp]
theorem coe_cellMap {n : ℕ} (c : Cell W w₀ n) : ⇑(cellMap c) = cellFun c :=
  (rfl)

/-- The characteristic map of a cell of `J W` is defined on the open ball. -/
@[simp]
theorem source_cellMap {n : ℕ} (c : Cell W w₀ n) : (cellMap c).source = ball 0 1 :=
  (rfl)

/-- The characteristic map of a cell of `J W` has as target the image of the open ball. -/
@[simp]
theorem target_cellMap {n : ℕ} (c : Cell W w₀ n) : (cellMap c).target = cellFun c '' ball 0 1 :=
  (rfl)

/-- The characteristic map of a cell of `J W` is continuous on the closed ball. -/
theorem continuousOn_cellFun {n : ℕ} (c : Cell W w₀ n) :
    ContinuousOn (cellFun c) (closedBall 0 1) :=
  continuousOn_iff_continuous_domRestrict.2 <| continuous_mk <| continuous_pi fun j ↦
    (continuousOn _ _).comp_continuous ((continuous_apply j).comp
      ((Fin.blockIsometryOfEq c.sum_dim).continuous.comp continuous_subtypeVal)) fun y ↦
        (Fin.mem_closedBall_iff_blockIsometryOfEq zero_le_one).1 y.property j

/-- The boundary sphere of a cell of `J W` maps outside its open cell: a word on the boundary has a
letter on the boundary of a cell of `W`, or is shorter. -/
private theorem disjoint_image_sphere_cellFun {n : ℕ} (c : Cell W w₀ n) :
    Disjoint (cellFun c '' sphere 0 1) (cellFun c '' ball 0 1) := by
  rw [image_ball_cellFun, disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨v, hv, h⟩
  obtain ⟨j, hj⟩ := Fin.exists_mem_sphere_blockIsometryOfEq one_pos hy
  -- The word of letters of `y` has all `k` letters, so it is the word `v`.
  have hlen := congrArg length h
  rw [length_mk_of_mem_pi_openCell c hv, cellFun_apply, eq_comm, length_mk_eq_iff] at hlen
  have hv' := mk_injOn (fun i ↦ ne_of_mem_openCell c (hv i (mem_univ i))) hlen h
  exact (disjoint_cellFrontier_openCell le_rfl).ne_of_mem (mem_image_of_mem _ hj)
    (hv j (mem_univ j)) (congrFun hv' j).symm

/-- The inverse of the characteristic map of a cell of `J W` is continuous on the open cell. -/
theorem continuousOn_symm_cellMap [T2Space W] {n : ℕ} (c : Cell W w₀ n) :
    ContinuousOn (cellMap c).symm (cellMap c).target :=
  (continuousOn_cellFun c).continuousOn_invFunOn_image_of_isCompact (isCompact_closedBall 0 1)
    ball_subset_closedBall (injOn_cellFun c)
      (by rw [closedBall_sdiff_ball]; exact disjoint_image_sphere_cellFun c)

/-- Two cells of `J W` with intersecting open cells are equal. -/
theorem pairwiseDisjoint_cellFun :
    (univ : Set (Σ n, Cell W w₀ n)).PairwiseDisjoint fun c ↦ cellFun c.2 '' ball 0 1 := by
  rintro ⟨n, c⟩ - ⟨n', c'⟩ - hne
  simp only [onFun, image_ball_cellFun, disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', h⟩
  obtain ⟨k, a, ha, hn⟩ := c
  obtain ⟨k', a', ha', hn'⟩ := c'
  -- Both words have all their letters, so the two sequences of cells have the same length.
  have hlen := congrArg length h
  rw [length_mk_of_mem_pi_openCell _ hv', length_mk_of_mem_pi_openCell _ hv] at hlen
  subst hlen
  obtain rfl := mk_injOn (fun i ↦ ne_of_mem_openCell _ (hv' i (mem_univ i)))
    (fun i ↦ ne_of_mem_openCell _ (hv i (mem_univ i))) h
  -- Each letter lies in the open cells of both letters of the cells.
  obtain rfl : a' = a := funext fun j ↦ eq_of_not_disjoint_openCell
    (not_disjoint_iff.2 ⟨v' j, hv' j (mem_univ j), hv j (mem_univ j)⟩)
  obtain rfl := hn'.symm.trans hn
  exact hne rfl

/-! ### Deleting the cell of the basepoint -/

/-- **Deleting the cell of the basepoint.** If the basepoint is a `0`-cell, then for any sequence
`(e₁, …, e_k)` of cells of `W`, deleting the cell of the basepoint gives a sequence of the same
total dimension, none of whose open cells contains the basepoint, such that every word with letters
in the closed cells of `e₁, …, e_k` reduces to a word with letters in the closed cells of the new
sequence. -/
private theorem exists_image_pi_closedCell_subset [T2Space W]
    (hw₀ : ∃ i : cell (univ : Set W) 0, RelCWComplex.map 0 i 0 = w₀) {k : ℕ}
    (a : Fin k → Σ m, cell (univ : Set W) m) :
    ∃ b : Σ k, Fin k → Σ m, cell (univ : Set W) m,
      (∀ j, w₀ ∉ openCell (b.2 j).1 (b.2 j).2) ∧ ∑ j, (b.2 j).1 = ∑ j, (a j).1 ∧
        (mk '' univ.pi fun j ↦ closedCell (a j).1 (a j).2 : Set (JamesReducedProduct W w₀)) ⊆
          mk '' univ.pi fun j ↦ closedCell (b.2 j).1 (b.2 j).2 := by
  have hx : w₀ ∈ skeletonLT (univ : Set W) 1 :=
    hw₀.elim fun i₀ h ↦ h ▸ (zeroCellCenter _ i₀).property
  induction k with
  | zero => exact ⟨⟨0, a⟩, finZeroElim, rfl, subset_rfl⟩
  | succ k ih =>
    obtain ⟨b, hb, hsum, hsub⟩ := ih (Fin.tail a)
    have htail {v : Fin (k + 1) → W} (hv : v ∈ univ.pi fun j ↦ closedCell (a j).1 (a j).2) :
        (mk (Fin.tail v) : JamesReducedProduct W w₀) ∈
          mk '' univ.pi fun j ↦ closedCell (b.2 j).1 (b.2 j).2 :=
      hsub ⟨Fin.tail v, fun j _ ↦ hv j.succ (mem_univ _), rfl⟩
    by_cases h₀ : w₀ ∈ openCell (a 0).1 (a 0).2
    · -- The first cell is the cell of the basepoint: delete it.
      have hdim := eq_zero_of_mem_skeletonLT_one_of_mem_openCell hx h₀
      have hcell := closedCell_eq_singleton_of_mem_openCell hx h₀
      refine ⟨b, hb, by rw [hsum, Fin.sum_univ_succ, hdim, zero_add, Fin.tail_def], ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hv₀ : v 0 = w₀ := by simpa [hcell] using hv 0 (mem_univ 0)
      rw [← Fin.cons_self_tail v, mk_cons, hv₀, letter_basepoint, one_mul]
      exact htail hv
    · -- The first cell is a letter: keep it.
      refine ⟨⟨b.1 + 1, Fin.cons (a 0) b.2⟩, Fin.cases h₀ hb, ?_, ?_⟩
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum, Fin.tail_def]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨v', hv', he⟩ := htail hv
      refine ⟨Fin.cons (v 0) v', Fin.forall_fin_succ.2 ⟨fun _ ↦ ?_, fun j _ ↦ ?_⟩, ?_⟩
      · exact hv 0 (mem_univ 0)
      · exact hv' j (mem_univ j)
      · rw [mk_cons, he, ← mk_cons, Fin.cons_self_tail]

/-- The cell of `J W` given by a sequence of cells of `W` none of whose open cells contains the
basepoint. -/
private abbrev toCell (b : Σ k, Fin k → Σ m, cell (univ : Set W) m)
    (hb : ∀ j, w₀ ∉ openCell (b.2 j).1 (b.2 j).2) : Σ n, Cell W w₀ n :=
  ⟨_, b.1, b.2, hb, rfl⟩

/-! ### The axioms of a CW complex -/

/-- The boundary of a cell of `J W` lies in finitely many closed cells of smaller dimension. -/
private theorem exists_finset_mapsTo_cellFun [T2Space W]
    (hw₀ : ∃ i : cell (univ : Set W) 0, RelCWComplex.map 0 i 0 = w₀)
    {n : ℕ} (c : Cell W w₀ n) :
    ∃ I : Π m, Finset (Cell W w₀ m), MapsTo (cellFun c) (sphere 0 1)
      (⋃ (m < n) (c' ∈ I m), cellFun c' '' closedBall 0 1) := by
  classical
  obtain ⟨k, a, ha, rfl⟩ := c
  -- The boundary of each letter lies in finitely many closed cells of `W` of smaller dimension.
  choose I hI using fun j ↦ CWComplex.cellFrontier_subset_finite_closedCell (a j).1 (a j).2
  choose b hb hbsum hbsub using fun t : Fin k → Σ m, cell (univ : Set W) m ↦
    exists_image_pi_closedCell_subset hw₀ t
  -- The cells of `J W` obtained by replacing one letter by such a cell.
  let F : Set (Σ n, Cell W w₀ n) := range fun p : Σ j : Fin k,
    (((Finset.range (a j).1).sigma (I j) : Finset (Σ m, cell (univ : Set W) m)) : Set _) ↦
      toCell (b (update a p.1 p.2.val)) (hb _)
  have hF : F.Finite := finite_range _
  refine ⟨fun m ↦ hF.toFinset.preimage (Sigma.mk m) sigma_mk_injective.injOn, fun y hy ↦ ?_⟩
  obtain ⟨j, hj⟩ := Fin.exists_mem_sphere_blockIsometryOfEq one_pos hy
  have hyc := (Fin.mem_closedBall_iff_blockIsometryOfEq (h := rfl) zero_le_one).1
    (sphere_subset_closedBall hy)
  obtain ⟨m, hm, f, hf, hyf⟩ := by simpa using hI j (mem_image_of_mem _ hj)
  refine mem_iUnion₂.2 ⟨_, ?_, mem_iUnion₂.2 ⟨(toCell (b (update a j ⟨m, f⟩)) (hb _)).2, ?_, ?_⟩⟩
  · -- Replacing the `j`-th letter lowers the dimension.
    refine (hbsum _).trans_lt <|
      Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, by simpa using hm⟩
    rcases eq_or_ne i j with rfl | hi
    · simpa using hm.le
    · simp [hi]
  · exact Finset.mem_preimage.2 (hF.mem_toFinset.2 ⟨⟨j, ⟨m, f⟩, by simp [hm, hf]⟩, rfl⟩)
  · rw [image_closedBall_cellFun]
    refine hbsub _ ⟨_, fun i _ ↦ ?_, rfl⟩
    dsimp only
    rcases eq_or_ne i j with rfl | hi
    · rw [update_self]
      exact hyf
    · rw [update_of_ne hi]
      exact mem_image_of_mem _ (hyc i)

/-- The closed cells of `J W` cover it. -/
private theorem iUnion_cellFun [T2Space W]
    (hw₀ : ∃ i : cell (univ : Set W) 0, RelCWComplex.map 0 i 0 = w₀) :
    ⋃ (n : ℕ) (c : Cell W w₀ n), cellFun c '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun w ↦ ?_
  obtain ⟨k, v, rfl⟩ := exists_mk_eq w
  -- Each letter lies in a closed cell of `W`.
  have hv (j : Fin k) : v j ∈ ⋃ (m : ℕ) (i : cell (univ : Set W) m), closedCell m i := by
    rw [CWComplex.union]
    exact mem_univ _
  choose m i hvi using fun j ↦ mem_iUnion₂.1 (hv j)
  obtain ⟨b, hb, -, hsub⟩ := exists_image_pi_closedCell_subset hw₀ fun j ↦ ⟨m j, i j⟩
  refine mem_iUnion₂.2 ⟨_, (toCell b hb).2, ?_⟩
  rw [image_closedBall_cellFun]
  exact hsub ⟨v, fun j _ ↦ hvi j, rfl⟩

/-- **The weak topology of `J W`.** A set meeting every closed cell of `J W` in a closed set is
closed. -/
private theorem isClosed_of_isClosed_inter_cellFun [T2Space W]
    (hw₀ : ∃ i : cell (univ : Set W) 0, RelCWComplex.map 0 i 0 = w₀)
    {A : Set (JamesReducedProduct W w₀)}
    (hA : ∀ (n : ℕ) (c : Cell W w₀ n), IsClosed (A ∩ cellFun c '' closedBall 0 1)) :
    IsClosed A := by
  refine isClosed_iff.2 fun k S g ↦ ?_
  have hg : Continuous fun s ↦ (mk (g s) : JamesReducedProduct W w₀) :=
    continuous_iff.1 continuous_id k S g
  -- The `j`-th coordinates of the compact family `g` lie in finitely many closed cells of `W`.
  have hfin (j : Fin k) : ∃ I : Set (Σ m, cell (univ : Set W) m), I.Finite ∧
      ∀ s, ∃ a ∈ I, g s j ∈ closedCell a.1 a.2 := by
    obtain ⟨I, hI, hsub⟩ := exists_finite_inter_subset_union_iUnion_closedCell_of_isCompact
      (C := (univ : Set W)) (isCompact_range ((continuous_apply j).comp g.continuous))
    exact ⟨I, hI, fun s ↦ by simpa using hsub ⟨mem_range_self s, mem_univ _⟩⟩
  choose I hI hgI using hfin
  choose b hb _ hbsub using fun t : Fin k → Σ m, cell (univ : Set W) m ↦
    exists_image_pi_closedCell_subset hw₀ t
  -- So `S` is covered by finitely many closed sets, each mapped into one closed cell of `J W`.
  have hcover : (fun s ↦ (mk (g s) : JamesReducedProduct W w₀)) ⁻¹' A =
      ⋃ t ∈ univ.pi I, (⋂ j, (fun s ↦ g s j) ⁻¹' closedCell (t j).1 (t j).2) ∩
        (fun s ↦ (mk (g s) : JamesReducedProduct W w₀)) ⁻¹'
          (A ∩ cellFun (toCell (b t) (hb t)).2 '' closedBall 0 1) := by
    refine Subset.antisymm (fun s hs ↦ ?_) (iUnion₂_subset fun _ _ ↦ inter_subset_right.trans
      (preimage_mono inter_subset_left))
    choose t ht hgt using fun j ↦ hgI j s
    refine mem_iUnion₂.2 ⟨t, fun j _ ↦ ht j, mem_iInter.2 hgt, hs, ?_⟩
    rw [image_closedBall_cellFun]
    exact hbsub t ⟨g s, fun j _ ↦ hgt j, rfl⟩
  rw [hcover]
  refine (Finite.pi hI).isClosed_biUnion fun t _ ↦ (isClosed_iInter fun j ↦ ?_).inter
    ((hA _ _).preimage hg)
  exact isClosed_closedCell.preimage ((continuous_apply j).comp g.continuous)

/-! ### The CW structure -/

/-- **The CW structure of the James reduced product.** For a Hausdorff CW complex `W` whose
basepoint is a `0`-cell, the cells of `J W` are the finite sequences `(e₁, …, e_k)` of cells of
`W` other than the basepoint, of dimension the sum of the dimensions of the `eᵢ`, with
characteristic maps `TauCeti.JamesReducedProduct.cellMap`. -/
@[instance_reducible]
def cwComplex [T2Space W] (hw₀ : ∃ i : cell (univ : Set W) 0, RelCWComplex.map 0 i 0 = w₀) :
    CWComplex (univ : Set (JamesReducedProduct W w₀)) where
  cell := Cell W w₀
  map _ c := cellMap c
  source_eq _ _ := rfl
  continuousOn _ c := continuousOn_cellFun c
  continuousOn_symm _ c := continuousOn_symm_cellMap c
  pairwiseDisjoint' := pairwiseDisjoint_cellFun
  mapsTo' _ c := exists_finset_mapsTo_cellFun hw₀ c
  closed' _ _ hA := isClosed_of_isClosed_inter_cellFun hw₀ hA
  union' := iUnion_cellFun hw₀

variable [T2Space W] (hw₀ : ∃ i : cell (univ : Set W) 0, RelCWComplex.map 0 i 0 = w₀)

/-- The `n`-cells of the CW structure `TauCeti.JamesReducedProduct.cwComplex` on `J W` are the
cells `TauCeti.JamesReducedProduct.Cell`, by construction. -/
def cellEquiv (n : ℕ) :
    letI := cwComplex hw₀
    cell (univ : Set (JamesReducedProduct W w₀)) n ≃ Cell W w₀ n :=
  Equiv.refl _

/-- The characteristic maps of the CW structure on `J W` are the maps
`TauCeti.JamesReducedProduct.cellFun`. -/
@[simp]
theorem map_cellEquiv_symm {n : ℕ} (c : Cell W w₀ n) :
    letI := cwComplex hw₀
    ⇑(RelCWComplex.map (C := (univ : Set (JamesReducedProduct W w₀))) n
      ((cellEquiv hw₀ n).symm c)) = cellFun c :=
  (rfl)

/-- The open cell of `J W` of the sequence `(e₁, …, e_k)` of cells of `W` is the set of reduced
words `x₁ ⋯ x_k` with `xᵢ` in the open cell of `eᵢ`. -/
@[simp]
theorem openCell_cellEquiv_symm {n : ℕ} (c : Cell W w₀ n) :
    letI := cwComplex hw₀
    openCell (C := (univ : Set (JamesReducedProduct W w₀))) n ((cellEquiv hw₀ n).symm c) =
      mk '' univ.pi fun j ↦ openCell (c.letters j).1 (c.letters j).2 :=
  image_ball_cellFun c

/-- The closed cell of `J W` of the sequence `(e₁, …, e_k)` of cells of `W` is the set of reduced
words of the words `x₁ ⋯ x_k` with `xᵢ` in the closed cell of `eᵢ`. -/
@[simp]
theorem closedCell_cellEquiv_symm {n : ℕ} (c : Cell W w₀ n) :
    letI := cwComplex hw₀
    closedCell (C := (univ : Set (JamesReducedProduct W w₀))) n ((cellEquiv hw₀ n).symm c) =
      mk '' univ.pi fun j ↦ closedCell (c.letters j).1 (c.letters j).2 :=
  image_closedBall_cellFun c

/-- **The empty word is a `0`-cell** of the CW structure `TauCeti.JamesReducedProduct.cwComplex`
on `J W`, the cell without letters. -/
theorem one_mem_skeletonLT_one :
    letI := cwComplex hw₀
    (1 : JamesReducedProduct W w₀) ∈
      skeletonLT (univ : Set (JamesReducedProduct W w₀)) 1 := by
  let _ := cwComplex hw₀
  let c : Cell W w₀ 0 := ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp⟩
  refine CWComplex.mem_skeletonLT_iff.2 ⟨0, by norm_num, (cellEquiv hw₀ 0).symm c, ?_⟩
  rw [openCell_cellEquiv_symm]
  exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp⟩

/-- The stage `J_r W` of the word-length filtration is the subcomplex of the cells of `J W` with at
most `r` letters. -/
def filtrationSubcomplex (r : ℕ) :
    letI := cwComplex hw₀
    Subcomplex (univ : Set (JamesReducedProduct W w₀)) :=
  letI := cwComplex hw₀
  { carrier := filtration W w₀ r
    I := fun n ↦ {c | (cellEquiv hw₀ n c).length ≤ r}
    closed' := isClosed_filtration isClosed_singleton r
    union' := by
      rw [empty_union]
      refine Subset.antisymm (iUnion₂_subset fun n c ↦ ?_) fun w hw ↦ ?_
      · rintro _ ⟨y, -, rfl⟩
        rw [← (cellEquiv hw₀ n).symm_apply_apply c, map_cellEquiv_symm, cellFun_apply]
        exact mem_filtration_iff.2 ((length_mk_le _).trans c.property)
      · -- `w` lies in an open cell, whose number of letters is the length of `w`.
        obtain ⟨n, c, hwc⟩ := mem_iUnion₂.1
          ((CWComplex.iUnion_openCell_eq_complex (C := (univ : Set (JamesReducedProduct W w₀))))
            ▸ mem_univ w)
        have hwc' := hwc
        rw [← (cellEquiv hw₀ n).symm_apply_apply c, openCell_cellEquiv_symm] at hwc'
        obtain ⟨v, hv, rfl⟩ := hwc'
        refine mem_iUnion₂.2 ⟨n, ⟨c, ?_⟩, hwc⟩
        rw [mem_ofPred_eq, ← length_mk_of_mem_pi_openCell _ hv]
        exact mem_filtration_iff.1 hw }

@[simp]
theorem coe_filtrationSubcomplex (r : ℕ) :
    letI := cwComplex hw₀
    (filtrationSubcomplex hw₀ r : Set (JamesReducedProduct W w₀)) = filtration W w₀ r :=
  (rfl)

/-- The cells of the subcomplex `J_r W` of `J W` are the cells with at most `r` letters. -/
@[simp]
theorem mem_filtrationSubcomplex_I (r : ℕ) {n : ℕ}
    (c : letI := cwComplex hw₀; cell (univ : Set (JamesReducedProduct W w₀)) n) :
    letI := cwComplex hw₀
    c ∈ (filtrationSubcomplex hw₀ r).I n ↔ (cellEquiv hw₀ n c).length ≤ r :=
  Iff.rfl

include hw₀ in
/-- **The James reduced product of a CW complex is a CW complex.** For a Hausdorff CW complex `W`
whose basepoint is a `0`-cell, `J W` is a Hausdorff CW complex in which every stage `J_r W` of the
word-length filtration is a subcomplex. -/
theorem exists_cwComplex :
    T2Space (JamesReducedProduct W w₀) ∧
      ∃ _ : CWComplex (univ : Set (JamesReducedProduct W w₀)),
        ∀ r, ∃ E : Subcomplex (univ : Set (JamesReducedProduct W w₀)),
          (E : Set (JamesReducedProduct W w₀)) = filtration W w₀ r :=
  ⟨inferInstance, cwComplex hw₀, fun r ↦ ⟨filtrationSubcomplex hw₀ r, rfl⟩⟩

omit [T2Space W] [CWComplex (univ : Set W)] in
/-- **The James reduced product of a space of CW type has CW type**, if the basepoint has the
homotopy extension property. -/
theorem cwType [CWType W] (h : HasHomotopyExtensionProperty ({w₀} : Set W)) :
    CWType (JamesReducedProduct W w₀) := by
  -- Pass to a pointed CW model of `W`, whose basepoint is the point of a `0`-cell.
  obtain ⟨K, _, _, _, k, f, g, hk, hf, -, hgf, hfg⟩ := CWType.exists_homotopicRel_cwComplex h
  let := cwComplex (CWComplex.mem_skeletonLT_one_iff.1 hk)
  exact (mapHomotopyEquiv hf hgf hfg).cwType

end TauCeti.JamesReducedProduct
