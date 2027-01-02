/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Promotion.ShapeTriangle

/-!
# The operator `Δ` on standard tableaux

Let `T` be a standard Young tableau. The tableau `ΔT` is obtained from `T` by deleting the label
`0`, lowering the other labels by `1` and rectifying the skew tableau that is left. If `T` is not
empty, then the rectification consists of one inward slide, into the cell `(0, 0)` of the deleted
label. So `ΔT` has one cell fewer than `T`.

The iterate `Δ^k T` is the rectification of the tableau of the labels at least `k`, lowered by `k`.
Its shape is the diagram `T.shapeTriangle k n` in the last column of the triangle of shapes of `T`,
for `n` the number of cells. Therefore the shapes of the iterates give the labels of the evacuation
of `T`, which is defined through linear extensions: the labels below `j` in the evacuation fill the
shape of `Δ^(n - j) T`. This is the definition of evacuation by slides.

`Δ` changes the shape, so here it acts on the type `Σ μ, StandardYoungTableau μ` of standard
tableaux of all shapes, on which it can be iterated. On the empty tableau it is the identity.

For example, the tableau `T` with rows `0 2` and `1` has the iterates `ΔT` with the row `0 1` and
`Δ²T` with the row `0`. So the evacuation of `T` has its label `0` in the cell `(0, 0)` and its
label `1` in the cell `(0, 1)`, and its rows are `0 1` and `2`.

## Main definitions

* `TauCeti.StandardYoungTableau.delta`: the operator `Δ`.

## Main results

* `TauCeti.StandardYoungTableau.sigma_delta_eq_slide`: `ΔT` is a slide into `(0, 0)`.
* `TauCeti.StandardYoungTableau.shapeTriangle_delta`: the triangle of shapes of `ΔT`.
* `TauCeti.SkewStandardYoungTableau.delta_iterate_rectify`: the iterates of `Δ` are rectifications.
  `TauCeti.StandardYoungTableau.delta_iterate_eq_rectify_restrict` is the case of a straight shape.
* `TauCeti.StandardYoungTableau.evacuation_apply_lt_iff_mem_delta_iterate`: the labels of the
  evacuation in terms of the iterates of `Δ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999), Appendix 1
  by S. Fomin, Definition A1.2.8 and pp. 425--428.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The operator is
  `EnumerativeCombinatorics.delta` of `EnumerativeCombinatorics/Definitions.lean`, defined there by
  the slide. The results correspond to `EnumerativeCombinatorics.SkewFilling.IsStandard.delta` and
  `EnumerativeCombinatorics.evac_entry_lt_iff` in
  `EnumerativeCombinatorics/YoungTableau/Evacuation/DeltaOperator.lean`, and to
  `EnumerativeCombinatorics.delta_iterate_eq` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/Relabel.lean`, where the labels are lowered
  after the rectification. The proofs there follow the slides; here they compare the triangles of
  shapes.
-/

public section

namespace TauCeti.StandardYoungTableau

open YoungDiagram SkewStandardYoungTableau

variable {μ : YoungDiagram}

/-! ### The operator `Δ` -/

/-- The operator **`Δ`** on standard tableaux: delete the label `0`, lower the other labels by `1`,
and rectify. The rectification is the slide into the cell of the deleted label
(`TauCeti.StandardYoungTableau.sigma_delta_eq_slide`). The empty tableau is fixed. -/
noncomputable def delta (P : Σ μ, StandardYoungTableau μ) : Σ μ, StandardYoungTableau μ :=
  (((botEquiv P.1).symm P.2).restrict (Nat.le_add_left 1 P.1.card) rfl
    (initialDiagram_eq_outer _ (by omega))).rectify

/-- The defining equation of `Δ`. -/
theorem delta_def (P : Σ μ, StandardYoungTableau μ) :
    delta P = (((botEquiv P.1).symm P.2).restrict (Nat.le_add_left 1 P.1.card) rfl
      (initialDiagram_eq_outer _ (by omega))).rectify := (rfl)

/-- **`ΔT` is the slide into the cell of the label `0`**: it is the inward slide into `(0, 0)` of
the tableau of the labels of `T` that are at least `1`, lowered by `1`. If `T` is not empty, then
`(0, 0)` is a corner as required
(`TauCeti.SkewStandardYoungTableau.isCorner_initialDiagram_one`). -/
theorem sigma_delta_eq_slide (T : StandardYoungTableau μ)
    (hb : (((botEquiv μ).symm T).initialDiagram 1).IsCorner (0, 0)) :
    (⟨⊥, _, (botEquiv _).symm (delta ⟨μ, T⟩).2⟩ :
        Σ inner outer, SkewStandardYoungTableau inner outer) =
      ⟨_, _, (((botEquiv μ).symm T).restrict (Nat.le_add_left 1 μ.card) rfl
        (initialDiagram_eq_outer _ (by omega))).slide hb⟩ := by
  rw [← sigma_rectify_eq_self _ (erase_initialDiagram_one _), rectify_slide, delta_def]

/-- **`Δ` removes the first row of the triangle of shapes**: the diagram at `(i, j)` in the
triangle of `ΔT` is the one at `(i + 1, j + 1)` in the triangle of `T`. -/
@[simp]
theorem shapeTriangle_delta (P : Σ μ, StandardYoungTableau μ) (i j : ℕ) :
    (delta P).2.shapeTriangle i j = P.2.shapeTriangle (i + 1) (j + 1) := by
  rw [delta_def, shapeTriangle_rectify_restrict, rectify_bot, Equiv.apply_symm_apply,
    shapeTriangle_min_right _ (Nat.le_succ _)]

/-- The iterate `Δ^k` removes the first `k` rows of the triangle of shapes. -/
@[simp]
theorem shapeTriangle_delta_iterate (P : Σ μ, StandardYoungTableau μ) (k i j : ℕ) :
    (delta^[k] P).2.shapeTriangle i j = P.2.shapeTriangle (i + k) (j + k) := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', shapeTriangle_delta, ih, Nat.add_assoc, Nat.add_assoc,
      Nat.add_comm 1 k]

/-! ### The shapes of the iterates -/

/-- The iterate `Δ^k` removes `k` cells, or all cells if there are fewer than `k`. -/
@[simp]
theorem card_delta_iterate_fst (P : Σ μ, StandardYoungTableau μ) (k : ℕ) :
    (delta^[k] P).1.card = P.1.card - k := by
  rw [← shapeTriangle_zero_left_of_card_le (delta^[k] P).2 (Nat.le_add_right _ P.1.card),
    shapeTriangle_delta_iterate, card_shapeTriangle]
  omega

/-- `Δ` removes one cell from a nonempty tableau. -/
@[simp]
theorem card_delta_fst (P : Σ μ, StandardYoungTableau μ) : (delta P).1.card = P.1.card - 1 :=
  card_delta_iterate_fst P 1

/-- **The shapes of the iterates of `Δ`** are the last column of the triangle of shapes: for a
tableau with `n` cells, the shape of its image under `Δ^k` is the diagram at `(k, n)`. -/
theorem delta_iterate_fst (P : Σ μ, StandardYoungTableau μ) (k : ℕ) :
    (delta^[k] P).1 = P.2.shapeTriangle k P.1.card := by
  rw [← shapeTriangle_zero_left_of_card_le (delta^[k] P).2 (j := P.1.card) (by simp),
    shapeTriangle_delta_iterate, Nat.zero_add, shapeTriangle_of_card_le _ (Nat.le_add_right _ k)]

/-- The shape of `ΔT` is the diagram at `(1, n)` in the triangle of shapes of `T`, for `n` the
number of cells. -/
theorem delta_fst (P : Σ μ, StandardYoungTableau μ) :
    (delta P).1 = P.2.shapeTriangle 1 P.1.card :=
  delta_iterate_fst P 1

/-- The shape of a nonempty tableau covers that of its image under `Δ` in Young's lattice. -/
theorem delta_fst_covBy (P : Σ μ, StandardYoungTableau μ) (h : 0 < P.1.card) :
    (delta P).1 ⋖ P.1 := by
  simpa [delta_fst] using P.2.shapeTriangle_succ_left_covBy h h

/-- `Δ` fixes the empty tableau and no other. -/
@[simp]
theorem delta_eq_self_iff {P : Σ μ, StandardYoungTableau μ} : delta P = P ↔ P.1.card = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := card_delta_fst P
    rw [h] at this
    omega
  · have hbot (i j : ℕ) : P.2.shapeTriangle i j = ⊥ := by
      rw [shapeTriangle_of_card_le _ (h.trans_le j.zero_le),
        shapeTriangle_of_le _ (h.trans_le i.zero_le)]
    refine sigma_eq_iff_forall_shapeTriangle_zero_left_eq.mpr fun j => ?_
    rw [shapeTriangle_delta, hbot, hbot]

/-- **The labels of the evacuation**: for a tableau `T` with `n` cells, a cell has a label less than
`j` in the evacuation of `T` exactly when it lies in the shape of `Δ^(n - j) T`. -/
theorem evacuation_apply_lt_iff_mem_delta_iterate (T : StandardYoungTableau μ) (c : ↥μ.cells)
    (j : ℕ) :
    (μ.evacuation T c : ℕ) < j ↔ (c : ℕ × ℕ) ∈ (delta^[μ.card - j] ⟨μ, T⟩).1 := by
  rw [delta_iterate_fst, evacuation_apply_lt_iff]

end TauCeti.StandardYoungTableau

namespace TauCeti.SkewStandardYoungTableau

open StandardYoungTableau

variable {inner outer κ : YoungDiagram} {k l : ℕ}

/-- **The iterates of `Δ` are rectifications**: applying `Δ^k` to the rectification of a standard
skew tableau `T` gives the rectification of the tableau of the labels of `T` that are at least `k`,
lowered by `k`. Here `l` is any upper bound of `k` and of the number of cells. A tableau of straight
shape is its own rectification (`TauCeti.SkewStandardYoungTableau.rectify_bot`). -/
theorem delta_iterate_rectify
    (T : SkewStandardYoungTableau inner outer) (hkl : k ≤ l) (hl : outer.card - inner.card ≤ l)
    (hκ : T.initialDiagram k = κ) :
    delta^[k] T.rectify = (T.restrict hkl hκ (T.initialDiagram_eq_outer hl)).rectify := by
  refine sigma_eq_iff_forall_shapeTriangle_zero_left_eq.mpr fun j => ?_
  rw [shapeTriangle_delta_iterate, shapeTriangle_rectify_restrict,
    shapeTriangle_min_right _ (T.card_rectify_fst.trans_le hl)]

end TauCeti.SkewStandardYoungTableau

namespace TauCeti.StandardYoungTableau

open SkewStandardYoungTableau

/-- **The iterates of `Δ` on a standard Young tableau**: `Δ^k T` is the rectification of the tableau
of the labels of `T` that are at least `k`, lowered by `k`. Here `l` is any upper bound of `k` and
of the number of cells. -/
theorem delta_iterate_eq_rectify_restrict {μ κ : YoungDiagram} {k l : ℕ}
    (T : StandardYoungTableau μ) (hkl : k ≤ l) (hl : μ.card ≤ l)
    (hκ : ((botEquiv μ).symm T).initialDiagram k = κ) :
    delta^[k] ⟨μ, T⟩ = (((botEquiv μ).symm T).restrict hkl hκ
      (initialDiagram_eq_outer _ ((Nat.sub_le _ _).trans hl))).rectify := by
  rw [← delta_iterate_rectify _ hkl ((Nat.sub_le _ _).trans hl), rectify_bot,
    Equiv.apply_symm_apply]

end TauCeti.StandardYoungTableau
