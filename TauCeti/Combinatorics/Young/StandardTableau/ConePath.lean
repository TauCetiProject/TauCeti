/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord
import TauCeti.Data.List.OfFn

/-!
# Standard tableaux as lattice paths in a cone

Let `μ` be a Young diagram with `n` cells and `ℓ` rows, of lengths `μ₀ ≥ ⋯ ≥ μ_(ℓ-1)`. Reading a
standard tableau of shape `μ` label by label and raising, for each label, the coordinate of its row
by one gives a lattice path `0 = v₀, v₁, …, v_n = (μ₀, …, μ_(ℓ-1))` in `ℕ^ℓ` whose steps are unit
coordinate vectors. The coordinate `r` of `v_k` is the number of labels below `k` in row `r`, so
`v_k` lists the row lengths of the diagram of the cells labelled below `k`, and the path stays in
the cone `x₀ ≥ x₁ ≥ ⋯ ≥ x_(ℓ-1)`. Conversely, every such path comes from exactly one standard
tableau. The coordinates raised by the steps form the row word of the tableau, so the equivalence
rests on the one between standard tableaux and lattice words.

## Main definitions

* `TauCeti.StandardYoungTableau.conePath`: the lattice path of a standard tableau.
* `TauCeti.StandardYoungTableau.conePathEquiv`: the equivalence between the standard tableaux of
  shape `μ` and the lattice paths in the cone from the origin to the row lengths of `μ`.

## Main results

* `TauCeti.StandardYoungTableau.conePath_succ`: the `k`-th step raises the coordinate of the row
  containing the label `k`.
* `TauCeti.StandardYoungTableau.conePath_eq_rowLen_initialDiagram`: for `k < n`, the `k`-th point
  of the path is the vector of row lengths of the diagram of the cells labelled below `k`; from
  `k = n` on it is that of `μ` (`TauCeti.StandardYoungTableau.conePath_of_card_le`).
* `YoungDiagram.natCard_conePath`: these paths are as many as the standard tableaux.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press (1999),
  Proposition 7.10.3(e).
* R. M. Adin and Y. Roichman, *Standard Young tableaux*, in *Handbook of Enumerative
  Combinatorics*, CRC Press (2015), arXiv:1408.4497, Section 2.5.
* Axiom Math, *Stanley's Enumerative Combinatorics formalized in Lean 4*
  (https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0), by Colin Defant, file
  `EnumerativeCombinatorics/YoungTableau/LatticeWord.lean`. The path of a word, its steps, and the
  proof that the cone paths are exactly the paths of lattice words follow
  `EnumerativeCombinatorics.toPath`, `EnumerativeCombinatorics.toPath_succ`,
  `EnumerativeCombinatorics.toPath_mem`, `EnumerativeCombinatorics.toPath_injective` and
  `EnumerativeCombinatorics.ncard_latticeWords_eq_ncard_conePaths`; the count follows
  `EnumerativeCombinatorics.numSYT_eq_ncard_conePaths` in
  `EnumerativeCombinatorics/YoungTableau/StandardTableauCount.lean`. The conditions defining the
  paths are those of `EnumerativeCombinatorics.conePaths` in
  `EnumerativeCombinatorics/Definitions.lean`, with coordinates indexed by the rows of `μ` instead
  of finitely supported vectors.
-/

public section

namespace TauCeti.StandardYoungTableau

open YoungTableau

variable {μ : YoungDiagram}

/-- The `k`-th point of the lattice path of a standard tableau `T` of shape `μ`: its coordinate `r`
is the number of labels below `k` in row `r`, that is, the number of letters `r` among the first
`k` letters of the row word of `T`. The coordinates are indexed by the rows of `μ`. -/
def conePath (T : StandardYoungTableau μ) (k : ℕ) (r : Fin (μ.colLen 0)) : ℕ :=
  (T.rowWord.take k).count (r : ℕ)

/-- The coordinates of the path of a tableau count the letters in the prefixes of its row word. -/
theorem conePath_apply (T : StandardYoungTableau μ) (k : ℕ) (r : Fin (μ.colLen 0)) :
    T.conePath k r = (T.rowWord.take k).count (r : ℕ) :=
  (rfl)

/-- The path of a tableau starts at the origin. -/
@[simp]
theorem conePath_zero (T : StandardYoungTableau μ) : T.conePath 0 = 0 := by
  ext r
  simp [conePath_apply]

/-- From time `μ.card` on, the path of a tableau of shape `μ` stays at the vector of row lengths of
`μ`. -/
@[simp]
theorem conePath_of_card_le (T : StandardYoungTableau μ) {k : ℕ} (hk : μ.card ≤ k) :
    T.conePath k = fun r : Fin (μ.colLen 0) => μ.rowLen r := by
  ext r
  rw [conePath_apply, List.take_of_length_le (by simpa using hk), count_rowWord]

/-- The `k`-th step of the path of a tableau raises the coordinate of the row containing the label
`k` by one. -/
theorem conePath_succ (T : StandardYoungTableau μ) (k : Fin μ.card) :
    T.conePath (k + 1) = T.conePath k +
      Pi.single ⟨rowIndex T.toTableau k, rowIndex_lt_colLen_zero T.toTableau k⟩ 1 := by
  ext r
  simp [conePath_apply, rowWord_def, List.count_take_succ_ofFn, Pi.single_apply, Fin.ext_iff,
    eq_comm]

/-- The points of the path of a tableau have weakly decreasing coordinates. -/
theorem antitone_conePath (T : StandardYoungTableau μ) (k : ℕ) : Antitone (T.conePath k) :=
  (T.isLatticeWord_rowWord.of_prefix (List.take_prefix k _)).antitone_count.comp_monotone
    Fin.val_strictMono.monotone

/-- For `k < μ.card`, the `k`-th point of the path of a tableau of shape `μ` is the vector of row
lengths of the diagram of the cells labelled below `k`. -/
theorem conePath_eq_rowLen_initialDiagram (T : StandardYoungTableau μ) (k : Fin μ.card) :
    T.conePath k = fun r : Fin (μ.colLen 0) => (T.initialDiagram k).rowLen r := by
  ext r
  rw [conePath_apply, count_take_rowWord]

/-- A standard tableau is determined by its path. -/
theorem conePath_injective : Function.Injective (conePath (μ := μ)) := fun T U h => by
  refine rowIndex_injective μ (funext fun k => ?_)
  have hk := T.conePath_succ k
  rw [h, U.conePath_succ k, add_right_inj, Pi.single_left_inj one_ne_zero, Fin.mk.injEq] at hk
  exact hk.symm

/-- Every path with unit steps from the origin to the row lengths of `μ` in the cone of weakly
decreasing vectors is the path of a standard tableau of shape `μ`. -/
private theorem exists_conePath_eq {p : Fin (μ.card + 1) → Fin (μ.colLen 0) → ℕ} (h₀ : p 0 = 0)
    (h₁ : p (Fin.last _) = fun r : Fin (μ.colLen 0) => μ.rowLen r)
    (hstep : ∀ i : Fin μ.card, ∃ r, p i.succ = p i.castSucc + Pi.single r 1)
    (hanti : ∀ i, Antitone (p i)) :
    ∃ T : StandardYoungTableau μ, ∀ k : Fin (μ.card + 1), T.conePath k = p k := by
  choose f hf using hstep
  -- The word of the path lists the coordinates raised by its steps.
  let w := List.ofFn fun k => (f k : ℕ)
  have hw (k : Fin (μ.card + 1)) (r : Fin (μ.colLen 0)) : (w.take k).count (r : ℕ) = p k r := by
    induction k using Fin.induction with
    | zero => simp [h₀]
    | succ k ih =>
      rw [hf, Pi.add_apply, ← ih]
      simp [w, List.count_take_succ_ofFn, Pi.single_apply, Fin.ext_iff, eq_comm]
  have hzero (k : ℕ) {i : ℕ} (hi : μ.colLen 0 ≤ i) : (w.take k).count i = 0 := by
    refine List.count_eq_zero_of_not_mem fun h => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take h)
    exact (f j).isLt.not_ge hi
  have hlattice : w.IsLatticeWord := by
    refine List.isLatticeWord_iff.mpr fun q hq i => ?_
    have hlen : q.length < μ.card + 1 := Nat.lt_succ_of_le (by simpa [w] using hq.length_le)
    rw [List.prefix_iff_eq_take.mp hq]
    rcases lt_or_ge (i + 1) (μ.colLen 0) with hi | hi
    · simpa only [← hw] using hanti ⟨q.length, hlen⟩
        (Fin.mk_le_mk.mpr i.le_succ : (⟨i, i.lt_succ_self.trans hi⟩ : Fin _) ≤ ⟨i + 1, hi⟩)
    · exact (hzero _ hi).trans_le (Nat.zero_le _)
  have hcount (i : ℕ) : w.count i = μ.rowLen i := by
    rw [← w.take_of_length_le (i := μ.card) (by simp [w])]
    rcases lt_or_ge i (μ.colLen 0) with hi | hi
    · exact (hw (Fin.last _) ⟨i, hi⟩).trans (congrFun h₁ _)
    · rw [hzero _ hi, YoungDiagram.rowLen_eq_zero_iff.mpr hi]
  obtain ⟨T, hT⟩ := (exists_rowWord_eq_iff w).mpr ⟨hlattice, hcount⟩
  exact ⟨T, fun k => funext fun r => by rw [conePath_apply, hT, hw]⟩

/-- **Standard tableaux are lattice paths in a cone.** The standard tableaux of shape `μ`, with `ℓ`
rows, correspond to the lattice paths `0 = v₀, v₁, …, v_n = (μ₀, …, μ_(ℓ-1))` in `ℕ^ℓ`, where
`n = μ.card`, whose steps are unit coordinate vectors and which stay in the cone
`x₀ ≥ x₁ ≥ ⋯ ≥ x_(ℓ-1)`: the coordinate `r` of `v_k` is the number of labels below `k` in row
`r`. -/
noncomputable def conePathEquiv (μ : YoungDiagram) :
    StandardYoungTableau μ ≃
      {p : Fin (μ.card + 1) → Fin (μ.colLen 0) → ℕ //
        p 0 = 0 ∧ p (Fin.last _) = (fun r : Fin (μ.colLen 0) => μ.rowLen r) ∧
          (∀ i : Fin μ.card, ∃ r, p i.succ = p i.castSucc + Pi.single r 1) ∧
            ∀ i, Antitone (p i)} :=
  Equiv.ofBijective
    (fun T => ⟨fun k => T.conePath k, T.conePath_zero, T.conePath_of_card_le le_rfl,
      fun i => ⟨_, T.conePath_succ i⟩, fun i => T.antitone_conePath i⟩)
    ⟨fun T U h => conePath_injective <| funext fun k => by
      rcases le_total k μ.card with hk | hk
      · exact congrFun (congrArg Subtype.val h) ⟨k, Nat.lt_succ_of_le hk⟩
      · rw [T.conePath_of_card_le hk, U.conePath_of_card_le hk],
    fun ⟨_, h₀, h₁, hstep, hanti⟩ => (exists_conePath_eq h₀ h₁ hstep hanti).imp fun _ hT =>
      Subtype.ext (funext hT)⟩

/-- The `k`-th point of the lattice path corresponding to a tableau `T` is `T.conePath k`. -/
@[simp]
theorem coe_conePathEquiv_apply (T : StandardYoungTableau μ) (k : Fin (μ.card + 1)) :
    (conePathEquiv μ T : _ → Fin (μ.colLen 0) → ℕ) k = T.conePath k :=
  (rfl)

/-- The path of the tableau corresponding to a lattice path is that lattice path. -/
@[simp]
theorem conePath_conePathEquiv_symm (p) (k : Fin (μ.card + 1)) :
    ((conePathEquiv μ).symm p).conePath k = p.val k := by
  rw [← coe_conePathEquiv_apply, Equiv.apply_symm_apply]

/-- The path of the tableau corresponding to a lattice path `p` is at `p k.castSucc` before its
`k`-th step. This is `conePath_conePathEquiv_symm` with the time `(k.castSucc : ℕ)` in its simp
normal form `(k : ℕ)`. -/
@[simp]
theorem conePath_conePathEquiv_symm_castSucc (p) (k : Fin μ.card) :
    ((conePathEquiv μ).symm p).conePath k = p.val k.castSucc := by
  simpa only [Fin.val_castSucc] using conePath_conePathEquiv_symm p k.castSucc

/-- The path of the tableau corresponding to a lattice path `p` is at `p k.succ` after its `k`-th
step. This is `conePath_conePathEquiv_symm` with the time `(k.succ : ℕ)` in its simp normal form
`(k : ℕ) + 1`. -/
@[simp]
theorem conePath_conePathEquiv_symm_succ (p) (k : Fin μ.card) :
    ((conePathEquiv μ).symm p).conePath (k + 1) = p.val k.succ := by
  simpa only [Fin.val_succ] using conePath_conePathEquiv_symm p k.succ

end TauCeti.StandardYoungTableau

namespace YoungDiagram

open TauCeti

/-- The lattice paths with unit coordinate steps from the origin to the vector of row lengths of
`μ`, all of whose points have weakly decreasing coordinates, are as many as the standard tableaux
of shape `μ`. -/
theorem natCard_conePath (μ : YoungDiagram) :
    Nat.card {p : Fin (μ.card + 1) → Fin (μ.colLen 0) → ℕ //
      p 0 = 0 ∧ p (Fin.last _) = (fun r : Fin (μ.colLen 0) => μ.rowLen r) ∧
        (∀ i : Fin μ.card, ∃ r, p i.succ = p i.castSucc + Pi.single r 1) ∧
          ∀ i, Antitone (p i)} = standardCount μ := by
  rw [standardCount_def, ← Nat.card_eq_fintype_card,
    Nat.card_congr (StandardYoungTableau.conePathEquiv μ)]

end YoungDiagram
