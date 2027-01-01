/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Chain

/-!
# Restriction of a standard skew tableau to an interval of labels

The cells of a standard skew tableau `T` whose labels lie in an interval `[k, l)` form a skew shape,
the difference of the initial diagrams of `T` at `l` and at `k`. With every label lowered by `k`
they form a standard skew tableau again, `TauCeti.SkewStandardYoungTableau.restrict`. Its chain of
diagrams is the part of the chain of `T` from the initial diagram at `k` to the one at `l`.

The semistandard restriction `TauCeti.SkewSemistandardYoungTableau.restrict` keeps the letters as
they are. So the underlying semistandard tableau of the restriction defined here has the same shape
and the entries lowered by `k`.

For example, the restriction to `[1, 3)` of the tableau with rows `0 1` and `2` has the label `0` in
the cell `(0, 1)` and the label `1` in the cell `(1, 0)`.

## Main definitions

* `TauCeti.SkewStandardYoungTableau.restrict`: the restriction to an interval of labels, which are
  lowered so as to start from `0`.

## Main results

* `TauCeti.SkewStandardYoungTableau.initialDiagram_restrict`: the initial diagrams of a restriction.
* `TauCeti.SkewStandardYoungTableau.toSemistandard_restrict_apply`: the entries of a restriction in
  terms of the semistandard restriction.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1 (by S. Fomin), Section A1.2, pp. 425--428.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The restriction corresponds to
  `EnumerativeCombinatorics.SkewFilling.restrictEntries` in
  `EnumerativeCombinatorics/Definitions.lean`, which keeps the labels as they are, and
  `TauCeti.SkewStandardYoungTableau.restrict_restrict` to
  `EnumerativeCombinatorics.restrictEntries_restrictEntries` in
  `EnumerativeCombinatorics/YoungTableau/JeuDeTaquin/Relabel.lean`.
-/

public section

namespace TauCeti.SkewStandardYoungTableau

variable {inner outer μ ν : YoungDiagram} {k l : ℕ}

/-- A cell of the skew shape between the initial diagrams at `k` and at `l` is a skew cell with
label in `[k, l)`. -/
private theorem exists_le_apply_lt {T : SkewStandardYoungTableau inner outer}
    (hμ : T.initialDiagram k = μ) (hν : T.initialDiagram l = ν) (c : ↥(ν.cells \ μ.cells)) :
    ∃ hc : c.val ∈ outer.cells \ inner.cells, k ≤ T ⟨c, hc⟩ ∧ (T ⟨c, hc⟩ : ℕ) < l := by
  subst hμ hν
  exact mem_initialDiagram_sdiff_initialDiagram.mp c.property

/-- The labels of the cells between two initial diagrams are less than the number of these cells
when they are lowered by the smaller cutoff. -/
private theorem apply_sub_lt {T : SkewStandardYoungTableau inner outer}
    (hμ : T.initialDiagram k = μ) (hν : T.initialDiagram l = ν)
    {c : ↥(outer.cells \ inner.cells)} (hk : k ≤ T c) (hl : (T c : ℕ) < l) :
    (T c : ℕ) - k < ν.card - μ.card := by
  have hc := (T c).isLt
  have hsucc : (T.initialDiagram (T c + 1)).card ≤ (T.initialDiagram l).card :=
    Finset.card_le_card <| YoungDiagram.cells_subset_iff.mpr <|
      T.monotone_initialDiagram (Nat.succ_le_of_lt hl)
  rw [hν, T.card_initialDiagram hc] at hsucc
  rw [← hμ, T.card_initialDiagram (by omega)]
  omega

variable (T : SkewStandardYoungTableau inner outer) (hkl : k ≤ l) (hμ : T.initialDiagram k = μ)
  (hν : T.initialDiagram l = ν)

/-- **The restriction of a standard skew tableau to the labels in `[k, l)`**, lowered by `k`: the
standard tableau of shape `ν / μ` with the label `T c - k` in the cell `c`, where `μ` and `ν` are
the initial diagrams at `k` and at `l`. The shapes are passed as parameters, together with the
equations identifying them, as for `TauCeti.SkewSemistandardYoungTableau.restrict`. -/
noncomputable def restrict : SkewStandardYoungTableau μ ν where
  le := hμ ▸ hν ▸ T.monotone_initialDiagram hkl
  labeling := Equiv.ofBijective
    (fun c =>
      have hc := exists_le_apply_lt hμ hν c
      ⟨T ⟨c, hc.1⟩ - k, apply_sub_lt hμ hν hc.2.1 hc.2.2⟩) <| by
    have hle : μ ≤ ν := hμ ▸ hν ▸ T.monotone_initialDiagram hkl
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun c d h => ?_, ?_⟩
    · obtain ⟨hc, hkc, -⟩ := exists_le_apply_lt hμ hν c
      obtain ⟨hd, hkd, -⟩ := exists_le_apply_lt hμ hν d
      have h' : (T ⟨c, hc⟩ : ℕ) = T ⟨d, hd⟩ :=
        (tsub_left_inj hkc hkd).mp (congrArg Fin.val h)
      exact Subtype.ext (Subtype.mk.inj (T.bijective.injective (Fin.ext h')))
    · rw [Fintype.card_coe, Fintype.card_fin,
        YoungDiagram.card_cells_sdiff hle]
  row_strict' a b hi hj := by
    obtain ⟨ha, hka, -⟩ := exists_le_apply_lt hμ hν a
    obtain ⟨hb, -⟩ := exists_le_apply_lt hμ hν b
    exact Nat.sub_lt_sub_right hka (T.row_strict ⟨a, ha⟩ ⟨b, hb⟩ hi hj)
  col_strict' a b hj hi := by
    obtain ⟨ha, hka, -⟩ := exists_le_apply_lt hμ hν a
    obtain ⟨hb, -⟩ := exists_le_apply_lt hμ hν b
    exact Nat.sub_lt_sub_right hka (T.col_strict ⟨a, ha⟩ ⟨b, hb⟩ hj hi)

/-- The label of a cell in a restriction is its label in the tableau, lowered by `k`. -/
private theorem restrict_mk_val {c : ℕ × ℕ} (h : c ∈ ν.cells \ μ.cells)
    (hc : c ∈ outer.cells \ inner.cells) :
    (T.restrict hkl hμ hν ⟨c, h⟩ : ℕ) = T ⟨c, hc⟩ - k :=
  -- by definition of the labeling of `restrict`
  (rfl)

/-- The labels of a restriction are the entries of the tableau, lowered by `k`. -/
@[simp]
theorem restrict_apply_val (c : ↥(ν.cells \ μ.cells)) :
    (T.restrict hkl hμ hν c : ℕ) = T.toSemistandard c.val.1 c.val.2 - k := by
  obtain ⟨hc, -⟩ := exists_le_apply_lt hμ hν c
  rw [T.toSemistandard_apply ⟨c, hc⟩, ← restrict_mk_val T hkl hμ hν c.property hc]

/-- The entries of the underlying semistandard tableau of a restriction are those of the
semistandard restriction, lowered by `k`. -/
@[simp]
theorem toSemistandard_restrict_apply (i j : ℕ) :
    (T.restrict hkl hμ hν).toSemistandard i j =
      T.toSemistandard.restrict hkl (T.initialDiagram_def k ▸ hμ) (T.initialDiagram_def l ▸ hν) i j
        - k := by
  by_cases hc : (i, j) ∈ ν.cells \ μ.cells
  · rw [SkewSemistandardYoungTableau.restrict_apply_of_mem_sdiff _ _ _ _ hc,
      toSemistandard_apply _ ⟨_, hc⟩, restrict_apply_val]
  · rw [SkewSemistandardYoungTableau.zeros_of_notMem_sdiff _ hc,
      SkewSemistandardYoungTableau.zeros_of_notMem_sdiff _ hc, Nat.zero_sub]

/-- The cell labelled `i` in the restriction to the labels in `[k, l)` is the cell labelled `k + i`
in the tableau. -/
theorem coe_labeling_symm_restrict (i : Fin (ν.card - μ.card))
    (hi : k + i < outer.card - inner.card) :
    ((T.restrict hkl hμ hν).labeling.symm i : ℕ × ℕ) = T.labeling.symm ⟨k + i, hi⟩ := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := (T.restrict hkl hμ hν).labeling.surjective i
  obtain ⟨hc', hk, -⟩ := exists_le_apply_lt hμ hν ⟨c, hc⟩
  have hT : T.labeling ⟨c, hc'⟩ = ⟨k + (T.restrict hkl hμ hν).labeling ⟨c, hc⟩, hi⟩ :=
    Fin.ext <| by
      simpa only [labeling_apply, restrict_mk_val _ _ _ _ _ hc'] using
        (Nat.add_sub_cancel' hk).symm
  rw [Equiv.symm_apply_apply, ← hT, Equiv.symm_apply_apply]

/-- The initial diagram at the cutoff `m` of the restriction to the labels in `[k, l)` is that of
the tableau at `k + m`, or at `l` if `k + m` exceeds `l`. -/
@[simp]
theorem initialDiagram_restrict (m : ℕ) :
    (T.restrict hkl hμ hν).initialDiagram m = T.initialDiagram (min l (k + m)) := by
  subst hμ hν
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, initialDiagram_def,
    SkewSemistandardYoungTableau.mem_splitShape, toSemistandard_restrict_apply,
    SkewSemistandardYoungTableau.restrict_apply]
  grind

/-- A restriction of the shape of the tableau is the tableau. -/
@[simp]
theorem restrict_eq_self (hμ : T.initialDiagram k = inner) (hν : T.initialDiagram l = outer) :
    T.restrict hkl hμ hν = T := by
  ext c
  -- the cell labelled `0` belongs to the restriction, so `k = 0`
  obtain ⟨d, hd⟩ := T.bijective.surjective ⟨0, (Nat.zero_le _).trans_lt (T c).isLt⟩
  obtain ⟨_, hk, -⟩ := exists_le_apply_lt hμ hν d
  obtain rfl : k = 0 := by simpa [hd] using hk
  rw [restrict_apply_val, toSemistandard_apply, Nat.sub_zero]

/-- **A restriction of a restriction is a restriction** of the tableau, to any interval of labels
that gives the same shape. By `TauCeti.SkewStandardYoungTableau.initialDiagram_restrict`, the
interval `[min l (k + m), min l (k + n))` does; it is empty if `k + m` is at least `l`. -/
theorem restrict_restrict {m n p q : ℕ} {μ' ν' : YoungDiagram} (hmn : m ≤ n)
    (hμ' : (T.restrict hkl hμ hν).initialDiagram m = μ')
    (hν' : (T.restrict hkl hμ hν).initialDiagram n = ν') (hpq : p ≤ q)
    (hp : T.initialDiagram p = μ') (hq : T.initialDiagram q = ν') :
    (T.restrict hkl hμ hν).restrict hmn hμ' hν' = T.restrict hpq hp hq := by
  ext c
  obtain ⟨hc, hm, -⟩ := exists_le_apply_lt hμ' hν' c
  obtain ⟨hc', hk, hl⟩ : ∃ hc' : c.val ∈ outer.cells \ inner.cells,
      k ≤ T ⟨c, hc'⟩ ∧ (T ⟨c, hc'⟩ : ℕ) < l := exists_le_apply_lt hμ hν ⟨c, hc⟩
  obtain ⟨_, hpc, -⟩ := exists_le_apply_lt hp hq c
  rw [restrict_mk_val T hkl hμ hν hc hc'] at hm
  -- the cell `c` has a label, so the two lower cutoffs, which give the same diagram, are equal
  have hcard : (T.initialDiagram (min l (k + m))).card = (T.initialDiagram p).card := by
    rw [← T.initialDiagram_restrict hkl hμ hν, hμ', hp]
  have hlt := (T ⟨c, hc'⟩).isLt
  rw [T.card_initialDiagram (by omega), T.card_initialDiagram (by omega)] at hcard
  rw [restrict_mk_val _ hmn hμ' hν' c.property hc, restrict_mk_val T hkl hμ hν hc hc',
    restrict_mk_val T hpq hp hq c.property hc']
  omega

end TauCeti.SkewStandardYoungTableau
