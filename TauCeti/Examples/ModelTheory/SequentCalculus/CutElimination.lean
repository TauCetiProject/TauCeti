/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SequentCalculus.CutElimination

/-!
# Examples: cut elimination for the sequent calculus `LK`

These examples exercise the tower of twos and cut elimination with its height bound, from a
downstream module through public statements only.

* `tower 0 h = h`, `tower 1 3 = 8`, `tower 2 2 = 16` and `tower 2 3 = 256`.
* For an atomic `p`, the identity sequent `¬¬p ⇒ ¬¬p` has a derivation of height `3` with one cut,
  on `p`, through `¬¬p ⇒ p` and `p ⇒ ¬¬p`, each of height `2`; its cut rank is `1`. Cut
  elimination gives a derivation of it without cuts of height at most `tower 1 3 = 8`.
* The reduction lemma removes that cut directly, keeping the cut rank `depth p = 0` and the height
  at most `2 + 2 + 1 = 5`.
-/

public section

universe u v

open FirstOrder FirstOrder.Language BoundedFormula TauCeti.SequentCalculus LKDerivation

variable {L : Language.{u, v}}

/-! ### The tower of twos -/

example (h : ℕ) : Nat.tower 0 h = h := Nat.tower_zero h

example : Nat.tower 1 3 = 8 := by simp

example : Nat.tower 2 2 = 16 := by simp

example : Nat.tower 2 3 = 256 := by simp

/-! ### Eliminating a cut on an atom -/

section DoubleNegation

variable {p : L.Formula ℕ}

open Classical in
-- `¬¬p ⇒ p, ¬¬p` and `p, ¬¬p ⇒ ¬¬p` have derivations of height `2` without cuts, and the cut on
-- `p` between them derives `¬¬p ⇒ ¬¬p` with height `3` and cut rank `1`. The first is left
-- implication on `¬¬p = ¬p → ⊥`, then right implication on `¬p = p → ⊥` and an initial sequent on
-- `p`; the second is right implication on `¬¬p`, then left implication on `¬p`.
example (hp : p.IsAtomic) :
    ∃ (d₁ : LKDerivation {(p.imp ⊥).imp ⊥} (insert p {(p.imp ⊥).imp ⊥}))
      (d₂ : LKDerivation (insert p {(p.imp ⊥).imp ⊥}) {(p.imp ⊥).imp ⊥}),
      d₁.height = 2 ∧ d₁.cutRank = 0 ∧ d₂.height = 2 ∧ d₂.cutRank = 0 ∧
        (cut p d₁ d₂).height = 3 ∧ (cut p d₁ d₂).cutRank = 1 :=
  ⟨impL (p.imp ⊥) ⊥ (by simp) (impR p ⊥ (by simp) (ax p hp (by simp) (by simp)))
      (botL (by simp)),
    impR (p.imp ⊥) ⊥ (by simp) (impL p ⊥ (by simp) (ax p hp (by simp) (by simp)) (botL (by simp))),
    by simp [hp.depth_eq_zero]⟩

open Classical in
-- Cut elimination: `¬¬p ⇒ ¬¬p` has a derivation without cuts of height at most `tower 1 3 = 8`,
-- obtained from the derivation of height `3` with one cut on `p`.
example (hp : p.IsAtomic) :
    ∃ d : LKDerivation {(p.imp ⊥).imp ⊥} {(p.imp ⊥).imp ⊥}, d.cutRank = 0 ∧ d.height ≤ 8 := by
  let d₁ : LKDerivation {(p.imp ⊥).imp ⊥} (insert p {(p.imp ⊥).imp ⊥}) :=
    impL (p.imp ⊥) ⊥ (by simp) (impR p ⊥ (by simp) (ax p hp (by simp) (by simp))) (botL (by simp))
  let d₂ : LKDerivation (insert p {(p.imp ⊥).imp ⊥}) {(p.imp ⊥).imp ⊥} :=
    impR (p.imp ⊥) ⊥ (by simp) (impL p ⊥ (by simp) (ax p hp (by simp) (by simp)) (botL (by simp)))
  obtain ⟨d, c, h⟩ := (cut p d₁ d₂).exists_cutRank_eq_zero_height_le
  exact ⟨d, c, by simpa [d₁, d₂, hp.depth_eq_zero] using h⟩

open Classical in
-- The reduction lemma removes the cut on `p` directly, within height `2 + 2 + 1 = 5`.
example (hp : p.IsAtomic) :
    ∃ d : LKDerivation {(p.imp ⊥).imp ⊥} {(p.imp ⊥).imp ⊥}, d.cutRank = 0 ∧ d.height ≤ 5 := by
  let d₁ : LKDerivation {(p.imp ⊥).imp ⊥} (insert p {(p.imp ⊥).imp ⊥}) :=
    impL (p.imp ⊥) ⊥ (by simp) (impR p ⊥ (by simp) (ax p hp (by simp) (by simp))) (botL (by simp))
  let d₂ : LKDerivation (insert p {(p.imp ⊥).imp ⊥}) {(p.imp ⊥).imp ⊥} :=
    impR (p.imp ⊥) ⊥ (by simp) (impL p ⊥ (by simp) (ax p hp (by simp) (by simp)) (botL (by simp)))
  obtain ⟨d, c, h⟩ := exists_cutRank_le_height_le_of_cut hp.depth_eq_zero.le d₁ d₂
    (by simp [d₁]) (by simp [d₂])
  exact ⟨d, by omega, by simpa [d₁, d₂] using h⟩

end DoubleNegation
