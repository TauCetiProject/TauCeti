/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumericalSemigroup.ExtendedSemiModule
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Fin.IncreasingPairs
import TauCeti.GroupTheory.Perm.Cycle.Inversions

/-!
# Viehmann's bound on chart index sets

Let `m` be coprime to `h`. For an extended semi-module `(A, φ)` for an `h`-tuple `μ`, the chart
index set `V = {(a, b) ∈ A × A | a < b, φ b < φ a, φ (a - h) < φ b}` has as many elements as the
dimension of the stratum of `(A, φ)` in the superbasic affine Deligne–Lusztig variety of Hodge type
`μ` ([Vie06, Theorem 4.3]). This file proves Viehmann's bound on it ([Vie06, Theorem 5.3]):
`2 |V| + (h - 1) ≤ ∑ᵢ ∑ⱼ (μⱼ - μᵢ)`, the sum of truncated differences over all ordered pairs; for
increasing `μ` it reads `2 |V| ≤ ∑ᵢ (2i + 1 - h) μᵢ - (h - 1)`, that is
`|V| ≤ ⟨ρ, μ - ν⟩ - (h - 1) / 2`. The cyclic extended semi-module attached to the normalized
semi-module of type `μ` attains the bound ([Vie06, Proposition 5.2]), so the right side is the
dimension of the component of the affine Deligne–Lusztig variety.

## Proof outline

For `v : ℕ` and a residue `r` modulo `h`, the residue class of `r` in `A` contains exactly one
element `a` with `φ (a - h) < v ≤ φ a`, the *level representative* `E.levelRep v r`. Passing from
level `v` to level `v + 1`, the representatives with `φ a = v` move up by `h`, and the others
stay. A pair `(a, b) ∈ V` is exactly a pair of level-`φ b` representatives where `b` moves, `a`
stays, and `a < b`. The number of pairs at level `v` where one representative moves and the other
stays is `k (h - k)` with `k = #{i | μᵢ ≤ v}`, and summed over all levels these give
`∑ᵢ ∑ⱼ (μⱼ - μᵢ)`.

Each such pair contributes to `V` exactly when the moving representative is the larger one. To
compare the two cases, a potential `Ψ v` sums, over ordered pairs of level-`v` representatives
`(x, y)`, the number of `k : ℕ` with `k h < x - y`. Moving `b` by `h` past a fixed `a` raises `Ψ`
by one if `a < b`, lowers it by one if `b + h < a`, and leaves it unchanged if `b < a < b + h`
(an *overtaking*). Far enough up, the representatives are the residue basis translated by
`N h - m`, so `Ψ` returns to its initial value, and `2 |V|` is the number of mixed pairs minus the
number of overtakings. Every pair of residue classes whose representatives end in the opposite
order from where they start must overtake at some level; since the final representative of the
class `r` is the translate of the initial one of `r + m`, and `+ m` permutes the residues in one
cycle, at least `h - 1` pairs end reversed (`Equiv.Perm.card_sub_one_le_card_filter_lt_and_lt`).

The statement is [Vie06, Theorem 5.3]; the potential argument above is not taken from [Vie06]. It
uses neither the normalization of `A`, nor the bound `φ ≤ semiModuleJump` off the half-lines of
`A`, nor the hypothesis `∑ μ = m` of [Vie06], so the theorems here do not assume them.

## Main results

* `TauCeti.ExtendedSemiModule.two_mul_ncard_chartIndices_add_le`: for `m` coprime to `h`,
  `2 |V| + (h - 1) ≤ ∑ᵢ ∑ⱼ (μⱼ - μᵢ)` (truncated subtraction in `ℕ`).
* `TauCeti.ExtendedSemiModule.chartIndices_bound`: for `m` coprime to `h` and increasing `μ`,
  `V` is finite and `2 |V| ≤ ∑ᵢ (2i + 1 - h) μᵢ - (h - 1)`.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Theorem 4.3, Proposition 5.2 and
  Theorem 5.3.
-/

public section

namespace TauCeti

namespace ExtendedSemiModule

open Finset

variable {m h : ℕ} {μ : Fin h → ℕ} (E : ExtendedSemiModule m h μ)

/-! ### Level representatives -/

/-- The level representatives: `E.levelRep 0 r` is the least element of `A` congruent to `r`
modulo `h`, and passing from level `v` to `v + 1` a representative `a` with `φ a = v` moves to
`a + h` while the others stay. For `m` coprime to `h`, `E.levelRep v r` is the unique element `a`
of `A` congruent to `r` with `φ (a - h) < v ≤ φ a` (`levelRep_spec` and `eq_levelRep`). -/
private noncomputable def levelRep : ℕ → ZMod h → ℤ
  | 0, r => sInf {a | a ∈ E.A ∧ (a : ZMod h) = r}
  | v + 1, r => if E.φ (levelRep v r) = v then levelRep v r + h else levelRep v r

private theorem levelRep_zero (r : ZMod h) :
    E.levelRep 0 r = sInf {a | a ∈ E.A ∧ (a : ZMod h) = r} := by
  rw [levelRep]

private theorem levelRep_succ (v : ℕ) (r : ZMod h) :
    E.levelRep (v + 1) r =
      if E.φ (E.levelRep v r) = v then E.levelRep v r + h else E.levelRep v r := by
  rw [levelRep]

/-- The level representative `E.levelRep v r` lies in `A`, is congruent to `r`, and satisfies
`φ (a - h) < v ≤ φ a`. -/
private theorem levelRep_spec (hmh : m.Coprime h) (v : ℕ) (r : ZMod h) :
    E.levelRep v r ∈ E.A ∧ ((E.levelRep v r : ℤ) : ZMod h) = r ∧
      E.φ (E.levelRep v r - h) < v ∧ (v : WithBot ℕ) ≤ E.φ (E.levelRep v r) := by
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  have hh := E.h_pos
  induction v with
  | zero =>
    -- The least element of `A` in the residue class of `r` exists because `A` contains a
    -- half-line, and its predecessor `a - h` is not in `A`.
    have hne : {a | a ∈ E.A ∧ (a : ZMod h) = r}.Nonempty := by
      obtain ⟨b, ⟨hb, hbr⟩, -⟩ :=
        hA.existsUnique_mem_residueBasis_modEq E.h_pos hmh (r.cast : ℤ)
      exact ⟨b, residueBasis_subset hb, by
        rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr hbr, ZMod.intCast_zmod_cast]⟩
    have hbdd : BddBelow {a | a ∈ E.A ∧ (a : ZMod h) = r} :=
      hA.bddBelow.mono fun _ ha => ha.1
    obtain ⟨hmem, hres⟩ := Int.csInf_mem hne hbdd
    rw [levelRep_zero]
    refine ⟨hmem, hres, ?_, ?_⟩
    · have hnot : sInf {a | a ∈ E.A ∧ (a : ZMod h) = r} - h ∉ E.A := fun hmem' => by
        have := csInf_le hbdd ⟨hmem', by push_cast; rw [hres, ZMod.natCast_self, sub_zero]⟩
        omega
      rw [(E.φ_eq_bot_iff _).mpr hnot]
      exact WithBot.bot_lt_coe 0
    · obtain ⟨n, hn⟩ := E.exists_φ_eq_coe hmem
      rw [hn]
      exact_mod_cast Nat.zero_le n
  | succ v ih =>
    obtain ⟨hmem, hres, hlow, hup⟩ := ih
    rw [levelRep_succ]
    split_ifs with hv
    · refine ⟨hA.add_h_mem _ hmem, by push_cast; rw [hres, ZMod.natCast_self, add_zero], ?_, ?_⟩
      · rw [add_sub_cancel_right, hv]
        exact_mod_cast Nat.lt_succ_self v
      · calc ((v + 1 : ℕ) : WithBot ℕ) = E.φ (E.levelRep v r) + 1 := by rw [hv]; norm_cast
          _ ≤ E.φ (E.levelRep v r + h) := E.φ_add_h _
    · refine ⟨hmem, hres, hlow.trans (by exact_mod_cast Nat.lt_succ_self v), ?_⟩
      obtain ⟨n, hn⟩ := E.exists_φ_eq_coe hmem
      rw [hn] at hup hv ⊢
      norm_cast at hup hv ⊢
      omega

/-- Two elements of `A` congruent modulo `h`, one with `v ≤ φ x` and the other with
`φ (y - h) < v`, satisfy `y ≤ x`. -/
private theorem le_of_le_φ_of_φ_sub_lt {x y : ℤ} {v : ℕ} (hx : (v : WithBot ℕ) ≤ E.φ x)
    (hy : E.φ (y - h) < v) (hxy : (x : ZMod h) = y) : y ≤ x := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y h).mp hxy
  have hk1 : 0 < k := by
    have : (0 : ℤ) < h := by exact_mod_cast E.h_pos
    nlinarith
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨(k - 1).toNat, by omega⟩
  have hyx : y - h = x + j * h := by linear_combination hk
  have hle := E.φ_add_le_φ_add_mul x j
  rw [← hyx] at hle
  exact absurd (hx.trans ((le_add_of_nonneg_right (by simp)).trans hle)) (not_le.mpr hy)

/-- An element `a` with `φ (a - h) < v ≤ φ a` is the level representative of its residue class
at level `v`. -/
private theorem eq_levelRep (hmh : m.Coprime h) {a : ℤ} {v : ℕ} (hlow : E.φ (a - h) < v)
    (hup : (v : WithBot ℕ) ≤ E.φ a) : a = E.levelRep v a := by
  obtain ⟨-, hres, hlow', hup'⟩ := E.levelRep_spec hmh v a
  exact le_antisymm (E.le_of_le_φ_of_φ_sub_lt hup' hlow hres)
    (E.le_of_le_φ_of_φ_sub_lt hup hlow' hres.symm)

/-- Level representatives of distinct residues are distinct. -/
private theorem levelRep_injective (hmh : m.Coprime h) (v : ℕ) :
    Function.Injective (E.levelRep v) := fun r s hrs => by
  rw [← (E.levelRep_spec hmh v r).2.1, ← (E.levelRep_spec hmh v s).2.1, hrs]

/-- An element `a ∈ A` with `φ a = v` is the level representative of its residue class at level
`v`. -/
private theorem eq_levelRep_of_φ_eq (hmh : m.Coprime h) {a : ℤ} {v : ℕ} (ha : E.φ a = v) :
    a = E.levelRep v a := by
  refine E.eq_levelRep hmh ?_ ha.ge
  have := E.φ_add_h (a - h)
  rw [sub_add_cancel, ha] at this
  by_cases hb : E.φ (a - h) = ⊥
  · rw [hb]
    exact WithBot.bot_lt_coe v
  obtain ⟨n, hn⟩ := E.exists_φ_eq_coe ((E.φ_ne_bot_iff).mp hb)
  rw [hn] at this ⊢
  norm_cast at this ⊢

/-! ### Far up, the level representatives are a translate of the residue basis -/

/-- For all large `N`, the level-`N` representative of `r` is the level-`0` representative of
`r + m` translated by `N h - m`. -/
private theorem eventually_levelRep_eq (hmh : m.Coprime h) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ r : ZMod h,
      E.levelRep N r = E.levelRep 0 (r + m) + (N * h - m) := by
  have hA := E.isNormalizedSemiModule.toIsSemiModule
  have hh := E.h_pos
  obtain ⟨c, hc⟩ := hA.exists_Ici_subset hmh
  obtain ⟨L, hL⟩ := hA.bddBelow
  refine Filter.eventually_atTop.mpr ⟨(c + h + m - L).toNat, fun N hN r => ?_⟩
  obtain ⟨hmem, hres, hlow, -⟩ := E.levelRep_spec hmh 0 (r + m)
  set b := E.levelRep 0 (r + m)
  have hbh : b - h ∉ E.A := by
    intro hmem'
    obtain ⟨n, hn⟩ := E.exists_φ_eq_coe hmem'
    rw [hn] at hlow
    exact absurd hlow (by exact_mod_cast Nat.not_lt_zero n)
  -- The translate `x = b + N h - m` and `x - h` lie in the half-line, where `φ` is the jump.
  set x := b + (N * h - m) with hx
  have hNh : (N : ℤ) ≤ N * h := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hh)
  have hbL := hL hmem
  have hxc : Set.Ici (x - h) ⊆ E.A :=
    (Set.Ici_subset_Ici.mpr (by omega)).trans hc
  have hxc' : Set.Ici x ⊆ E.A := (Set.Ici_subset_Ici.mpr (by omega)).trans hxc
  have hjump (y : ℤ) (hy : Set.Ici y ⊆ E.A) : y + m - N * h ∈ E.A ↔ N ≤ semiModuleJump m h E.A y :=
    add_sub_mul_mem_iff_le_semiModuleJump hh hA.bddBelow hA.add_h_mem
      (hy (by simp only [Set.mem_Ici]; omega)) N
  have hxr : (x : ZMod h) = r := by
    rw [hx]
    push_cast
    rw [hres, ZMod.natCast_self, mul_zero, zero_sub, add_neg_cancel_right]
  rw [← hxr]
  refine (E.eq_levelRep hmh ?_ ?_).symm
  · rw [E.φ_eq_semiModuleJump _ hxc]
    have : ¬ N ≤ semiModuleJump m h E.A (x - h) := by
      rw [← hjump _ hxc, show x - h + m - N * h = b - h by linear_combination hx]
      exact hbh
    exact_mod_cast not_le.mp this
  · rw [E.φ_eq_semiModuleJump _ hxc']
    have : N ≤ semiModuleJump m h E.A x := by
      rw [← hjump _ hxc', show x + m - N * h = b by linear_combination hx]
      exact hmem
    exact_mod_cast this

/-! ### The number of moving representatives -/

/-- At level `v`, the number of residues whose representative moves is the number of `i` with
`μᵢ ≤ v`. -/
private theorem card_filter_φ_levelRep_eq (hmh : m.Coprime h) [NeZero h] (v : ℕ) :
    #{r : ZMod h | E.φ (E.levelRep v r) = v} = #{i : Fin h | μ i ≤ v} := by
  obtain ⟨seq, hseq⟩ := E.exists_isSequenceDecomposition
  obtain ⟨e, he⟩ := hseq.exists_perm
  have hφseq (l : Fin h) (j : ℕ) : E.φ (seq l j) = ((μ (e l) + j : ℕ) : WithBot ℕ) := by
    induction j with
    | zero => simpa using he l
    | succ j ih => rw [hseq.φ_succ, ih]; norm_cast
  rw [← Finset.card_equiv e (s := {l | μ (e l) ≤ v}) (by simp)]
  -- Send the sequence `l` to the residue of its term with `φ = v`.
  refine (Finset.card_bij (fun l _ => ((seq l (v - μ (e l)) : ℤ) : ZMod h)) ?_ ?_ ?_).symm
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    have hφ : E.φ (seq l (v - μ (e l))) = v := by rw [hφseq]; congr 1; omega
    rw [← E.eq_levelRep_of_φ_eq hmh hφ, hφ]
  · intro l hl l' hl' hll'
    simp only [mem_filter, mem_univ, true_and] at hl hl'
    have hφ : E.φ (seq l (v - μ (e l))) = v := by rw [hφseq]; congr 1; omega
    have hφ' : E.φ (seq l' (v - μ (e l'))) = v := by rw [hφseq]; congr 1; omega
    have := (E.eq_levelRep_of_φ_eq hmh hφ).trans (hll' ▸ (E.eq_levelRep_of_φ_eq hmh hφ').symm)
    exact congrArg Prod.fst (@hseq.injective (l, _) (l', _) this)
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    obtain ⟨⟨l, j⟩, hlj⟩ := hseq.range_eq.symm ▸ (E.levelRep_spec hmh v r).1
    simp only at hlj
    rw [← hlj, hφseq] at hr
    have hj : μ (e l) + j = v := by exact_mod_cast hr
    refine ⟨l, by omega, ?_⟩
    rw [show v - μ (e l) = j by omega, hlj, (E.levelRep_spec hmh v r).2.1]

/-! ### The potential -/

/-- For `0 < h`, the number of `k : ℕ` with `k h < z`. Moving the first point of a pair `(x, y)` up
by `h` adds one when `y < x + h`, and moving the second up by `h` removes one when `y < x`. -/
private def crossingCount (h : ℕ) (z : ℤ) : ℤ :=
  max ((z - 1) / h + 1) 0

private theorem crossingCount_sub (hh : 0 < h) (z : ℤ) :
    crossingCount h (z - h) + (if 0 < z then 1 else 0) = crossingCount h z := by
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hq : (z - h - 1) / h = (z - 1) / h - 1 := by
    rw [show z - h - 1 = (z - 1) + (-1) * h by ring, Int.add_mul_ediv_right _ _ hh'.ne']
    ring
  have h0 : 0 ≤ (z - 1) / h ↔ 0 < z := by rw [Int.ediv_nonneg_iff_of_pos hh']; omega
  simp only [crossingCount, hq]
  split_ifs with hz <;> omega

private theorem crossingCount_add (hh : 0 < h) (z : ℤ) :
    crossingCount h (z + h) = crossingCount h z + (if -h < z then 1 else 0) := by
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hq : (z + h - 1) / h = (z - 1) / h + 1 := by
    rw [show z + h - 1 = (z - 1) + 1 * h by ring, Int.add_mul_ediv_right _ _ hh'.ne']
  have h1 : -1 ≤ (z - 1) / h ↔ -h < z := by rw [Int.le_ediv_iff_mul_le hh']; omega
  simp only [crossingCount, hq]
  split_ifs with hz <;> omega

/-- The change of the potential on an unordered pair of representatives `a, b`, where `a` moves
by `h` exactly when `P` and `b` exactly when `Q`: unchanged when both or neither move; when only
`b` moves it is `2 [a < b] + [b < a < b + h] - 1`. -/
private theorem crossingCount_step (hh : 0 < h) {a b : ℤ} {P Q : Prop} [Decidable P] [Decidable Q]
    (hab : (P ↔ Q) ∨ a ≠ b) :
    crossingCount h ((if P then a + h else a) - (if Q then b + h else b)) -
        crossingCount h (a - b) +
      (crossingCount h ((if Q then b + h else b) - (if P then a + h else a)) -
        crossingCount h (b - a)) =
      (2 * (if (¬P ∧ Q) ∧ a < b then 1 else 0) +
          (if (¬P ∧ Q) ∧ b < a ∧ a < b + h then 1 else 0) - (if ¬P ∧ Q then 1 else 0)) +
        (2 * (if (¬Q ∧ P) ∧ b < a then 1 else 0) +
          (if (¬Q ∧ P) ∧ a < b ∧ b < a + h then 1 else 0) - (if ¬Q ∧ P then 1 else 0)) := by
  have s₁ := crossingCount_sub hh (a - b)
  have s₂ := crossingCount_sub hh (b - a)
  have a₁ := crossingCount_add hh (a - b)
  have a₂ := crossingCount_add hh (b - a)
  by_cases hP : P <;> by_cases hQ : Q
  · simp only [hP, hQ, ↓reduceIte, add_sub_add_right_eq_sub, sub_self, not_true_eq_false,
      false_and, mul_zero, add_zero]
  · have hne : a ≠ b := hab.resolve_left (by tauto)
    simp only [hP, hQ, ↓reduceIte, not_true_eq_false, not_false_eq_true, true_and, false_and,
      and_true]
    rw [show a + h - b = a - b + h by ring, show b - (a + h) = b - a - h by ring]
    split_ifs at s₁ s₂ a₁ a₂ ⊢ <;> omega
  · have hne : a ≠ b := hab.resolve_left (by tauto)
    simp only [hP, hQ, ↓reduceIte, not_true_eq_false, not_false_eq_true, true_and, false_and,
      and_true]
    rw [show a - (b + h) = a - b - h by ring, show b + h - a = b - a + h by ring]
    split_ifs at s₁ s₂ a₁ a₂ ⊢ <;> omega
  · simp only [hP, hQ, ↓reduceIte, sub_self, not_false_eq_true, and_false, false_and, mul_zero,
      add_zero]

variable [NeZero h]

/-- The potential at level `v`: over ordered pairs of level-`v` representatives `(x, y)`, the sum
of the number of `k : ℕ` with `k h < x - y`. -/
private noncomputable def potential (v : ℕ) : ℤ :=
  ∑ p : ZMod h × ZMod h, crossingCount h (E.levelRep v p.1 - E.levelRep v p.2)

/-- At level `v`, the number of ordered pairs of residues whose first representative stays and
whose second moves. -/
private noncomputable def numMixed (v : ℕ) : ℕ :=
  #{p : ZMod h × ZMod h | E.φ (E.levelRep v p.1) ≠ v ∧ E.φ (E.levelRep v p.2) = v}

/-- At level `v`, the number of mixed pairs whose staying representative is the smaller one: these
are the elements of the chart index set with second coordinate at level `v`. -/
private noncomputable def numChart (v : ℕ) : ℕ :=
  #{p : ZMod h × ZMod h | (E.φ (E.levelRep v p.1) ≠ v ∧ E.φ (E.levelRep v p.2) = v) ∧
    E.levelRep v p.1 < E.levelRep v p.2}

/-- At level `v`, the number of overtakings: mixed pairs whose moving representative `b` jumps over
the staying one `a`, that is `b < a < b + h`. -/
private noncomputable def numOvertake (v : ℕ) : ℕ :=
  #{p : ZMod h × ZMod h | (E.φ (E.levelRep v p.1) ≠ v ∧ E.φ (E.levelRep v p.2) = v) ∧
    E.levelRep v p.2 < E.levelRep v p.1 ∧ E.levelRep v p.1 < E.levelRep v p.2 + h}

/-- From level `v` to level `v + 1`, the potential rises by twice the number of chart pairs plus
the number of overtakings, minus the number of mixed pairs. -/
private theorem potential_succ_sub (hmh : m.Coprime h) (v : ℕ) :
    E.potential (v + 1) - E.potential v =
      2 * (E.numChart v : ℤ) + E.numOvertake v - E.numMixed v := by
  -- The change `t` of each term, and its claimed value `w`.
  set t : ZMod h × ZMod h → ℤ := fun p =>
    crossingCount h (E.levelRep (v + 1) p.1 - E.levelRep (v + 1) p.2) -
      crossingCount h (E.levelRep v p.1 - E.levelRep v p.2) with ht
  set w : ZMod h × ZMod h → ℤ := fun p =>
    2 * (if (E.φ (E.levelRep v p.1) ≠ v ∧ E.φ (E.levelRep v p.2) = v) ∧
        E.levelRep v p.1 < E.levelRep v p.2 then 1 else 0) +
      (if (E.φ (E.levelRep v p.1) ≠ v ∧ E.φ (E.levelRep v p.2) = v) ∧
        E.levelRep v p.2 < E.levelRep v p.1 ∧ E.levelRep v p.1 < E.levelRep v p.2 + h
        then 1 else 0) -
      (if E.φ (E.levelRep v p.1) ≠ v ∧ E.φ (E.levelRep v p.2) = v then 1 else 0) with hw
  -- On each unordered pair the two agree, by `crossingCount_step`.
  have key (p : ZMod h × ZMod h) : t p + t p.swap = w p + w p.swap := by
    simp only [ht, hw, Prod.fst_swap, Prod.snd_swap]
    rw [levelRep_succ, levelRep_succ]
    refine crossingCount_step E.h_pos ?_
    by_cases hp : p.1 = p.2
    · exact Or.inl (by rw [hp])
    · exact Or.inr ((E.levelRep_injective hmh v).ne hp)
  have hswap (f : ZMod h × ZMod h → ℤ) : ∑ p : ZMod h × ZMod h, f p.swap = ∑ p, f p :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  have hsum : ∑ p, (t p + t p.swap) = ∑ p, (w p + w p.swap) := sum_congr rfl fun p _ => key p
  rw [sum_add_distrib, sum_add_distrib, hswap t, hswap w] at hsum
  have htw : ∑ p, t p = ∑ p, w p := by linarith
  have hpot : E.potential (v + 1) - E.potential v = ∑ p, t p := by
    simp only [potential, ht, sum_sub_distrib]
  rw [hpot, htw]
  simp only [hw, numChart, numOvertake, numMixed, natCast_card_filter, mul_sum, sum_add_distrib,
    sum_sub_distrib]

/-- Summed over the levels below `N`, the change of the potential. -/
private theorem potential_sub_potential_zero (hmh : m.Coprime h) (N : ℕ) :
    E.potential N - E.potential 0 =
      ∑ v ∈ range N, (2 * (E.numChart v : ℤ) + E.numOvertake v - E.numMixed v) := by
  rw [← sum_range_sub]
  exact sum_congr rfl fun v _ => E.potential_succ_sub hmh v

/-- If every level-`N` representative is the translate by `N h - m` of the level-`0`
representative of the next residue class, the potential at level `N` is its initial value. -/
private theorem potential_eq_potential_zero {N : ℕ}
    (hN : ∀ r : ZMod h, E.levelRep N r = E.levelRep 0 (r + m) + (N * h - m)) :
    E.potential N = E.potential 0 := by
  simp only [potential, hN, add_sub_add_right_eq_sub]
  exact Fintype.sum_equiv ((Equiv.addRight (m : ZMod h)).prodCongr (Equiv.addRight _)) _ _
    fun _ => rfl

/-! ### Counting the chart index set level by level -/

/-- If `φ b < N` for every `(a, b) ∈ V`, the chart index set has as many elements as the chart
pairs at the levels below `N`. -/
private theorem ncard_chartIndices_eq_sum (hmh : m.Coprime h) {N : ℕ}
    (hN : ∀ p ∈ E.chartIndices, E.φ p.2 < N) :
    E.chartIndices.ncard = ∑ v ∈ range N, E.numChart v := by
  set T := ((range N) ×ˢ (univ : Finset (ZMod h × ZMod h))).filter (fun q =>
    (E.φ (E.levelRep q.1 q.2.1) ≠ q.1 ∧ E.φ (E.levelRep q.1 q.2.2) = q.1) ∧
      E.levelRep q.1 q.2.1 < E.levelRep q.1 q.2.2) with hTdef
  have hT : #T = ∑ v ∈ range N, E.numChart v := by
    simp only [T, numChart, card_filter, sum_product]
  -- Each `(a, b) ∈ V` is the pair of representatives of the residues of `a` and `b` at the level
  -- `φ b`.
  have himage : E.chartIndices =
      ↑(T.image fun q => (E.levelRep q.1 q.2.1, E.levelRep q.1 q.2.2)) := by
    ext ⟨a, b⟩
    simp only [hTdef, coe_image, Set.mem_image, mem_coe, mem_filter, mem_product, mem_range,
      mem_univ, and_true, Prod.exists, Prod.mk.injEq]
    constructor
    · intro hab
      obtain ⟨-, hb, hlt, hba, hlow⟩ := (E.mem_chartIndices).mp hab
      obtain ⟨n, hn⟩ := E.exists_φ_eq_coe hb
      have hnN : n < N := by have := hN _ hab; rw [hn] at this; exact_mod_cast this
      rw [hn] at hba hlow
      have ha' := E.eq_levelRep hmh hlow hba.le
      have hb' := E.eq_levelRep_of_φ_eq hmh hn
      refine ⟨n, a, b, ⟨hnN, ⟨?_, ?_⟩, ?_⟩, ha'.symm, hb'.symm⟩
      · rw [← ha']
        exact hba.ne'
      · rw [← hb', hn]
      · rwa [← ha', ← hb']
    · rintro ⟨v, r, s, ⟨-, ⟨hr, hs⟩, hlt⟩, rfl, rfl⟩
      obtain ⟨hrA, -, hrlow, hrup⟩ := E.levelRep_spec hmh v r
      obtain ⟨hsA, -, -, -⟩ := E.levelRep_spec hmh v s
      refine (E.mem_chartIndices).mpr ⟨hrA, hsA, hlt, ?_, ?_⟩
      · rw [hs]
        exact lt_of_le_of_ne hrup (Ne.symm hr)
      · rwa [hs]
  rw [himage, Set.ncard_coe_finset, card_image_of_injOn, hT]
  rintro ⟨v, r, s⟩ hq ⟨v', r', s'⟩ hq' hqq'
  simp only [hTdef, coe_filter, Set.mem_ofPred_eq, mem_product, mem_range, mem_univ,
    and_true] at hq hq'
  simp only [Prod.mk.injEq] at hqq' ⊢
  obtain ⟨hr, hs⟩ := hqq'
  have hvv' : (v : WithBot ℕ) = v' := by rw [← hq.2.1.2, ← hq'.2.1.2, hs]
  refine ⟨by exact_mod_cast hvv', ?_, ?_⟩
  · rw [← (E.levelRep_spec hmh v r).2.1, hr, (E.levelRep_spec hmh v' r').2.1]
  · rw [← (E.levelRep_spec hmh v s).2.1, hs, (E.levelRep_spec hmh v' s').2.1]

/-- Below a level `N` with `μⱼ ≤ N` for all `j`, the mixed pairs number `∑ᵢ ∑ⱼ (μⱼ - μᵢ)`. -/
private theorem sum_numMixed (hmh : m.Coprime h) {N : ℕ} (hN : ∀ j, μ j ≤ N) :
    ∑ v ∈ range N, E.numMixed v = ∑ i, ∑ j, (μ j - μ i) := by
  -- At level `v`, the staying residues number `#{j | v < μⱼ}` and the moving ones `#{i | μᵢ ≤ v}`.
  have hmixed (v : ℕ) : E.numMixed v = ∑ i, ∑ j, if μ i ≤ v ∧ v < μ j then 1 else 0 := by
    have hmove := E.card_filter_φ_levelRep_eq hmh v
    have hstay : #{r : ZMod h | E.φ (E.levelRep v r) ≠ v} = #{j : Fin h | v < μ j} := by
      have h₁ := card_filter_add_card_filter_not (s := (univ : Finset (ZMod h)))
        (fun r => E.φ (E.levelRep v r) = v)
      have h₂ := card_filter_add_card_filter_not (s := (univ : Finset (Fin h))) (fun i => μ i ≤ v)
      simp only [card_univ, ZMod.card, Fintype.card_fin, not_le] at h₁ h₂
      simp only [ne_eq]
      omega
    have hprod : (univ.filter fun p : ZMod h × ZMod h => E.φ (E.levelRep v p.1) ≠ v ∧
        E.φ (E.levelRep v p.2) = v) =
        (univ.filter fun r => E.φ (E.levelRep v r) ≠ v) ×ˢ
          (univ.filter fun r => E.φ (E.levelRep v r) = v) := by
      ext
      simp
    rw [numMixed, hprod, card_product, hstay, hmove, mul_comm, card_filter, card_filter,
      sum_mul_sum]
    simp only [ite_zero_mul_ite_zero, mul_one, ite_and]
  simp only [hmixed]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter, ← Nat.card_Ico]
  congr 1
  ext v
  simp only [mem_filter, mem_range, mem_Ico]
  have := hN j
  omega

/-! ### Overtakings -/

omit [NeZero h] in
/-- If the representatives of `r` and `s` start in one order and end at level `N` in the other,
then at some level below `N` the representative of `r` overtakes that of `s`. -/
private theorem exists_overtake (hmh : m.Coprime h) {N : ℕ} {r s : ZMod h}
    (h₀ : E.levelRep 0 r < E.levelRep 0 s) (hN : E.levelRep N s < E.levelRep N r) :
    ∃ v < N, (E.φ (E.levelRep v s) ≠ v ∧ E.φ (E.levelRep v r) = v) ∧
      E.levelRep v r < E.levelRep v s ∧ E.levelRep v s < E.levelRep v r + h := by
  have hrs : r ≠ s := by rintro rfl; exact lt_irrefl _ h₀
  -- Find the last level `v < N` at which the representative of `r` is below that of `s`.
  obtain ⟨v, hvN, hv, hv'⟩ : ∃ v < N, E.levelRep v r < E.levelRep v s ∧
      ¬ E.levelRep (v + 1) r < E.levelRep (v + 1) s := by
    induction N with
    | zero => exact absurd (h₀.trans hN) (lt_irrefl _)
    | succ N ih =>
      by_cases hlt : E.levelRep N r < E.levelRep N s
      · exact ⟨N, N.lt_succ_self, hlt, not_lt.mpr hN.le⟩
      · obtain ⟨v, hvN, hv⟩ := ih (lt_of_le_of_ne (not_lt.mp hlt)
          ((E.levelRep_injective hmh N).ne (Ne.symm hrs)))
        exact ⟨v, hvN.trans N.lt_succ_self, hv⟩
  refine ⟨v, hvN, ?_⟩
  have hne := (E.levelRep_injective hmh (v + 1)).ne hrs
  rw [levelRep_succ, levelRep_succ] at hv' hne
  by_cases hr : E.φ (E.levelRep v r) = v <;> by_cases hs : E.φ (E.levelRep v s) = v <;>
    simp only [hr, hs, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, true_and,
      and_true, false_and] at hv' hne ⊢ <;> omega

/-- If every level-`N` representative is the translate by `N h - m` of the level-`0`
representative of the next residue class, then at least `h - 1` overtakings occur below `N`. -/
private theorem le_sum_numOvertake (hmh : m.Coprime h) {N : ℕ}
    (hN : ∀ r : ZMod h, E.levelRep N r = E.levelRep 0 (r + m) + (N * h - m)) :
    h - 1 ≤ ∑ v ∈ range N, E.numOvertake v := by
  -- Adding `m` permutes the residues in a single cycle.
  have hcycle (x y : ZMod h) : (Equiv.addRight (m : ZMod h)).SameCycle x y := by
    set u := ZMod.unitOfCoprime m hmh
    refine ⟨(((y - x) * (u⁻¹ : (ZMod h)ˣ) : ZMod h).val : ℤ), ?_⟩
    have hpow (n : ℕ) : (Equiv.addRight (m : ZMod h) ^ n) x = x + n * m := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; push_cast; simp; ring
    rw [zpow_natCast, hpow, ZMod.natCast_zmod_val, mul_assoc,
      show ((u⁻¹ : (ZMod h)ˣ) : ZMod h) * m = 1 by
        rw [← ZMod.coe_unitOfCoprime m hmh, Units.inv_mul], mul_one, add_sub_cancel]
  have hreversed := Equiv.Perm.card_sub_one_le_card_filter_lt_and_lt
    (E.levelRep_injective hmh 0) (fun x y => hcycle x y)
  rw [ZMod.card] at hreversed
  refine hreversed.trans ?_
  -- Each reversed pair overtakes at some level below `N`.
  set T := ((range N) ×ˢ (univ : Finset (ZMod h × ZMod h))).filter fun q =>
    (E.φ (E.levelRep q.1 q.2.1) ≠ q.1 ∧ E.φ (E.levelRep q.1 q.2.2) = q.1) ∧
      E.levelRep q.1 q.2.2 < E.levelRep q.1 q.2.1 ∧
        E.levelRep q.1 q.2.1 < E.levelRep q.1 q.2.2 + h
  have hT : #T = ∑ v ∈ range N, E.numOvertake v := by
    simp only [T, numOvertake, card_filter, sum_product]
  rw [← hT]
  have hsub : (univ.filter fun p : ZMod h × ZMod h => E.levelRep 0 p.1 < E.levelRep 0 p.2 ∧
      E.levelRep 0 (p.2 + m) < E.levelRep 0 (p.1 + m)) ⊆ T.image fun q => (q.2.2, q.2.1) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have hpN : E.levelRep N p.2 < E.levelRep N p.1 := by
      rw [hN, hN]
      linarith [hp.2]
    obtain ⟨v, hvN, hv⟩ := E.exists_overtake hmh hp.1 hpN
    exact mem_image.mpr ⟨(v, p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hvN,
      mem_univ _⟩, hv⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

omit [NeZero h]

/-! ### Viehmann's bound -/

/-- **Viehmann's bound on chart index sets** ([Vie06, Theorem 5.3]): for `m` coprime to `h`,
every extended semi-module for `μ` satisfies `2 |V| + (h - 1) ≤ ∑ᵢ ∑ⱼ (μⱼ - μᵢ)`, where the
differences are truncated at `0`, so that the right side sums `|μᵢ - μⱼ|` over the pairs `i < j`.
-/
theorem two_mul_ncard_chartIndices_add_le (hmh : m.Coprime h) (E : ExtendedSemiModule m h μ) :
    2 * E.chartIndices.ncard + (h - 1) ≤ ∑ i, ∑ j, (μ j - μ i) := by
  have : NeZero h := ⟨E.h_pos.ne'⟩
  -- Choose a level `N` above the second coordinates of `V` and above `μ`, at which the
  -- representatives are a translate of the residue basis.
  have e₁ : ∀ᶠ N : ℕ in Filter.atTop, ∀ p ∈ E.chartIndices, E.φ p.2 < N := by
    obtain ⟨B, hB⟩ :=
      ((E.finite_chartIndices hmh).image fun p => WithBot.unbotD 0 (E.φ p.2)).bddAbove
    refine Filter.eventually_atTop.mpr ⟨B + 1, fun N hN p hp => ?_⟩
    obtain ⟨n, hn⟩ := E.exists_φ_eq_coe ((E.mem_chartIndices).mp hp).2.1
    have hnB : n ≤ B := by simpa [hn] using hB ⟨p, hp, rfl⟩
    rw [hn]
    exact_mod_cast (show n < N by omega)
  have e₂ : ∀ᶠ N : ℕ in Filter.atTop, ∀ j, μ j ≤ N :=
    Filter.eventually_atTop.mpr ⟨∑ j, μ j, fun N hN j =>
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hN⟩
  obtain ⟨N, h₁, h₂, h₃⟩ := (e₁.and (e₂.and (E.eventually_levelRep_eq hmh))).exists
  -- The potential returns to its initial value, so `2 |V|` is the number of mixed pairs minus the
  -- number of overtakings.
  have hpot := E.potential_sub_potential_zero hmh N
  rw [E.potential_eq_potential_zero h₃, sub_self, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum] at hpot
  have hchart := E.ncard_chartIndices_eq_sum hmh h₁
  have hmixed := E.sum_numMixed hmh h₂
  have hover := E.le_sum_numOvertake hmh h₃
  omega

/-- **Viehmann's bound on chart index sets** for increasing `μ` ([Vie06, Theorem 5.3]): for `m`
coprime to `h`, the chart index set `V` of every extended semi-module for `μ` is finite and
`2 |V| ≤ ∑ᵢ (2i + 1 - h) μᵢ - (h - 1)`; that is, `|V| ≤ ⟨ρ, μ - ν⟩ - (h - 1) / 2` in Viehmann's
increasing convention, where `⟨ρ, ν⟩ = 0` for the slope `ν = (m / h, …, m / h)`. -/
theorem chartIndices_bound (hmh : m.Coprime h) (hμ : Monotone μ) (E : ExtendedSemiModule m h μ) :
    E.chartIndices.Finite ∧
      2 * (E.chartIndices.ncard : ℤ) ≤
        ∑ i : Fin h, (2 * (i : ℤ) + 1 - h) * (μ i : ℤ) - ((h : ℤ) - 1) := by
  refine ⟨E.finite_chartIndices hmh, ?_⟩
  have hbound := E.two_mul_ncard_chartIndices_add_le hmh
  have hh := E.h_pos
  -- For increasing `μ`, the truncated difference `μⱼ - μᵢ` vanishes unless `i < j`.
  have hsum : ((∑ i, ∑ j, (μ j - μ i) : ℕ) : ℤ) =
      ∑ i : Fin h, (2 * (i : ℤ) + 1 - h) * (μ i : ℤ) := by
    have := Fin.sum_sum_ite_lt_sub fun i => (μ i : ℤ)
    simp only [smul_eq_mul] at this
    rw [← this, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [Nat.cast_sub (hμ hij.le)]
    · rw [Nat.sub_eq_zero_of_le (hμ (not_lt.mp hij)), Nat.cast_zero]
  rw [← hsum]
  omega

end ExtendedSemiModule

end TauCeti
