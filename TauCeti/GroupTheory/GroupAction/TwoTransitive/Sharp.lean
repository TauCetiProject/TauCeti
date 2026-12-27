/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.SetTheory.Cardinal.Embedding
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.GroupTheory.GroupAction.Regular.Basic
import TauCeti.GroupTheory.GroupAction.SubMulAction

/-!
# Sharp multiple transitivity and the order of a multiply transitive group

A group `G` acting on `Ω` is *sharply `k`-transitive* when it acts regularly on the injective
`k`-tuples of points `Fin k ↪ Ω`: it is `k`-transitive (`MulAction.IsMultiplyPretransitive G Ω k`)
and the action on `Fin k ↪ Ω` is free (`IsCancelSMul G (Fin k ↪ Ω)`). No predicate is introduced
for this pair.

On `n` points there are `n (n - 1) ⋯ (n - k + 1) = n.descFactorial k` injective `k`-tuples, so the
orbit-stabilizer theorem for the action on tuples counts the elements of a `k`-transitive group:
for `k ≤ n`, `n.descFactorial k` divides its order, with equality exactly when the group is sharply
`k`-transitive. The group need not be finite; an infinite group has `Nat.card G = 0`.

The remaining statements hold on sets of every cardinality, with "at least `j` points" written
`j ≤ ENat.card Ω` as in Mathlib's `MulAction.isMultiplyPretransitive_of_le'`. A group acting freely
on the `k`-tuples of at least `k` points acts faithfully on the points, and on at least `k + 2`
points it is not `(k + 1)`-transitive: an element carrying one `(k + 1)`-tuple to another tuple
with the same first `k` entries fixes those entries, so it is the identity. Sharp transitivity
descends to point stabilizers: `G` is sharply `(k + 1)`-transitive exactly when it is transitive
and the stabilizer of a point is sharply `k`-transitive on the other points.

The symmetric group on `n` points is sharply `(n - 1)`-transitive and the alternating group is
sharply `(n - 2)`-transitive, both by counting. The symmetric group is also `n`-transitive, so the
bound of `k + 2` points in the last statement cannot be lowered.

## Main statements

* `MulAction.natCard_eq_descFactorial_mul_natCard_stabilizer`: the order of a `k`-transitive group
  is `n.descFactorial k` times the order of the stabilizer of a `k`-tuple.
* `MulAction.descFactorial_natCard_dvd_natCard`: `n.descFactorial k` divides the order of a
  `k`-transitive group on at least `k` points.
* `MulAction.isCancelSMul_embedding_iff_natCard`: for `k ≤ n`, a `k`-transitive group is sharply
  `k`-transitive if and only if its order is `n.descFactorial k`.
* `MulAction.faithfulSMul_of_isCancelSMul_embedding`: a group acting freely on the `k`-tuples of
  at least `k` points acts faithfully on the points.
* `MulAction.isCancelSMul_embedding_succ_iff`: a transitive group acts freely on the
  `(k + 1)`-tuples if and only if the stabilizer of a point acts freely on the `k`-tuples of the
  other points.
* `MulAction.isMultiplyPretransitive_succ_and_isCancelSMul_iff`: on at least `k + 1` points, `G` is
  sharply `(k + 1)`-transitive if and only if it is transitive and a point stabilizer is sharply
  `k`-transitive on the other points.
* `MulAction.not_isMultiplyPretransitive_succ_of_isCancelSMul_embedding`: a group acting freely on
  the `k`-tuples of at least `k + 2` points is not `(k + 1)`-transitive.
* `Equiv.Perm.isCancelSMul_embedding`, `alternatingGroup.isCancelSMul_embedding`: the symmetric
  and alternating groups on `n` points are sharply `(n - 1)`- and `(n - 2)`-transitive.

## References

* H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, §9, for multiply transitive
  groups and their point stabilizers.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Chapter 7, for multiply transitive and sharply multiply transitive groups.
-/

public section

open SubMulAction

namespace MulAction

variable {G Ω : Type*} [Group G] [MulAction G Ω] {k : ℕ}

/-- **Orbit-stabilizer for `k`-tuples.** The order of a `k`-transitive group is
`(Nat.card Ω).descFactorial k` times the order of the stabilizer of any injective `k`-tuple. If `Ω`
is infinite and `k ≥ 1`, both sides are `0`. -/
theorem natCard_eq_descFactorial_mul_natCard_stabilizer [IsMultiplyPretransitive G Ω k]
    (x : Fin k ↪ Ω) :
    Nat.card G = (Nat.card Ω).descFactorial k * Nat.card (stabilizer G x) := by
  rw [← (stabilizer G x).card_mul_index, index_stabilizer_of_transitive, Nat.card_embedding_eq,
    Nat.card_fin, mul_comm]

/-- The order of a `k`-transitive group on at least `k` points is divisible by
`n (n - 1) ⋯ (n - k + 1)`, where `n = Nat.card Ω`. -/
theorem descFactorial_natCard_dvd_natCard [IsMultiplyPretransitive G Ω k]
    (hk : k ≤ ENat.card Ω) : (Nat.card Ω).descFactorial k ∣ Nat.card G := by
  obtain ⟨x, -⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set Ω)) (n := k) (by simpa using hk)
  exact Dvd.intro _ (natCard_eq_descFactorial_mul_natCard_stabilizer x).symm

/-- Let `n = Nat.card Ω` and `k ≤ n`. A `k`-transitive group acts freely on the injective
`k`-tuples, that is, it is sharply `k`-transitive, if and only if its order is
`n (n - 1) ⋯ (n - k + 1)`. -/
theorem isCancelSMul_embedding_iff_natCard [IsMultiplyPretransitive G Ω k]
    (hk : k ≤ Nat.card Ω) :
    IsCancelSMul G (Fin k ↪ Ω) ↔ Nat.card G = (Nat.card Ω).descFactorial k := by
  have hcard : Nat.card (Fin k ↪ Ω) = (Nat.card Ω).descFactorial k := by
    rw [Nat.card_embedding_eq, Nat.card_fin]
  rw [← hcard]
  have hpos : Nat.card (Fin k ↪ Ω) ≠ 0 := by
    rwa [hcard, Ne, Nat.descFactorial_eq_zero_iff_lt, not_lt]
  have : Finite (Fin k ↪ Ω) := Nat.finite_of_card_ne_zero hpos
  obtain ⟨x⟩ := (Nat.card_ne_zero.mp hpos).1
  exact ⟨fun _ ↦ natCard_eq_of_regular G x, isCancelSMul_of_natCard_eq⟩

/-- A group acting freely on the injective `k`-tuples of a set with at least `k` points acts
faithfully on the points. In particular a sharply `k`-transitive group on at least `k` points is
faithful. -/
theorem faithfulSMul_of_isCancelSMul_embedding [IsCancelSMul G (Fin k ↪ Ω)]
    (hk : k ≤ ENat.card Ω) : FaithfulSMul G Ω := by
  obtain ⟨x, -⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set Ω)) (n := k) (by simpa using hk)
  exact ⟨fun h ↦ IsCancelSMul.right_cancel _ _ x (Function.Embedding.ext fun i ↦ h (x i))⟩

/-- A transitive group acts freely on the injective `(k + 1)`-tuples if and only if the stabilizer
of a point `a` acts freely on the injective `k`-tuples of points other than `a`. -/
theorem isCancelSMul_embedding_succ_iff [IsPretransitive G Ω] (a : Ω) :
    IsCancelSMul G (Fin (k + 1) ↪ Ω) ↔
      IsCancelSMul (stabilizer G a) (Fin k ↪ ofStabilizer G a) := by
  simp only [isCancelSMul_iff_eq_one_of_smul_eq]
  refine ⟨fun H h y hy ↦ Subtype.ext (H h (ofStabilizer.snoc y) ?_), fun H g x hx ↦ ?_⟩
  · rw [ofStabilizer.smul_snoc, hy]
  -- Move the last entry of `x` to `a`; the conjugate of `g` then fixes `a` and the other entries.
  obtain ⟨g', y, hy⟩ := exists_smul_of_last_eq G a x
  have hfix : (g' * g * g'⁻¹) • ofStabilizer.snoc y = ofStabilizer.snoc y := by
    rw [← hy, mul_smul, mul_smul, inv_smul_smul, hx]
  have hmem : g' * g * g'⁻¹ ∈ stabilizer G a := by
    have := congrArg (fun z : Fin (k + 1) ↪ Ω ↦ z (Fin.last k)) hfix
    exact mem_stabilizer_iff.mpr (by simpa only [smul_apply, ofStabilizer.snoc_last] using this)
  have hy' : (⟨_, hmem⟩ : stabilizer G a) • y = y := by
    have hsnoc := (ofStabilizer.smul_snoc ⟨_, hmem⟩ y).symm.trans hfix
    ext i
    simpa only [ofStabilizer.snoc_castSucc] using
      congrArg (fun z : Fin (k + 1) ↪ Ω ↦ z i.castSucc) hsnoc
  simpa using congrArg Subtype.val (H _ y hy')

/-- **Sharp transitivity and point stabilizers.** On at least `k + 1` points, `G` is sharply
`(k + 1)`-transitive if and only if it is transitive and the stabilizer of a point `a` is sharply
`k`-transitive on the points other than `a`. -/
theorem isMultiplyPretransitive_succ_and_isCancelSMul_iff (hk : k + 1 ≤ ENat.card Ω) (a : Ω) :
    IsMultiplyPretransitive G Ω (k + 1) ∧ IsCancelSMul G (Fin (k + 1) ↪ Ω) ↔
      IsPretransitive G Ω ∧ IsMultiplyPretransitive (stabilizer G a) (ofStabilizer G a) k ∧
        IsCancelSMul (stabilizer G a) (Fin k ↪ ofStabilizer G a) := by
  refine ⟨fun ⟨h, hfree⟩ ↦ ?_, fun ⟨_, h, hfree⟩ ↦ ?_⟩
  · have : IsPretransitive G Ω :=
      is_one_pretransitive_iff.mp (isMultiplyPretransitive_of_le' (n := k + 1) (by omega) hk)
    exact ⟨this, ofStabilizer.isMultiplyPretransitive.mp h,
      (isCancelSMul_embedding_succ_iff a).mp hfree⟩
  · exact ⟨ofStabilizer.isMultiplyPretransitive.mpr h,
      (isCancelSMul_embedding_succ_iff a).mpr hfree⟩

/-- A group acting freely on the injective `k`-tuples of a set with at least `k + 2` points is not
`(k + 1)`-transitive. In particular a sharply `k`-transitive group on at least `k + 2` points is
not `(k + 1)`-transitive. -/
theorem not_isMultiplyPretransitive_succ_of_isCancelSMul_embedding [IsCancelSMul G (Fin k ↪ Ω)]
    (hk : k + 2 ≤ ENat.card Ω) : ¬IsMultiplyPretransitive G Ω (k + 1) := by
  intro h
  obtain ⟨z, -⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set Ω)) (n := k + 2) (by simpa using hk)
  -- The tuples `z 0, …, z (k - 1), z k` and `z 0, …, z (k - 1), z (k + 1)`.
  let u : Fin (k + 1) ↪ Ω := Fin.castSuccEmb.trans z
  let v : Fin (k + 1) ↪ Ω := (Fin.succAboveEmb (Fin.last k).castSucc).trans z
  obtain ⟨g, hg⟩ := exists_smul_eq G u v
  -- An element carrying `u` to `v` fixes their first `k` entries, so it is the identity.
  have hg1 : g = 1 := IsCancelSMul.eq_one_of_smul (x := Fin.castSuccEmb.trans u) <| by
    ext i
    simpa [u, v, Fin.succAbove_of_castSucc_lt] using
      congrArg (fun w : Fin (k + 1) ↪ Ω ↦ w i.castSucc) hg
  have := congrArg (fun w : Fin (k + 1) ↪ Ω ↦ w (Fin.last k)) hg
  simp [hg1, u, v] at this

end MulAction

/-- The symmetric group on `n` points is sharply `(n - 1)`-transitive: it acts freely on the
injective `(n - 1)`-tuples, as its order `n!` is `n.descFactorial (n - 1)`. -/
theorem Equiv.Perm.isCancelSMul_embedding (α : Type*) [Finite α] :
    IsCancelSMul (Equiv.Perm α) (Fin (Nat.card α - 1) ↪ α) := by
  have := Equiv.Perm.isMultiplyPretransitive α (Nat.card α - 1)
  rw [MulAction.isCancelSMul_embedding_iff_natCard (Nat.sub_le _ _), Nat.card_perm]
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le (Nat.card α) 1)
  rcases Nat.eq_zero_or_pos (Nat.card α) with h0 | h0
  · simp [h0]
  · rw [Nat.sub_sub_self h0, Nat.factorial_one, one_mul] at h
    exact h.symm

/-- The alternating group on `n` points is sharply `(n - 2)`-transitive: it acts freely on the
injective `(n - 2)`-tuples, as its order `n! / 2` is `n.descFactorial (n - 2)` for `n ≥ 2`. -/
theorem alternatingGroup.isCancelSMul_embedding (α : Type*) [Fintype α] [DecidableEq α] :
    IsCancelSMul (alternatingGroup α) (Fin (Nat.card α - 2) ↪ α) := by
  have := alternatingGroup.isMultiplyPretransitive α
  rw [MulAction.isCancelSMul_embedding_iff_natCard (Nat.sub_le _ _)]
  rcases lt_or_ge (Nat.card α) 2 with h | h
  · have : Subsingleton α := Finite.card_le_one_iff_subsingleton.mp (by omega)
    rw [Nat.sub_eq_zero_of_le h.le, Nat.descFactorial_zero, Nat.card_unique]
  · have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp h
    have h2 := two_mul_nat_card_alternatingGroup (α := α)
    have h3 := Nat.factorial_mul_descFactorial (Nat.sub_le (Nat.card α) 2)
    rw [Nat.card_perm] at h2
    rw [Nat.sub_sub_self h, Nat.factorial_two] at h3
    omega
