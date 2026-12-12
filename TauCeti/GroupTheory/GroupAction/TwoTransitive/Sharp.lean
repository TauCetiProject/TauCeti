/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.Regular.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.SetTheory.Cardinal.Embedding
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# Sharp multiple transitivity

An action is sharply `k`-transitive when it is transitive and free on the injections
`Fin k ↪ α`. For a finite set of `n` points with `k ≤ n`, this is equivalent to
`k`-transitivity together with group order `n.descFactorial k`. Multiple transitivity alone
implies that this falling factorial divides the group order.

Freeness on injective tuples implies faithfulness on points, provided such a tuple exists.
For a transitive action, freeness on injective `(k + 1)`-tuples is equivalent to freeness of a
point stabilizer on injective `k`-tuples of the remaining points. Finally, freeness on
`k`-tuples prevents `(k + 1)`-transitivity when there are at least `k + 2` points. The
faithfulness, stabilizer and obstruction results also apply to infinite sets, with size bounds
expressed using `ENat.card`.

The stabilizer reduction extends Mathlib's
`SubMulAction.ofStabilizer.isMultiplyPretransitive` (Wielandt, *Finite Permutation Groups*,
Theorem 9.1) to sharp transitivity. Counting uses the regular-action equivalence
`MulAction.regularEquiv` and Mathlib's `Fintype.card_embedding_eq`.
-/

public section

namespace TauCeti

open MulAction

variable {G α : Type*} [Group G] [MulAction G α] {k : ℕ}

/-- In a `k`-transitive action on at least `k` points, the falling factorial of the degree
divides the group order. The group need not be finite. -/
theorem descFactorial_dvd_natCard_of_isMultiplyPretransitive
    [IsMultiplyPretransitive G α k] (hk : k ≤ Nat.card α) :
    (Nat.card α).descFactorial k ∣ Nat.card G := by
  classical
  rcases k with _ | k
  · simp
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite α
  have : Nonempty (Fin (k + 1) ↪ α) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hk)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin] using
    natCard_dvd_natCard_of_isPretransitive G (X := Fin (k + 1) ↪ α)

/-- A `k`-transitive action on at least `k` points is sharply `k`-transitive exactly when its
group order is the falling factorial of its degree. This includes `k = 0`, even on an
infinite set, where sharp transitivity means that the group is trivial. -/
theorem isCancelSMul_embedding_iff_natCard [IsMultiplyPretransitive G α k]
    (hk : k ≤ Nat.card α) :
    IsCancelSMul G (Fin k ↪ α) ↔ Nat.card G = (Nat.card α).descFactorial k := by
  classical
  have hfinite : Finite (Fin k ↪ α) := by
    rcases k with _ | k
    · infer_instance
    · have : Finite α := Nat.finite_of_card_ne_zero (by omega)
      infer_instance
  have hcard : Nat.card (Fin k ↪ α) = (Nat.card α).descFactorial k := by
    rcases k with _ | k
    · simp
    · have : Finite α := Nat.finite_of_card_ne_zero (by omega)
      let := Fintype.ofFinite α
      simp only [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]
  have : Nonempty (Fin k ↪ α) := by
    apply Finite.card_pos_iff.mp
    rw [hcard]
    exact Nat.descFactorial_pos.mpr hk
  constructor
  · intro hfree
    exact (natCard_eq_of_regular G (Classical.choice ‹Nonempty (Fin k ↪ α)›)).trans hcard
  · intro horder
    exact isCancelSMul_of_natCard_eq (horder.trans hcard.symm)

/-- Freeness on injective `k`-tuples implies faithfulness on points when at least `k` points
exist. No finiteness or transitivity is required. -/
theorem faithfulSMul_of_isCancelSMul_embedding [IsCancelSMul G (Fin k ↪ α)]
    (hk : (k : ℕ∞) ≤ ENat.card α) : FaithfulSMul G α := by
  obtain ⟨x, _⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set α)) (n := k) (by simpa using hk)
  exact ⟨fun {_ _} h ↦ IsCancelSMul.right_cancel _ _ x
    (Function.Embedding.ext fun i ↦ h (x i))⟩

/-- In a transitive action, freeness on injective `(k + 1)`-tuples is equivalent to freeness
of a point stabilizer on injective `k`-tuples of the remaining points. -/
theorem isCancelSMul_embedding_succ_iff [IsPretransitive G α] (a : α) :
    IsCancelSMul G (Fin (k + 1) ↪ α) ↔
      IsCancelSMul (stabilizer G a) (Fin k ↪ SubMulAction.ofStabilizer G a) := by
  constructor
  · intro hfree
    refine ⟨fun g h x heq ↦ Subtype.ext (IsCancelSMul.right_cancel _ _
      (SubMulAction.ofStabilizer.snoc x) ?_)⟩
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simpa only [smul_apply, SubMulAction.ofStabilizer.snoc_castSucc,
        SubMulAction.val_smul, Subgroup.smul_def] using
        congrArg Subtype.val (DFunLike.congr_fun heq j)
    · simpa only [smul_apply, SubMulAction.ofStabilizer.snoc_last] using
        g.property.trans h.property.symm
  · intro hfree
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro h x hx
    -- Move the last point to `a`; the conjugate of `h` then fixes the remaining tuple.
    obtain ⟨g, y, hgy⟩ := SubMulAction.exists_smul_of_last_eq G a x
    have hfix : (g * h * g⁻¹) • SubMulAction.ofStabilizer.snoc y =
        SubMulAction.ofStabilizer.snoc y := by
      rw [← hgy, mul_smul, mul_smul, inv_smul_smul, hx]
    have hmem : g * h * g⁻¹ ∈ stabilizer G a := by
      simpa only [mem_stabilizer_iff, smul_apply, SubMulAction.ofStabilizer.snoc_last] using
        DFunLike.congr_fun hfix (Fin.last k)
    have hy : (⟨g * h * g⁻¹, hmem⟩ : stabilizer G a) • y = y := by
      ext i
      simpa only [smul_apply, SubMulAction.ofStabilizer.snoc_castSucc,
        SubMulAction.val_smul, Subgroup.smul_def] using
        DFunLike.congr_fun hfix i.castSucc
    have heq := congrArg Subtype.val (IsCancelSMul.eq_one_of_smul hy)
    simpa only [Subgroup.coe_one, mul_inv_eq_one, mul_eq_left] using heq

/-- Sharp `(k + 1)`-transitivity is equivalent to transitivity together with sharp
`k`-transitivity of a point stabilizer on the other points. -/
theorem isMultiplyPretransitive_succ_and_isCancelSMul_iff (a : α)
    (hk : (k + 1 : ℕ) ≤ ENat.card α) :
    (IsMultiplyPretransitive G α (k + 1) ∧ IsCancelSMul G (Fin (k + 1) ↪ α)) ↔
      (IsPretransitive G α ∧
        IsMultiplyPretransitive (stabilizer G a) (SubMulAction.ofStabilizer G a) k ∧
        IsCancelSMul (stabilizer G a) (Fin k ↪ SubMulAction.ofStabilizer G a)) := by
  constructor
  · rintro ⟨htrans, hfree⟩
    have := is_one_pretransitive_iff.mp (isMultiplyPretransitive_of_le' (G := G) (by omega) hk)
    exact ⟨this, SubMulAction.ofStabilizer.isMultiplyPretransitive.mp htrans,
      (isCancelSMul_embedding_succ_iff a).mp hfree⟩
  · rintro ⟨htrans, hstab, hfree⟩
    exact ⟨SubMulAction.ofStabilizer.isMultiplyPretransitive.mpr hstab,
      (isCancelSMul_embedding_succ_iff a).mpr hfree⟩

/-- Freeness on injective `k`-tuples prevents `(k + 1)`-transitivity when at least `k + 2`
points exist. The bound allows the symmetric group's sharp `(n - 1)`-transitivity and
`n`-transitivity on `n` points. -/
theorem not_isMultiplyPretransitive_succ_of_isCancelSMul_embedding
    [IsCancelSMul G (Fin k ↪ α)] (hk : (k + 2 : ℕ) ≤ ENat.card α) :
    ¬ IsMultiplyPretransitive G α (k + 1) := by
  classical
  intro htrans
  -- Two extensions of the same `k`-tuple force an element to fix that tuple and move a point.
  obtain ⟨e, _⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set α)) (n := k + 2) (by simpa using hk)
  let x : Fin k ↪ α := (Fin.castAddEmb 2).trans e
  let a := e ⟨k, by omega⟩
  let b := e ⟨k + 1, by omega⟩
  have ha : a ∉ Set.range x := by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val (e.injective hi)
    simp at this
    omega
  have hb : b ∉ Set.range x := by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val (e.injective hi)
    simp at this
    omega
  obtain ⟨g, hg⟩ := exists_smul_eq G (Fin.Embedding.snoc x ha) (Fin.Embedding.snoc x hb)
  have hgx : g • x = x := by
    ext i
    simpa only [smul_apply, Fin.Embedding.snoc_castSucc] using
      DFunLike.congr_fun hg i.castSucc
  have hg1 := IsCancelSMul.eq_one_of_smul hgx
  have hab : a = b := by
    simpa only [hg1, one_smul, Fin.Embedding.snoc_last] using
      DFunLike.congr_fun hg (Fin.last k)
  have : k = k + 1 := congrArg Fin.val (e.injective hab)
  omega

end TauCeti
