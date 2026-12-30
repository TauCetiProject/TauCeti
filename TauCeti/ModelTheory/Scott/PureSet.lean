/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Scott.AshKnight
public import TauCeti.ModelTheory.Scott.Height
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.ModelTheory.BackAndForth.PureSet

/-!
# Internal stabilization and Scott height of pure sets

Every structure in the empty language stabilizes internally at zero: tuples with the same
equality pattern are carried to one another by a permutation. The least internal stabilization
ordinal and every tuple's orbit rank are therefore zero, for finite, infinite, and
empty sets alike. Their internal Scott rank is one, their Ash–Knight rank is zero, and their
parameterless Scott rank is one.

This follows via `TauCeti.selfStabilizesCompletely_zero_of_forall_perm` in
`TauCeti.ModelTheory.Scott.Stabilization`, because every permutation vacuously preserves the
(empty) relations of the empty language.

The external Scott height, by contrast, sees the size of the set, because the partners of
external stabilization range over pure sets of every countable size. A pure set `M` stabilizes
externally at `α` exactly when `k < α` for every natural number `k` with `k ≤ |M|`
(`TauCeti.stabilizesCompletely_empty_iff`). So a finite pure set with `m` elements has Scott
height `m + 1` and an infinite one has Scott height `ω`. At a finite level `k ≤ |M|` the empty
tuple of `M` is equivalent to that of a set of size `k`, or of size `k + 1` when `|M| = k`, but
not one level higher. These pure sets show that the bound
`TauCeti.scottHeight_le_internalScottRank_add_omega0` is attained, and that no bound of the
Scott height by the internal Scott rank plus a natural number holds.

## Main results

* `TauCeti.internalScottRank_empty`: every pure set has internal Scott rank one.
* `TauCeti.ashKnightRank_empty`: every pure set has Ash–Knight rank zero.
* `TauCeti.parameterlessScottRank_empty`: every pure set has parameterless Scott rank one.
* `TauCeti.stabilizesCompletely_empty_iff`: the levels at which a pure set stabilizes externally.
* `TauCeti.scottHeight_empty_eq_natCard_add_one`: a finite pure set with `m` elements has Scott
  height `m + 1`.
* `TauCeti.scottHeight_empty_eq_omega0`: an infinite pure set has Scott height `ω`.
-/

public section

universe w o

namespace TauCeti

open FirstOrder Fin Set
open scoped Ordinal

variable (M : Type w) [Language.empty.Structure M]

/-- Every pure set stabilizes internally at zero, regardless of its cardinality. -/
theorem selfStabilizesCompletely_empty :
    SelfStabilizesCompletely (L := Language.empty) M (0 : Ordinal.{o}) :=
  selfStabilizesCompletely_zero_of_forall_perm M fun _ _ R _ => isEmptyElim R

/-- The least internal stabilization ordinal of a pure set is zero. -/
@[simp]
theorem selfStabilizationOrdinal_empty :
    selfStabilizationOrdinal (L := Language.empty) M = 0 :=
  selfStabilizationOrdinal_eq_zero_of_forall_perm M fun _ _ R _ => isEmptyElim R

/-- Every finite tuple in a pure set has orbit rank zero. -/
@[simp]
theorem orbitRank_empty {n : ℕ} (a : Fin n → M) :
    orbitRank (L := Language.empty) a = 0 := by
  apply le_antisymm _ bot_le
  simpa using orbitRank_le_selfStabilizationOrdinal (L := Language.empty) a

/-- Every pure set has internal Scott rank one, including finite and empty sets. -/
@[simp]
theorem internalScottRank_empty : internalScottRank (L := Language.empty) M = 1 := by
  apply le_antisymm _ one_le_internalScottRank
  simp

/-- Every pure set has Ash–Knight rank `0`. -/
@[simp]
theorem ashKnightRank_empty : ashKnightRank (L := Language.empty) M = 0 := by
  have h := ashKnightRank_le_two_mul_selfStabilizationOrdinal (L := Language.empty) M
  rw [selfStabilizationOrdinal_empty M, mul_zero] at h
  exact le_antisymm h bot_le

/-- Every pure set, of any cardinality, has parameterless Scott rank `1`. -/
@[simp]
theorem parameterlessScottRank_empty :
    parameterlessScottRank (L := Language.empty) M = 1 := by
  have : Finite (Σ k, Language.empty.Relations k) := by
    have : IsEmpty (Σ k, Language.empty.Relations k) := ⟨fun p => isEmptyElim p.2⟩
    infer_instance
  have h0 : OrbitsDefinableBySigmaInf (L := Language.empty) M (0 : Ordinal.{w}) :=
    (orbitsDefinableBySigmaInf_def M _).mpr fun n a => by
      refine ⟨(firstOrderAtomicDiagram (L := Language.empty) a).toOmega,
        Language.BoundedFormulaInf.isSigmaInf_zero.mpr
          (Language.BoundedFormulaInf.isFinitaryQF_firstOrderAtomicDiagram a), fun b => ?_⟩
      rw [Language.BoundedFormula.realize_toInf, realize_firstOrderAtomicDiagram_iff_sameAtomicType]
      refine ⟨fun hab => ?_, fun ⟨σ, hσ⟩ => hσ ▸ (σ.bfLe (0 : Ordinal.{0}) a).sameAtomicType⟩
      obtain ⟨σ, -, hσ⟩ := exists_perm_apply_eq_of_eq_iff (fun _ : M => ())
        hab.eq_iff fun _ => rfl
      exact ⟨{ toEquiv := σ
               map_fun' := fun f => isEmptyElim f
               map_rel' := fun r => isEmptyElim r }, funext hσ⟩
  have hpos : 0 < parameterlessScottRank (L := Language.empty) M :=
    (parameterlessScottRank_pos_iff M).mpr ⟨0, h0⟩
  exact le_antisymm (parameterlessScottRank_le zero_lt_one (h0.mono bot_le))
    (Order.one_le_iff_pos.mpr hpos)

variable {M}

/-- A pure set does not stabilize externally at any finite level `k` at most its size. -/
private theorem not_stabilizesCompletely_natCast_empty {k : ℕ} (hk : (k : ℕ∞) ≤ ENat.card M) :
    ¬ StabilizesCompletely (L := Language.empty) M (k : Ordinal.{o}) := by
  intro h
  -- The partner is a set with `j` elements: `k + 1` if `M` has exactly `k` elements, else `k`.
  -- Their empty tuples are equivalent at level `k` but not at level `k + 1`.
  obtain ⟨j, hjk, hj⟩ : ∃ j : ℕ, min (ENat.card M) k = min (j : ℕ∞) k ∧
      min (ENat.card M) (k + 1 : ℕ) ≠ min (j : ℕ∞) (k + 1 : ℕ) := by
    rcases hk.eq_or_lt with hk | hk
    · refine ⟨k + 1, by simp [← hk], ?_⟩
      rw [← hk, min_eq_left (by norm_cast; omega), min_self]
      norm_cast
      omega
    · refine ⟨k, by simp [hk.le], ?_⟩
      rw [min_eq_right (by exact_mod_cast Order.add_one_le_of_lt hk),
        min_eq_left (by norm_cast; omega)]
      norm_cast
      omega
  let _ : Language.empty.Structure (Fin j) := Language.emptyStructure
  have hstep := (stabilizesCompletely_def M _).1 h (Fin j) 0 Fin.elim0 Fin.elim0
  rw [← Nat.cast_add_one, bfEquiv_empty_elim0_natCast_iff, bfEquiv_empty_elim0_natCast_iff,
    ENat.card_eq_coe_natCard (Fin j), Nat.card_fin] at hstep
  exact hj (hstep hjk)

/-- **External stabilization of pure sets.** A pure set `M` stabilizes externally at `α` exactly
when `α` exceeds every natural number at most the size of `M`. -/
theorem stabilizesCompletely_empty_iff {α : Ordinal.{o}} :
    StabilizesCompletely (L := Language.empty) M α ↔
      ∀ k : ℕ, (k : ℕ∞) ≤ ENat.card M → (k : Ordinal.{o}) < α := by
  refine ⟨fun h k hk => lt_of_not_ge fun hα =>
    not_stabilizesCompletely_natCast_empty hk (h.mono hα),
    fun h => (stabilizesCompletely_def M α).2 fun N _ _ n a b hab => ?_⟩
  rcases lt_or_ge α ω with hα | hα
  · obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.1 hα
    have hM : ENat.card M < j := lt_of_not_ge fun hj => (h j hj).false
    obtain ⟨hpat, hmin⟩ := (bfEquiv_empty_natCast_iff j a b).1 hab
    -- The tuple of `M` leaves fewer than `j` elements outside, so the truncation at `j` is exact.
    have hra : (range a)ᶜ.encard < j := encard_le_card.trans_lt hM
    rw [min_eq_left hra.le] at hmin
    have hrb : (range b)ᶜ.encard ≤ j := by
      by_contra! hb
      exact hra.ne (hmin.trans (min_eq_right hb.le))
    rw [min_eq_left hrb] at hmin
    exact bfEquiv_empty_of_encard_compl_range_eq hpat hmin _
  · exact (bfEquiv_empty_iff_of_omega0_le (hα.trans le_self_add) a b).2
      ((bfEquiv_empty_iff_of_omega0_le hα a b).1 hab)

/-- A finite pure set with `m` elements has Scott height `m + 1`. -/
@[simp]
theorem scottHeight_empty_eq_natCard_add_one [Finite M] :
    scottHeight (L := Language.empty) M = Nat.card M + 1 := by
  refine eq_of_forall_ge_iff fun α => ?_
  rw [scottHeight_le_iff, stabilizesCompletely_empty_iff, ENat.card_eq_coe_natCard,
    Order.add_one_le_iff]
  exact ⟨fun h => h _ le_rfl,
    fun h k hk => (Nat.cast_le.2 (ENat.natCast_le_natCast.1 hk)).trans_lt h⟩

/-- An infinite pure set, of any cardinality, has Scott height `ω`. -/
@[simp]
theorem scottHeight_empty_eq_omega0 [Infinite M] :
    scottHeight (L := Language.empty) M = ω := by
  refine eq_of_forall_ge_iff fun α => ?_
  rw [scottHeight_le_iff, stabilizesCompletely_empty_iff, ENat.card_eq_top_of_infinite]
  simp only [le_top, forall_const]
  exact ⟨fun h => Ordinal.omega0_le.2 fun k => (h k).le,
    fun h k => (Ordinal.natCast_lt_omega0 k).trans_le h⟩

end TauCeti
