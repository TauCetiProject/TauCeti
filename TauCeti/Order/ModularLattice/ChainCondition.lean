/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.ModularLattice
public import Mathlib.Order.WellFounded

import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.SuccPred.Nat
import Mathlib.Order.OrderIsoNat

/-!
# Chain conditions in modular lattices

Let `a` and `b` be sequences in a modular lattice with the descending chain condition, such that
`a i ⊔ b i = ⊤` for all `i` and `b i ≤ a n` for `i < n`. Then some `a j` is the top element
(`IsModularLattice.exists_eq_top_of_sup_eq_top`): otherwise the meets `a 0 ⊓ ⋯ ⊓ a (n - 1)` would
decrease strictly. The dual statement holds under the ascending chain condition
(`IsModularLattice.exists_eq_bot_of_inf_eq_bot`).

Applied to kernels and ranges of endomorphisms, this is the last step in the proofs that nil
subrings of the endomorphism ring of an Artinian or Noetherian module are nilpotent
[Fisher 1972, Thms. 1.5 and 2.1].

A bounded modular lattice with the ascending chain condition has the descending chain condition as
soon as above each `a ≠ ⊤` there is some `c > a` with `[a, c]` satisfying it
(`IsModularLattice.wellFoundedLT_of_forall_exists_wellFoundedLT_Icc`).

## References

* J. W. Fisher, *Nil subrings of endomorphism rings of modules*, Proc. Amer. Math. Soc. 34
  (1972), 75–78, proof of Theorem 1.5.
-/

public section

namespace IsModularLattice

variable {L : Type*} [Lattice L] [IsModularLattice L]

/-- A modular lattice has the descending chain condition if both intervals below and above one
element have it. This is the interval form of `wellFounded_lt_exact_sequence`. -/
theorem wellFoundedLT_of_Iic_Ici (a : L) [WellFoundedLT (Set.Iic a)]
    [WellFoundedLT (Set.Ici a)] : WellFoundedLT L := by
  let lower : L → Set.Iic a := fun x ↦ ⟨x ⊓ a, inf_le_right⟩
  let upper : L → Set.Ici a := fun x ↦ ⟨x ⊔ a, le_sup_right⟩
  have gci : GaloisCoinsertion (Subtype.val : Set.Iic a → L) lower :=
    (show GaloisConnection (Subtype.val : Set.Iic a → L) lower from fun x y ↦ by
      change (x : L) ≤ y ↔ (x : L) ≤ y ⊓ a
      exact ⟨fun h ↦ le_inf h x.property, fun h ↦ h.trans inf_le_left⟩).toGaloisCoinsertion
        fun x ↦ by
          change (x : L) ⊓ a ≤ x
          exact inf_le_left
  have gi : GaloisInsertion upper (Subtype.val : Set.Ici a → L) :=
    (show GaloisConnection upper (Subtype.val : Set.Ici a → L) from fun x y ↦ by
      change x ⊔ a ≤ (y : L) ↔ x ≤ y
      exact ⟨fun h ↦ le_sup_left.trans h, fun h ↦ sup_le h y.property⟩).toGaloisInsertion
        fun y ↦ by
          change (y : L) ≤ (y : L) ⊔ a
          exact le_sup_left
  exact wellFounded_lt_exact_sequence a Subtype.val lower Subtype.val upper gci gi
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- A modular lattice has the ascending chain condition if both intervals below and above one
element have it. This is the interval form of `wellFounded_gt_exact_sequence`. -/
theorem wellFoundedGT_of_Iic_Ici (a : L) [WellFoundedGT (Set.Iic a)]
    [WellFoundedGT (Set.Ici a)] : WellFoundedGT L := by
  let lower : L → Set.Iic a := fun x ↦ ⟨x ⊓ a, inf_le_right⟩
  let upper : L → Set.Ici a := fun x ↦ ⟨x ⊔ a, le_sup_right⟩
  have gci : GaloisCoinsertion (Subtype.val : Set.Iic a → L) lower :=
    (show GaloisConnection (Subtype.val : Set.Iic a → L) lower from fun x y ↦ by
      change (x : L) ≤ y ↔ (x : L) ≤ y ⊓ a
      exact ⟨fun h ↦ le_inf h x.property, fun h ↦ h.trans inf_le_left⟩).toGaloisCoinsertion
        fun x ↦ by
          change (x : L) ⊓ a ≤ x
          exact inf_le_left
  have gi : GaloisInsertion upper (Subtype.val : Set.Ici a → L) :=
    (show GaloisConnection upper (Subtype.val : Set.Ici a → L) from fun x y ↦ by
      change x ⊔ a ≤ (y : L) ↔ x ≤ y
      exact ⟨fun h ↦ le_sup_left.trans h, fun h ↦ sup_le h y.property⟩).toGaloisInsertion
        fun y ↦ by
          change (y : L) ≤ (y : L) ⊔ a
          exact le_sup_left
  exact wellFounded_gt_exact_sequence a Subtype.val lower Subtype.val upper gci gi
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- In a modular lattice with the descending chain condition, let `a b : ℕ → L` satisfy
`a i ⊔ b i = ⊤` for all `i` and `b i ≤ a n` for `i < n`. Then some `a j` is `⊤`: the meets
`a 0 ⊓ ⋯ ⊓ a (j - 1)` stabilize, so they lie below `a j` for some `j`, and the modular law moves
the lower end of the meet up to `j` [Fisher 1972, proof of Thm. 1.5]. -/
theorem exists_eq_top_of_sup_eq_top [OrderTop L] [WellFoundedLT L] (a b : ℕ → L)
    (hsup : ∀ i, a i ⊔ b i = ⊤) (hle : ∀ i n, i < n → b i ≤ a n) : ∃ j, a j = ⊤ := by
  let H (i j : ℕ) : L := (Finset.Ico i j).inf a
  have hH_succ {i j : ℕ} (hij : i < j) : H i j = a i ⊓ H (i + 1) j := by
    simp only [H, ← Finset.insert_Ico_add_one_left_eq_Ico hij, Finset.inf_insert]
  have hH_self (j : ℕ) : H j j = ⊤ := by simp [H]
  obtain ⟨j, hj⟩ := WellFoundedLT.antitone_chain_condition (f := H 0)
    fun _ _ hab ↦ Finset.inf_mono (Finset.Ico_subset_Ico_right hab)
  -- By the modular law, `H i j ≤ a j` propagates from `i = 0` up to `i = j`.
  have key (i : ℕ) (hi : i ≤ j) : H i j ≤ a j := by
    induction i with
    | zero =>
      rw [hj (j + 1) j.le_succ]
      exact Finset.inf_le (Finset.mem_Ico.2 ⟨j.zero_le, j.lt_succ_self⟩)
    | succ i ih =>
      have hb : b i ≤ H (i + 1) j :=
        Finset.le_inf fun l hl ↦ hle i l (Finset.mem_Ico.1 hl).1
      calc H (i + 1) j
          = (b i ⊔ a i) ⊓ H (i + 1) j := by rw [sup_comm, hsup, top_inf_eq]
        _ = b i ⊔ a i ⊓ H (i + 1) j := sup_inf_assoc_of_le _ hb
        _ = b i ⊔ H i j := by rw [hH_succ hi]
        _ ≤ a j := sup_le (hle i j hi) (ih (Nat.le_of_succ_le hi))
  exact ⟨j, top_le_iff.1 (hH_self j ▸ key j le_rfl)⟩

/-- In a modular lattice with the ascending chain condition, let `a b : ℕ → L` satisfy
`a i ⊓ b i = ⊥` for all `i` and `a n ≤ b i` for `i < n`. Then some `a j` is `⊥`. This is the order
dual of `IsModularLattice.exists_eq_top_of_sup_eq_top`. -/
theorem exists_eq_bot_of_inf_eq_bot [OrderBot L] [WellFoundedGT L] (a b : ℕ → L)
    (hinf : ∀ i, a i ⊓ b i = ⊥) (hle : ∀ i n, i < n → a n ≤ b i) : ∃ j, a j = ⊥ :=
  exists_eq_top_of_sup_eq_top (L := Lᵒᵈ) (fun i ↦ OrderDual.toDual (a i))
    (fun i ↦ OrderDual.toDual (b i)) hinf hle

/-- **The descending chain condition from local pieces.** In a bounded modular lattice with the
ascending chain condition, suppose that above every `a ≠ ⊤` there is some `c > a` such that the
interval `[a, c]` has the descending chain condition. Then the whole lattice has the descending
chain condition. By ascending induction each interval `[a, ⊤]` has it, since `x ↦ (x ⊓ c, x ⊔ c)`
embeds `[a, ⊤]` strictly monotonically in `[a, c] × [c, ⊤]` (`strictMono_inf_prod_sup`). For the
lattice of submodules: a Noetherian module each of whose nonzero quotients has a nonzero Artinian
submodule is Artinian. -/
theorem wellFoundedLT_of_forall_exists_wellFoundedLT_Icc [BoundedOrder L] [WellFoundedGT L]
    (h : ∀ a : L, a ≠ ⊤ → ∃ c, a < c ∧ WellFoundedLT (Set.Icc a c)) : WellFoundedLT L := by
  have key (a : L) : WellFoundedLT (Set.Ici a) := by
    induction a using WellFoundedGT.induction with
    | ind a ih =>
      by_cases ha : a = ⊤
      · subst ha
        have : Subsingleton (Set.Ici (⊤ : L)) :=
          ⟨fun x y ↦ Subtype.ext ((top_le_iff.1 x.property).trans (top_le_iff.1 y.property).symm)⟩
        infer_instance
      obtain ⟨c, hac, hc⟩ := h a ha
      have := ih c hac
      refine StrictMono.wellFoundedLT (β := Set.Icc a c × Set.Ici c)
        (f := fun x ↦ (⟨x ⊓ c, le_inf x.property hac.le, inf_le_right⟩, ⟨x ⊔ c, le_sup_right⟩))
        fun x y hxy ↦ ?_
      have hlt := strictMono_inf_prod_sup (z := c) (Subtype.coe_lt_coe.2 hxy)
      simpa only [Prod.lt_iff, ← Subtype.coe_lt_coe, ← Subtype.coe_le_coe] using hlt
  exact StrictMono.wellFoundedLT (f := fun x : L ↦ (⟨x, bot_le⟩ : Set.Ici (⊥ : L)))
    fun _ _ h ↦ h

end IsModularLattice
