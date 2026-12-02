/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.NaturalExtension.Space
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided

/-!
# Two-sided shifts are histories of one-sided shifts

At history coordinate `n`, the one-sided sequence starts at index `-n` of the two-sided
configuration. Compatibility of the histories guarantees that all such readings agree.

The measurable equivalence `TauCeti.shiftHistoryEquiv` identifies two-sided configurations
`ℤ → α` with the natural-extension space of the one-sided shift on `ℕ → α`. Its inverse
semiconjugates the forward map of the natural extension to the two-sided shift
(`TauCeti.semiconj_shiftHistoryEquiv_symm`), and a history of admissible one-sided configurations
reconstructs a point of the two-sided subshift of finite type
(`TauCeti.shiftHistoryConfig_mem_sftTwoSided`). Together these identify the two-sided shift with
the natural extension of the one-sided shift, so that invariant measures and their entropy can be
moved from one to the other.
-/

public section

open Set SymbolicDynamics.FullShift

namespace TauCeti

variable {α : Type*}

/-- The backward history of a two-sided configuration under the one-sided shift. -/
def shiftHistory (x : ℤ → α) : NaturalExtensionSpace (shift (1 : ℕ) : (ℕ → α) → ℕ → α) :=
  ⟨fun n k ↦ x ((k : ℤ) - n), by
    apply mem_naturalExtensionHistories.2
    intro n
    funext k
    simp only [shift_apply]
    congr 1
    omega⟩

/-- A history reads the two-sided sequence from the corresponding history coordinate. -/
@[simp]
theorem shiftHistory_apply (x : ℤ → α) (n k : ℕ) :
    (shiftHistory x).val n k = x ((k : ℤ) - n) := by
  unfold shiftHistory
  rfl

/-- Reconstruct the two-sided configuration of a compatible history using its present and past. -/
def shiftHistoryConfig
    (x : NaturalExtensionSpace (shift (1 : ℕ) : (ℕ → α) → ℕ → α)) : ℤ → α
  | .ofNat n => x.val 0 n
  | .negSucc n => x.val (n + 1) 0

-- The two equations expose the branches of the integer-indexed reconstruction.
@[simp]
theorem shiftHistoryConfig_natCast
    (x : NaturalExtensionSpace (shift (1 : ℕ) : (ℕ → α) → ℕ → α)) (n : ℕ) :
    shiftHistoryConfig x (n : ℤ) = x.val 0 n := by
  unfold shiftHistoryConfig
  rfl

@[simp]
theorem shiftHistoryConfig_negSucc
    (x : NaturalExtensionSpace (shift (1 : ℕ) : (ℕ → α) → ℕ → α)) (n : ℕ) :
    shiftHistoryConfig x (Int.negSucc n) = x.val (n + 1) 0 := by
  unfold shiftHistoryConfig
  rfl

/-- Reading the configuration of a history reproduces its overlapping one-sided coordinates. -/
theorem shiftHistoryConfig_sub (x : NaturalExtensionSpace (shift (1 : ℕ) : (ℕ → α) → ℕ → α))
    (n k : ℕ) : shiftHistoryConfig x ((k : ℤ) - n) = x.val n k := by
  induction n generalizing k with
  | zero => rw [Nat.cast_zero, sub_zero, shiftHistoryConfig_natCast]
  | succ n ih =>
    cases k with
    | zero =>
      rw [show ((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = Int.negSucc n by omega,
        shiftHistoryConfig_negSucc]
    | succ k =>
      rw [show ((k + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = (k : ℤ) - n by omega, ih]
      have h := congrFun (mem_naturalExtensionHistories.1 x.property n) k
      simpa only [shift_apply, Nat.add_comm 1 k] using h.symm

/-- Every history consisting of admissible one-sided configurations reconstructs a point of the
two-sided subshift of finite type. -/
theorem shiftHistoryConfig_mem_sftTwoSided {A : α → α → Bool}
    {x : NaturalExtensionSpace (shift (1 : ℕ) : (ℕ → α) → ℕ → α)}
    (hx : ∀ n, x.val n ∈ sftOneSided A) : shiftHistoryConfig x ∈ sftTwoSided A := by
  apply mem_sftTwoSided.2
  intro k
  let n := (-k).toNat
  let m := k.toNat
  have hk : k = (m : ℤ) - n := by dsimp [m, n]; omega
  have hk' : k + 1 = ((m + 1 : ℕ) : ℤ) - n := by dsimp [m, n]; omega
  rw [hk', hk, shiftHistoryConfig_sub, shiftHistoryConfig_sub]
  exact mem_sftOneSided.1 (hx n) m

/-- The canonical measurable identification between two-sided configurations and compatible
one-sided histories. -/
def shiftHistoryEquiv [MeasurableSpace α] :
    (ℤ → α) ≃ᵐ NaturalExtensionSpace (shift (1 : ℕ) : (ℕ → α) → ℕ → α) where
  toFun := shiftHistory
  invFun := shiftHistoryConfig
  left_inv x := by
    funext k
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, shiftHistoryConfig_natCast, shiftHistory_apply,
        Nat.cast_zero, sub_zero]
    | negSucc n =>
      rw [shiftHistoryConfig_negSucc, shiftHistory_apply]
      rw [show ((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = Int.negSucc n by omega]
  right_inv x := by
    apply Subtype.ext
    funext n k
    rw [shiftHistory_apply, shiftHistoryConfig_sub]
  measurable_toFun := by
    apply Measurable.subtype_mk
    exact measurable_pi_iff.2 fun n ↦ measurable_pi_iff.2 fun k ↦
      measurable_pi_apply ((k : ℤ) - n)
  measurable_invFun := by
    have h (n k : ℕ) :
        Measurable (fun x : NaturalExtensionSpace (shift (1 : ℕ) : (ℕ → α) → ℕ → α) ↦
          x.val n k) :=
      (measurable_pi_apply k).comp ((measurable_pi_apply n).comp measurable_subtypeVal)
    apply measurable_pi_iff.2
    intro k
    cases k with
    | ofNat n => exact h 0 n
    | negSucc n => exact h (n + 1) 0

@[simp]
theorem shiftHistoryEquiv_apply [MeasurableSpace α] (x : ℤ → α) :
    shiftHistoryEquiv x = shiftHistory x := by
  unfold shiftHistoryEquiv
  rfl

@[simp]
theorem shiftHistoryEquiv_symm_apply [MeasurableSpace α]
    (x : NaturalExtensionSpace (shift (1 : ℕ) : (ℕ → α) → ℕ → α)) :
    shiftHistoryEquiv.symm x = shiftHistoryConfig x := by
  unfold shiftHistoryEquiv
  rfl

/-- Moving forward in a history agrees with shifting the configuration. -/
theorem semiconj_shiftHistory :
    Function.Semiconj (shiftHistory : (ℤ → α) →
      NaturalExtensionSpace (shift (1 : ℕ) : (ℕ → α) → ℕ → α))
      (shift (1 : ℤ)) naturalExtensionForward := by
  intro x
  apply Subtype.ext
  funext n k
  rw [shiftHistory_apply]
  rw [← naturalExtensionCoordinate_eq_eval]
  cases n with
  | zero =>
    rw [naturalExtensionCoordinate_zero_forward, naturalExtensionCoordinate_eq_eval]
    simp only [shift_apply, shiftHistory_apply]
    exact congrArg x (by omega)
  | succ n =>
    rw [naturalExtensionCoordinate_succ_forward, naturalExtensionCoordinate_eq_eval,
      shiftHistory_apply, shift_apply]
    congr 1
    omega

/-- Shifting the configuration reconstructed from a history agrees with moving the history
forward. -/
theorem semiconj_shiftHistoryEquiv_symm [MeasurableSpace α] :
    Function.Semiconj (shiftHistoryEquiv (α := α)).symm naturalExtensionForward
      (shift (1 : ℤ)) := by
  intro x
  let e := shiftHistoryEquiv (α := α)
  apply e.injective
  rw [e.apply_symm_apply]
  have h : e (shift (1 : ℤ) (e.symm x)) = naturalExtensionForward (e (e.symm x)) := by
    simpa only [e, shiftHistoryEquiv_apply] using semiconj_shiftHistory (e.symm x)
  rw [h, e.apply_symm_apply]

end TauCeti
