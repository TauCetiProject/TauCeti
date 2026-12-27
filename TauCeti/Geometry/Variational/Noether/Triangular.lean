/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.Noether.Prolongation
import TauCeti.Algebra.BigOperators.Pi
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod

/-!
# Finite triangular elimination of prolonged identities

One substitution can reach another dependent slot only at strictly smaller total
derivative order. The inverse thus uses at most `|I|` substitutions in row `I`,
independently of the number of equations, the gauge rank or the coefficient ring.
We keep the leading minus sign on the identity rows so that the same change of
coordinates applies to the odd generators of the equation complex.
-/

public section

open Finset

noncomputable section

namespace TauCeti.Noether

variable {ι γ δ S : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype δ]
  (t : ι) (q : ℕ) (C : CoefficientIndex ι q → Coefficients ι γ δ S)

section

variable [CommSemiring S]

/-- One substitution into a dependent slot, with zero on the independent slots. -/
def step : Module.End S (Slot ι γ δ q → S) :=
  LinearMap.pi fun s ↦ Sum.elim (fun a ↦
    if h : s.2.val t = 0 then 0 else
      correction q C a ⟨s.2.val - Pi.single t 1, sum_sub_single_lt t q s.2 h⟩)
    (fun _ ↦ 0) s.1

@[simp] theorem step_independent (v : Slot ι γ δ q → S) (s : Slot ι γ δ q) (hs : Independent t s) :
    step t q C v s = 0 := by
  obtain ⟨a | b, I⟩ := s
  · simp [step, (independent_inl t a I).mp hs]
  · rfl

theorem step_dependent (v : Slot ι γ δ q → S) (a : γ) (J : ι → ℕ) (hJ : ∑ i, J i < q) :
    step t q C v (.inl a, raiseIndex t J hJ) = correction q C a ⟨J, hJ⟩ v := by
  simp [step]

/-- Support of an identity row after removing its leading term. It suffices to vanish
on the independent slots and on the slots strictly below the leading derivative order. -/
theorem correction_eq_zero (v : Slot ι γ δ q → S) (a : γ) (J : CoefficientIndex ι q)
    (hv : ∀ s, Independent t s ∨ ∑ i, s.2.val i ≤ ∑ i, J.val i → v s = 0) :
    correction q C a J v = 0 := by
  rw [correction_apply]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : S))
  · refine sum_eq_zero fun i _ ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun K _ ↦ ?_
    have he : entry q (.inr b) (K + Pi.single i 1) v = 0 := by
      rw [entry_apply]
      split
      · exact hv _ (.inl (independent_inr t b _))
      · rfl
    rw [he, mul_zero, smul_zero]
  · refine sum_eq_zero fun l _ ↦ sum_eq_zero fun K hK ↦ ?_
    have he : entry q l K v = 0 := by
      rw [entry_apply]
      split
      · exact hv _ (.inr (sum_le_sum fun i _ ↦ mem_Iic.mp hK i))
      · rfl
    rw [he, mul_zero, smul_zero]

/-- Row-wise bound on the length of a chain of substitutions. -/
theorem step_pow_apply_eq_zero (k : ℕ) (v : Slot ι γ δ q → S) (s : Slot ι γ δ q)
    (h : ∑ i, s.2.val i < k) : (step t q C ^ k) v s = 0 := by
  induction k generalizing s with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    by_cases hs : Independent t s
    · exact step_independent t q C _ s hs
    obtain ⟨a, J, hJ, rfl⟩ := (not_independent_iff t s).mp hs
    have hj : ∑ i, J i < k := by simpa [sum_add_distrib] using h
    rw [step_dependent]
    apply correction_eq_zero t
    intro u hu
    rcases hu with hi | he
    · cases k with
      | zero => exact (Nat.not_lt_zero _ hj).elim
      | succ k => rw [pow_succ', mul_apply_eq_comp, step_independent t q C _ u hi]
    · exact ih u (lt_of_le_of_lt he hj)

/-- Nilpotence with index bounded by the cutoff plus one. -/
theorem step_pow_eq_zero : step t q C ^ (q + 1) = 0 := by
  ext v s
  exact step_pow_apply_eq_zero t q C _ v s (Nat.lt_succ_of_le (mem_multiIndicesLE.mp s.2.prop))

end

variable [CommRing S]

/-- The unitriangular part of the basis change. Its inverse is a finite geometric sum. -/
def elimination : (Slot ι γ δ q → S) ≃ₗ[S] (Slot ι γ δ q → S) :=
  let N := step t q C
  let P := ∑ k ∈ range (q + 1), N ^ k
  LinearEquiv.ofLinearMap (1 - N) P
    (by
      rw [← Module.End.mul_eq_comp, ← Module.End.one_eq_id, mul_neg_geom_sum,
        step_pow_eq_zero, sub_zero])
    (by
      rw [← Module.End.mul_eq_comp, ← Module.End.one_eq_id, geom_sum_mul_neg,
        step_pow_eq_zero, sub_zero])

theorem elimination_apply (v : Slot ι γ δ q → S) :
    elimination t q C v = v - step t q C v :=
  (rfl)

/-- The inverse in each row only needs the powers through its own derivative order. -/
theorem elimination_symm_apply (w : Slot ι γ δ q → S) (s : Slot ι γ δ q) :
    (elimination t q C).symm w s =
      ∑ k ∈ range ((∑ i, s.2.val i) + 1), (step t q C ^ k) w s := by
  rw [elimination, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    LinearMap.sum_apply, Finset.sum_apply]
  refine (sum_subset (range_mono (Nat.succ_le_succ (mem_multiIndicesLE.mp s.2.prop)))
    fun k _ hk ↦ ?_).symm
  exact step_pow_apply_eq_zero t q C k w s (le_of_not_gt (mt mem_range.mpr hk))

open scoped Classical in
/-- The signed change of basis, preserving independent rows and inserting identities. -/
def normalForm : (Slot ι γ δ q → S) ≃ₗ[S] (Slot ι γ δ q → S) :=
  (elimination t q C).trans (LinearEquiv.piCongrRight fun s ↦
    if Independent t s then LinearEquiv.refl S S else LinearEquiv.neg S)

@[simp] theorem normalForm_independent (v : Slot ι γ δ q → S) (s : Slot ι γ δ q)
    (hs : Independent t s) : normalForm t q C v s = v s := by
  simp [normalForm, hs, elimination_apply, step_independent t q C v s hs]

/-- The coefficient on the eliminated equation is minus one. -/
theorem normalForm_dependent (v : Slot ι γ δ q → S) (a : γ) (J : ι → ℕ)
    (hJ : ∑ i, J i < q) :
    normalForm t q C v (.inl a, raiseIndex t J hJ) =
      -v (.inl a, raiseIndex t J hJ) + correction q C a ⟨J, hJ⟩ v := by
  simp [normalForm, elimination_apply, step_dependent, sub_eq_add_neg, add_comm]

open scoped Classical in
/-- Undo the signs on dependent rows before solving the unitriangular system. -/
theorem normalForm_symm_eq (w : Slot ι γ δ q → S) :
    (normalForm t q C).symm w =
      (elimination t q C).symm (fun s ↦ if Independent t s then w s else -w s) := by
  rw [normalForm, LinearEquiv.symm_trans_apply, LinearEquiv.piCongrRight_symm]
  apply congrArg (elimination t q C).symm
  funext s
  by_cases h : Independent t s <;> simp [h]

open scoped Classical in
/-- After changing the signs, only powers up to the order of the requested row
contribute to the inverse. -/
theorem normalForm_symm_apply (w : Slot ι γ δ q → S) (s : Slot ι γ δ q) :
    (normalForm t q C).symm w s =
      ∑ k ∈ range ((∑ i, s.2.val i) + 1),
        (step t q C ^ k) (fun u ↦ if Independent t u then w u else -w u) s := by
  rw [normalForm_symm_eq, elimination_symm_apply]

end TauCeti.Noether
