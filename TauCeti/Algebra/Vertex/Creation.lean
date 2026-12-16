/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import TauCeti.Algebra.Vertex.Dong

/-!
# Translation from state differentiation and a zero-mode witness

Creation and state differentiation determine the complete vacuum series. Over a module
with injective positive-integer actions, locality and an actual zero-mode witness then
supply operator translation covariance, without assuming it in advance.

We deeply thank Fedor K. Popov and Leonardo Rastelli for their foundational work and the
maintained Lean VOA source. Adaptation by Jin-Cheng Guu, aided by Muse Spark and Codex.
The ungraded case without a zero-mode witness is not covered by the covariance theorem.
-/

public section
noncomputable section

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Creation and state differentiation give the division-free negative vacuum series. -/
theorem factorial_smul_ncoeff_apply_of_state_derivative
    (F : V → VertexOperator R V) (vac : V) (T : Module.End R V)
    (hc : ∀ a : V, ((F a)[[-1]]) vac = a)
    (hd : ∀ a : V, F (T a) = derivative (F a)) (a : V) (k : ℕ) :
    k.factorial • ((F a)[[-(k : ℤ) - 1]]) vac = (T ^ k) a := by
  induction k generalizing a with
  | zero => simpa using hc a
  | succ k ih =>
    have h := ih (T a)
    rw [hd, ncoeff_derivative, LinearMap.smul_apply,
      show -(-(k : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by omega,
      show (-(k : ℤ) - 1) - 1 = -((k + 1 : ℕ) : ℤ) - 1 by omega,
      natCast_zsmul] at h
    rw [smul_comm] at h
    simpa only [Nat.factorial_succ, mul_nsmul,
      pow_succ, mul_apply_eq_comp] using h

/-- When the displayed factorial is a unit, state differentiation gives its inverse-action
creation coefficient. No field or characteristic-zero hypothesis is needed. -/
theorem ncoeff_apply_vacuum_neg_of_state_derivative
    (F : V → VertexOperator R V) (vac : V) (T : Module.End R V)
    (hc : ∀ a : V, ((F a)[[-1]]) vac = a)
    (hd : ∀ a : V, F (T a) = derivative (F a)) (a : V) (k : ℕ)
    (u : Rˣ) (hu : (u : R) = (k.factorial : R)) :
    ((F a)[[-(k : ℤ) - 1]]) vac = u⁻¹ • (T ^ k) a := by
  apply eq_inv_smul_iff.mpr
  rw [Units.smul_def, hu, Nat.cast_smul_eq_nsmul]
  exact factorial_smul_ncoeff_apply_of_state_derivative F vac T hc hd a k

/-- State differentiation intertwines translation with every vacuum coefficient. -/
theorem apply_ncoeff_apply_vacuum_of_state_derivative [HasUniqueDiv V]
    (F : V → VertexOperator R V) (vac : V) (T : Module.End R V)
    (hc : ∀ a : V, ((F a)[[-1]]) vac = a)
    (hn : ∀ (a : V) (n : ℤ), 0 ≤ n → ((F a)[[n]]) vac = 0)
    (hd : ∀ a : V, F (T a) = derivative (F a)) (a : V) (n : ℤ) :
    T (((F a)[[n]]) vac) = ((F (T a))[[n]]) vac := by
  rcases lt_or_ge n 0 with hlt | hge
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 :=
      ⟨(-n - 1).toNat, by omega⟩
    apply (nsmul_right_inj k.factorial_ne_zero).mp
    rw [← map_nsmul, factorial_smul_ncoeff_apply_of_state_derivative F vac T hc hd,
      factorial_smul_ncoeff_apply_of_state_derivative F vac T hc hd]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', ← pow_succ]
  · rw [hn a n hge, hn (T a) n hge, map_zero]

/-- A general conformal state supplies commutator covariance from VOA3, creation
and all-state locality. The zero-mode witness is the actual L(−1) operator. -/
theorem lie_ncoeff_of_state_derivative [HasUniqueDiv V]
    (F : V → VertexOperator R V) (vac w : V) (T : Module.End R V)
    (hc : ∀ a : V, ((F a)[[-1]]) vac = a)
    (hn : ∀ (a : V) (n : ℤ), 0 ≤ n → ((F a)[[n]]) vac = 0)
    (hd : ∀ a : V, F (T a) = derivative (F a))
    (hw : (F w)[[0]] = T)
    (hl : ∀ a b : V, ∃ N : ℕ, (F a).IsLocalOfOrder (F b) N)
    (a : V) (n : ℤ) : ⁅T, (F a)[[n]]⁆ = (derivative (F a))[[n]] := by
  have hT : T vac = 0 := by
    rw [← hw]
    exact hn w 0 le_rfl
  have hzero (A B : VertexOperator R V) (n : ℤ) :
      (nthProduct 0 A B)[[n]] = ⁅A[[0]], B[[n]]⁆ := by
    simp [ncoeff_nonnegResidueProduct, Ring.lie_def]
  have he : nthProduct 0 (F w) (F a) = F (T a) := by
    apply eq_of_ncoeff_apply_vacuum_eq F vac hc
    · intro b
      obtain ⟨Nwa, hwa⟩ := hl w a
      obtain ⟨Nwb, hwb⟩ := hl w b
      obtain ⟨Nab, hab⟩ := hl a b
      exact ⟨_, hwa.nthProduct_left hwb hab 0⟩
    · exact hl (T a)
    · intro m
      rw [hzero, hw, Ring.lie_def, LinearMap.sub_apply,
        mul_apply_eq_comp, mul_apply_eq_comp, hT, map_zero, sub_zero]
      exact apply_ncoeff_apply_vacuum_of_state_derivative F vac T hc hn hd a m
  have e := congrArg (fun B : VertexOperator R V => B[[n]]) he
  rw [hzero, hw, hd] at e
  exact e

end VertexOperator
