/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Stepanov.Interpolation
public import TauCeti.FieldTheory.Finite.Stepanov.AuxiliaryPolynomial
import TauCeti.FieldTheory.Finite.Stepanov.Parameters
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.HasseDeriv

/-!
# Counting power residues by Stepanov's method

The nonzero auxiliary polynomial furnished by Stepanov interpolation bounds the number of
points at which a polynomial takes a nonzero power value. The parameters control its degree
and the multiplicity imposed at each point.
-/

public section

open Finset Polynomial
open scoped Polynomial

namespace Polynomial

/-- A parameterized bound for the number of nonzero power residues assumed by `f`.
Here `e` divides the order of the multiplicative group, so the nonzero `e`-th powers are
the elements whose `((Nat.card F - 1) / e)`-th power is one. -/
theorem mul_card_filter_eval_pow_eq_one_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e D J M : ℕ} (he : e ∣ Nat.card F - 1) (f : F[X])
    (hf : ∀ (b : F) (h : F[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ e → f ≠ C b * h ^ ℓ)
    (hM : M ≤ Nat.card F) (hD : e * D + (e - 1) * f.natDegree < Nat.card F)
    (hcount : ∑ ℓ ∈ range M, (ℓ * f.natDegree + D + J) < e * J * (D + 1)) :
    M * (univ.filter fun x : F ↦ f.eval x ^ ((Nat.card F - 1) / e) = 1).card ≤
      ((e - 1) * ((Nat.card F - 1) / e)) * f.natDegree + (D + (J - 1) * Nat.card F) := by
  classical
  let q := Nat.card F
  let c := (q - 1) / e
  obtain ⟨A, ⟨i, hi⟩, hcoeff, hdeg, hvan⟩ :=
    exists_ne_zero_and_forall_eval_hasseDeriv_sum_eq_zero (c := c) hM f hcount
  have hne : ∑ i : Fin e, f ^ ((i : ℕ) * c) * (A i).eval (X ^ q) ≠ 0 := fun h ↦
    hi ((sum_pow_mul_eval_X_pow_eq_zero_iff he hf hcoeff hD).mp h i)
  apply (mul_card_le_natDegree_of_forall_eval_hasseDeriv_eq_zero hne
    (fun x hx ↦ hvan x (mem_filter.mp hx).2)).trans
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_mul_le ..).trans
  apply Nat.add_le_add
  · rw [natDegree_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · apply ((A i).natDegree_eval_le_of_coeff_natDegree_le _ (hcoeff i)).trans
    rw [natDegree_X_pow]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have := hdeg i; omega)) _


/-- Among all values of a polynomial satisfying the Kummer nonpower condition, the
proportion of nonzero `e`-th powers is at most `1/e` up to a square-root error. The
constants depend only on the exponent and the degree, independently of the field. -/
theorem mul_card_filter_eval_pow_eq_one_le_add_sqrt {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {e : ℕ} (he : e ∣ Nat.card F - 1) (f : F[X])
    (hf : ∀ (b : F) (h : F[X]) (ℓ : ℕ), 1 < ℓ → ℓ ∣ e → f ≠ C b * h ^ ℓ)
    (hq : (4 * (e + 1) * (f.natDegree + 2)) ^ 2 ≤ Nat.card F) :
    e * (univ.filter fun x : F ↦ f.eval x ^ ((Nat.card F - 1) / e) = 1).card ≤
      Nat.card F + 8 * (e + 1) * (f.natDegree + 2) * (f.natDegree + 1) *
        ((Nat.card F).sqrt + 1) := by
  have he0 := Nat.pos_of_dvd_of_pos he (by have := Finite.one_lt_card (α := F); omega)
  have hcm : (e - 1) * ((Nat.card F - 1) / e) ≤ Nat.card F := by
    calc
      _ ≤ e * ((Nat.card F - 1) / e) := Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ ≤ Nat.card F - 1 := Nat.mul_div_le ..
      _ ≤ Nat.card F := Nat.sub_le ..
  apply TauCeti.Stepanov.mul_le_add_sqrt_of_forall_mul_le he0
    (Nat.mul_le_mul_right f.natDegree hcm) hq
  intro D J M hM hD hcount
  simpa only [Nat.add_left_comm D, Nat.add_assoc] using
    mul_card_filter_eval_pow_eq_one_le he f hf hM hD hcount

end Polynomial
