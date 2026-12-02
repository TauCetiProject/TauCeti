/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Stepanov.Interpolation
public import TauCeti.FieldTheory.Finite.Stepanov.AuxiliaryPolynomial
import Mathlib.Data.Nat.Sqrt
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


/-- With `M = e*k` vanishing conditions and `J = k+1` outer coefficients, a quadratic
bound on the inner coefficient degrees leaves a nonzero interpolation kernel. -/
private theorem stepanov_interpolation_count {e k m : ℕ} (he : 0 < e) :
    let D := (e * m + 2) * (k + 1) ^ 2
    ∑ ℓ ∈ range (e * k), (ℓ * m + D + (k + 1)) <
      e * (k + 1) * (D + 1) := by
  dsimp only
  calc
    _ ≤ ∑ _ℓ ∈ range (e * k), ((e * k) * m + (e * m + 2) * (k + 1) ^ 2 + (k + 1)) := by
      apply sum_le_sum
      intro ℓ hℓ
      gcongr
      exact (mem_range.mp hℓ).le
    _ < _ := by
      simp only [sum_const, card_range, Nat.nsmul_eq_mul]
      ring_nf
      omega

/-- The interpolation degree budget fits whenever `4(e+1)(m+2)k` is at most the square
root of the field order. -/
private theorem stepanov_degree_budget {e k m q : ℕ} (hk : 0 < k)
    (hq : (4 * (e + 1) * (m + 2) * k) ^ 2 ≤ q) :
    e * ((e * m + 2) * (k + 1) ^ 2) + (e - 1) * m < q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply lt_of_lt_of_le _ hq
  calc
    _ ≤ e * ((e * m + 2) * (k.succ + 1) ^ 2) + e * m := by gcongr; omega
    _ < _ := by simp only [Nat.succ_eq_add_one]; ring_nf; omega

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
  classical
  let q := Nat.card F
  let m := f.natDegree
  let L := 4 * (e + 1) * (m + 2)
  let k := q.sqrt / L
  let D := (e * m + 2) * (k + 1) ^ 2
  let S := (univ.filter fun x : F ↦ f.eval x ^ ((q - 1) / e) = 1).card
  have hL : 0 < L := by dsimp [L]; positivity
  have hLq : L ≤ q.sqrt := Nat.le_sqrt.mpr (by simpa only [← sq] using hq)
  have hk : 0 < k := Nat.div_pos hLq hL
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he (by have := Finite.one_lt_card (α := F); omega)
  have hLk : L * k ≤ q.sqrt := Nat.mul_div_le _ _
  have heL : e ≤ L := by dsimp [L]; ring_nf; omega
  have hM : e * k ≤ q := ((Nat.mul_le_mul_right k heL).trans hLk).trans (Nat.sqrt_le_self _)
  have hD : e * D + (e - 1) * m < q := stepanov_degree_budget hk
    ((Nat.pow_le_pow_left hLk 2).trans (Nat.sqrt_le' _))
  have hcount := mul_card_filter_eval_pow_eq_one_le he f hf hM hD
    (stepanov_interpolation_count (m := m) (k := k) he0)
  have hcm : (e - 1) * ((q - 1) / e) ≤ q := by
    calc
      _ ≤ e * ((q - 1) / e) := Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ ≤ q - 1 := Nat.mul_div_le ..
      _ ≤ q := Nat.sub_le ..
  have hDq : D ≤ q := by
    have : 1 * D ≤ e * D := Nat.mul_le_mul_right _ he0
    omega
  have hs : q.sqrt + 1 ≤ (k + 1) * L :=
    (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self k)
  have hqk : q ≤ (2 * L * k) * (q.sqrt + 1) := by
    apply (Nat.lt_succ_sqrt' q).le.trans
    rw [sq]
    apply Nat.mul_le_mul_right
    calc
      _ ≤ (k + 1) * L := hs
      _ ≤ (2 * k) * L := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hsum : (e * k) * S ≤ (m + 1) * q + k * q := by
    change (e * k) * S ≤ (e - 1) * ((q - 1) / e) * m + (D + ((k + 1) - 1) * q) at hcount
    calc
      _ ≤ _ := hcount
      _ ≤ q * m + (q + k * q) := by simp only [Nat.add_sub_cancel]; gcongr
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hk
  change k * (e * S) ≤ k * (q + 8 * (e + 1) * (m + 2) * (m + 1) * (q.sqrt + 1))
  calc
    k * (e * S) = e * k * S := by ring
    _ ≤ (m + 1) * q + k * q := hsum
    _ ≤ (m + 1) * ((2 * L * k) * (q.sqrt + 1)) + k * q := by gcongr
    _ = _ := by dsimp [L]; ring

end Polynomial
