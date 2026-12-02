/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Stepanov.Trace.Interpolation
import TauCeti.Algebra.Polynomial.HasseDeriv

/-!
# A Stepanov bound for trace fibers

A nonzero auxiliary polynomial has multiplicity at least `M` at each zero. The resulting
parameterized bound applies to shifted trace polynomials, including nonzero trace fibers.
-/

public section

open Finset
open scoped Polynomial

namespace Polynomial

/-- A polynomial of leading degree `m k` with the derivative budget of a trace polynomial
satisfies the Stepanov zero-count bound when the field order is `q k`. -/
theorem mul_card_filter_trace_aux_le {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {S : E[X]} {q k m D J M : ℕ} (hk : 0 < k) (hQ : Nat.card E = q * k)
    (hm : q.Coprime m) (hS : S ≠ 0) (hd : S.natDegree = m * k)
    (hder : ∀ ℓ, 0 < ℓ → (hasseDeriv ℓ S).natDegree ≤ ℓ * m) (hD : D < k)
    (hM : M ≤ Nat.card E) (hcount : ∑ ℓ ∈ range M, (ℓ * m + D + J) < q * J * (D + 1)) :
    M * (univ.filter fun x : E ↦ S.eval x = 0).card ≤
      D + (q - 1) * (m * k) + (J - 1) * Nat.card E := by
  obtain ⟨B, ⟨u, hu⟩, hB, hvan⟩ := exists_ne_zero_trace_interpolation S hder hM hcount
  have hne : ∑ u, B u * S ^ (u.1 : ℕ) * X ^ ((u.2 : ℕ) * Nat.card E) ≠ 0 := by
    rw [hQ]
    exact fun h ↦ hu ((sum_mul_pow_trace_mul_X_pow_eq_zero_iff hk hm hS hd B
      (fun v ↦ (hB v).trans_lt hD)).mp h u)
  apply (mul_card_le_natDegree_of_forall_eval_hasseDeriv_eq_zero hne
    (fun x hx ↦ hvan x (mem_filter.mp hx).2)).trans
  apply natDegree_sum_le_of_forall_le
  intro u _
  apply natDegree_mul_le.trans (Nat.add_le_add _ _)
  · apply natDegree_mul_le.trans (Nat.add_le_add (hB u) _)
    rw [natDegree_pow, hd]
    exact Nat.mul_le_mul_right _ (by have := u.1.isLt; omega)
  · rw [natDegree_X_pow]
    exact Nat.mul_le_mul_right _ (by have := u.2.isLt; omega)

/-- The parameterized count of any fiber of the trace of a polynomial. The coefficients
may lie in the extension. -/
theorem mul_card_filter_trace_eval_eq_le (F : Type*) [Field F] [Finite F]
    {E : Type*} [Field E] [Fintype E] [Algebra F E] [DecidableEq F] (f : E[X]) (b : F)
    {n m D J M : ℕ} (hn : Module.finrank F E = n + 1) (hm : f.natDegree = m)
    (hpos : 0 < m) (hcop : (Nat.card F).Coprime m) (hD : D < Nat.card F ^ n)
    (hM : M ≤ Nat.card E)
    (hcount : ∑ ℓ ∈ range M, (ℓ * m + D + J) < Nat.card F * J * (D + 1)) :
    M * (univ.filter fun x : E ↦ Algebra.trace F E (f.eval x) = b).card ≤
      D + (Nat.card F - 1) * (m * Nat.card F ^ n) + (J - 1) * Nat.card E := by
  classical
  let := Fintype.ofFinite F
  let T := frobeniusTracePoly (Nat.card F) (n + 1) f
  let S := T - C (algebraMap F E b)
  have h₁ : 1 < Nat.card F := Finite.one_lt_card
  have hq : Nat.card E = Nat.card F * Nat.card F ^ n := by
    simpa only [Nat.card_eq_fintype_card, hn, pow_succ'] using
      (Module.card_eq_pow_finrank (K := F) (V := E))
  have hd : S.natDegree = m * Nat.card F ^ n := by
    rw [natDegree_sub_C, natDegree_frobeniusTracePoly_succ h₁ _ (hm ▸ hpos), hm, mul_comm]
  have hne : S ≠ 0 := fun h ↦ by
    have hh : 0 < S.natDegree := hd.symm ▸ Nat.mul_pos hpos (pow_pos (by omega) _)
    simp [h] at hh
  have hder (ℓ : ℕ) (hℓ : 0 < ℓ) : (hasseDeriv ℓ S).natDegree ≤ ℓ * m := by
    obtain ⟨p, hp, a, hprime, hcard⟩ := FiniteField.card' F
    let : Fact p.Prime := ⟨hprime⟩
    let : CharP E p := (Algebra.charP_iff F E p).mp hp
    simp only [S, T, map_sub, hasseDeriv_C _ _ hℓ, sub_zero, Nat.card_eq_fintype_card, hcard]
    simpa only [hm] using natDegree_hasseDeriv_frobeniusTracePoly_le p a (n + 1) f hℓ
  have he (x : E) : S.eval x = 0 ↔ Algebra.trace F E (f.eval x) = b := by
    change (T - C (algebraMap F E b)).eval x = 0 ↔ _
    simp only [T, eval_sub, eval_C, sub_eq_zero, ← hn, eval_frobeniusTracePoly]
    exact (algebraMap F E).injective.eq_iff
  simpa only [he] using mul_card_filter_trace_aux_le (S := S) (by positivity) hq hcop hne hd
    hder hD hM hcount

end Polynomial
