/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.LegendreSymbol.NegOne
import TauCeti.NumberTheory.ThetaLift.Direction.PredictedDivisibility.SinglePlace

/-!
# The sign of the partner for a height-one column

If `p ≡ -1` modulo the label modulus, the partner `-p^e t` fixes the occupied label at each
odd exponent. Omitting the minus sign sends it to `-t` instead.
-/

open TauCeti TauCeti.ComplexMultiplication

/-- At an inert prime the two signs give different divisibilities whenever `t ≠ -t`. -/
example {d p q : ℕ} [Fact d.Prime] [NeZero q] (hp : legendreSym d p = -1)
    (hq : (p : ZMod q) = -1) (t : ZMod q) (ht : -t ≠ t) :
    let a : ZMod q → Option Empty → ℕ := Pi.single t (fun i ↦ i.elim 1 fun _ ↦ 0)
    predictedDivisibility d p Empty.elim a (fun e u ↦ -(p : ZMod q) ^ e * u) = 0 ∧
      predictedDivisibility d p Empty.elim a (fun e u ↦ (p : ZMod q) ^ e * u) =
        gammaPrime d p ∧ 0 < gammaPrime d p := by
  have hpd := ne_of_legendreSym_eq_neg_one hp
  have hpow (e : ℕ) (he : e ∈ positivePartnerExponents d p) : (p : ZMod q) ^ e = -1 := by
    rw [hq, ((mem_positivePartnerExponents_iff_odd hp).mp he).neg_one_pow]
  refine ⟨predictedDivisibility_single_none_of_forall_eq _ _ _ _ hpd ?_, ?_, ?_⟩
  · intro e he
    simp [hpow e he]
  · have hne (e : ℕ) (he : e ∈ positivePartnerExponents d p) :
        (p : ZMod q) ^ e * t ≠ t := by simpa [hpow e he] using ht
    simpa using predictedDivisibility_single_none_of_forall_ne Empty.elim t 1
      (fun e u ↦ (p : ZMod q) ^ e * u) hpd hne
  · have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast two_le_of_legendreSym_eq_neg_one hp
    rw [gammaPrime_of_legendreSym_eq_neg_one hp]
    exact div_pos (by linarith) (by nlinarith)
