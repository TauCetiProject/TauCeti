/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.NumberTheory.Padics.Haar.Congruence

/-!
# Polynomial valuation shells over the p-adic integers

The level n congruence condition cuts out a finite union of cylinders.
Subtracting the next level gives the exact valuation shell, excluding zeros
of the polynomial at every level. This counting formula holds at
every prime, including when the polynomial is identically zero.
-/

@[expose] public section

namespace PadicInt.Congruence

open MeasureTheory Set

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (f : MvPolynomial (Fin d) ℤ_[p])

/-- Solutions modulo p^n, with the level-zero quotient included. -/
def solutions (n : ℕ) : Set (Level p d n) :=
  {x | MvPolynomial.eval₂ (PadicInt.toZModPow n) x f = 0}

/-- Normalized finite congruence count. -/
def normalizedCount (n : ℕ) : ℝ :=
  (Nat.card (solutions f n) : ℝ) / (p : ℝ) ^ (d * n)

/-- Inputs at which p^n divides the polynomial value. -/
def divisibleLocus (n : ℕ) : Set (Input p d) :=
  {x | (p : ℤ_[p]) ^ n ∣ MvPolynomial.eval x f}

theorem divisibleLocus_eq (n : ℕ) :
    divisibleLocus f n = reduce p d n ⁻¹' solutions f n := by
  ext x
  change (p : ℤ_[p]) ^ n ∣ MvPolynomial.eval x f ↔
    MvPolynomial.eval₂ (PadicInt.toZModPow n) (PadicInt.toZModPow n ∘ x) f = 0
  rw [← MvPolynomial.eval₂_comp, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

theorem measurableSet_divisibleLocus (n : ℕ) : MeasurableSet (divisibleLocus f n) := by
  rw [divisibleLocus_eq, ← Set.biUnion_preimage_singleton]
  exact MeasurableSet.biUnion (Set.to_countable _) fun x _ => (fiber_closed p d n x).measurableSet

theorem volume_divisibleLocus (n : ℕ) :
    (haar p d).real (divisibleLocus f n) = normalizedCount f n := by
  rw [divisibleLocus_eq, digits, normalizedCount]

@[simp] theorem normalizedCount_zero : normalizedCount f 0 = 1 := by
  rw [← volume_divisibleLocus]
  simp [divisibleLocus]

/-- Measure of the shell on which the polynomial value has exact valuation n. -/
theorem volume_shell (n : ℕ) :
    (haar p d).real (divisibleLocus f n \ divisibleLocus f (n + 1)) =
      normalizedCount f n - normalizedCount f (n + 1) := by
  have h : divisibleLocus f (n + 1) ⊆ divisibleLocus f n :=
    fun _ hx => dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) hx
  rw [measureReal_sdiff h (measurableSet_divisibleLocus f _), volume_divisibleLocus,
    volume_divisibleLocus]

end

end PadicInt.Congruence
