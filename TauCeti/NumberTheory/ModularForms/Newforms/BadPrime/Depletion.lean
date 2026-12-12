/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.Depletion
public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Primes

/-!
# Trivial Euler factors of newforms

At a prime `p`, all coefficients with index divisible by `p` vanish exactly when the exponent
of `p` in the level exceeds both one and its exponent in the conductor of the nebentypus.
In this case the entire L-function is unchanged by `p`-depletion.
-/

public section

open UpperHalfPlane

namespace HeckeRing.GL2.Newform

variable {N p : ℕ} [NeZero N] {k : ℤ}

/-- The Fourier coefficients at every multiple of a prime vanish precisely when its level
exponent exceeds both one and the exponent of the character conductor. -/
theorem forall_dvd_qExpansion_coeff_eq_zero_iff (f : Newform N k) (hp : p.Prime) :
    (∀ n, p ∣ n → (qExpansion 1 f.toCuspForm).coeff n = 0) ↔
      max 1 (f.dirichletLift.conductor.factorization p) < N.factorization p := by
  constructor
  · intro h
    have ha := h p dvd_rfl
    have hbad := (f.mem_badPrimes_iff (p := p)).mpr
      ⟨hp, by simp [ha, h (p ^ 2) (dvd_pow_self p two_ne_zero)]⟩
    have hpN := (f.mem_badPrimes_iff_dvd.mp hbad).2
    have hv := hp.factorization_pos_of_dvd (NeZero.ne N) hpN
    have hc := (Nat.factorization_le_iff_dvd f.dirichletLift.conductor_ne_zero (NeZero.ne N)).mpr
      f.dirichletLift.conductor_dvd_level p
    have hne := (f.qExpansion_coeff_prime_ne_zero_iff hp hpN).not.mp (not_not.mpr ha)
    omega
  · intro h n hn
    have hpN := Nat.dvd_of_factorization_pos (p := p) (n := N) (by omega)
    have ha := f.qExpansion_coeff_prime_eq_zero_of_factorization_conductor_lt hp (by omega)
      (by omega)
    obtain ⟨m, rfl⟩ := hn
    have hm := (heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul k hp hpN _).mp
      (f.heckeUCuspNat_eq_qExpansion_coeff_smul hp hpN) m
    simpa [ha] using hm

/-- The entire L-function is unchanged by removing the Euler factor at `p` exactly when the
level exponent exceeds both one and the conductor exponent at `p`. -/
theorem L_depletion_eq_iff (f : Newform N k) (hk : 0 < k) [hp : Fact p.Prime]
    {L : ℕ} [NeZero L] (hNL : N * p ∣ L) (hpL : p * p ∣ L) :
    ModularForm.L hk (CuspForm.depletion p hNL hpL f.toCuspForm) = ModularForm.L hk f.toCuspForm ↔
      max 1 (f.dirichletLift.conductor.factorization p) < N.factorization p :=
  (CuspForm.L_depletion_eq_iff hk f.toCuspForm hNL hpL).trans
    (f.forall_dvd_qExpansion_coeff_eq_zero_iff hp.out)

end HeckeRing.GL2.Newform
