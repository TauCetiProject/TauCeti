/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.Depletion
public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification

/-!
# Trivial Euler factors of newforms

For a positive-weight newform, removing the Euler factor at a prime `p` preserves its
entire L-function exactly when the level exponent exceeds both one and the exponent of `p`
in the conductor of the nebentypus.
-/

public section

namespace HeckeRing.GL2.Newform

variable {N p : ℕ} [NeZero N] {k : ℤ}

/-- The entire L-function is unchanged by removing the Euler factor at `p` exactly when the
level exponent exceeds both one and the conductor exponent at `p`. -/
theorem L_depletion_eq_iff (f : Newform N k) (hk : 0 < k) [hp : Fact p.Prime]
    {L : ℕ} [NeZero L] (hNL : N * p ∣ L) (hpL : p * p ∣ L) :
    ModularForm.L hk (CuspForm.depletion p hNL hpL f.toCuspForm) = ModularForm.L hk f.toCuspForm ↔
      max 1 (f.dirichletLift.conductor.factorization p) < N.factorization p :=
  (CuspForm.L_depletion_eq_iff hk f.toCuspForm hNL hpL).trans
    (f.forall_dvd_qExpansion_coeff_eq_zero_iff hp.out)

end HeckeRing.GL2.Newform
