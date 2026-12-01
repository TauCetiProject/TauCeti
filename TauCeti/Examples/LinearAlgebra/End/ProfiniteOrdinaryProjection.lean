/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.End.ProfiniteOrdinaryProjection
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Examples of the profinite ordinary projector

On the `p`-adic integers with the filtration `J n = (p ^ n)`:

* multiplication by `p` has ordinary projector `0`, although no power of `p` vanishes, so the
  projector is not a fixed power of `U`;
* multiplication by a unit `u` has ordinary projector `1`.
-/

open IsLocalRing Module.End

example (p : ℕ) [Fact p.Prime] :
    have : Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) := PadicInt.finite_residueField
    (FiniteQuotientSystem.ofModuleFinite (maximalIdeal ℤ_[p]) (Ideal.fg_of_isNoetherianRing _)
      (algebraMap ℤ_[p] (Module.End ℤ_[p] ℤ_[p]) p)).ordinaryProjection = 0 := by
  intro _
  refine (FiniteQuotientSystem.ordinaryProjection_eq_zero_iff _).2 fun x n ↦ ⟨n, ?_⟩
  rw [FiniteQuotientSystem.ofModuleFinite_submodule, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, ← map_pow, Module.algebraMap_end_apply,
    smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

example (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    have : Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) := PadicInt.finite_residueField
    (FiniteQuotientSystem.ofModuleFinite (maximalIdeal ℤ_[p]) (Ideal.fg_of_isNoetherianRing _)
      (algebraMap ℤ_[p] (Module.End ℤ_[p] ℤ_[p]) u)).ordinaryProjection = 1 :=
  (FiniteQuotientSystem.ordinaryProjection_eq_one_iff _).2 (u.isUnit.map _)
