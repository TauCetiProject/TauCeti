/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.End.Profinite.GenEigenspaceProjection
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Examples of projections onto generalized eigenspaces of profinite modules

On the `p`-adic integers with the filtration `J n = (p ^ n)`, let `T` be multiplication by
`c + p` and `Q` multiplication by `d`:

* the projection for `(T, c)` is the identity, because `T - c = p` is topologically nilpotent;
* nevertheless no power of `T - c` kills a nonzero vector, so the maximal generalized
  `c`-eigenspace of `T` in the algebraic sense is zero: the projection is not the projection onto
  an algebraic generalized eigenspace;
* the joint projection for `(T, c)` and `(Q, d)` is the identity, its range is all of `ℤ_[p]`;
* the projection for `(T, c + 1)` vanishes, because `T - (c + 1) = p - 1` is a unit.

For `p = 11`, `c = 5` and `d = 6` this is multiplication by `T = 16` and `Q = 6`, with the ordinary
roots `α = 2` and `β = 3`, so that `c = α + β` and `d = αβ`.
-/

open IsLocalRing Module.End

variable (p : ℕ) [Fact p.Prime] (c d : ℤ_[p])

/-- The finite quotient system `J n = (p ^ n)` for multiplication by `c + p` on `ℤ_[p]`, to which
the following examples apply. -/
example :
    ∃ h : (algebraMap ℤ_[p] (Module.End ℤ_[p] ℤ_[p]) (c + p)).FiniteQuotientSystem ℕ,
      ∀ n, h.submodule n = Ideal.span {(p : ℤ_[p]) ^ n} := by
  have : Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) := PadicInt.finite_residueField
  refine ⟨.ofModuleFinite (maximalIdeal ℤ_[p]) (Ideal.fg_of_isNoetherianRing _) _, fun n ↦ ?_⟩
  rw [FiniteQuotientSystem.ofModuleFinite_submodule, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]

/-- For multiplication by `c + p`, the projection at `c` is `1`. -/
example (h : (algebraMap ℤ_[p] (Module.End ℤ_[p] ℤ_[p]) (c + p)).FiniteQuotientSystem ℕ)
    (hJ : ∀ n, h.submodule n = Ideal.span {(p : ℤ_[p]) ^ n}) :
    h.maxGenEigenspaceProjection c = 1 := by
  refine (FiniteQuotientSystem.maxGenEigenspaceProjection_eq_one_iff _ _).2 fun x n ↦ ⟨n, ?_⟩
  rw [hJ, ← map_sub, add_sub_cancel_left, ← map_pow, Module.algebraMap_end_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- The maximal generalized `c`-eigenspace of multiplication by `c + p` in the algebraic sense is
zero. -/
example : (algebraMap ℤ_[p] (Module.End ℤ_[p] ℤ_[p]) (c + p)).maxGenEigenspace c = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hx
  rw [← Algebra.algebraMap_eq_smul_one, ← map_sub, add_sub_cancel_left, ← map_pow,
    Module.algebraMap_end_apply, smul_eq_mul] at hk
  exact (mul_eq_zero.1 hk).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

/-- The joint projection for multiplication by `c + p` at `c` and by `d` at `d` is `1`. -/
example (h : (algebraMap ℤ_[p] (Module.End ℤ_[p] ℤ_[p]) (c + p)).FiniteQuotientSystem ℕ)
    (hJ : ∀ n, h.submodule n = Ideal.span {(p : ℤ_[p]) ^ n})
    (hQ : ∀ n, h.submodule n ≤
      (h.submodule n).comap (algebraMap ℤ_[p] (Module.End ℤ_[p] ℤ_[p]) d)) :
    h.maxGenEigenspaceProjection c * (h.ofLeComap _ hQ).maxGenEigenspaceProjection d = 1 := by
  have hT : h.maxGenEigenspaceProjection c = 1 := by
    refine (FiniteQuotientSystem.maxGenEigenspaceProjection_eq_one_iff _ _).2 fun x n ↦ ⟨n, ?_⟩
    rw [hJ, ← map_sub, add_sub_cancel_left, ← map_pow, Module.algebraMap_end_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [hT, one_mul, FiniteQuotientSystem.maxGenEigenspaceProjection_eq_one_iff]
  exact fun x n ↦ ⟨1, by simp⟩

/-- For multiplication by `c + p`, the projection at `c + 1` is `0`, since `p - 1` is a unit. -/
example (h : (algebraMap ℤ_[p] (Module.End ℤ_[p] ℤ_[p]) (c + p)).FiniteQuotientSystem ℕ) :
    h.maxGenEigenspaceProjection (c + 1) = 0 := by
  rw [FiniteQuotientSystem.maxGenEigenspaceProjection_eq_zero_iff, ← map_sub]
  refine IsUnit.map _ ?_
  rw [add_sub_add_left_eq_sub, ← neg_sub, IsUnit.neg_iff]
  exact isUnit_one_sub_self_of_mem_nonunits _ PadicInt.p_nonunit
