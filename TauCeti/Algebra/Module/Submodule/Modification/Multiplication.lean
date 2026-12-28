/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import TauCeti.Algebra.Module.Submodule.Modification.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
import TauCeti.Algebra.Algebra.Operations
import TauCeti.RingTheory.Ideal.Colon

/-!
# Controlling multiplication by modifying a submodule

Let `M` be a submodule of an algebra over `R`, with `M * M` finitely generated, and let `I` be a
finitely generated ideal. Suppose products in `M` belong to `M` locally away from `V(I)`. For some
`n` the submodule `N = I ^ n • M` satisfies `N * N ≤ I • N`. It agrees with `M` away from `V(I)`
and its multiplication vanishes modulo `I`. Conversely, even a modification closed under
multiplication forces this local containment.

This generalizes the shrinking step in the GromovWitten contributors'
`GromovWitten/Algebra/TameGluing.lean`, lines 425–501 at revision
`f27f369076556f42df6f09bb02cdd802fc0bfa2f` (Apache 2.0). There `I` is the maximal ideal of a
two-dimensional local ring and `M` consists of fractions with bounded denominators subject to
local conditions at height-one primes.
-/

public section

namespace Submodule

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

variable {I : Ideal R} {M N : Submodule R A}

/-- If products in `M` lie in `M` locally away from `V(I)`, multiplying by a power of `I`
makes the products land in the `I`-multiple of the resulting submodule. -/
theorem exists_pow_smul_mul_le_of_forall_prime (hI : I.FG) (hmul : (M * M).FG)
    (h : ∀ p : Ideal R, [p.IsPrime] → ¬ I ≤ p → M * M ≤ saturation p.primeCompl M) :
    ∃ n : ℕ, (I ^ n • M) * (I ^ n • M) ≤ I • (I ^ n • M) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, I ^ c • (M * M) ≤ M :=
    exists_pow_smul_le_of_forall_prime hI fun p _ hp ↦
      hmul.exists_smul_mem_of_le_saturation (h p hp)
  refine ⟨c + 1, ?_⟩
  rw [ideal_smul_mul_ideal_smul, ← Submodule.mul_smul]
  -- Of the two factors of I^(c+1), use c powers to clear the product and reserve one.
  have he : I ^ (c + 1) * I ^ (c + 1) = I * I ^ (c + 1) * I ^ c := by
    rw [pow_succ' I c]
    ac_rfl
  rw [he, Submodule.mul_smul]
  exact smul_mono_right _ hc

/-- A modification of `M` closed under multiplication forces products in `M` to belong to
`M` locally away from the modifying ideal. No finite generation is needed. -/
theorem IsModificationAlong.mul_le_saturation (h : IsModificationAlong I N M)
    (hN : N * N ≤ N) {p : Ideal R} [p.IsPrime] (hp : ¬ I ≤ p) :
    M * M ≤ saturation p.primeCompl M := by
  obtain ⟨n, hNM, hMN⟩ := isModificationAlong_def.mp h
  obtain ⟨r, hrI, hrp⟩ := not_le_iff_exists_mem_notMem.mp hp
  have hr : r ^ n ∈ I ^ n := Ideal.pow_mem_pow hrI n
  have hu : r ^ n ∈ p.primeCompl := pow_mem (Ideal.mem_primeCompl_iff.mpr hrp) n
  refine mul_le.mpr fun x hx y hy ↦ mem_saturation_iff.mpr
    ⟨_, p.primeCompl.mul_mem hu (p.primeCompl.mul_mem hu hu), ?_⟩
  rw [mul_smul, ← smul_mul_smul_comm]
  exact hNM (smul_mem_smul hr (hN (mul_mem_mul (hMN (smul_mem_smul hr hx))
    (hMN (smul_mem_smul hr hy)))))

end Submodule
