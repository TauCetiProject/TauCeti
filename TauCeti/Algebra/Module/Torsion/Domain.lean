/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Torsion elements over a domain

Over a commutative domain every nonzero scalar is a nonzerodivisor, so an element of a module is
torsion exactly when its annihilator `Ideal.torsionOf R M x` is nonzero
(`Ideal.torsionOf_ne_bot_iff_mem_torsion`). Thus a cyclic submodule `R ∙ x` is either free of
rank one, when the annihilator vanishes, or contained in the torsion submodule; this is the
dichotomy between the free and the torsion summands of a cyclic decomposition.

Over a unique factorization domain a module is torsion-free as soon as every prime element acts
injectively on it (`Module.isTorsionFree_of_forall_prime_isSMulRegular`), since every nonzero scalar
is a unit times a product of primes.
-/

public section

namespace Ideal

/-- Over a domain, an element is torsion exactly when its annihilator is nonzero: every nonzero
scalar is a nonzerodivisor. -/
theorem torsionOf_ne_bot_iff_mem_torsion {R M : Type*} [CommSemiring R] [IsDomain R]
    [AddCommMonoid M] [Module R M] {x : M} :
    torsionOf R M x ≠ ⊥ ↔ x ∈ Submodule.torsion R M := by
  rw [Submodule.mem_torsion_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨a, ha, ha0⟩
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, (mem_torsionOf_iff x a).1 ha⟩
  · rintro ⟨⟨a, ha⟩, hax⟩
    exact ⟨a, (mem_torsionOf_iff x a).2 hax, nonZeroDivisors.ne_zero ha⟩

end Ideal

/-- **Torsion-freeness is tested on primes.** A module over a commutative ring with unique
factorization on which every regular prime element acts injectively is torsion-free: every regular
scalar is a unit times a product of regular primes. For additive monoids, with the prime numbers,
see `TauCeti.hasUniqueDiv_of_forall_prime`. -/
theorem Module.isTorsionFree_of_forall_prime_isSMulRegular {R M : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] [AddCommGroup M] [Module R M]
    (h : ∀ p : R, Prime p → IsRegular p → IsSMulRegular M p) : Module.IsTorsionFree R M where
  isSMulRegular r hr := by
    induction r using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      -- `0` is regular only in the zero ring, over which `M` is trivial
      have := hr.subsingleton
      have := Module.subsingleton R M
      exact Function.injective_of_subsingleton _
    | h₂ x hx => exact hx.isSMulRegular M
    | h₃ a p _ hp ih =>
      obtain ⟨hpr, har⟩ := isRegular_mul_iff.1 hr
      exact (h p hp hpr).mul (ih har)
