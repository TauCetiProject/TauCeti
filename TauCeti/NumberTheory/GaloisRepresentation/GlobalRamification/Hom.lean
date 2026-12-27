/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Over
public import TauCeti.NumberTheory.GaloisRepresentation.InertiaInvariants
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.KrullDimension.PID

/-!
# Unramifiedness of a group homomorphism at a rational prime

Let a group `G` act by ring automorphisms on a commutative ring `R`; the case of interest is the
absolute Galois group `G_ℚ = Gal(ℚ^alg/ℚ)` acting on the algebraic integers. A homomorphism
`ρ : G →* H`, typically a Galois representation `G_ℚ →* GL₂(A)`, is **unramified at** `ℓ` if for
every prime `Q` of `R` lying over `(ℓ) ⊆ ℤ` the inertia subgroup `I_Q = Q.inertia G` lies in the
kernel of `ρ`, that is, every inertia element at every prime above `ℓ` acts trivially.

Quantifying over all primes above `ℓ` makes the condition independent of choices: the inertia
subgroups at the conjugate primes `σ • Q` are the conjugates `σ I_Q σ⁻¹`, and the kernel of `ρ` is
normal (`MonoidHom.inertia_smul_le_ker_iff`). At a prime number `ℓ`, lying over `(ℓ)` is the same
as containing `ℓ` (`MonoidHom.isUnramifiedAt_iff_natCast_mem`).

## Main definitions

* `MonoidHom.IsUnramifiedAt R ρ ℓ`: every inertia subgroup at a prime of `R` above `ℓ` lies in the
  kernel of `ρ`.

## Main results

* `MonoidHom.isUnramifiedAt_iff_forall_apply_eq_one`: every inertia element at every prime above
  `ℓ` acts trivially.
* `MonoidHom.isUnramifiedAt_iff_natCast_mem`: for a prime number `ℓ`, the primes above `ℓ` are the
  primes containing `ℓ`.
* `Subgroup.Normal.inertia_smul_le_iff`, `MonoidHom.inertia_smul_le_ker_iff`: the test at a
  prime `Q` and at a conjugate prime `σ • Q` agree, for any normal subgroup and so for the kernel.
* `MonoidHom.IsUnramifiedAt.comp`, `MonoidHom.isUnramifiedAt_comp_iff_of_injective`,
  `MonoidHom.isUnramifiedAt_conj_iff`: every homomorphism of targets, for instance a change of
  coefficients, preserves unramifiedness; an injective one, for instance conjugation by an
  invertible matrix, reflects it.
* `MonoidHom.isUnramifiedAt_one`: the trivial homomorphism is unramified everywhere.
* `MonoidHom.isUnramifiedAt_iff_inertiaInvariants_eq_top`: a matrix representation is unramified
  at `ℓ` exactly when its inertia invariants at every prime above `ℓ` are everything.
-/

public section

open Pointwise

/-- **Conjugate primes.** For a normal subgroup `N`, the inertia subgroup of a conjugate prime
`σ • Q` lies in `N` exactly when that of `Q` does: it is the conjugate `σ I_Q σ⁻¹`. -/
theorem Subgroup.Normal.inertia_smul_le_iff {G : Type*} [Group G] {R : Type*} [CommRing R]
    [MulSemiringAction G R] {N : Subgroup G} (hN : N.Normal) (σ : G) (Q : Ideal R) :
    (σ • Q).inertia G ≤ N ↔ Q.inertia G ≤ N := by
  rw [Ideal.inertia_smul]
  conv_lhs => rw [← Subgroup.normal_iff_map_conj_eq.1 hN σ]
  exact Subgroup.map_le_map_iff_of_injective (f := (MulAut.conj σ : G →* G))
    (MulAut.conj σ).injective

namespace MonoidHom

variable {G : Type*} [Group G] (R : Type*) [CommRing R] [MulSemiringAction G R]
  {H : Type*} [Group H]

/-- A homomorphism `ρ : G →* H` is **unramified at** `ℓ`, for an action of `G` on the commutative
ring `R`, if for every prime `Q` of `R` lying over the ideal `(ℓ)` of `ℤ`, the inertia subgroup
`Q.inertia G` is contained in the kernel of `ρ`. -/
def IsUnramifiedAt (ρ : G →* H) (ℓ : ℕ) : Prop :=
  ∀ Q : Ideal R, Q.IsPrime → Q.LiesOver (Ideal.span {(ℓ : ℤ)}) → Q.inertia G ≤ ρ.ker

variable {R} {ρ : G →* H} {ℓ : ℕ}

/-- `ρ` is unramified at `ℓ` exactly when the inertia subgroup of every prime above `ℓ` lies in its
kernel. -/
theorem isUnramifiedAt_iff : ρ.IsUnramifiedAt R ℓ ↔
    ∀ Q : Ideal R, Q.IsPrime → Q.LiesOver (Ideal.span {(ℓ : ℤ)}) → Q.inertia G ≤ ρ.ker :=
  Iff.rfl

/-- `ρ` is unramified at `ℓ` exactly when every inertia element at every prime above `ℓ` is sent to
`1`. -/
theorem isUnramifiedAt_iff_forall_apply_eq_one :
    ρ.IsUnramifiedAt R ℓ ↔ ∀ Q : Ideal R, Q.IsPrime → Q.LiesOver (Ideal.span {(ℓ : ℤ)}) →
      ∀ g ∈ Q.inertia G, ρ g = 1 := by
  refine forall₃_congr fun Q _ _ ↦ ⟨fun h g hg ↦ mem_ker.1 (h hg), fun h g hg ↦ mem_ker.2 (h g hg)⟩

/-- **Primes above a prime number.** For a prime number `ℓ`, `ρ` is unramified at `ℓ` exactly when
the inertia subgroup of every prime of `R` containing `ℓ` lies in the kernel of `ρ`. -/
theorem isUnramifiedAt_iff_natCast_mem (hℓ : ℓ.Prime) :
    ρ.IsUnramifiedAt R ℓ ↔
      ∀ Q : Ideal R, Q.IsPrime → (ℓ : R) ∈ Q → Q.inertia G ≤ ρ.ker := by
  refine forall_congr' fun Q ↦ forall_congr' fun hQ ↦ ?_
  rw [Ideal.liesOver_span_iff hQ.ne_top (Nat.prime_iff_prime_int.1 hℓ), map_natCast]

/-- **Conjugate primes.** The inertia subgroup of a conjugate prime `σ • Q` lies in the kernel of
`ρ` exactly when that of `Q` does: it is the conjugate `σ I_Q σ⁻¹`, and the kernel is normal. -/
theorem inertia_smul_le_ker_iff (ρ : G →* H) (σ : G) (Q : Ideal R) :
    (σ • Q).inertia G ≤ ρ.ker ↔ Q.inertia G ≤ ρ.ker :=
  ρ.normal_ker.inertia_smul_le_iff σ Q

/-- If every element killed by `ρ` is killed by `τ`, then `τ` is unramified wherever `ρ` is. -/
theorem IsUnramifiedAt.of_ker_le {H' : Type*} [Group H'] {τ : G →* H'} (h : ρ.IsUnramifiedAt R ℓ)
    (hker : ρ.ker ≤ τ.ker) : τ.IsUnramifiedAt R ℓ :=
  fun Q hQ hQℓ ↦ (h Q hQ hQℓ).trans hker

/-- **Change of target.** Composing with any homomorphism `f : H →* H'`, such as a change of
coefficients `GL₂(A) →* GL₂(B)`, preserves unramifiedness. -/
theorem IsUnramifiedAt.comp {H' : Type*} [Group H'] (h : ρ.IsUnramifiedAt R ℓ) (f : H →* H') :
    (f.comp ρ).IsUnramifiedAt R ℓ :=
  h.of_ker_le fun g hg ↦ by simp [(mem_ker).1 hg]

/-- Composing with an injective homomorphism neither creates nor destroys ramification. -/
theorem isUnramifiedAt_comp_iff_of_injective {H' : Type*} [Group H'] {f : H →* H'}
    (hf : Function.Injective f) : (f.comp ρ).IsUnramifiedAt R ℓ ↔ ρ.IsUnramifiedAt R ℓ := by
  rw [IsUnramifiedAt, IsUnramifiedAt, ker_comp_of_injective ρ f hf]

/-- **Conjugating the representation.** Conjugating `ρ` by an element of `H`, for instance by an
invertible matrix, does not change whether it is unramified at `ℓ`. -/
@[simp]
theorem isUnramifiedAt_conj_iff (M : H) :
    ((MulAut.conj M : H →* H).comp ρ).IsUnramifiedAt R ℓ ↔ ρ.IsUnramifiedAt R ℓ :=
  isUnramifiedAt_comp_iff_of_injective (MulAut.conj M).injective

variable (R ℓ) in
/-- The trivial homomorphism is unramified at every `ℓ`. -/
@[simp]
theorem isUnramifiedAt_one : (1 : G →* H).IsUnramifiedAt R ℓ := by
  simp [IsUnramifiedAt]

/-- **Unramifiedness through inertia invariants.** A matrix representation `ρ : G →* GL_n(A)` is
unramified at `ℓ` exactly when at every prime `Q` above `ℓ` the inertia invariants `(A^n)^{I_Q}`
are all of `A^n`. -/
theorem isUnramifiedAt_iff_inertiaInvariants_eq_top {n : Type*} [Fintype n] [DecidableEq n]
    {A : Type*} [CommRing A] {ρ : G →* Matrix.GeneralLinearGroup n A} :
    ρ.IsUnramifiedAt R ℓ ↔ ∀ Q : Ideal R, Q.IsPrime → Q.LiesOver (Ideal.span {(ℓ : ℤ)}) →
      ρ.inertiaInvariants Q = ⊤ := by
  simp only [IsUnramifiedAt, inertiaInvariants_eq_top_iff]

end MonoidHom
