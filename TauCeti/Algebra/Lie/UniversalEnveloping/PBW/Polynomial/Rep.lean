/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.Algebra.LieRinehartAlgebra.PolynomialRep
import TauCeti.Algebra.LieRinehartAlgebra.Trivial

/-!
# The PBW representation of a Lie algebra on a polynomial algebra

Let `L` be a Lie algebra over a commutative ring `R`, free with a basis `b` indexed by a linearly
ordered type `ι`, and let `S = R[zᵢ | i ∈ ι]` be the polynomial algebra on the same index set.
This file constructs the representation of `L` on `S` that proves the linear-independence half
of the Poincaré--Birkhoff--Witt theorem: a Lie algebra homomorphism

`b.pbwPolynomialRep : L →ₗ⁅R⁆ Module.End R S`

such that

* `bᵢ` acts on a monomial `z^σ` all of whose variables are at least `i` by multiplication by
  `zᵢ`;
* every `x : L` acts on a polynomial of total degree at most `d` as multiplication by the linear
  form `zₓ = ∑ᵢ (b.repr x i) zᵢ`, up to an error of total degree at most `d`.

Given a word `x₁ ⋯ xₙ` in `L`, the induced action of `U(L)` therefore sends `1` to `zₓ₁ ⋯ zₓₙ`
up to lower-degree terms, and sends an ordered monomial `bᵢ₁ ⋯ bᵢₙ` (`i₁ ≤ ⋯ ≤ iₙ`) to the monomial
`zᵢ₁ ⋯ zᵢₙ` exactly. This is what separates the graded pieces of the PBW filtration from each
other.

The representation is the case of zero anchor of the representation
`Module.Basis.lieRinehartPolynomialRep` of a Lie–Rinehart algebra, where the construction is
carried out.

## Main definitions and results

* `Module.Basis.pbwPolynomialRep`: the representation.
* `Module.Basis.pbwPolynomialRep_basis_monomial_of_le`: the action of `bₗ` on a monomial in
  variables at least `l` is multiplication by `zₗ`.
* `Module.Basis.pbwPolynomialRep_sub_mul_mem_restrictTotalDegree`: up to terms of total degree at
  most `d`, the action on a polynomial of total degree at most `d` is multiplication by the
  corresponding linear form.
* `Module.Basis.pbwPolynomialRep_mem_restrictTotalDegree`: the action raises total degree by at
  most one.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Chapter V, §17.4,
  Lemma A.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §2.7.
-/

public section

open MvPolynomial

universe u v w

namespace Module.Basis

variable {R : Type u} {L : Type v} {ι : Type w} [CommRing R] [LieRing L]

/-- The zero action of a Lie ring on `R`. With it a Lie algebra over `R` is a Lie–Rinehart algebra
over `R` with zero anchor. -/
private abbrev trivialLieRingModule : LieRingModule L R where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] trivialLieRingModule

private instance : LieModule.IsTrivial L R where
  trivial _ _ := rfl

variable [LieAlgebra R L] [LinearOrder ι] (b : Basis ι R L)

/-- **The PBW representation.** For a Lie algebra `L` with a basis `b` indexed by a linearly
ordered type `ι`, the representation of `L` on the polynomial algebra `R[zᵢ | i ∈ ι]` in which
`bₗ` acts on a monomial in variables at least `l` by multiplication by `zₗ`
(`Module.Basis.pbwPolynomialRep_basis_monomial_of_le`), and every element acts as multiplication
by its linear form up to lower-degree terms
(`Module.Basis.pbwPolynomialRep_sub_mul_mem_restrictTotalDegree`). It is the representation
`Module.Basis.lieRinehartPolynomialRep` for the zero anchor. -/
noncomputable def pbwPolynomialRep : L →ₗ⁅R⁆ Module.End R (MvPolynomial ι R) :=
  b.lieRinehartPolynomialRep R

/-- A basis vector `bₗ` acts on a monomial with any coefficient, all of whose variables are at
least `l`, as multiplication by the variable `zₗ`. -/
@[simp↓]
theorem pbwPolynomialRep_basis_monomial_of_le {l : ι} {σ : ι →₀ ℕ} (r : R)
    (h : ∀ i ∈ σ.support, l ≤ i) :
    b.pbwPolynomialRep (b l) (monomial σ r) = X l * monomial σ r := by
  have hr : (monomial σ r : MvPolynomial ι R) = r • monomial σ 1 := by simp [smul_monomial]
  rw [hr, map_smul, pbwPolynomialRep, b.lieRinehartPolynomialRep_basis_monomial_one_of_le h,
    mul_smul_comm]

/-- On polynomials of total degree at most `d`, the action of `x` is multiplication by the linear
form `zₓ = b.constr R X x`, up to an error of total degree at most `d`. -/
theorem pbwPolynomialRep_sub_mul_mem_restrictTotalDegree {d : ℕ} (x : L) {p : MvPolynomial ι R}
    (hp : p ∈ restrictTotalDegree ι R d) :
    b.pbwPolynomialRep x p - b.constr R X x * p ∈ restrictTotalDegree ι R d :=
  b.lieRinehartPolynomialRep_sub_mul_mem_restrictTotalDegree x hp

/-- The action raises total degree by at most one. -/
theorem pbwPolynomialRep_mem_restrictTotalDegree {d : ℕ} (x : L) {p : MvPolynomial ι R}
    (hp : p ∈ restrictTotalDegree ι R d) :
    b.pbwPolynomialRep x p ∈ restrictTotalDegree ι R (d + 1) :=
  b.lieRinehartPolynomialRep_mem_restrictTotalDegree x hp

end Module.Basis
