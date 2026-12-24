/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Charpoly.SkewHamiltonian
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# Self-adjoint operators of a symplectic form have square characteristic polynomial

Let `R` be a commutative ring (for instance a field, `ℤ_ℓ` or `ℤ/ℓⁿ`), let `ω` be an alternating
bilinear form on a finite free `R`-module `V` that is a perfect pairing, and let `α` be an
endomorphism of `V` such that the form `ω (α x) y` is again alternating. When `2` is left
regular in `R` (for instance `2 ≠ 0` in a field) this says exactly that `α` is self-adjoint for
`ω`, `ω (α x) y = ω x (α y)` (`LinearMap.BilinForm.IsAlt.isAlt_compLeft_iff`). Then the
characteristic polynomial of `α` is the square of a monic polynomial; in particular, when `R` has
no zero divisors, every eigenvalue of `α` has even multiplicity. Over a field, a nondegenerate form on a
finite-dimensional space is a perfect pairing (`LinearMap.IsPerfPair.of_injective`).

In a basis, with `Ω` the matrix of `ω` and `A` that of `α`, the matrices `Ω` and `Aᵀ Ω` are
skew-symmetric with zero diagonal, so `A` is skew-Hamiltonian and the statement is
`Matrix.exists_monic_charpoly_eq_sq_of_transpose_eq_neg_of_diag_eq_zero`.

In characteristic two self-adjointness alone does not suffice: for `ω` with matrix
`!![0, 1; -1, 0]` over `F₂(t)`, every `α` with matrix `!![a, b; c, a]` is self-adjoint, while its
characteristic polynomial `X ^ 2 + a ^ 2 + b c` is not a square when `b c = t`.

For abelian varieties the statement applies to an endomorphism that is symmetric for the
Rosati involution, acting on the symplectic rational Tate module (or on the integral Tate module,
when the Weil pairing on it is perfect).

## Main results

* `LinearMap.BilinForm.IsAlt.exists_monic_charpoly_eq_sq`: the basis-free statement for an
  endomorphism `α` with `ω.compLeft α` alternating.
* `LinearMap.BilinForm.IsAlt.exists_monic_charpoly_eq_sq_of_isSelfAdjoint`: the same for a
  self-adjoint `α` when `2` is left regular.
* `LinearMap.BilinForm.IsAlt.even_rootMultiplicity_charpoly`: over a ring without zero divisors,
  every root of the characteristic polynomial has even multiplicity. For a self-adjoint `α` with `2` left regular, its hypothesis
  is supplied by `LinearMap.BilinForm.IsAlt.isAlt_compLeft_iff`.

## References

* J. Caro, H. Pasten, *A Chabauty–Coleman bound for surfaces*, arXiv:2102.01055v2, Lemma 5.2
  and its proof, pp. 16–17.
-/

public section

open Polynomial

namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] {ω : LinearMap.BilinForm R V} [ω.IsPerfPair]
  {α : Module.End R V}

/-- **An endomorphism alternating for a symplectic form has square characteristic polynomial.**
Over a commutative ring, if `ω` is an alternating perfect pairing on a finite free module and
`ω (α x) y` is again alternating, then the characteristic polynomial of `α` is the square of a
monic polynomial. -/
theorem IsAlt.exists_monic_charpoly_eq_sq (hω : ω.IsAlt) (hα : (ω.compLeft α).IsAlt) :
    ∃ Q : R[X], Q.Monic ∧ α.charpoly = Q ^ 2 := by
  classical
  let b := Module.Free.chooseBasis R V
  have hA := hα.transpose_toMatrix b
  have hAd := hα.toMatrix_apply_self b
  rw [toMatrix_compLeft] at hA hAd
  obtain ⟨Q, hQ, h⟩ := Matrix.exists_monic_charpoly_eq_sq_of_transpose_eq_neg_of_diag_eq_zero
    (hω.transpose_toMatrix b) (hω.toMatrix_apply_self b)
    (Module.Basis.isUnit_det_of_isPerfPair b b ω ‹_›) hA hAd
  exact ⟨Q, hQ, by rw [← LinearMap.charpoly_toMatrix α b, h]⟩

/-- **A self-adjoint endomorphism of a symplectic form has square characteristic polynomial**,
when `2` is left regular: if `ω` is an alternating perfect pairing on a finite free module over a
commutative ring and `ω (α x) y = ω x (α y)`, then the characteristic polynomial of `α` is the
square of a monic polynomial. -/
theorem IsAlt.exists_monic_charpoly_eq_sq_of_isSelfAdjoint (hω : ω.IsAlt)
    (h2 : IsLeftRegular (2 : R)) (hα : ω.IsSelfAdjoint α) :
    ∃ Q : R[X], Q.Monic ∧ α.charpoly = Q ^ 2 :=
  hω.exists_monic_charpoly_eq_sq ((hω.isAlt_compLeft_iff h2).2 hα)

/-- **The eigenvalues of an endomorphism alternating for a symplectic form have even
multiplicity**: if `ω` is an alternating perfect pairing on a finite free module over a
commutative ring without zero divisors and `ω (α x) y` is again alternating, then every root of
the characteristic polynomial of `α` has even multiplicity. -/
theorem IsAlt.even_rootMultiplicity_charpoly [NoZeroDivisors R] (hω : ω.IsAlt)
    (hα : (ω.compLeft α).IsAlt) (a : R) :
    Even (α.charpoly.rootMultiplicity a) := by
  nontriviality R using Subsingleton.elim α.charpoly 0, rootMultiplicity_zero
  have := NoZeroDivisors.to_isDomain R
  obtain ⟨Q, -, h⟩ := hω.exists_monic_charpoly_eq_sq hα
  have hQ : Q * Q ≠ 0 := by
    rw [← sq, ← h]
    exact α.charpoly_monic.ne_zero
  rw [h, sq, rootMultiplicity_mul hQ]
  exact ⟨_, rfl⟩

end LinearMap.BilinForm
