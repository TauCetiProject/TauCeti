/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Charpoly.SkewHamiltonian

/-!
# Self-adjoint operators of a symplectic form have square characteristic polynomial

Let `ω` be a nondegenerate alternating bilinear form on a finite-dimensional vector space `V`
over a field `F`, and let `α` be an endomorphism of `V` such that the form `ω (α x) y` is again
alternating. When `2 ≠ 0` in `F` this says exactly that `α` is self-adjoint for `ω`,
`ω (α x) y = ω x (α y)`. Then the characteristic polynomial of `α` is the square of a monic
polynomial; in particular every eigenvalue of `α` has even multiplicity.

In a basis, with `Ω` the matrix of `ω` and `A` that of `α`, the matrices `Ω` and `Aᵀ Ω` are
skew-symmetric with zero diagonal, so `A` is skew-Hamiltonian and the statement is
`Matrix.exists_monic_charpoly_eq_sq_of_transpose_eq_neg_of_diag_eq_zero`.

In characteristic two self-adjointness alone does not suffice: for `ω` with matrix
`!![0, 1; -1, 0]` over `F₂(t)`, every `α` with matrix `!![a, b; c, a]` is self-adjoint, while its
characteristic polynomial `X ^ 2 + a ^ 2 + b c` is not a square when `b c = t`.

For abelian varieties the statement applies to an endomorphism that is symmetric for the
Rosati involution, acting on the symplectic rational Tate module.

## Main results

* `LinearMap.BilinForm.IsAlt.exists_monic_charpoly_eq_sq`: the basis-free statement for an
  endomorphism `α` with `ω.compLeft α` alternating.
* `LinearMap.BilinForm.IsAlt.exists_monic_charpoly_eq_sq_of_isAdjointPair`: the same for a
  self-adjoint `α` when `2 ≠ 0`.
* `LinearMap.BilinForm.IsAlt.even_rootMultiplicity_charpoly`: every root of the characteristic
  polynomial has even multiplicity. For a self-adjoint `α` with `2 ≠ 0`, its hypothesis is
  supplied by `LinearMap.BilinForm.IsAlt.isAlt_compLeft_of_isAdjointPair`.

## References

* J. Caro, H. Pasten, *A Chabauty–Coleman bound for surfaces*, arXiv:2102.01055v2, Lemma 5.2
  and its proof, pp. 16–17.
-/

public section

open Polynomial

namespace LinearMap.BilinForm

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {ω : LinearMap.BilinForm F V} {α : Module.End F V}

/-- **An endomorphism alternating for a symplectic form has square characteristic polynomial.**
If `ω` is a nondegenerate alternating form and `ω (α x) y` is again alternating, then the
characteristic polynomial of `α` is the square of a monic polynomial. -/
theorem IsAlt.exists_monic_charpoly_eq_sq (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hα : (ω.compLeft α).IsAlt) : ∃ Q : F[X], Q.Monic ∧ α.charpoly = Q ^ 2 := by
  let b := Module.finBasis F V
  have hmat {B : LinearMap.BilinForm F V} (hB : B.IsAlt) :
      (toMatrix b B).transpose = -toMatrix b B ∧ ∀ i, toMatrix b B i i = 0 :=
    (Matrix.isAlt_toBilin'_iff _).1
      ((Matrix.isAlt_toBilin_iff b _).1 (by rwa [Matrix.toBilin_toMatrix]))
  obtain ⟨hΩ, hΩd⟩ := hmat hω
  obtain ⟨hA, hAd⟩ := hmat hα
  rw [toMatrix_compLeft] at hA hAd
  obtain ⟨Q, hQ, h⟩ := Matrix.exists_monic_charpoly_eq_sq_of_transpose_eq_neg_of_diag_eq_zero hΩ
    hΩd ((nondegenerate_iff_det_ne_zero b).1 hnd).isUnit hA hAd
  exact ⟨Q, hQ, by rw [← LinearMap.charpoly_toMatrix α b, h]⟩

/-- **A self-adjoint endomorphism of a symplectic form has square characteristic polynomial**,
when `2 ≠ 0`: if `ω` is a nondegenerate alternating form and `ω (α x) y = ω x (α y)`, then the
characteristic polynomial of `α` is the square of a monic polynomial. -/
theorem IsAlt.exists_monic_charpoly_eq_sq_of_isAdjointPair (hω : ω.IsAlt)
    (hnd : ω.Nondegenerate) (h2 : (2 : F) ≠ 0) (hα : IsAdjointPair ω ω α α) :
    ∃ Q : F[X], Q.Monic ∧ α.charpoly = Q ^ 2 :=
  hω.exists_monic_charpoly_eq_sq hnd (hω.isAlt_compLeft_of_isAdjointPair h2 hα)

/-- **The eigenvalues of an endomorphism alternating for a symplectic form have even
multiplicity**: if `ω` is a nondegenerate alternating form and `ω (α x) y` is again alternating,
then every root of the characteristic polynomial of `α` has even multiplicity. -/
theorem IsAlt.even_rootMultiplicity_charpoly (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hα : (ω.compLeft α).IsAlt) (a : F) : Even (α.charpoly.rootMultiplicity a) := by
  obtain ⟨Q, -, h⟩ := hω.exists_monic_charpoly_eq_sq hnd hα
  have hQ : Q * Q ≠ 0 := by
    rw [← sq, ← h]
    exact α.charpoly_monic.ne_zero
  rw [h, sq, rootMultiplicity_mul hQ]
  exact ⟨_, rfl⟩

end LinearMap.BilinForm
