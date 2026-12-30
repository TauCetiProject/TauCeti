/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.Representation.OfPoints.Basic

/-!
# Coordinate functions on closed subgroups of `SLₙ`

Let `H` be the coordinate Hopf algebra of a closed subgroup of `GLₙ`, a quotient of `O(GLₙ)`, and
suppose the matrices of its points have determinant one. A coordinate function on the group of
points is then a polynomial in the matrix entries: an element of `O(GLₙ)` is a polynomial divided by
a power of the determinant, and here the determinant is one.

The matrices may be indexed by any type equivalent to `Fin n`, as for the symplectic group, whose
matrices have rows and columns indexed by `Fin m ⊕ Fin m`.

## Main results

* `TauCeti.GeneralLinear.mem_pointFunctions_iff_exists_eval_eq`: the coordinate functions on such a
  group of points are the polynomials in the matrix entries.
-/

public section

open MvPolynomial

namespace TauCeti.GeneralLinear

variable {k G H m : Type*} [Field k] [Group G] [CommRing H] [HopfAlgebra k H] {n : ℕ}

/-- **Coordinate functions are polynomials in the matrix entries.** Let `q : O(GLₙ) → H` be a
surjection of algebras and `e` an identification of `G` with the points of `H`, under which `g` has
the matrix `M g`, of determinant one. Then the coordinate functions on `G` are the functions
`g ↦ P(M g)`, for `P` a polynomial in the matrix entries. -/
theorem mem_pointFunctions_iff_exists_eval_eq {e : G ≃* WithConv (H →ₐ[k] k)}
    (q : coordinateHopfAlgebra k n →ₐ[k] H) (hq : Function.Surjective q) (σ : m ≃ Fin n)
    (M : G → Matrix m m k)
    (hM : ∀ g i j, (e g).ofConv (q (genericMatrix k n (σ i) (σ j))) = M g i j)
    (hdet : ∀ g, ((M g).submatrix σ.symm σ.symm).det = 1) {a : G → k} :
    a ∈ HopfAlgebra.pointFunctions e ↔
      ∃ P : MvPolynomial (m × m) k, ∀ g, a g = eval (fun p ↦ M g p.1 p.2) P := by
  have hentry (g i j) : (e g).ofConv (q (genericMatrix k n i j)) = M g (σ.symm i) (σ.symm j) := by
    simpa only [Equiv.apply_symm_apply] using hM g (σ.symm i) (σ.symm j)
  have heval (g) (P : MatrixMonoid.CoordinateRing k (Fin n)) :
      (e g).ofConv (q (coordinateHopfAlgebraAlgEquiv k n (coordinateRingMap k n P))) =
        eval (fun p ↦ M g (σ.symm p.1) (σ.symm p.2)) P := by
    have halg : ((e g).ofConv.comp q).comp ((coordinateHopfAlgebraAlgEquiv k n).toAlgHom.comp
        (coordinateRingMap k n)) = aeval fun p ↦ M g (σ.symm p.1) (σ.symm p.2) := by
      refine algHom_ext fun p ↦ ?_
      simpa [genericMatrix_apply] using hentry g p.1 p.2
    simpa [aeval_eq_eval] using DFunLike.congr_fun halg P
  rw [HopfAlgebra.mem_pointFunctions]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨f, rfl⟩ := hq x
    obtain ⟨d, P, hP⟩ := exists_mul_det_genericMatrix_pow_eq k n f
    refine ⟨rename (Prod.map σ.symm σ.symm) P, fun g ↦ ?_⟩
    have hg := congr((e g).ofConv (q $hP))
    have hdet' : (e g).ofConv (q (genericMatrix k n).det) = 1 := by
      rw [← hdet g, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      exact hentry g i j
    rw [map_mul, map_mul, map_pow, map_pow, hdet', one_pow, mul_one, hx, heval] at hg
    rw [hg, eval_rename]
    rfl
  · rintro ⟨P, hP⟩
    refine ⟨q (coordinateHopfAlgebraAlgEquiv k n (coordinateRingMap k n
      (rename (Prod.map σ σ) P))), fun g ↦ ?_⟩
    rw [heval, eval_rename, hP]
    congr
    ext p
    simp

end TauCeti.GeneralLinear
