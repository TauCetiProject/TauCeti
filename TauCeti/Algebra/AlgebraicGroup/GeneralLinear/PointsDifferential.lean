/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.OfPoints.Differential

/-!
# The differential of matrix multiplication on column vectors

Let `I` be a Hopf ideal of the coordinate Hopf algebra `O(GLₙ)`, cutting out a closed subgroup of
`GLₙ`, and let the group `G` be its group of points, with `g` having the matrix `M g`. If `G` acts
on column vectors by `v ↦ M g *ᵥ v`, then the Lie algebra of the subgroup acts, through the
differential, by multiplication by tangent matrices.

The matrices may be indexed by any type equivalent to `Fin n`, as for the symplectic group, whose
matrices have rows and columns indexed by `Fin m ⊕ Fin m`.

## Main results

* `TauCeti.GeneralLinear.differential_eq_mulVecLin_tangentMatrix`: matrix multiplication
  differentiates to multiplication by the tangent matrix.
-/

public section

open TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.GeneralLinear

/-- **Matrix multiplication differentiates to matrix multiplication.** Let `e` identify `G` with
the points of the closed subgroup of `GLₙ` cut out by `I`, under which `g` has the matrix `M g`. If
each `g` acts on column vectors by `v ↦ M g *ᵥ v`, then `X` in the Lie algebra acts by the ambient
tangent matrix of the tangent vector it names. -/
theorem differential_eq_mulVecLin_tangentMatrix {k G L m : Type*} [Field k] [IsAlgClosed k]
    [Group G] [LieRing L] [LieAlgebra k L] [Fintype m] {n : ℕ}
    (I : HopfIdeal k (coordinateHopfAlgebra k n))
    [IsReduced (coordinateHopfAlgebra k n ⧸ I.toIdeal)]
    {e : G ≃* WithConv ((coordinateHopfAlgebra k n ⧸ I.toIdeal) →ₐ[k] k)} (σ : m ≃ Fin n)
    {M : G → Matrix m m k}
    (hM : ∀ g i j, (e g).ofConv
      (Ideal.Quotient.mkₐ k I.toIdeal (genericMatrix k n (σ i) (σ j))) = M g i j)
    {ρ : Representation k G (m → k)}
    (hρ : ρ.HasCoefficientsIn (HopfAlgebra.pointFunctions e))
    (h : ∀ g, ρ g = Matrix.mulVecLin (M g))
    (τ : L ≃ₗ⁅k⁆ Derivation k (coordinateHopfAlgebra k n ⧸ I.toIdeal)
      (Bialgebra.CounitAlgebra k (coordinateHopfAlgebra k n ⧸ I.toIdeal) k)) (X : L) :
    hρ.differential τ X =
      ((tangentMatrix n (I.quotientLieHom (τ X))).submatrix σ σ).mulVecLin := by
  classical
  refine (Pi.basisFun k _).ext fun j ↦ funext fun i ↦ ?_
  refine (hρ.apply_differential_apply_eq τ (LinearMap.proj i) (Pi.basisFun k _ j)
    (fun g ↦ (hM g i j).trans (by simp [h])) X).trans ?_
  -- The two sides are the same scalar, read in the coefficient algebras at the counits of the
  -- quotient and of `O(GLₙ)`.
  simpa [tangentMatrix_apply, genericMatrix_apply] using
    (Bialgebra.CounitAlgebra.algEquivSelf_apply k _ k _).symm

end TauCeti.GeneralLinear
