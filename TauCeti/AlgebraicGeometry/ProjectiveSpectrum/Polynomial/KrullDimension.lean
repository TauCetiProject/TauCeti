/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension

/-!
# Krull dimension of polynomial projective space over a field

The polynomial projective space `ℙ^J_k = Proj k[Xⱼ | j ∈ J]` over a field `k`, with `d + 1`
variables, has Krull dimension `d`. It is isomorphic to the projective spectrum of the symmetric
algebra of `k^J` (`Module.Basis.projSymmetricAlgebraIsoPolynomial`), whose dimension is
`TauCeti.SymmetricAlgebra.topologicalKrullDim_proj_eq_of_finrank_eq_succ`.

This is the dimension at which intersection numbers and the degrees of rational self-maps of
`ℙ^J_k` are computed.
-/

public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **The dimension of projective space.** If `J` has `d + 1` elements, the polynomial projective
space `Proj k[Xⱼ | j ∈ J]` over a field `k` has Krull dimension `d`. -/
theorem topologicalKrullDim_polynomial {k J : Type u} [Field k] [Fintype J] {d : ℕ}
    (hJ : Fintype.card J = d + 1) :
    topologicalKrullDim (Proj (MvPolynomial.homogeneousSubmodule J k)) = (d : WithBot ℕ∞) := by
  let b := Pi.basisFun k J
  rw [← IsHomeomorph.topologicalKrullDim_eq _
    b.projSymmetricAlgebraIsoPolynomial.hom.homeomorph.isHomeomorph]
  exact TauCeti.SymmetricAlgebra.topologicalKrullDim_proj_eq_of_finrank_eq_succ
    (by rw [Module.finrank_fintype_fun_eq_card, hJ])

end AlgebraicGeometry.Proj
