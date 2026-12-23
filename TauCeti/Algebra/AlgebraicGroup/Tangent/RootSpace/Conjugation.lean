/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace

/-!
# Conjugation by torus points on adjoint weight spaces

Let `D(M) → G = Spec H` be a homomorphism from a diagonalizable group, with coordinate map
`π : H → R[M]`. A rational point `s` of `D(M)` gives an inner automorphism of `G`. This file shows
that its differential multiplies the `α`-weight space of the Lie algebra by the value `α(s)`.

This is what conjugation by a point of a split maximal torus does to the root vectors of a pinning.

## Main results

* `Derivation.dualCotangentMap_pointConjugationBialgEquiv_of_mem_adjointWeightSpace`: the
  differential of conjugation by `s` is multiplication by `α(s)` on the `α`-weight space.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1 (the roots of a split reductive group).
-/

public section

open WithConv
open scoped TensorProduct

namespace Derivation

open TauCeti

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {M : Type w} [CommGroup M]

/-- **Conjugation by a point `s` of a diagonalizable group acts on the `α`-weight space by the
scalar `α(s)`**, the value of `s` at the monomial of `α`. -/
theorem dualCotangentMap_pointConjugationBialgEquiv_of_mem_adjointWeightSpace
    (π : H →ₐc[R] MonoidAlgebra R M) (s : WithConv (MonoidAlgebra R M →ₐ[R] R)) {α : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α) :
    dualCotangentMap
        (HopfAlgebra.pointConjugationBialgEquiv (BialgHom.mapDomain π s)).toBialgHom x =
      s.ofConv (MonoidAlgebra.single α 1) • x := by
  have h := tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of R R)
    (BialgHom.mapDomain π s) (1 ⊗ₜ[R] x)
  rw [BialgHom.mapDomain_apply, ofConv_toConv,
    endOfPoint_tmul_of_mem_adjointWeightSpace π s.ofConv 1 hx, mul_comm, ← smul_eq_mul,
    ← TensorProduct.smul_tmul', _root_.map_smul, tangentScalarExtensionEquiv_one_tmul_self] at h
  apply (cotangentLinearEquiv (R := R) (A := H) (B := R)).injective
  rw [cotangentLinearEquiv_dualCotangentMap, derivationComp_pointConjugationBialgEquiv,
    mapValue_ofId_eq_pointInCounitAlgebra, BialgHom.mapDomain_apply, _root_.map_smul]
  exact h.symm

end Derivation
