/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.MarkedPoint
public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.DecomposedGeneric
public import TauCeti.RepresentationTheory.Irreducible.Absolute

import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Genericity

/-!
# Genericity of the original elliptic endpoint

Let `E : y² = h(x)` be an elliptic curve over an imaginary quadratic field `K`, let `p ≥ 5` be a
prime, and let `F = K(μ₃ₚ)`. For `t ∈ K` with `Ψ₂Sq(t) ≠ 0` let `B_t = E.quadraticTwistAt t` be the
twist `h(t) y² = h(x)` of `E`. In the proof of the modularity of `E` cited below, automorphy is
transferred to `B_t` from another curve through congruences between Galois representations over `F`.
The automorphy lifting theorem used there asks that the mod `p` cohomology `H¹(B_t)` be absolutely
irreducible on the absolute Galois group of `F(ζ_p)`, which is `F` itself, and decomposed generic
(`MonoidHom.IsDecomposedGeneric`). This file proves both properties when the image of the Galois
action on `E[p]` contains `SL(E[p])`.

The mod `p` cohomology `H¹(B_t)` is dual to the `p`-torsion `B_t[p]`, and the statement here is
about that dual, `Representation.dual` of `WeierstrassCurve.torsionGaloisRepresentation`, as a
representation of `Gal(Ω/K)` for a separably closed Galois extension `Ω` of `K`, such as an
algebraic closure. The comparison with étale cohomology is not part of this file. The two properties
hold more generally over any finite abelian extension of a number field `K` Galois over `ℚ` with
`2 [K : ℚ] < p`
(`WeierstrassCurve.isAbsolutelyIrreducible_and_isDecomposedGeneric_dual_quadraticTwistAt`).

## Main results

* `isAbsolutelyIrreducible_and_isDecomposedGeneric_dual_quadraticTwistAt_of_isCyclotomicExtension`
  (in `WeierstrassCurve`): both properties for `B_t[p]*` over `K(μ₃ₚ)`, for `K` quadratic.

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, preprint
  (4 October 2026), Lemma 8.2, p. 22.
* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor, J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  Definition 4.3.1.
-/

public section

open Module

namespace WeierstrassCurve

/-- **Genericity of the original endpoint.** Let `E` be an elliptic curve over a quadratic field
`K`, let `p > 3` be a prime, let `F = K(μ₃ₚ)`, and let `Ω` be a separably closed Galois extension of
`K` containing `F`. Suppose that the image of the Galois action on `E[p]` contains `SL(E[p])`. Then
for every `t ∈ K` with `Ψ₂Sq(t) ≠ 0`, the dual of the Galois action on the `p`-torsion of
`B_t = E.quadraticTwistAt t` is, on `Gal(Ω/F)`, absolutely irreducible and, read as matrices in any
basis, decomposed generic. As `F` contains the `p`-th roots of unity, `Gal(Ω/F)` is also the
absolute Galois group of `F(ζ_p)`. -/
theorem
    isAbsolutelyIrreducible_and_isDecomposedGeneric_dual_quadraticTwistAt_of_isCyclotomicExtension
    {K F Ω : Type*} [Field K] [CharZero K] [Algebra.IsQuadraticExtension ℚ K] [Field F]
    [NumberField F] [Algebra K F] {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {3 * p} K F]
    [Field Ω] [DecidableEq Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] [IsGalois K Ω]
    [IsSepClosed Ω]
    (E : WeierstrassCurve K) [E.IsElliptic] (hp : 3 < p)
    (hE : (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p)
        (V := AddSubgroup.torsionBy (E⁄Ω).toAffine.Point (p : ℤ))).range ≤
      (E.torsionGaloisRepresentation Ω p).asGroupHom.range)
    {t : K} (ht : E.Ψ₂Sq.eval t ≠ 0) :
    Representation.IsAbsolutelyIrreducible
        (((E.quadraticTwistAt t).torsionGaloisRepresentation Ω p).dual.comp
          (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K))) ∧
      ∀ b : Basis (Fin 2) (ZMod p)
          (Dual (ZMod p)
            (AddSubgroup.torsionBy ((E.quadraticTwistAt t)⁄Ω).toAffine.Point (p : ℤ))),
        ((Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
          (((E.quadraticTwistAt t).torsionGaloisRepresentation Ω p).dual.asGroupHom.comp
            (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K)))).IsDecomposedGeneric := by
  have := IsCyclotomicExtension.isAbelianGalois {3 * p} K F
  have hp4 : p ≠ 4 := by
    rintro rfl
    exact absurd (Fact.out : Nat.Prime 4) (by decide)
  refine E.isAbsolutelyIrreducible_and_isDecomposedGeneric_dual_quadraticTwistAt hp ?_ hE ht
  rw [Algebra.IsQuadraticExtension.finrank_eq_two ℚ K]
  omega

end WeierstrassCurve
