/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.LargeImage
public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.DecomposedGeneric
public import TauCeti.RepresentationTheory.Irreducible.Absolute

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Genericity

/-!
# Genericity of the quadratic twists `B_t`

Let `E : y² = h(x)` be an elliptic curve over a number field `K` Galois over `ℚ`, and let `p ≥ 5` be
a prime with `2 [K : ℚ] < p`. For `t ∈ K` with `Ψ₂Sq(t) ≠ 0` let `B_t = E.quadraticTwistAt t` be the
twist `h(t) y² = h(x)` of `E`. If the image of the Galois action on `E[p]` contains `SL(E[p])`, then
the image of the action on `B_t[p]` contains `SL(B_t[p])`, by invariance of large image under these
twists
(`range_toGeneralLinearGroup_le_range_asGroupHom_torsionGaloisRepresentation_quadraticTwistAt_iff`
in the namespace `WeierstrassCurve`). So the dual of the action on `B_t[p]` is absolutely
irreducible and decomposed generic (`MonoidHom.IsDecomposedGeneric`) over every finite abelian
extension of `K`.

## Main results

* `WeierstrassCurve.isAbsolutelyIrreducible_and_isDecomposedGeneric_dual_quadraticTwistAt`: both
  properties for `B_t[p]*` over a finite abelian extension.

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

variable {K F Ω : Type*} [Field K] [Field F] [Algebra K F] [IsAbelianGalois K F] [Field Ω]
  [DecidableEq Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] {p : ℕ} [Fact p.Prime]

/-- **Genericity of the quadratic twists `B_t`.** Let `E` be an elliptic curve over a number field
`K` Galois over `ℚ`, let `p > 3` be a prime with `2 [K : ℚ] < p`, and let `Ω` be a separably closed
Galois extension of `K`. Suppose that the image of the Galois action on `E[p]` contains `SL(E[p])`.
Then for every `t ∈ K` with `Ψ₂Sq(t) ≠ 0` and every finite abelian extension `F / K` in `Ω`, the
dual of the Galois action on the `p`-torsion of `B_t = E.quadraticTwistAt t` is, on `Gal(Ω/F)`,
absolutely irreducible and, read as matrices in any basis, decomposed generic. -/
theorem isAbsolutelyIrreducible_and_isDecomposedGeneric_dual_quadraticTwistAt
    [NumberField K] [NumberField F] [IsGalois K Ω] [IsSepClosed Ω] [IsGalois ℚ K]
    (E : WeierstrassCurve K) [E.IsElliptic] (hp : 3 < p) (hpK : 2 * finrank ℚ K < p)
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
  have := E.isElliptic_quadraticTwistAt ht
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨s, hs⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K Ω (E.Ψ₂Sq.eval t)) 2
  have hB :=
    (range_toGeneralLinearGroup_le_range_asGroupHom_torsionGaloisRepresentation_quadraticTwistAt_iff
      E ht hs p).2 hE
  refine ⟨isAbsolutelyIrreducible_dual_torsionGaloisRepresentation_comp_restrictScalarsHom _ hp
    (Nat.cast_ne_zero.2 (NeZero.ne p)) hB, fun b ↦ ?_⟩
  exact
  isDecomposedGeneric_unitsMap_toMatrixAlgEquiv_dual_torsionGaloisRepresentation_restrictScalarsHom
    _ hp hpK hB b

end WeierstrassCurve
