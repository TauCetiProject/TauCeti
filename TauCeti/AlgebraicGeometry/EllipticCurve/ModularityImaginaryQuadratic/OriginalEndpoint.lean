/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.LargeImage
public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.DecomposedGeneric
public import TauCeti.RepresentationTheory.Irreducible.Absolute

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Continuous
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.LinearAlgebra.SpecialLinearGroup
import TauCeti.NumberTheory.GaloisRepresentation.Genericity.LargeImage
import TauCeti.NumberTheory.GaloisRepresentation.Irreducibility.Restriction
import TauCeti.RepresentationTheory.AsGroupHom
import TauCeti.RepresentationTheory.Dual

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

The mod `p` cohomology `H¹(B_t)` is dual to the `p`-torsion `B_t[p]`, and the statements here are
about that dual, `Representation.dual` of `WeierstrassCurve.torsionGaloisRepresentation`, as a
representation of `Gal(Ω/K)` for a separably closed Galois extension `Ω` of `K`, such as an
algebraic closure. The comparison with étale cohomology is not part of this file.

* The image of the action on `B_t[p]` contains `SL(B_t[p])`, by invariance of large image under
  quadratic twists, so the image of the action on the dual contains the special linear group of the
  dual (`Representation.range_toGeneralLinearGroup_le_range_asGroupHom_dual_iff`).
* Since `SL₂(𝔽_p)` is perfect for `p ≥ 5`, that remains true on `Gal(Ω/F)` for every abelian
  extension `F / K`, and gives absolute irreducibility there.
* Decomposed genericity is a property of the matrices of the action in a basis; here it is proved in
  every basis. It comes from the Chebotarev density theorem, applied to a finite Galois extension
  through which the action factors
  (`MonoidHom.isDecomposedGeneric_unitsMap_toMatrixAlgEquiv_comp_of_range_toGeneralLinearGroup_le`).

Quadratic fields and `K(μ₃ₚ)` enter only in the last theorem: the others allow any number field `K`
Galois over `ℚ` with `2 [K : ℚ] < p` and any finite abelian extension `F / K`.

## Main results

* `WeierstrassCurve.isAbsolutelyIrreducible_dual_torsionGaloisRepresentation_comp`: absolute
  irreducibility of `E[p]*` over an abelian extension.
* `WeierstrassCurve.isDecomposedGeneric_dual_torsionGaloisRepresentation_comp`: decomposed
  genericity of `E[p]*` over an abelian extension.
* `WeierstrassCurve.isAbsolutelyIrreducible_and_isDecomposedGeneric_dual_quadraticTwistAt`: both
  properties for `B_t[p]*` over an abelian extension.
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

variable {K F Ω : Type*} [Field K] [Field F] [Algebra K F] [IsAbelianGalois K F] [Field Ω]
  [DecidableEq Ω] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω] {p : ℕ} [Fact p.Prime]

/-- **Absolute irreducibility of `E[p]*` over an abelian extension.** Let `W` be an elliptic curve
over a field `K`, let `p > 3` be a prime invertible in `K`, and let `Ω` be a separably closed
extension of `K`. If the image of the Galois action on `W[p]` contains `SL(W[p])`, the dual of that
action is absolutely irreducible on `Gal(Ω/F)` for every abelian extension `F / K` in `Ω`. -/
theorem isAbsolutelyIrreducible_dual_torsionGaloisRepresentation_comp [IsSepClosed Ω]
    (W : WeierstrassCurve K) [W.IsElliptic] (hp : 3 < p) (hpK : (p : K) ≠ 0)
    (hW : (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p)
        (V := AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ))).range ≤
      (W.torsionGaloisRepresentation Ω p).asGroupHom.range) :
    Representation.IsAbsolutelyIrreducible ((W.torsionGaloisRepresentation Ω p).dual.comp
      (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K))) := by
  obtain ⟨b⟩ := (W⁄Ω).nonempty_basis_torsionBy p
    (by simpa using (algebraMap K Ω).injective.ne hpK)
  have : Finite (AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ)) :=
    (W⁄Ω).toAffine.finite_torsionBy (Int.natCast_ne_zero.2 (NeZero.ne p))
  have : Nontrivial (AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ)) := ⟨b 0, 0, b.ne_zero 0⟩
  have : Group.IsPerfect (SpecialLinearGroup (ZMod p)
      (Dual (ZMod p) (AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ)))) :=
    (SpecialLinearGroup.isPerfect_iff b.dualBasis).2
      ⟨Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard (by rwa [Nat.card_zmod])⟩
  exact
    Representation.isAbsolutelyIrreducible_comp_restrictScalarsHom_of_range_toGeneralLinearGroup_le
      ((Representation.range_toGeneralLinearGroup_le_range_asGroupHom_dual_iff _).2 hW)

section NumberField

variable [NumberField K] [NumberField F] [IsGalois K Ω]

/-- **Decomposed genericity of `E[p]*` over an abelian extension.** Let `W` be an elliptic curve
over a number field `K` Galois over `ℚ`, let `p > 3` be a prime with `2 [K : ℚ] < p`, and let `Ω` be
a Galois extension of `K`, possibly infinite. If the image of the Galois action on the `p`-torsion
`W[p]` of `W(Ω)` contains `SL(W[p])`, then for every finite abelian extension `F / K` in `Ω` the
dual of that action on `Gal(Ω/F)`, read as matrices in any basis `b` of the dual of `W[p]`, is
decomposed generic. -/
theorem isDecomposedGeneric_dual_torsionGaloisRepresentation_comp [IsGalois ℚ K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hp : 3 < p) (hpK : 2 * finrank ℚ K < p)
    (hW : (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p)
        (V := AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ))).range ≤
      (W.torsionGaloisRepresentation Ω p).asGroupHom.range)
    (b : Basis (Fin 2) (ZMod p)
      (Dual (ZMod p) (AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ)))) :
    ((Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
      ((W.torsionGaloisRepresentation Ω p).dual.asGroupHom.comp
        (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K)))).IsDecomposedGeneric := by
  have : Finite (AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ)) :=
    (W⁄Ω).toAffine.finite_torsionBy (Int.natCast_ne_zero.2 (NeZero.ne p))
  have hker : (W.torsionGaloisRepresentation Ω p).ker ≤
      (W.torsionGaloisRepresentation Ω p).dual.asGroupHom.ker := fun σ hσ ↦
    Units.ext (Representation.ker_le_ker_dual _ hσ)
  refine
    MonoidHom.isDecomposedGeneric_unitsMap_toMatrixAlgEquiv_comp_of_range_toGeneralLinearGroup_le b
      (Subgroup.isOpen_mono hker (W.isOpen_ker_torsionGaloisRepresentation (NeZero.ne p)))
      ((Representation.range_toGeneralLinearGroup_le_range_asGroupHom_dual_iff _).2 hW) ?_ ?_
  all_goals rwa [Nat.card_zmod]

/-- **Genericity of the quadratic twists `B_t`.** Let `E` be an elliptic curve over a number field
`K` Galois over `ℚ`, let `p > 3` be a prime with `2 [K : ℚ] < p`, and let `Ω` be a separably closed
Galois extension of `K`. Suppose that the image of the Galois action on `E[p]` contains `SL(E[p])`.
Then for every `t ∈ K` with `Ψ₂Sq(t) ≠ 0` and every finite abelian extension `F / K` in `Ω`, the
dual of the Galois action on the `p`-torsion of `B_t = E.quadraticTwistAt t` is, on `Gal(Ω/F)`,
absolutely irreducible and, read as matrices in any basis, decomposed generic. -/
theorem isAbsolutelyIrreducible_and_isDecomposedGeneric_dual_quadraticTwistAt [IsSepClosed Ω]
    [IsGalois ℚ K]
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
  exact ⟨isAbsolutelyIrreducible_dual_torsionGaloisRepresentation_comp _ hp
      (Nat.cast_ne_zero.2 (NeZero.ne p)) hB,
    isDecomposedGeneric_dual_torsionGaloisRepresentation_comp _ hp hpK hB⟩

omit [IsAbelianGalois K F] in
/-- **Genericity of the original endpoint.** Let `E` be an elliptic curve over a quadratic field
`K`, let `p > 3` be a prime, let `F = K(μ₃ₚ)`, and let `Ω` be a separably closed Galois extension of
`K` containing `F`. Suppose that the image of the Galois action on `E[p]` contains `SL(E[p])`. Then
for every `t ∈ K` with `Ψ₂Sq(t) ≠ 0`, the dual of the Galois action on the `p`-torsion of
`B_t = E.quadraticTwistAt t` is, on `Gal(Ω/F)`, absolutely irreducible and, read as matrices in any
basis, decomposed generic. As `F` contains the `p`-th roots of unity, `Gal(Ω/F)` is also the
absolute Galois group of `F(ζ_p)`. -/
theorem
    isAbsolutelyIrreducible_and_isDecomposedGeneric_dual_quadraticTwistAt_of_isCyclotomicExtension
    [IsSepClosed Ω] [Algebra.IsQuadraticExtension ℚ K] [IsCyclotomicExtension {3 * p} K F]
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

end NumberField

end WeierstrassCurve
