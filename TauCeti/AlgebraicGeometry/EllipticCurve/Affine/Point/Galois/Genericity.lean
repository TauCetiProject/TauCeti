/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.DecomposedGeneric
public import TauCeti.RepresentationTheory.AsGroupHom
public import TauCeti.RepresentationTheory.Irreducible.Absolute

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Continuous
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.LinearAlgebra.SpecialLinearGroup
import TauCeti.NumberTheory.GaloisRepresentation.Genericity.LargeImage
import TauCeti.NumberTheory.GaloisRepresentation.Irreducibility.Restriction
import TauCeti.RepresentationTheory.Dual

/-!
# Genericity of the torsion of an elliptic curve with large image

Let `E` be an elliptic curve over a field `K`, let `p ≥ 5` be a prime invertible in `K`, and let `Ω`
be an extension of `K`. Suppose that the image of the action of `Gal(Ω/K)` on the `p`-torsion `E[p]`
of `E(Ω)` contains `SL(E[p])`. This file proves that, if `Ω` is separably closed, the dual of that
action stays absolutely irreducible on `Gal(Ω/F)` for every abelian extension `F / K` in `Ω`. It
also proves that, if `K` is a number field Galois over `ℚ` with `2 [K : ℚ] < p`, `Ω / K` is Galois
and `F / K` is finite, the dual is decomposed generic on `Gal(Ω/F)`
(`MonoidHom.IsDecomposedGeneric`). These are the conditions on a residual representation in
automorphy lifting theorems. They are stated for the dual, `Representation.dual` of
`WeierstrassCurve.torsionGaloisRepresentation`, because the mod `p` cohomology of `E` is dual to
`E[p]`; the comparison with étale cohomology is not part of this file.

* The image of the action on the dual contains the special linear group of the dual
  (`Representation.range_toGeneralLinearGroup_le_range_asGroupHom_dual_iff`).
* Since `SL₂(𝔽_p)` is perfect for `p ≥ 5`, that remains true on `Gal(Ω/F)` for every abelian
  extension `F / K`, and gives absolute irreducibility there.
* Decomposed genericity is a property of the matrices of the action in a basis; here it is proved in
  every basis. It comes from the Chebotarev density theorem, applied to a finite Galois extension
  through which the action factors
  (`MonoidHom.isDecomposedGeneric_unitsMap_toMatrixAlgEquiv_comp_of_range_toGeneralLinearGroup_le`).

## Main results

In the namespace `WeierstrassCurve`:

* absolute irreducibility of `E[p]*` over an abelian extension:
`isAbsolutelyIrreducible_dual_torsionGaloisRepresentation_comp_restrictScalarsHom`;
* decomposed genericity of `E[p]*` over a finite abelian extension:
`isDecomposedGeneric_matrixHom_dual_torsionGaloisRepresentation_comp_restrictScalarsHom`.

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
theorem isAbsolutelyIrreducible_dual_torsionGaloisRepresentation_comp_restrictScalarsHom
    [IsSepClosed Ω] (W : WeierstrassCurve K) [W.IsElliptic] (hp : 3 < p) (hpK : (p : K) ≠ 0)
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

/-- **Decomposed genericity of `E[p]*` over an abelian extension.** Let `W` be an elliptic curve
over a number field `K` Galois over `ℚ`, let `p > 3` be a prime with `2 [K : ℚ] < p`, and let `Ω` be
a Galois extension of `K`, possibly infinite. If the image of the Galois action on the `p`-torsion
`W[p]` of `W(Ω)` contains `SL(W[p])`, then for every finite abelian extension `F / K` in `Ω` the
dual of that action on `Gal(Ω/F)`, read as matrices in any basis `b` of the dual of `W[p]`, is
decomposed generic. -/
theorem
  isDecomposedGeneric_matrixHom_dual_torsionGaloisRepresentation_comp_restrictScalarsHom
    [NumberField K] [NumberField F] [IsGalois K Ω] [IsGalois ℚ K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hp : 3 < p) (hpK : 2 * finrank ℚ K < p)
    (hW : (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p)
        (V := AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ))).range ≤
      (W.torsionGaloisRepresentation Ω p).asGroupHom.range)
    (b : Basis (Fin 2) (ZMod p)
      (Dual (ZMod p) (AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ)))) :
    (((W.torsionGaloisRepresentation Ω p).dual.matrixHom b).comp
      (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K))).IsDecomposedGeneric := by
  have : Finite (AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (p : ℤ)) :=
    (W⁄Ω).toAffine.finite_torsionBy (Int.natCast_ne_zero.2 (NeZero.ne p))
  have hker : (W.torsionGaloisRepresentation Ω p).ker ≤
      (W.torsionGaloisRepresentation Ω p).dual.asGroupHom.ker := fun σ hσ ↦
    Units.ext (Representation.ker_le_ker_dual _ hσ)
  have hmat : ((W.torsionGaloisRepresentation Ω p).dual.matrixHom b).comp
      (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K)) =
      (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
        ((W.torsionGaloisRepresentation Ω p).dual.asGroupHom.comp
          (AlgEquiv.restrictScalarsHom K : Gal(Ω/F) →* Gal(Ω/K))) :=
    MonoidHom.ext fun _ ↦ Representation.matrixHom_apply _ b _
  rw [hmat]
  refine
    MonoidHom.isDecomposedGeneric_unitsMap_toMatrixAlgEquiv_comp_of_range_toGeneralLinearGroup_le b
      (Subgroup.isOpen_mono hker (W.isOpen_ker_torsionGaloisRepresentation (NeZero.ne p)))
      ((Representation.range_toGeneralLinearGroup_le_range_asGroupHom_dual_iff _).2 hW) ?_ ?_
  all_goals rwa [Nat.card_zmod]

end WeierstrassCurve
