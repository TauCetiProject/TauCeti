/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.ModularInvariant
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Holomorphic
import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation

/-!
# The uniformisation of `Y₁(N)` is a homeomorphism

For `N ≥ 4`, sending `z ∈ ℍ` to the point `u₁(z) = (E_z, 1 / N)` of the fine moduli scheme
`Y₁(N)`, where `E_z = ℂ / (ℤ z + ℤ)`, induces a bijection `Γ₁(N) \ ℍ ≃ Y₁(N)(ℂ)`
(`TauCeti.gamma1QuotientEquivYOnePoints`), which is continuous for the topology of complex points
(`TauCeti.continuous_gamma1QuotientEquivYOnePoints`). This file shows that it is a homeomorphism
(`TauCeti.gamma1QuotientHomeomorphYOnePoints`).

It suffices that `u₁` is proper. The `j`-invariant of the universal Tate normal form pulls back to
a regular function `j_Y` on `Y₁(N)`, whose values are continuous on `Y₁(N)(ℂ)`, and
`j_Y(u₁(z)) = j(z)` (`TauCeti.sectionValue_gamma1QuotientEquivYOnePoints_mk_j`). Indeed `u₁(z)`
lies over the Tate normal form of `(E_z, 1 / N)`
(`TauCeti.gamma1QuotientEquivYOnePoints_mk_comp_yOneι`), which has the `j`-invariant of the
Weierstrass model of `E_z` (`TauCeti.PointedWeierstrassCurve.j_tateNormalForm`), and that is
`j(z)` (`UpperHalfPlane.weierstrassCurve_j_periodPair`). The modular invariant is proper on
`Γ₁(N) \ ℍ` (`Subgroup.isProperMap_jQuotient`): the identification of `Γ₁(N) \ ℍ` with the coarse
quotient by the image of `Γ₁(N)` in `PSL(2, ℝ)` (`Subgroup.orbitRelQuotientHomeomorphMap`)
transfers to it the properness of `j` on that quotient, whose compactification is compact. Since
`Y₁(N)(ℂ)` is Hausdorff, as `Y₁(N)` is separated, `u₁` is proper, hence closed.

The holomorphic charts of `Y₁(N)(ℂ)`, for which `u₁` is a biholomorphism, are not constructed
here.

## Main definitions

* `TauCeti.gamma1QuotientHomeomorphYOnePoints`: for `N ≥ 4`, the uniformisation
  `Γ₁(N) \ ℍ ≃ₜ Y₁(N)(ℂ)` as a homeomorphism.

## Main results

* `TauCeti.sectionValue_gamma1QuotientEquivYOnePoints_mk_j`: the pullback to `Y₁(N)` of the
  `j`-invariant of the universal Tate normal form takes the value `j(z)` at `u₁(z)`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5, 2.1 and 7.7.
-/

public section

open UpperHalfPlane CongruenceSubgroup CategoryTheory AlgebraicGeometry MulAction
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

namespace TauCeti

open SchemePointTopology AlgebraicGeometry.UniversalTate WeierstrassCurve.UniversalTate

variable (N : ℕ)

/-- **The `j`-invariant of `u₁(z)` is `j(z)`.** For `N ≥ 4`, the pullback to `Y₁(N)` of the
`j`-invariant of the universal Tate normal form, a regular function on `Y₁(N)`, takes the value
`j(z)` at `u₁(z) = (E_z, 1 / N)`, the underlying point of
`TauCeti.gamma1QuotientHomeomorphYOnePoints N hN ⟦z⟧`. So the uniformisation identifies the
fibres of the two `j`-maps. -/
theorem sectionValue_gamma1QuotientEquivYOnePoints_mk_j (hN : 4 ≤ N) (z : ℍ) :
    (gamma1QuotientEquivYOnePoints N hN ⟦z⟧).sectionValue
      ((yOneι N).app ⊤ ((Scheme.ΓSpecIso (.of (ULift.{0} Ring))).inv curveULift.j)) =
      TauCeti.ModularForm.j z := by
  have : NeZero N := ⟨by omega⟩
  have := ((PointedWeierstrassCurve.mem_exactOrder_iff _).1
    (pointedWeierstrassCurve_mem_exactOrder (N := N) z)).1
  have := (⟨PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z)⟩ :
      WeierstrassCurve.IsElliptic _)
  -- the value is the `j`-invariant of the Tate normal form of `(E_z, 1 / N)`
  rw [← Scheme.Hom.sectionValue_comp, gamma1QuotientEquivYOnePoints_mk_comp_yOneι,
    Scheme.Hom.sectionValue_specMap, Iso.inv_hom_id_apply, CommRingCat.ofHom_apply,
    ← WeierstrassCurve.map_j]
  simp_rw [map_liftULift]
  -- which is that of the Weierstrass model of `E_z`
  rw [PointedWeierstrassCurve.j_tateNormalForm]
  simp_rw [pointedWeierstrassCurve_curve]
  exact weierstrassCurve_j_periodPair z

/-- The uniformisation of `Y₁(N)` is a proper map. -/
private theorem isProperMap_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N) :
    IsProperMap fun q : orbitRel.Quotient (Gamma1 N) ℍ ↦
      (⟨gamma1QuotientEquivYOnePoints N hN q, specZIsTerminal.hom_ext _ _⟩ :
        Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) := by
  have : NeZero N := ⟨by omega⟩
  refine isProperMap_of_comp_of_t2 (continuous_gamma1QuotientEquivYOnePoints N hN)
    (continuous_iff_continuousAt.2 fun _ ↦ continuousAt_sectionValue
      ((yOneι N).app ⊤ ((Scheme.ΓSpecIso (.of (ULift.{0} Ring))).inv curveULift.j)) (by simp)) ?_
  convert (Gamma1 N).isProperMap_jQuotient using 1
  funext q
  induction q using Quotient.inductionOn with
  | h z =>
    rw [Function.comp_apply, Subgroup.jQuotient_mk]
    exact sectionValue_gamma1QuotientEquivYOnePoints_mk_j N hN z

/-- The uniformisation of `Y₁(N)` followed by the identification of the morphisms
`Spec ℂ ⟶ Y₁(N)` with the complex points of `Y₁(N)` over `ℤ`. -/
private theorem coe_gamma1QuotientEquivYOnePoints_trans (hN : 4 ≤ N) :
    ⇑((gamma1QuotientEquivYOnePoints N hN).trans
      (Equiv.subtypeUnivEquiv fun _ ↦ specZIsTerminal.hom_ext _ _).symm) =
      fun q : orbitRel.Quotient (Gamma1 N) ℍ ↦
        (⟨gamma1QuotientEquivYOnePoints N hN q, specZIsTerminal.hom_ext _ _⟩ :
          Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) := by
  funext q
  rw [Equiv.trans_apply, Equiv.subtypeUnivEquiv_symm_apply]

/-- **The uniformisation of `Y₁(N)` is a homeomorphism.** For `N ≥ 4`, the bijection
`u₁ : Γ₁(N) \ ℍ ≃ Y₁(N)(ℂ)`, sending the orbit of `z` to the point `(E_z, 1 / N)`, is a
homeomorphism for the topology of complex points (`TauCeti.SchemePointTopology.topology`). Here
`Y₁(N)` is a scheme over `ℤ` through `Spec ℤ[A, B][Δ⁻¹]`. -/
noncomputable def gamma1QuotientHomeomorphYOnePoints (hN : 4 ≤ N) :
    orbitRel.Quotient (Gamma1 N) ℍ ≃ₜ
      Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring)) :=
  Equiv.toHomeomorphOfContinuousClosed
    ((gamma1QuotientEquivYOnePoints N hN).trans
      (Equiv.subtypeUnivEquiv fun _ ↦ specZIsTerminal.hom_ext _ _).symm)
    (by
      rw [coe_gamma1QuotientEquivYOnePoints_trans]
      exact continuous_gamma1QuotientEquivYOnePoints N hN)
    (by
      rw [coe_gamma1QuotientEquivYOnePoints_trans]
      exact (isProperMap_gamma1QuotientEquivYOnePoints N hN).isClosedMap)

/-- The homeomorphism `TauCeti.gamma1QuotientHomeomorphYOnePoints` is the uniformisation
`TauCeti.gamma1QuotientEquivYOnePoints`. -/
@[simp]
theorem gamma1QuotientHomeomorphYOnePoints_apply_val (hN : 4 ≤ N)
    (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    (gamma1QuotientHomeomorphYOnePoints N hN q).val = gamma1QuotientEquivYOnePoints N hN q := by
  rw [gamma1QuotientHomeomorphYOnePoints, Equiv.toHomeomorphOfContinuousClosed_apply,
    Equiv.trans_apply, Equiv.subtypeUnivEquiv_symm_apply]

/-- The inverse of the homeomorphism `TauCeti.gamma1QuotientHomeomorphYOnePoints` is the inverse
of the uniformisation `TauCeti.gamma1QuotientEquivYOnePoints`. -/
@[simp]
theorem gamma1QuotientHomeomorphYOnePoints_symm_apply (hN : 4 ≤ N)
    (x : Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) :
    (gamma1QuotientHomeomorphYOnePoints N hN).symm x =
      (gamma1QuotientEquivYOnePoints N hN).symm x.val := by
  rw [gamma1QuotientHomeomorphYOnePoints, Equiv.toHomeomorphOfContinuousClosed_symm_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.subtypeUnivEquiv_apply]

end TauCeti
