/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.ModularInvariant
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ExactOrder
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Holomorphic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation

/-!
# The uniformisation of `Y₁(N)` is a homeomorphism

For `N ≥ 4`, sending `z ∈ ℍ` to the point `u₁(z) = (E_z, 1 / N)` of the fine moduli scheme
`Y₁(N)`, where `E_z = ℂ / (ℤ z + ℤ)`, induces a bijection `Γ₁(N) \ ℍ ≃ Y₁(N)(ℂ)`
(`TauCeti.gamma1QuotientEquivYOnePoints`), which is continuous for the topology of complex points
(`TauCeti.continuous_gamma1QuotientEquivYOnePoints`). This file shows that it is a homeomorphism
(`TauCeti.gamma1QuotientHomeomorphYOnePoints`).

It suffices that `u₁` is proper. The `j`-invariant of the universal Tate normal form is a regular
function on `Y₁(N)`, so its value `j_Y` at complex points is continuous, and `j_Y(u₁(z)) = j(z)`:
`u₁(z)` classifies the Tate normal form of `(E_z, 1 / N)`, which is a change of variables of the
Weierstrass model of `E_z`, whose `j`-invariant is `j(z)`
(`UpperHalfPlane.weierstrassCurve_j_periodPair`). The modular invariant is proper on `Γ₁(N) \ ℍ`
(`Subgroup.isProperMap_jQuotient_comp_map_of_le`), and `Y₁(N)(ℂ)` is Hausdorff since `Y₁(N)` is
separated, so `u₁` is proper, hence closed.

The holomorphic charts of `Y₁(N)(ℂ)`, for which `u₁` is a biholomorphism, are not constructed
here.

## Main definitions

* `TauCeti.gamma1QuotientHomeomorphYOnePoints`: for `N ≥ 4`, the uniformisation
  `Γ₁(N) \ ℍ ≃ₜ Y₁(N)(ℂ)` as a homeomorphism.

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

/-- The value at a complex point of `Y₁(N)` of the `j`-invariant of the universal Tate normal
form. -/
private noncomputable def jValue
    (x : Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) : ℂ :=
  (SchemePointTopology.affineHomeomorph (ULift.{0} Ring)).symm (map (yOneι N) rfl x)
    curveULift.j

private theorem continuous_jValue : Continuous (jValue N) :=
  (PointTopology.continuous_eval _).comp
    ((SchemePointTopology.affineHomeomorph _).symm.continuous.comp (continuous_map _ _))

/-- The `j`-invariant of `u₁(z)` is `j(z)`. -/
private theorem jValue_gamma1QuotientEquivYOnePoints_mk (hN : 4 ≤ N) (z : ℍ) :
    jValue N ⟨gamma1QuotientEquivYOnePoints N hN ⟦z⟧, specZIsTerminal.hom_ext _ _⟩ =
      TauCeti.ModularForm.j z := by
  have : NeZero N := ⟨by omega⟩
  have hc := PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN z)
  -- the classified Tate normal form is a change of variables of the Weierstrass model of `E_z`
  have hord := ((PointedWeierstrassCurve.mem_exactOrder_iff _).1
    (pointedWeierstrassCurve_mem_exactOrder (N := N) z)).2
  obtain ⟨hb, C, hC⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm
    (z.pointedWeierstrassCurve N) (nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by omega))
    (nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by omega))
  have hW : curveULift.map (liftULift hc) = C • z.periodPair.weierstrassCurve := by
    rw [map_liftULift, ← PointedWeierstrassCurve.tateNormalForm_curve _ hb, ← hC,
      PointedWeierstrassCurve.smul_curve, pointedWeierstrassCurve_curve]
  rw [jValue, map_yOneι_gamma1QuotientEquivYOnePoints_mk N hN z hc,
    SchemePointTopology.affineHomeomorph_symm_apply, Equiv.apply_symm_apply]
  simp only [AlgHom.coe_mk]
  rw [← WeierstrassCurve.map_j, ← weierstrassCurve_j_periodPair,
    ← WeierstrassCurve.variableChange_j z.periodPair.weierstrassCurve C]
  -- the `j`-invariants agree since the curves do
  have hj (W : WeierstrassCurve ℂ) [W.IsElliptic] (h : W = C • z.periodPair.weierstrassCurve) :
      W.j = (C • z.periodPair.weierstrassCurve).j := by
    subst h
    rfl
  exact hj _ hW

/-- The uniformisation of `Y₁(N)` is a proper map. -/
private theorem isProperMap_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N) :
    IsProperMap fun q : orbitRel.Quotient (Gamma1 N) ℍ ↦
      (⟨gamma1QuotientEquivYOnePoints N hN q, specZIsTerminal.hom_ext _ _⟩ :
        Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) := by
  have : NeZero N := ⟨by omega⟩
  refine isProperMap_of_comp_of_t2 (continuous_gamma1QuotientEquivYOnePoints N hN)
    (continuous_jValue N) ?_
  convert (Gamma1 N).isProperMap_jQuotient_comp_map_of_le.comp
    (Gamma1 N).quotientHomeomorphQuotientMap.isProperMap using 1
  funext q
  induction q using Quotient.inductionOn with
  | h z =>
    simp only [Function.comp_apply, Subgroup.quotientHomeomorphQuotientMap_mk,
      Setoid.map_of_le_mk, ModularGroup.jQuotient_mk]
    exact jValue_gamma1QuotientEquivYOnePoints_mk N hN z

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
    (continuous_gamma1QuotientEquivYOnePoints N hN)
    (isProperMap_gamma1QuotientEquivYOnePoints N hN).isClosedMap

/-- The homeomorphism `TauCeti.gamma1QuotientHomeomorphYOnePoints` is the uniformisation
`TauCeti.gamma1QuotientEquivYOnePoints`. -/
@[simp]
theorem gamma1QuotientHomeomorphYOnePoints_apply_val (hN : 4 ≤ N)
    (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    (gamma1QuotientHomeomorphYOnePoints N hN q).val = gamma1QuotientEquivYOnePoints N hN q :=
  (rfl)

/-- The inverse of the homeomorphism `TauCeti.gamma1QuotientHomeomorphYOnePoints` is the inverse
of the uniformisation `TauCeti.gamma1QuotientEquivYOnePoints`. -/
@[simp]
theorem gamma1QuotientHomeomorphYOnePoints_symm_apply (hN : 4 ≤ N)
    (x : Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) :
    (gamma1QuotientHomeomorphYOnePoints N hN).symm x =
      (gamma1QuotientEquivYOnePoints N hN).symm x.val :=
  (rfl)

end TauCeti
