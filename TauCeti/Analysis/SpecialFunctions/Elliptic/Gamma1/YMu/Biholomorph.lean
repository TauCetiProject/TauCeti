/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YMu.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Biholomorph
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.SmoothCurve
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Holomorphic

/-!
# The uniformisation of `Y_μ(N)` is a biholomorphism

Let `N ≥ 4`, and let `Y_μ(N)` be the base of an elliptic curve `Y` representing the multiplicative
level problem over `ℂ`. It is a smooth curve over `ℂ`
(`TauCeti.AlgebraicGeometry.ModuliProblem.smoothOfRelativeDimension_one_structureMap`), so its
complex points form a Riemann surface, with the algebraic uniformizers as charts
(`TauCeti.SchemePointTopology.chartedSpaceOfSmoothCurve`). This file proves that the homeomorphism
`u_μ : Γ₁(N) \ ℍ ≃ₜ Y_μ(N)(ℂ)` sending `z` to the point classifying `(E_z, α_z)`
(`TauCeti.gamma1QuotientHomeomorphYMuPoints`) is a biholomorphism
(`TauCeti.gamma1QuotientBiholomorphYMuPoints`). So a map out of `Y_μ(N)(ℂ)` is holomorphic exactly
when its pullback to `ℍ` along `u_μ` is.

The map `z ↦ u_μ(z)` is an analytic family of complex points, since `z ↦ u₁(z)` is one of `Y₁(N)`
and `Y_μ(N)` is the base change of `Y₁(N)` to `ℂ`. Hence it is holomorphic on `ℍ`, and
`u_μ ∘ u₁⁻¹` is a holomorphic homeomorphism between the Riemann surfaces `Y₁(N)(ℂ)` and
`Y_μ(N)(ℂ)`, so a biholomorphism.

## Main definitions

* `TauCeti.gamma1QuotientBiholomorphYMuPoints`: the uniformisation of `Y_μ(N)` as a biholomorphism
  of Riemann surfaces.

## Main results

* `TauCeti.isAnalyticFamilyAt_gamma1QuotientHomeomorphYMuPoints`: `z ↦ u_μ(z)` is an analytic
  family of points of `Y_μ(N)`.
* `TauCeti.mdifferentiable_gamma1QuotientHomeomorphYMuPoints_mk`: `z ↦ u_μ(z)` is holomorphic.
* `TauCeti.mdifferentiable_comp_gamma1QuotientHomeomorphYMuPoints_mk_iff`: a map out of
  `Y_μ(N)(ℂ)` is holomorphic exactly when its pullback to `ℍ` is.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5, 2.1 and 7.7.
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§1–2.
-/

public noncomputable section

open UpperHalfPlane CongruenceSubgroup CategoryTheory AlgebraicGeometry MulAction

open scoped ContDiff Manifold MatrixGroups TauCeti.SchemePointTopology

namespace TauCeti

open SchemePointTopology AlgebraicGeometry AlgebraicGeometry.ModuliProblem
  AlgebraicGeometry.UniversalTate WeierstrassCurve.UniversalTate

variable {N : ℕ} [NeZero N] (hN : 4 ≤ N) {Y : EllObj (Spec (.of ℂ))}
  (h : (multiplicativeLevel (Spec (.of ℂ)) N).RepresentableBy Y)

/-- **The uniformisation of `Y_μ(N)` is an analytic family of points**: every regular function on
`Y_μ(N)` near `u_μ(z)` is holomorphic in `z`. -/
theorem isAnalyticFamilyAt_gamma1QuotientHomeomorphYMuPoints (z : ℍ) :
    IsAnalyticFamilyAt (fun w : ℂ ↦ gamma1QuotientHomeomorphYMuPoints hN h ⟦ofComplex w⟧)
      (z : ℂ) := by
  have hP := isPullback_multiplicativeLevelToYOne (Complex.isPrimitiveRoot_exp N (NeZero.ne N)) hN h
  rw [← isAnalyticFamilyAt_pointsBaseChangeEquiv_iff hP]
  convert isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints N hN z using 2 with w
  exact Subtype.ext (by
    rw [pointsBaseChangeEquiv_apply_val, gamma1QuotientHomeomorphYMuPoints_val_comp])

variable [SmoothOfRelativeDimension 1 Y.structureMap]

/-- **The uniformisation `ℍ → Y_μ(N)(ℂ)` is holomorphic.** The map sending `z ∈ ℍ` to the point
classifying `(E_z, α_z)` is holomorphic. The smoothness of `Y_μ(N)` that gives the charts is
`TauCeti.AlgebraicGeometry.ModuliProblem.smoothOfRelativeDimension_one_structureMap`. -/
theorem mdifferentiable_gamma1QuotientHomeomorphYMuPoints_mk :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℍ ↦ gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧ := by
  intro z
  -- read on `ℂ` through `UpperHalfPlane.ofComplex`, the family is analytic at `z`
  have hz := ((contMDiffAt_iff_isAnalyticFamilyAt.mpr
    (isAnalyticFamilyAt_gamma1QuotientHomeomorphYMuPoints hN h z)).mdifferentiableAt
      (by simp)).comp z (UpperHalfPlane.mdifferentiable_coe z)
  exact hz.congr_of_eventuallyEq (.of_forall fun z' ↦ by simp [ofComplex_apply])

/-- The comparison `u_μ ∘ u₁⁻¹ : Y₁(N)(ℂ) ≃ₜ Y_μ(N)(ℂ)` of the two uniformisations. -/
private def yOnePointsHomeomorphYMuPoints :
    Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring)) ≃ₜ
      Points (R := ℂ) Y.structureMap :=
  (gamma1QuotientHomeomorphYOnePoints N hN).symm.trans (gamma1QuotientHomeomorphYMuPoints hN h)

omit [SmoothOfRelativeDimension 1 Y.structureMap] in
private theorem yOnePointsHomeomorphYMuPoints_apply (q : orbitRel.Quotient (Gamma1 N) ℍ) :
    yOnePointsHomeomorphYMuPoints hN h (gamma1QuotientHomeomorphYOnePoints N hN q) =
      gamma1QuotientHomeomorphYMuPoints hN h q := by
  rw [yOnePointsHomeomorphYMuPoints, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

/-- The comparison `u_μ ∘ u₁⁻¹` is holomorphic: its pullback to `ℍ` along `u₁` is `u_μ`. -/
private theorem mdifferentiable_yOnePointsHomeomorphYMuPoints :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (yOnePointsHomeomorphYMuPoints hN h) :=
  (mdifferentiable_comp_gamma1QuotientHomeomorphYOnePoints_mk_iff N hN).mp <| by
    simpa only [yOnePointsHomeomorphYMuPoints_apply] using
      mdifferentiable_gamma1QuotientHomeomorphYMuPoints_mk hN h

/-- **The uniformisation of `Y_μ(N)` is a biholomorphism.** For `N ≥ 4`, the bijection
`u_μ : Γ₁(N) \ ℍ ≃ Y_μ(N)(ℂ)`, sending the orbit of `z` to the point classifying `(E_z, α_z)`, is a
biholomorphism between the coarse quotient of the image of `Γ₁(N)` in `PSL(2, ℝ)` and the complex
points of `Y_μ(N)`. -/
def gamma1QuotientBiholomorphYMuPoints :
    orbitRel.Quotient ((Gamma1 N).map sl2zToPSL2R) ℍ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      Points (R := ℂ) Y.structureMap :=
  (gamma1QuotientBiholomorphYOnePoints N hN).trans
    { toEquiv := (yOnePointsHomeomorphYMuPoints hN h).toEquiv
      contMDiff_toFun := (mdifferentiable_yOnePointsHomeomorphYMuPoints hN h).contMDiff
      contMDiff_invFun := (Homeomorph.mdifferentiable_symm _
        (mdifferentiable_yOnePointsHomeomorphYMuPoints hN h)).contMDiff }

/-- The biholomorphism `TauCeti.gamma1QuotientBiholomorphYMuPoints` sends the orbit of `z` to
`u_μ(z)`. -/
@[simp]
theorem gamma1QuotientBiholomorphYMuPoints_mk (z : ℍ) :
    gamma1QuotientBiholomorphYMuPoints hN h (Quotient.mk _ z) =
      gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧ := by
  rw [gamma1QuotientBiholomorphYMuPoints, Diffeomorph.coe_trans, Function.comp_apply,
    gamma1QuotientBiholomorphYOnePoints_mk]
  -- the second factor of the composite is `u_μ ∘ u₁⁻¹` by definition
  exact yOnePointsHomeomorphYMuPoints_apply hN h ⟦z⟧

/-- The inverse of `TauCeti.gamma1QuotientBiholomorphYMuPoints` is the inverse of the homeomorphism
`TauCeti.gamma1QuotientHomeomorphYMuPoints`, read on the coarse quotient of the image of `Γ₁(N)` in
`PSL(2, ℝ)`. -/
@[simp]
theorem gamma1QuotientBiholomorphYMuPoints_symm_apply (x : Points (R := ℂ) Y.structureMap) :
    (gamma1QuotientBiholomorphYMuPoints hN h).symm x =
      (Gamma1 N).orbitRelQuotientHomeomorphMap sl2zToPSL2R_smul
        ((gamma1QuotientHomeomorphYMuPoints hN h).symm x) :=
  -- the inverse is `u₁⁻¹` after `u₁ ∘ u_μ⁻¹` by definition
  (gamma1QuotientBiholomorphYOnePoints_symm_apply N hN _).trans
    (congrArg _ ((gamma1QuotientHomeomorphYOnePoints N hN).symm_apply_apply _))

/-- **Holomorphic maps on `Y_μ(N)(ℂ)` are holomorphic maps on `ℍ`.** For `N ≥ 4`, a map `f` from the
complex points of `Y_μ(N)` to a complex manifold is holomorphic exactly when its pullback
`z ↦ f(u_μ(z))` along the uniformisation is holomorphic on `ℍ`. -/
theorem mdifferentiable_comp_gamma1QuotientHomeomorphYMuPoints_mk_iff
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℂ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {f : Points (R := ℂ) Y.structureMap → M'} :
    MDifferentiable 𝓘(ℂ) I' (fun z : ℍ ↦ f (gamma1QuotientHomeomorphYMuPoints hN h ⟦z⟧)) ↔
      MDifferentiable 𝓘(ℂ) I' f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦
    hf.comp (mdifferentiable_gamma1QuotientHomeomorphYMuPoints_mk hN h)⟩
  -- `f` is holomorphic after `e = u_μ ∘ u₁⁻¹`, and `f = (f ∘ e) ∘ e⁻¹`
  let e := yOnePointsHomeomorphYMuPoints hN h
  have hfe : MDifferentiable 𝓘(ℂ) I' (f ∘ e) :=
    (mdifferentiable_comp_gamma1QuotientHomeomorphYOnePoints_mk_iff N hN).mp <| by
      simpa only [Function.comp_apply, e, yOnePointsHomeomorphYMuPoints_apply] using hf
  simpa [Function.comp_def] using
    hfe.comp (e.mdifferentiable_symm (mdifferentiable_yOnePointsHomeomorphYMuPoints hN h))

end TauCeti
