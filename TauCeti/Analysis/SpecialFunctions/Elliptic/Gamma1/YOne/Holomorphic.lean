/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Subscheme

/-!
# The uniformisation of `Y₁(N)` is holomorphic

For `N ≥ 4`, sending `z ∈ ℍ` to the point `u₁(z) = (E_z, 1 / N)` of the fine moduli scheme
`Y₁(N)`, where `E_z = ℂ / (ℤ z + ℤ)`, induces a bijection `Γ₁(N) \ ℍ ≃ Y₁(N)(ℂ)`
(`TauCeti.gamma1QuotientEquivYOnePoints`). This file proves that `u₁` is holomorphic: read on
`ℂ` through `UpperHalfPlane.ofComplex`, it is an analytic family of complex points of `Y₁(N)`
at every point of `ℍ`, so every regular function on an open neighbourhood of `u₁(z)` has
holomorphic values along it near `z` (`TauCeti.SchemePointTopology.IsAnalyticFamilyAt`).

The scheme `Y₁(N)` is a locally closed subscheme of the plane `Spec ℤ[A, B][Δ⁻¹]` of elliptic
Tate normal forms, so it suffices that its coordinates are holomorphic along `u₁`
(`TauCeti.SchemePointTopology.isAnalyticFamilyAt_map_iff`). The coordinates `A` and `B` of
`u₁(z)` are the Tate normal form coefficients `(a(z), b(z))` of `(E_z, 1 / N)`. They are
rational functions of `g₂`, `g₃` and the division values `℘(1 / N)` and `℘'(1 / N)` of the
lattice `ℤ z + ℤ`, hence holomorphic
(`UpperHalfPlane.mdifferentiable_fst_tateNormalFormCoeffs_pointedWeierstrassCurve`). Every
element of `ℤ[A, B][Δ⁻¹]` is a polynomial in `A` and `B` divided by a power of the
discriminant, which does not vanish, so its values are holomorphic too
(`WeierstrassCurve.UniversalTate.analyticAt_lift`).

Consequently a regular function on `Y₁(N)` pulls back along `u₁` to a holomorphic function on
`ℍ`, which is `Γ₁(N)`-invariant since `u₁` factors through `Γ₁(N) \ ℍ`, and `u₁` is continuous
for the topology of `Y₁(N)(ℂ)` defined by the values of regular functions. The charts of
`Y₁(N)(ℂ)` and the inverse of `u₁` are not constructed here.

## Main results

* `WeierstrassCurve.UniversalTate.analyticAt_lift`: the classifying homomorphism
  `ℤ[A, B][Δ⁻¹] →+* 𝕜` of an analytic family of elliptic Tate normal forms has analytic values.
* `TauCeti.isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints`: `u₁` is holomorphic at every point
  of `ℍ`.
* `TauCeti.mdifferentiableAt_sectionValue_gamma1QuotientEquivYOnePoints` and
  `TauCeti.mdifferentiable_sectionValue_gamma1QuotientEquivYOnePoints`: regular functions on
  `Y₁(N)` pull back along `u₁` to holomorphic functions on `ℍ`.
* `TauCeti.continuous_gamma1QuotientEquivYOnePoints`: `u₁` is continuous for the topology of
  complex points defined by the values of regular functions.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5 and 7.7.
-/

public section

open UpperHalfPlane CongruenceSubgroup CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Manifold

namespace WeierstrassCurve.UniversalTate

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **The coordinates of an analytic family of Tate normal forms.** If `a` and `b` are analytic
at `z` and every curve `Y² + a(w)XY + b(w)Y = X³ + b(w)X²` is elliptic, then the value at every
`x ∈ ℤ[A, B][Δ⁻¹]` of the classifying homomorphism of the curve at `w` is analytic at `z`: it is
a polynomial in `a(w)` and `b(w)` divided by a power of the discriminant. -/
theorem analyticAt_lift {a b : E → 𝕜} {z : E} (ha : AnalyticAt 𝕜 a z) (hb : AnalyticAt 𝕜 b z)
    (h : ∀ w, IsUnit (tateNormalForm (a w) (b w)).Δ) (x : Ring) :
    AnalyticAt 𝕜 (fun w ↦ lift (h w) x) z := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj polyCurve.Δ x
  have hv : ∀ i, AnalyticAt 𝕜 (fun w ↦ ![a w, b w] i) z := Fin.forall_fin_two.mpr ⟨ha, hb⟩
  -- the classifying homomorphism substitutes `a(w)` and `b(w)` into polynomials
  have hlift (w : E) (q : MvPolynomial (Fin 2) ℤ) :
      lift (h w) (algebraMap _ Ring q) = MvPolynomial.aeval ![a w, b w] q := by
    rw [lift_algebraMap, MvPolynomial.aeval_def, algebraMap_int_eq, MvPolynomial.coe_eval₂Hom]
  have hΔ (w : E) : MvPolynomial.aeval ![a w, b w] polyCurve.Δ ≠ 0 := by
    rw [← hlift]
    exact ((IsLocalization.Away.algebraMap_isUnit polyCurve.Δ).map (lift (h w))).ne_zero
  have hx : (fun w ↦ lift (h w) x) = fun w ↦
      MvPolynomial.aeval ![a w, b w] p / MvPolynomial.aeval ![a w, b w] polyCurve.Δ ^ n := by
    funext w
    rw [eq_div_iff (pow_ne_zero n (hΔ w)), ← hlift, ← hlift, ← map_pow, ← map_mul, hp]
  rw [hx]
  exact (AnalyticAt.aeval_mvPolynomial hv p).div ((AnalyticAt.aeval_mvPolynomial hv _).pow n)
    (pow_ne_zero n (hΔ z))

end WeierstrassCurve.UniversalTate

namespace TauCeti

open SchemePointTopology AlgebraicGeometry.UniversalTate WeierstrassCurve.UniversalTate

variable (N : ℕ)

/-- **The uniformisation of `Y₁(N)` is holomorphic.** For `N ≥ 4`, the family of complex points
`u₁(z) = (E_z, 1 / N)` of `Y₁(N)`, read on `ℂ` through `UpperHalfPlane.ofComplex`, is analytic at
every point of `ℍ`: every regular function on an open neighbourhood of `u₁(z)` has holomorphic
values along it near `z`. Here `Y₁(N)` is a scheme over `ℤ` through `Spec ℤ[A, B][Δ⁻¹]`. -/
theorem isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N) (z : ℍ) :
    IsAnalyticFamilyAt (f := yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))
      (fun w : ℂ ↦ ⟨gamma1QuotientEquivYOnePoints N hN ⟦ofComplex w⟧,
        specZIsTerminal.hom_ext _ _⟩) (z : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  have hc (y : ℍ) := PointedWeierstrassCurve.isUnit_Δ_of_mem_tateNormalFormExactOrder
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hN y)
  rw [← isAnalyticFamilyAt_map_iff (yOneι N) rfl]
  -- the image in `Spec ℤ[A, B][Δ⁻¹]` is the family of classifying homomorphisms
  have key (w : ℂ) : SchemePointTopology.map (yOneι N) rfl
      (⟨gamma1QuotientEquivYOnePoints N hN ⟦ofComplex w⟧, specZIsTerminal.hom_ext _ _⟩ :
        Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) =
      Spec.homEquivAlgHom.symm
        { liftULift (hc (ofComplex w)) with commutes' := fun r ↦ by simp } := by
    refine Subtype.ext ?_
    rw [map_val, Spec.homEquivAlgHom_symm_apply_val,
      ← (yOnePointsEquiv ℂ N).symm_apply_apply (gamma1QuotientEquivYOnePoints N hN _),
      yOnePointsEquiv_gamma1QuotientEquivYOnePoints_mk, yOnePointsEquiv_symm_comp_yOneι]
  simp only [key]
  refine isAnalyticFamilyAt_homEquivAlgHom_symm_iff.2 fun x ↦ ?_
  simpa only [AlgHom.coe_mk, liftULift_apply] using analyticAt_lift
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      mdifferentiable_fst_tateNormalFormCoeffs_pointedWeierstrassCurve z.im_pos)
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      mdifferentiable_snd_tateNormalFormCoeffs_pointedWeierstrassCurve z.im_pos)
    (fun w ↦ hc (ofComplex w)) x.down

/-- **Regular functions pull back to holomorphic functions.** If `s` is a regular function on an
open `U` of `Y₁(N)` containing `u₁(z)`, then `z' ↦ s(u₁(z'))` is holomorphic at `z`. -/
theorem mdifferentiableAt_sectionValue_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N) {z : ℍ}
    {U : (yOne.{0} N).Opens} (hz : gamma1QuotientEquivYOnePoints N hN ⟦z⟧ (closedPoint ℂ) ∈ U)
    (s : Γ(yOne.{0} N, U)) :
    MDiffAt (fun z' ↦ (gamma1QuotientEquivYOnePoints N hN ⟦z'⟧).sectionValue s) z := by
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  refine (isAnalyticFamilyAt_iff.1
    (isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints N hN z) U ?_ s).differentiableAt
  simpa only [ofComplex_apply] using hz

/-- **Regular functions on `Y₁(N)` are holomorphic functions on `ℍ`.** For `N ≥ 4`, a regular
function `s` on `Y₁(N)` pulls back along the uniformisation to the holomorphic function
`z ↦ s(u₁(z))` on `ℍ`, which is `Γ₁(N)`-invariant. -/
theorem mdifferentiable_sectionValue_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N)
    (s : Γ(yOne.{0} N, ⊤)) :
    MDiff fun z ↦ (gamma1QuotientEquivYOnePoints N hN ⟦z⟧).sectionValue s :=
  fun _ ↦ mdifferentiableAt_sectionValue_gamma1QuotientEquivYOnePoints N hN trivial s

open scoped SchemePointTopology in
/-- **The uniformisation of `Y₁(N)` is continuous.** For `N ≥ 4`, the bijection
`Γ₁(N) \ ℍ ≃ Y₁(N)(ℂ)` is continuous for the topology of complex points defined by the values
of regular functions (`TauCeti.SchemePointTopology.topology`). -/
theorem continuous_gamma1QuotientEquivYOnePoints (hN : 4 ≤ N) :
    Continuous fun q : MulAction.orbitRel.Quotient (Gamma1 N) ℍ ↦
      (⟨gamma1QuotientEquivYOnePoints N hN q, specZIsTerminal.hom_ext _ _⟩ :
        Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) := by
  have h : Continuous fun z : ℍ ↦
      (⟨gamma1QuotientEquivYOnePoints N hN ⟦z⟧, specZIsTerminal.hom_ext _ _⟩ :
        Points (R := ℂ) (yOneι.{0} N ≫ Spec.algebraMap ℤ (ULift.{0} Ring))) :=
    continuous_iff_continuousAt.2 fun z ↦ by
      simpa only [Function.comp_def, ofComplex_apply] using
        (isAnalyticFamilyAt_gamma1QuotientEquivYOnePoints N hN z).continuousAt.comp
          (x := z) UpperHalfPlane.continuous_coe.continuousAt
  exact isQuotientMap_quotient_mk'.continuous_iff.2 h

end TauCeti
