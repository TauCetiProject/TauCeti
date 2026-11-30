/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Series
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Parameter
public import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# Chord addition of parametrized affine points

This file establishes the binary comparison between the affine group law of
`WeierstrassCurve.fracCurve W σ KK` (over a field `KK` on which `MvPowerSeries σ O` acts
faithfully) and the formal addition series `WeierstrassCurve.formalAdd W`: whenever a substitution
separates two parameters `q₁` and `q₂`, their parametrized points satisfy
`θ(q₁) + θ(q₂) = θ(F(q₁, q₂))`.

Separating this comparison from `FormalGroup/Add/Assoc.lean` allows downstream consumers such as
`FormalGroup/InvariantDifferential.lean` and `Scheme/Addition/FormalPoint.lean` to use
`thetaPoint_add_of_subst_separates` without importing the universal associativity proof.

## Main statements

* `WeierstrassCurve.thetaPoint_add_of_subst_separates`: the chord addition of parametrized points,
  `θ(q₁) + θ(q₂) = θ(F(q₁, q₂))` on `WeierstrassCurve.fracCurve W σ KK`, whenever a substitution
  separates `q₁` from `q₂`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.1.

## Provenance

Adapted from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0) at commit
`66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`,
`EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean`, sections `Domain` and `Assembly`,
declarations `thetaPoint_add` and `pair_intercept_ne_zero_of_ne`.

Two of those are proved differently here, because this repository already has the content in a
more usable form. `pair_intercept_ne_zero_of_ne` collapses the cross combination with the single
rewrite `subst_pair_formalIntercept_mul_sub` where the source combines its two intercept readings
by hand; and Stoll's `hA` step inside `thetaPoint_add` argues through the constant coefficient,
whereas `subst_pair_thirdRootDenom_mul` already exhibits an explicit inverse.

The source's `wSeries` and `vSeries` are `formalW` and `formalU` here, continuing the renaming
this repository applies to that development.

The source's `interceptSeries_ne_zero` and `X_pair_intercept_ne_zero` have no counterpart. The
source needs them only because it supplies the nonvanishing intercept two different ways, an
elementary one at a pair of distinct variables and `pair_intercept_ne_zero_of_ne` elsewhere; here
`pair_intercept_ne_zero_of_ne` covers the variable pairs too, so `thetaPoint_add_of_ne` serves
all chord additions.

The statement is adapted rather than transcribed, because this repository states the `w`-equation
differently. Stoll carries a second copy of the equation as a private `def mvWStepAt` and phrases
the fixed-point property as `subst_wSeries_fix`; here `wEquationRHS` is already stated over an
arbitrary algebra, so reading it in `KK` *is* that definition, and `subst_formalW_wEquation`
supplies the fixed-point property. Stoll's proof is `congrArg` followed by unfolding `mvWStepAt`;
the corresponding step here has to move the coefficients across the base change instead, which is
what `fracCurve` in the statement records.
-/

public section

namespace WeierstrassCurve

open MvPowerSeries

variable {O : Type*} [CommRing O]
variable (W : WeierstrassCurve O) {σ : Type*} {KK : Type*} [Field KK]
  [Algebra (MvPowerSeries σ O) KK] [FaithfulSMul (MvPowerSeries σ O) KK]

variable [DecidableEq KK] in
/-- The sum of the parametrized points `θ(q₁)` and `θ(q₂)` is the point with affine coordinates
`(T / w(T), (1 - a₁ T - a₃ w(T)) / w(T))`, where `T` is the third root of the chord. -/
private theorem thetaPoint_add_eq_some (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0)
    (hx : q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) ≠ 0)
    {Tp : MvPowerSeries σ O} (hTp : Tp = subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :
    ∃ h₃ : (fracCurve W σ KK).toAffine.Nonsingular
      (algebraMap (MvPowerSeries σ O) KK Tp /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W)))
      ((1 - (fracCurve W σ KK).a₁ * algebraMap (MvPowerSeries σ O) KK Tp -
        (fracCurve W σ KK).a₃ *
          algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W))) /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W))),
      W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = Affine.Point.some _ _ h₃ := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  classical
  set ρ := algebraMap (MvPowerSeries σ O) KK
  have hinj : Function.Injective ρ := FaithfulSMul.algebraMap_injective (MvPowerSeries σ O) KK
  set Λp := subst (pairSubstitution q₁ q₂) (formalSlope W)
  set Np := subst (pairSubstitution q₁ q₂) (formalIntercept W)
  subst hTp
  set Tp := subst (pairSubstitution q₁ q₂) (formalThirdRoot W)
  set w₁ := PowerSeries.subst q₁ (formalW W)
  set w₂ := PowerSeries.subst q₂ (formalW W)
  set wT := PowerSeries.subst Tp (formalW W)
  -- the chord identities, read in `KK`
  have hslope : ρ Λp * (ρ q₂ - ρ q₁) = ρ w₂ - ρ w₁ := by
    rw [← map_sub, ← map_sub, ← map_mul]
    exact congrArg ρ (subst_pair_formalSlope_mul W h₁ h₂)
  have hNint : ρ Np = ρ w₁ - ρ Λp * ρ q₁ := by
    rw [← map_mul, ← map_sub]
    exact congrArg ρ (subst_pair_formalIntercept_eq_inl W h₁ h₂)
  have hwTeq : ρ wT = ρ Λp * ρ Tp + ρ Np := by
    have h := congrArg ρ (subst_pair_formalThirdRoot_formalW W h₁ h₂)
    simp only [map_add, map_mul] at h
    exact h
  have hT₃ : (1 + (fracCurve W σ KK).a₂ * ρ Λp + (fracCurve W σ KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ KK).a₆ * ρ Λp ^ 3) * (ρ Tp + ρ q₁ + ρ q₂) =
      -((fracCurve W σ KK).a₁ * ρ Λp + (fracCurve W σ KK).a₂ * ρ Np +
        (fracCurve W σ KK).a₃ * ρ Λp ^ 2 + 2 * (fracCurve W σ KK).a₄ * ρ Λp * ρ Np +
        3 * (fracCurve W σ KK).a₆ * ρ Λp ^ 2 * ρ Np) := by
    have h := congrArg ρ (subst_pair_formalThirdRoot_relation W h₁ h₂)
    simp only [map_add, map_mul, map_neg, map_pow, map_one, map_ofNat] at h
    rw [fracCurve_a₁, fracCurve_a₂, fracCurve_a₃, fracCurve_a₄, fracCurve_a₆]
    exact h
  -- nonvanishing
  have hA : (1 + (fracCurve W σ KK).a₂ * ρ Λp + (fracCurve W σ KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ KK).a₆ * ρ Λp ^ 3) ≠ 0 := by
    intro h
    refine subst_pair_thirdRootDenom_ne_zero W h₁ h₂ (hinj ?_)
    rw [fracCurve_a₂, fracCurve_a₄, fracCurve_a₆] at h
    simpa [map_zero] using h
  have hTp0 : Tp ≠ 0 := subst_pair_formalThirdRoot_ne_zero W h₁ h₂ hN
  have hTc : constantCoeff Tp = 0 := constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have hwT0 : ρ wT ≠ 0 := W.algebraMap_subst_formalW_ne_zero hTc hTp0
  have hxρ : ρ q₁ * ρ w₂ - ρ q₂ * ρ w₁ ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact fun h ↦ hx (hinj (by rw [h, map_zero]))
  -- the two parametrized points satisfy the Weierstrass equation of `fracCurve W`
  have hwq₁ := W.algebraMap_subst_formalW_wEquation (T := KK)
    (PowerSeries.HasSubst.of_constantCoeff_zero h₁)
  have hwq₂ := W.algebraMap_subst_formalW_wEquation (T := KK)
    (PowerSeries.HasSubst.of_constantCoeff_zero h₂)
  rw [← fracCurve_def W σ KK, wEquationRHS_def] at hwq₁ hwq₂
  -- the honest group law of `fracCurve W`, applied to the two points
  obtain ⟨h₃, hadd⟩ := chord_point_add (fracCurve W σ KK) hwq₁ hwq₂ hslope hNint hT₃ hwTeq hA
    hwT0 hxρ (W.thetaPoint_nonsingular hΔ h₁ hq₁0) (W.thetaPoint_nonsingular hΔ h₂ hq₂0)
  rw [W.thetaPoint_eq_some hΔ h₁ hq₁0 (W.thetaPoint_nonsingular hΔ h₁ hq₁0),
    W.thetaPoint_eq_some hΔ h₂ hq₂0 (W.thetaPoint_nonsingular hΔ h₂ hq₂0)]
  exact ⟨h₃, hadd⟩

/-- The point with affine coordinates `(T / w(T), (1 - a₁ T - a₃ w(T)) / w(T))`, for `T` the third
root of the chord of `θ(q₁)` and `θ(q₂)`, is the parametrized point of the addition series
`F(q₁, q₂)`. -/
private theorem some_eq_thetaPoint_formalAdd (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0)
    {Tp : MvPowerSeries σ O} (hTp : Tp = subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
    (h₃ : (fracCurve W σ KK).toAffine.Nonsingular
      (algebraMap (MvPowerSeries σ O) KK Tp /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W)))
      ((1 - (fracCurve W σ KK).a₁ * algebraMap (MvPowerSeries σ O) KK Tp -
        (fracCurve W σ KK).a₃ *
          algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W))) /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W)))) :
    Affine.Point.some _ _ h₃ = W.thetaPoint hΔ hF hF0 := by
  classical
  subst hTp
  -- `h₃` is reverted so `set` rewrites its type alongside the goal `Affine.Point.some _ _ h₃`,
  -- whose implicit coordinate arguments are read from `h₃`'s type.
  revert h₃
  set Tp := subst (pairSubstitution q₁ q₂) (formalThirdRoot W)
  intro h₃
  have hTp0 : Tp ≠ 0 := subst_pair_formalThirdRoot_ne_zero W h₁ h₂ hN
  have hTc : constantCoeff Tp = 0 := constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have hF_eq : subst (pairSubstitution q₁ q₂) (formalAdd W) =
      PowerSeries.subst Tp (formalInverse W) :=
    (subst_pair_formalAdd W h₁ h₂).trans (PowerSeries.subst_def _ _).symm
  have ⟨hi, hi0⟩ := W.constantCoeff_subst_formalInverse_and_ne_zero hTc hTp0
  have hθ : W.thetaPoint hΔ hF hF0 = -W.thetaPoint hΔ hTc hTp0 :=
    ((W.thetaPoint_inj hΔ hF hi hF0 hi0).mpr hF_eq).trans
      (W.thetaPoint_subst_formalInverse hΔ hTc hTp0)
  rw [hθ, W.thetaPoint_eq_some hΔ hTc hTp0 (W.thetaPoint_nonsingular hΔ hTc hTp0)]
  simp only [Affine.Point.neg_some, Affine.Point.some.injEq, Affine.negY, true_and]
  have hwT0 : algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst Tp (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero hTc hTp0
  field_simp

variable [DecidableEq KK] in
/-- **The chord addition of parametrized points**: `θ(q₁) + θ(q₂) = θ(F(q₁, q₂))`.

The two parametrized points lie on `fracCurve W`, the chord through them meets the curve again at
the parameter `z₃`, and the addition series is exactly the reflection of that third point. So the
group law of an honest Weierstrass curve, applied to the two points, computes `F(q₁, q₂)`. -/
private theorem thetaPoint_add (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0)
    (hx : q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) ≠ 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  classical
  obtain ⟨h₃, hadd⟩ := thetaPoint_add_eq_some W hΔ h₁ h₂ hq₁0 hq₂0 hN hx rfl
  exact hadd.trans (some_eq_thetaPoint_formalAdd W hΔ h₁ h₂ hN hF hF0 rfl h₃)

/-- The intercept at a pair is nonzero as soon as the two parameters are distinct and not
mutually inverse.

If the intercept vanished, the cross combination `q₁ w(q₂) - q₂ w(q₁)` would vanish with it, so
the two parametrized points would share an `x`-coordinate and hence agree up to sign. Injectivity
of `θ` then contradicts one of the two hypotheses. -/
private theorem pair_intercept_ne_zero_of_ne (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ PowerSeries.subst q₂ (formalInverse W)) :
    subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0 := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  classical
  intro h0
  set ρ := algebraMap (MvPowerSeries σ O) KK
  -- a vanishing intercept collapses the cross combination, so the `x`-coordinates agree
  have hqw : q₁ * PowerSeries.subst q₂ (formalW W) -
      q₂ * PowerSeries.subst q₁ (formalW W) = 0 := by
    rw [subst_pair_formalIntercept_mul_sub W h₁ h₂, h0, zero_mul]
  have hw₁0 : ρ (PowerSeries.subst q₁ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₁ hq₁0
  have hw₂0 : ρ (PowerSeries.subst q₂ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₂ hq₂0
  have hx : ρ q₁ / ρ (PowerSeries.subst q₁ (formalW W)) =
      ρ q₂ / ρ (PowerSeries.subst q₂ (formalW W)) := by
    rw [div_eq_div_iff hw₁0 hw₂0, ← map_mul, ← map_mul]
    exact congrArg ρ (by linear_combination hqw)
  -- `xRep` is the projective `x`-coordinate, so the dichotomy comes out on the points themselves
  have hxr : (W.thetaPoint hΔ h₁ hq₁0).xRep = (W.thetaPoint hΔ h₂ hq₂0).xRep := by
    rw [W.thetaPoint_eq_some hΔ h₁ hq₁0 (W.thetaPoint_nonsingular hΔ h₁ hq₁0),
      W.thetaPoint_eq_some hΔ h₂ hq₂0 (W.thetaPoint_nonsingular hΔ h₂ hq₂0)]
    simp only [Affine.Point.xRep_some, Matrix.vecCons_inj, and_true]
    exact hx
  have hcase := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  have ⟨hi, hi0⟩ := W.constantCoeff_subst_formalInverse_and_ne_zero h₂ hq₂0
  rcases hcase with hc | hc
  · exact hne₁ ((W.thetaPoint_inj hΔ h₁ h₂ hq₁0 hq₂0).mp hc)
  · rw [← W.thetaPoint_subst_formalInverse hΔ h₂ hq₂0] at hc
    exact hne₂ ((W.thetaPoint_inj hΔ h₁ hi hq₁0 hi0).mp hc)

variable [DecidableEq KK] in
/-- **The chord addition of parametrized points, from distinctness alone**: `θ(q₁) + θ(q₂) =
θ(F(q₁, q₂))` as soon as `q₁` is neither `q₂` nor its formal inverse.

This is the form the associativity argument uses. Both nondegeneracy hypotheses of
`thetaPoint_add` come out of those two: the intercept is nonzero by
`pair_intercept_ne_zero_of_ne`, and the cross combination is then nonzero too, since
`subst_pair_formalIntercept_mul_sub` factors it as `ν(q₁, q₂) (q₁ - q₂)`. -/
private theorem thetaPoint_add_of_ne (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ PowerSeries.subst q₂ (formalInverse W))
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  have hN := W.pair_intercept_ne_zero_of_ne hΔ h₁ h₂ hq₁0 hq₂0 hne₁ hne₂
  refine W.thetaPoint_add hΔ h₁ h₂ hq₁0 hq₂0 hN ?_ hF hF0
  rw [subst_pair_formalIntercept_mul_sub W h₁ h₂]
  exact mul_ne_zero hN (sub_ne_zero.mpr hne₁)

variable [DecidableEq KK] in
/-- **The chord addition of parametrized points, from a separating substitution.**

A single substitution sending `q₁` to `X` and `q₂` to `0` supplies both distinctness hypotheses of
`thetaPoint_add_of_ne` at once: `q₁ ≠ q₂` directly, and `q₁ ≠ ι(q₂)` because the formal inverse of
`q₂` has no constant term either, so the substitution kills it too. This is the form the
associativity assembly uses, where the separating substitution is a `coordSpecialize`. -/
theorem thetaPoint_add_of_subst_separates (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {g : σ → MvPowerSeries Unit O} (hg : HasSubst g)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hg₁ : subst g q₁ = PowerSeries.X) (hg₂ : subst g q₂ = 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  exact W.thetaPoint_add_of_ne hΔ h₁ h₂ hq₁0 hq₂0 (ne_of_subst_eq_X_of_subst_eq_zero hg₁ hg₂)
    (ne_of_subst_eq_X_of_subst_eq_zero hg₁ <| by
      rw [PowerSeries.subst_def]
      exact subst_subst_eq_zero (hasSubst_of_constantCoeff_zero fun _ ↦ h₂) hg
        (fun _ ↦ hg₂) (constantCoeff_formalInverse W)) hF hF0

end WeierstrassCurve

end
