/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Series
public import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Unit

/-!
# The chord construction along an arbitrary pair of parameters

`FormalGroup/Chord.lean` builds the chord data — the slope `λ`, the intercept `ν`, the third
root `z₃` and the addition series `F` — as two-variable series in `MvPowerSeries (Unit ⊕ Unit) O`,
and states their defining identities in the two variables themselves. This file substitutes an
**arbitrary pair** `(q₁, q₂)` of series with vanishing constant coefficient for those variables,
and carries each identity across.

`FormalGroup/Add/Inverse.lean` already does this for the one pair `(z, ι(z))`. Its versions are
this file's, specialized; see the Provenance note there.

## Main results

* `WeierstrassCurve.subst_pair_toMvPowerSeries_inl`,
  `WeierstrassCurve.subst_pair_toMvPowerSeries_inr`: the one-variable `w`-expansion, embedded in
  either variable, becomes `w(q₁)` respectively `w(q₂)`.
* `WeierstrassCurve.subst_pair_formalSlope_mul`: `λ(q₁, q₂) * (q₂ - q₁) = w(q₂) - w(q₁)`.
* `WeierstrassCurve.subst_pair_formalThirdRoot_formalW`: the `w`-expansion at the third root
  is the chord line read there.
* `WeierstrassCurve.subst_pair_thirdRootDenom_mul`: Vieta's denominator stays a unit at the
  pair, and `WeierstrassCurve.subst_pair_thirdRootDenom_ne_zero`: in particular it is nonzero.
* `WeierstrassCurve.subst_pair_formalThirdRoot_relation`: the defining relation of `z₃` at
  the pair, with that inverse cleared.
* `WeierstrassCurve.constantCoeff_subst_pair_formalThirdRoot`: the third root at the pair again
  vanishes at the origin, so it is itself a legitimate parameter.
* `WeierstrassCurve.subst_pair_formalAdd`: the addition series at the pair is the formal inverse
  read at `z₃`.
* `WeierstrassCurve.subst_pair_formalIntercept_eq_inl`,
  `WeierstrassCurve.subst_pair_formalIntercept_eq_inr`: the chord's intercept at the pair, read
  from either of the two points.
* `WeierstrassCurve.subst_pair_formalIntercept_mul_sub`: the cross combination
  `q₁ w(q₂) - q₂ w(q₁) = ν(q₁, q₂) * (q₁ - q₂)`, which is what the two readings buy.
* `WeierstrassCurve.subst_pair_formalThirdRoot_ne_zero`: a nonzero intercept forces a nonzero
  third root.
* `WeierstrassCurve.map_subst_pair_X_formalAdd`,
  `WeierstrassCurve.subst_subst_pair_formalAdd_eq_X`, and
  `WeierstrassCurve.subst_pair_formalAdd_ne_zero`: base change, right-unit specialization, and
  nonvanishing of `formalAdd` at a pair of parameters.

## Implementation notes

The pair is the family `MvPowerSeries.pairSubstitution q₁ q₂` on `Unit ⊕ Unit`.
`Add/Inverse.lean` specializes these lemmas to `pairSubstitution PowerSeries.X (formalInverse W)`.

Two of Stoll's helpers in this range are not ported, because this repository already has them in
a more general form. His `subst_pair_rename`, which pushes the substitution through the
one-variable-into-two-variable embedding, is Mathlib's `PowerSeries.subst_toMvPowerSeries`
composed with `Sum.elim_inl`/`Sum.elim_inr` — this repository builds the two-variable series with
`PowerSeries.toMvPowerSeries` where the source uses `MvPowerSeries.rename`. His
`subst_wSeries_fix`, that `w` composed with any parameter solves the `w`-equation, is
`WeierstrassCurve.subst_formalW_wEquation` in `FormalGroup/WExpansion.lean`, stated there over an
arbitrary algebra.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.1.

## Provenance

Adapted from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0) at commit
`66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`,
`EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean`, declarations `hasSubst_pair`,
`pair_slope_identity`, `pair_A_mul` and `pair_T₃_relation`, together with `pair_online`
from `EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean`.

The source's `slopeSeries`, `interceptSeries` and `wSeries` are `formalSlope`, `formalIntercept`
and `formalW` here, continuing the renaming this repository applies to that development, so
`pair_slope_identity` and `pair_online` are `subst_pair_formalSlope_mul` and
`subst_pair_formalThirdRoot_formalW`.
Stoll's `A` for Vieta's denominator is `formalThirdRootDenom` here, so `pair_A_mul` and
`pair_T₃_relation` are `subst_pair_thirdRootDenom_mul` and
`subst_pair_formalThirdRoot_relation`.

Also from that file, `pair_thirdRoot_constantCoeff` is
`constantCoeff_subst_pair_formalThirdRoot`.
The source's `pair_F_comp` needs no counterpart of its own: it says the addition series at the
pair is the inverse series read at the third root, which here is `formalAdd`'s *definition*
(`Add/Series.lean`) pushed through the substitution, and that is `subst_pair_formalAdd`.
Its `pair_wF` is likewise omitted because `subst_pair_formalAdd` together with
`subst_formalW_subst_formalInverse` (`FormalGroup/Inverse.lean`) already supplies it at
`z₃(q₁, q₂)`.

The source's `pair_intercept_identity₁` and `pair_intercept_identity₂` are
`subst_pair_formalIntercept_eq_inl` and `subst_pair_formalIntercept_eq_inr` here.
-/

public section

namespace WeierstrassCurve

open MvPowerSeries

variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)
variable {σ : Type*} {q₁ q₂ : MvPowerSeries σ O}

/-- The `w`-expansion in the first parameter becomes `w(q₁)`. -/
@[simp]
theorem subst_pair_toMvPowerSeries_inl (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
      ((formalW W).toMvPowerSeries (Sum.inl ())) = PowerSeries.subst q₁ (formalW W) := by
  rw [PowerSeries.subst_toMvPowerSeries (hasSubst_pair h₁ h₂), pairSubstitution, Sum.elim_inl]

/-- The `w`-expansion in the second parameter becomes `w(q₂)`. -/
@[simp]
theorem subst_pair_toMvPowerSeries_inr (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
      ((formalW W).toMvPowerSeries (Sum.inr ())) = PowerSeries.subst q₂ (formalW W) := by
  rw [PowerSeries.subst_toMvPowerSeries (hasSubst_pair h₁ h₂), pairSubstitution, Sum.elim_inr]

/-! ### The chord through the two parametrized points -/

/-- The defining property of the slope, read at the pair `(q₁, q₂)`:
`λ(q₁, q₂) * (q₂ - q₁) = w(q₂) - w(q₁)`. -/
theorem subst_pair_formalSlope_mul (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalSlope W) * (q₂ - q₁) =
      PowerSeries.subst q₂ (formalW W) - PowerSeries.subst q₁ (formalW W) := by
  have h := congrArg (subst (pairSubstitution q₁ q₂)) (formalSlope_mul_X_add W)
  rw [← coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  simp only [map_mul, map_add] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_pair_toMvPowerSeries_inl W h₁ h₂,
    subst_pair_toMvPowerSeries_inr W h₁ h₂, subst_X (hasSubst_pair h₁ h₂)] at h
  simp only [pairSubstitution, Sum.elim_inl, Sum.elim_inr] at h
  linear_combination h

/-! ### The third point of the chord lies on the curve -/

/-- The on-line identity at the pair `(q₁, q₂)`: reading the `w`-expansion at the third root
gives the chord line read there. -/
theorem subst_pair_formalThirdRoot_formalW (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    PowerSeries.subst (subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) (formalW W) =
      subst (pairSubstitution q₁ q₂)
          (formalSlope W) *
        subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) +
        subst (pairSubstitution q₁ q₂)
          (formalIntercept W) := by
  rw [PowerSeries.subst_def]
  have h := congrArg (substAlgHom (hasSubst_pair h₁ h₂)) (subst_formalThirdRoot_formalW W)
  simp only [map_add, map_mul] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  rwa [subst_comp_subst_apply (hasSubst_formalThirdRoot W) (hasSubst_pair h₁ h₂)] at h

/-! ### Vieta's denominator and the third-root relation -/

/-- Vieta's denominator, read at the pair `(q₁, q₂)`, is still a unit: it times its `invOfUnit`
is `1`. -/
theorem subst_pair_thirdRootDenom_mul (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) *
      subst (pairSubstitution q₁ q₂)
        (invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1) = 1 := by
  have h := congrArg (substAlgHom (hasSubst_pair h₁ h₂))
    (mul_invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1 (constantCoeff_formalThirdRootDenom W))
  simp only [map_mul, map_add, map_one, map_pow] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_C] at h
  exact h

/-- Vieta's denominator at the pair is nonzero, because it has an explicit inverse. Over a
nontrivial base this is immediate from `subst_pair_thirdRootDenom_mul`; no coefficient
computation is needed. -/
theorem subst_pair_thirdRootDenom_ne_zero [Nontrivial O] (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) ≠ 0 := by
  intro h
  have hmul := subst_pair_thirdRootDenom_mul W h₁ h₂
  rw [h, zero_mul] at hmul
  exact zero_ne_one hmul

/-- The defining relation of the third root at the pair `(q₁, q₂)`, with the inverse of Vieta's
denominator eliminated. -/
theorem subst_pair_formalThirdRoot_relation (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) *
      (subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) + q₁ + q₂) =
      -(C W.a₁ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalIntercept W) +
        C W.a₃ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        2 * C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) *
          subst (pairSubstitution q₁ q₂)
            (formalIntercept W) +
        3 * C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 *
          subst (pairSubstitution q₁ q₂)
            (formalIntercept W)) := by
  have hexp := congrArg (substAlgHom (hasSubst_pair h₁ h₂)) (formalThirdRoot_def W)
  simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat] at hexp
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_X (hasSubst_pair h₁ h₂),
    subst_C] at hexp
  simp only [pairSubstitution, Sum.elim_inl, Sum.elim_inr] at hexp
  have hAd := subst_pair_thirdRootDenom_mul W h₁ h₂
  set Lp :=
    subst (pairSubstitution q₁ q₂)
      (formalSlope W)
  set Np :=
    subst (pairSubstitution q₁ q₂)
      (formalIntercept W)
  set Tp :=
    subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W)
  set dp :=
    subst (pairSubstitution q₁ q₂)
      (invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1)
  clear_value Lp Np Tp dp
  linear_combination (1 + C W.a₂ * Lp + C W.a₄ * Lp ^ 2 + C W.a₆ * Lp ^ 3) * hexp -
    (C W.a₁ * Lp + C W.a₂ * Np + C W.a₃ * Lp ^ 2 + 2 * C W.a₄ * Lp * Np +
      3 * C W.a₆ * Lp ^ 2 * Np) * hAd

/-! ### The third root as a parameter in its own right -/

/-- The third root, read at the pair `(q₁, q₂)`, again has vanishing constant coefficient, so it
is itself a legitimate parameter to substitute into a one-variable series. -/
@[simp]
theorem constantCoeff_subst_pair_formalThirdRoot (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    constantCoeff (subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W)) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂) (by rintro (j | j) <;> simpa)
    (constantCoeff_formalThirdRoot W)

/-- The addition series, read at the pair `(q₁, q₂)`, again has vanishing constant coefficient, so
a bracketed sum is itself a legitimate parameter — which is what lets an associativity argument
feed one bracketed sum into another. -/
@[simp]
theorem constantCoeff_subst_pair_formalAdd (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    constantCoeff (subst (pairSubstitution q₁ q₂)
      (formalAdd W)) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂) (by rintro (j | j) <;> simpa)
    (constantCoeff_formalAdd W)

/-- The addition series at the pair `(q₁, q₂)` is the formal inverse read at the third root
`z₃(q₁, q₂)`.

This is `formalAdd_def` pushed through the pair substitution, and it is the bridge that turns any
one-variable identity about `formalInverse` into a statement about the group law at the pair. -/
theorem subst_pair_formalAdd (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂) (formalAdd W) =
      subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (formalInverse W) := by
  rw [formalAdd_def, subst_comp_subst_apply (hasSubst_formalThirdRoot W) (hasSubst_pair h₁ h₂)]

/-! ### The chord data at the pair, read from either point -/

/-- The intercept of the chord through the two parametrized points, read at the pair `(q₁, q₂)`
from the first point: `ν(q₁, q₂) = w(q₁) - λ(q₁, q₂) * q₁`.

`subst_pair_formalIntercept_eq_inr` is the same intercept read from the second point; the two
statements differ only in which parameter appears on the right, and rewriting with either one
clears the intercept but leaves the slope behind. Combining the two readings is what cancels the
slope, and that combination is already packaged as `subst_pair_formalIntercept_mul_sub`, so a
consumer that wants the slope gone should reach for it rather than for these two. -/
theorem subst_pair_formalIntercept_eq_inl (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalIntercept W) = PowerSeries.subst q₁ (formalW W) -
      subst (pairSubstitution q₁ q₂)
        (formalSlope W) * q₁ := by
  simp [formalIntercept_def, subst_sub (hasSubst_pair h₁ h₂), subst_mul (hasSubst_pair h₁ h₂),
    subst_pair_toMvPowerSeries_inl W h₁ h₂, subst_X (hasSubst_pair h₁ h₂)]

/-- The same intercept read from the second point: `ν(q₁, q₂) = w(q₂) - λ(q₁, q₂) * q₂`. Together
with `subst_pair_formalIntercept_eq_inl` this is what expresses `q₁ * w(q₂) - q₂ * w(q₁)` through
the intercept alone.

The two readings differ only in which parameter appears on the right, and rewriting with either
one clears the intercept but leaves the slope behind; a consumer that wants the slope gone should
reach for `subst_pair_formalIntercept_mul_sub`, which packages the combination that cancels it. -/
theorem subst_pair_formalIntercept_eq_inr (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalIntercept W) = PowerSeries.subst q₂ (formalW W) -
      subst (pairSubstitution q₁ q₂)
        (formalSlope W) * q₂ := by
  linear_combination subst_pair_formalIntercept_eq_inl W h₁ h₂ + subst_pair_formalSlope_mul W h₁ h₂

/-- The cross combination `q₁ w(q₂) - q₂ w(q₁)` is expressed through the intercept alone:
`q₁ w(q₂) - q₂ w(q₁) = ν(q₁, q₂) * (q₁ - q₂)`.

Reading the intercept from *both* points is what makes the slope cancel, so this is the one
intercept identity with no `λ` in it: `subst_pair_formalIntercept_eq_inl` and
`subst_pair_formalIntercept_eq_inr` each clear the intercept but leave the slope behind. The
factored `(q₁ - q₂)` on the right is what the associativity assembly needs in order to know that
the chord's `x`-coordinates are distinct; reach for it there as a single rewrite rather than
recombining the two readings by hand. -/
theorem subst_pair_formalIntercept_mul_sub (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) =
      subst (pairSubstitution q₁ q₂)
        (formalIntercept W) * (q₁ - q₂) := by
  -- weighting the two readings by `q₂` and `q₁` makes the `λ` terms coincide and cancel
  linear_combination q₂ * subst_pair_formalIntercept_eq_inl W h₁ h₂ -
    q₁ * subst_pair_formalIntercept_eq_inr W h₁ h₂

/-- A nonzero intercept forces a nonzero third root: at `z₃ = 0` the on-line identity
`w(z₃) = λ z₃ + ν` collapses to `0 = ν`, since `w` has no constant term. -/
theorem subst_pair_formalThirdRoot_ne_zero (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0) :
    subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W) ≠ 0 := by
  intro h
  refine hN ?_
  have honline := subst_pair_formalThirdRoot_formalW W h₁ h₂
  rw [h, PowerSeries.subst_zero_of_constantCoeff_zero (constantCoeff_formalW W)] at honline
  linear_combination -honline

/-! ### Reading a pair through a further substitution -/

/-- Base change commutes with reading the addition series at a pair of variables: the variables
are fixed by `MvPowerSeries.map`, so only `map_formalAdd` is doing any work. -/
theorem map_subst_pair_X_formalAdd {σ' S : Type*} [CommRing S] (φ : O →+* S)
    (s₁ s₂ : σ') :
    MvPowerSeries.map φ (subst (pairSubstitution (X s₁ : MvPowerSeries σ' O) (X s₂))
        (formalAdd W)) =
      subst (pairSubstitution (X s₁ : MvPowerSeries σ' S) (X s₂)) (formalAdd (W.map φ)) := by
  rw [MvPowerSeries.map_subst (hasSubst_pair (constantCoeff_X _) (constantCoeff_X _)),
    map_formalAdd, pairSubstitution, ← Function.comp_def, Sum.comp_elim]
  simp only [Function.comp_def, MvPowerSeries.map_X]

/-- The addition series at a pair, read through a further substitution `g` that sends the first
parameter to `X` and the second to `0`: the right unit law makes the result `X`. -/
theorem subst_subst_pair_formalAdd_eq_X {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = PowerSeries.X) (hgb : subst g b = 0) :
    subst g (subst (pairSubstitution a b)
      (formalAdd W)) = PowerSeries.X := by
  rw [subst_comp_subst_apply (hasSubst_pair ha hb) hg, pairSubstitution, ← Function.comp_def,
    Sum.comp_elim]
  simp only [Function.comp_def, hga, hgb, PowerSeries.X_apply]
  exact subst_unitR_formalAdd W

/-- The addition series at a pair of parameters is nonzero, as soon as some substitution
separates the two: it sends the sum to `X` and the zero series to `0`. -/
theorem subst_pair_formalAdd_ne_zero [Nontrivial O] {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = PowerSeries.X) (hgb : subst g b = 0) :
    subst (pairSubstitution a b) (formalAdd W) ≠ 0 :=
  ne_of_subst_eq_X_of_subst_eq_zero (subst_subst_pair_formalAdd_eq_X W hg ha hb hga hgb)
    (by rw [← coe_substAlgHom hg, map_zero])

end WeierstrassCurve
