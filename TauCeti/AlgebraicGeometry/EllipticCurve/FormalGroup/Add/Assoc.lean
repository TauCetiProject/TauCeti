/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Series
public import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Parameter
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# Associativity of the chord group law

**Associativity of the chord addition series**, `F(F(t₁, t₂), t₃) = F(t₁, F(t₂, t₃))`, proved by
transporting the honest group law of a Weierstrass curve. The parameters are power series, so the
curve has to be read over a field containing them: `FormalGroup/Point/Parameter.lean` base changes
`W` along `O → MvPowerSeries σ O → KK` (`WeierstrassCurve.fracCurve`), records the `w`-equation
there, and identifies a parameter with the point `(q, w(q))` it names
(`WeierstrassCurve.thetaPoint`). `FormalGroup/Add/Point.lean` shows that chord addition of those
points *is* the addition series (`WeierstrassCurve.thetaPoint_add_of_subst_separates`), so
associativity of the curve's group law gives associativity of the series.

That argument needs a domain, so it runs over the universal curve, whose base `ℤ[A₁, ⋯, A₆]`
supplies one; `map_specialize` carries the conclusion to every `W` over every commutative ring.

## Main statements

* `WeierstrassCurve.formalAdd_assoc` : **the associativity of the addition series**, for every
  Weierstrass curve over every commutative ring.

## Provenance

Adapted from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0) at commit
`66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`,
`EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean`, `Universal` section (declaration
`assoc_addSeries_universal`), adapted here as `assoc_formalAdd_universal`. Four of that section's
declarations are not ported, because this repository or Mathlib already has them: `universal` and
`exists_map_universal` are `Universal.curve` and `map_specialize`, and the source's `X_ne_X` and
`X_ne_zero'` are Mathlib's `MvPowerSeries.X_inj` and
`nonZeroDivisors.ne_zero MvPowerSeries.X_mem_nonZeroDivisors` (while `universal_Δ_ne_zero` is
generalized by `fracCurve_Δ_ne_zero` in `FormalGroup/Point/Parameter.lean`, applied here to
`Universal.curve_Δ_ne_zero`).

The assembly also runs two specializations of the three parameters where the source runs one.
The source separates the middle parameter from the third with `X_ne_X`, a syntactic argument; the
corresponding hypothesis here is `q₂ ≠ ι(q₃)`, which no syntactic argument reaches, so the second
substitution `g'` of `subst_formalAdd_assoc_of_subst_separates` sends the middle parameter to
`X` and the third to `0`, exactly as the first substitution `g` does for the first parameter.
-/

public section

namespace WeierstrassCurve

open MvPowerSeries

variable {O : Type*} [CommRing O]

variable (W : WeierstrassCurve O) {σ : Type*} {KK : Type*} [Field KK]
  [Algebra (MvPowerSeries σ O) KK] [FaithfulSMul (MvPowerSeries σ O) KK]

/-! ### Associativity -/

/-- **Associativity of the addition series, from two separating substitutions.**

If a substitution `g` sends `q₁` to `X` and `q₂`, `q₃` to `0`, and a substitution `g'` sends `q₂`
to `X` and `q₃` to `0`, then each of the four chord additions in the two bracketings is licensed by
`thetaPoint_add_of_subst_separates`, both bracketings compute `θ(q₁) + θ(q₂) + θ(q₃)`, and
injectivity of `θ` gives `F(F(q₁, q₂), q₃) = F(q₁, F(q₂, q₃))`. -/
private theorem subst_formalAdd_assoc_of_subst_separates (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {g g' : σ → MvPowerSeries Unit O} (hg : HasSubst g) (hg' : HasSubst g')
    {q₁ q₂ q₃ : MvPowerSeries σ O} (hc₁ : constantCoeff q₁ = 0) (hc₂ : constantCoeff q₂ = 0)
    (hc₃ : constantCoeff q₃ = 0) (h10 : q₁ ≠ 0) (h20 : q₂ ≠ 0) (h30 : q₃ ≠ 0)
    (hg1 : subst g q₁ = PowerSeries.X) (hg2 : subst g q₂ = 0) (hg3 : subst g q₃ = 0)
    (hg'2 : subst g' q₂ = PowerSeries.X) (hg'3 : subst g' q₃ = 0) :
    subst (pairSubstitution (subst (pairSubstitution q₁ q₂) (formalAdd W)) q₃) (formalAdd W) =
      subst (pairSubstitution q₁ (subst (pairSubstitution q₂ q₃) (formalAdd W))) (formalAdd W) := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ O) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := O)
  classical
  -- the two inner sums
  set F₁₂ := subst (pairSubstitution q₁ q₂) (formalAdd W)
  set F₂₃ := subst (pairSubstitution q₂ q₃) (formalAdd W)
  have hF₁₂c : constantCoeff F₁₂ = 0 := constantCoeff_subst_pair_formalAdd W hc₁ hc₂
  have hF₂₃c : constantCoeff F₂₃ = 0 := constantCoeff_subst_pair_formalAdd W hc₂ hc₃
  have hgF₁₂ : subst g F₁₂ = PowerSeries.X := subst_subst_pair_formalAdd_eq_X W hg hc₁ hc₂ hg1 hg2
  have hgF₂₃ : subst g F₂₃ = 0 :=
    subst_subst_eq_zero (hasSubst_pair hc₂ hc₃) hg
      (fun s ↦ by rcases s with _ | _; exacts [hg2, hg3]) (constantCoeff_formalAdd W)
  -- each inner sum is nonzero, via the specialization separating its own two parameters
  have hF₁₂0 : F₁₂ ≠ 0 := subst_pair_formalAdd_ne_zero W hg hc₁ hc₂ hg1 hg2
  have hF₂₃0 : F₂₃ ≠ 0 := subst_pair_formalAdd_ne_zero W hg' hc₂ hc₃ hg'2 hg'3
  -- the two bracketed sums are again legitimate parameters
  have hLc := constantCoeff_subst_eq_zero (hasSubst_pair hF₁₂c hc₃)
    (by rintro (j | j) <;> simp [hF₁₂c, hc₃]) (constantCoeff_formalAdd W)
  have hRc := constantCoeff_subst_eq_zero (hasSubst_pair hc₁ hF₂₃c)
    (by rintro (j | j) <;> simp [hF₂₃c, hc₁]) (constantCoeff_formalAdd W)
  have hL0 := subst_pair_formalAdd_ne_zero W hg hF₁₂c hc₃ hgF₁₂ hg3
  have hR0 := subst_pair_formalAdd_ne_zero W hg hc₁ hF₂₃c hg1 hgF₂₃
  -- the θ-chain: both bracketings compute the same sum of three points, each addition licensed
  -- by the specialization that separates its two summands
  have e₁₂ := thetaPoint_add_of_subst_separates W hΔ hg hc₁ hc₂ h10 h20 hg1 hg2 hF₁₂c hF₁₂0
  have e₂₃ := thetaPoint_add_of_subst_separates W hΔ hg' hc₂ hc₃ h20 h30 hg'2 hg'3 hF₂₃c hF₂₃0
  have eL := thetaPoint_add_of_subst_separates W hΔ hg hF₁₂c hc₃ hF₁₂0 h30 hgF₁₂ hg3 hLc hL0
  have eR := thetaPoint_add_of_subst_separates W hΔ hg hc₁ hF₂₃c h10 hF₂₃0 hg1 hgF₂₃ hRc hR0
  have hpts : W.thetaPoint hΔ hLc hL0 = W.thetaPoint hΔ hRc hR0 := by
    rw [← eL, ← e₁₂, ← eR, ← e₂₃, add_assoc]
  exact (thetaPoint_inj W hΔ hLc hRc hL0 hR0).mp hpts

/-- **Associativity of the addition series for the universal curve.**

The three parameters are the three coordinate variables of
`ℤ[A₁, ⋯, A₆]⟦t₁, t₂, t₃⟧`, and the two ways of bracketing them are compared as points of the
honest elliptic curve `fracCurve Universal.curve` over that ring's fraction field: `θ` turns each
bracketing into a sum of three points, `thetaPoint_add_of_subst_separates` computes both,
associativity of the curve's group law identifies them, and `thetaPoint_inj` brings the equality
back to the series. -/
private theorem assoc_formalAdd_universal :
    subst (pairSubstitution
        (subst (pairSubstitution (X (Sum.inl ()) :
            MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial Coeff ℤ))
          (X (Sum.inr (Sum.inl ())))) (formalAdd Universal.curve))
        (X (Sum.inr (Sum.inr ()))))
      (formalAdd Universal.curve) =
    subst (pairSubstitution (X (Sum.inl ()) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial Coeff ℤ))
        (subst (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ()))))
          (formalAdd Universal.curve)))
      (formalAdd Universal.curve) := by
  classical
  set R := MvPolynomial Coeff ℤ
  set KK := FractionRing (MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
  have hΔ := fracCurve_Δ_ne_zero Universal.curve (σ := Unit ⊕ Unit ⊕ Unit) (KK := KK)
    Universal.curve_Δ_ne_zero
  have h10 : (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  have h20 : (X (Sum.inr (Sum.inl ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  have h30 : (X (Sum.inr (Sum.inr ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  -- the specialization separating the first parameter from the other two
  have hχ1 := subst_coordSpecialize_X_self (O := R) (Sum.inl () : Unit ⊕ Unit ⊕ Unit)
  have hχ2 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inl () : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inl ())) (by simp)
  have hχ3 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inl () : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inr ())) (by simp)
  -- the specialization separating the middle parameter from the other two
  have hχ'2 := subst_coordSpecialize_X_self (O := R) (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)
  have hχ'3 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inr ())) (by simp)
  exact subst_formalAdd_assoc_of_subst_separates Universal.curve hΔ (hasSubst_coordSpecialize _)
    (hasSubst_coordSpecialize _) (constantCoeff_X _) (constantCoeff_X _) (constantCoeff_X _)
    h10 h20 h30 hχ1 hχ2 hχ3 hχ'2 hχ'3

/-- **Associativity of the chord addition series**, for every Weierstrass curve over every
commutative ring: `F(F(t₁, t₂), t₃) = F(t₁, F(t₂, t₃))`.

The chord construction proves this only where the curve has a group law to borrow, so the
identity is proved for the universal curve — whose base `ℤ[A₁, ⋯, A₆]` is a domain, and whose
series ring therefore has a fraction field — and `map_specialize` carries it to every `W`.

The three variables are indexed by `Unit ⊕ Unit ⊕ Unit`, with the two bracketings written as
nested substitutions of `formalAdd` into itself. -/
theorem formalAdd_assoc :
    subst (pairSubstitution
        (subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O)
          (X (Sum.inr (Sum.inl ())))) (formalAdd W))
        (X (Sum.inr (Sum.inr ()))))
      (formalAdd W) =
    subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O)
        (subst (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ()))))
          (formalAdd W)))
      (formalAdd W) := by
  have h := congrArg (MvPowerSeries.map W.specialize) assoc_formalAdd_universal
  rw [MvPowerSeries.map_subst (hasSubst_pair
      (constantCoeff_subst_pair_formalAdd Universal.curve (constantCoeff_X _)
        (constantCoeff_X _)) (constantCoeff_X _)),
    MvPowerSeries.map_subst (hasSubst_pair (constantCoeff_X _)
      (constantCoeff_subst_pair_formalAdd Universal.curve (constantCoeff_X _)
        (constantCoeff_X _))),
    ← map_formalAdd] at h
  refine .trans ?_ (.trans h ?_)
  all_goals
    congr 1
    · funext i
      rcases i with u | u <;> simp [map_subst_pair_X_formalAdd, map_specialize]
    · simp [map_specialize]

end WeierstrassCurve

end
