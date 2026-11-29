/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.SelfConvolution
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The `w`-expansion of a Weierstrass curve

Substituting `x = z / w` and `y = -1 / w` into the Weierstrass equation of `W` and clearing
denominators turns it into

`w = z ^ 3 + a₁ z w + a₂ z ^ 2 w + a₃ w ^ 2 + a₄ z w ^ 2 + a₆ w ^ 3`,

which determines a unique power series `w(z) ∈ R⟦z⟧` with no terms below `z ^ 3`. This file
constructs that series, proves it satisfies the equation, and proves it is the only series with
vanishing constant coefficient that does.

The equation is also recorded with its parameter left free, as `WeierstrassCurve.wEquationRHS`,
and its solution shown unique at every parameter with vanishing constant coefficient: the formal
group obtains the inverse and the group law by substitution, and a substituted series solves the
equation at the substituted parameter rather than at `z`.

## Main definitions

* `WeierstrassCurve.formalWCoeff`: the coefficients of `w(z)`, by strong recursion.
* `WeierstrassCurve.formalW`: the series `w(z)` itself.
* `WeierstrassCurve.formalUCoeff`, `WeierstrassCurve.formalU`: the coefficients, and the series
  itself, of `u(z) = w(z) / z ^ 3`.
* `WeierstrassCurve.wEquationRHS`: the right-hand side of the displayed equation, with both the
  parameter and the unknown left free.

## Main results

* `WeierstrassCurve.formalW_wEquation`: **Silverman AEC IV.1.1(a), existence** — `w(z)`
  satisfies the displayed equation, as an identity of power series.
* `WeierstrassCurve.Projective.equation_neg_one_iff_wEquation`: the projective Weierstrass
  equation at `[q : -1 : v]` is the `w`-equation at the parameter `q`.
* `WeierstrassCurve.equation_formalW_point`: over a commutative ring, the `w`-expansion
  gives the projective point `[z : -1 : w(z)]` on the Weierstrass equation.
* `WeierstrassCurve.eq_formalW_of_wEquation`: **Silverman AEC IV.1.1(a), uniqueness** — any
  power series with vanishing constant coefficient satisfying that equation equals `w(z)`. The
  two together are the full statement, that `w(z)` is *the* such series.
* `WeierstrassCurve.eq_of_wEquation`: uniqueness at any parameter that itself has vanishing
  constant coefficient — two series with vanishing constant coefficient solving the equation at
  that parameter are equal.
* `WeierstrassCurve.eq_of_wEquation_mvPowerSeries`: that same uniqueness one index type up, for
  series in `MvPowerSeries σ S` over any `R`-algebra `S` — so it survives scalar extension. It is
  a sibling of `eq_of_wEquation` and not a generalisation of it: its proof needs subtraction, so
  this one asks for `[CommRing S]` on the *coefficient algebra*, but nothing of the parameter,
  whose constant coefficient the equation forces to be nilpotent. The curve's base ring `R` is a
  `CommSemiring` for both.
* `WeierstrassCurve.algebraMap_wEquationRHS` and `RingHom.map_wEquationRHS`: the equation's
  right-hand side commutes with algebra maps and compatible ring homomorphisms, so a solution over
  a ring transports along scalar extensions and base change.
* `WeierstrassCurve.wEquation_of_equation` and `WeierstrassCurve.nonsingular_of_wEquation`: the
  `w`-equation is the Weierstrass equation in the coordinates `z = -x / y`, `w = -1 / y`, and
  conversely over a field, a solution with `w ≠ 0` yields a nonsingular affine point when
  `W.Δ ≠ 0`.
* `WeierstrassCurve.subst_wEquationRHS`, `WeierstrassCurve.subst_formalW_wEquation`, and
  `WeierstrassCurve.algebraMap_subst_formalW_wEquation`: substituting a series `q` into the
  equation gives the equation at `q`, so `w(q)` solves it there and across any commutative
  algebra. When moreover `constantCoeff q = 0`, `eq_subst_formalW_of_wEquation` combines this with
  `eq_of_wEquation` to identify `w(q)` as the only such solution.
* `WeierstrassCurve.subst_formalW_eq_zero_iff`,
  `WeierstrassCurve.algebraMap_subst_formalW_eq_zero_iff`,
  `WeierstrassCurve.subst_formalW_ne_zero`, and `WeierstrassCurve.algebraMap_subst_formalW_ne_zero`:
  over any commutative ring, `w(q) = 0 ↔ q ^ 3 = 0` for every substitutable `q`, and the same
  after any faithful algebra map; when `q ≠ 0`, `subst_formalW_ne_zero` deduces `w(q) ≠ 0` from
  `HasSubst q` and `NoZeroDivisors S`, and `algebraMap_subst_formalW_ne_zero` deduces nonvanishing
  in `KK` from `IsReduced KK`, `FaithfulSMul`, and `constantCoeff q = 0`.
* `WeierstrassCurve.formalWCoeff_recurrence`: the coefficientwise recurrence — each coefficient
  of `w(z)` above the leading one, from the strictly earlier ones. This is the form to compute
  with; the strong recursion behind `formalWCoeff` is an implementation detail.
* `WeierstrassCurve.formalWCoeff_zero`, `_one`, `_two`, `_three`,
  `WeierstrassCurve.formalWCoeff_eq_zero_of_lt`, and `WeierstrassCurve.formalW_ne_zero`: the
  series begins `w(z) = z ^ 3 + ⋯`, so it is nonzero over a nontrivial semiring.
* `WeierstrassCurve.formalW_eq_X_pow_mul_formalU`: `w(z) = z ^ 3 * u(z)`, where
  `WeierstrassCurve.constantCoeff_formalU` gives `u(0) = 1`. Over a `CommRing` that makes `u(z)`
  a unit; at the `CommSemiring` generality of that section it does not.

## Scope

This is the `w`-expansion only, the foundation of the formal group of `W`; the group law
`F(z₁, z₂)` is not here. Mathlib's `FormalGroup` (`Mathlib/RingTheory/FormalGroup/Basic.lean`)
bundles an associativity proof, and associativity of the Weierstrass group law is a separate
theorem of real depth, so a `FormalGroup` term cannot be produced from the `w`-expansion alone.
The directory anticipates that later work.

## Provenance

Adapted from the AINTLIB `HasseWeil` project (`github.com/CBirkbeck/AINTLIB`, Apache-2.0, at
`dev/hasse-weil @ 513e83879e2f`), `HasseWeil/FormalGroup.lean`, declarations `formalW_step`,
`formalW_coeff`, `formalW`, `formalU_coeff`, the `formalW_coeff_*` lemmas and `formalW_recurrence`.

The statement of uniqueness at an arbitrary parameter is adapted from Michael Stoll's
`EllipticCurves` project (`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, at
`66889eada51a`), `EllipticCurves/WeierstrassFormalGroup/Chord.lean`, declarations `wStepAt` and
`eq_of_wStepAt_fixed`. There the equation is a `def` used only internally; here it is the public
`wEquationRHS`, so the existing statements in this file are phrased through it too. The univariate
proof is not Stoll's: that argues by contraction for the `z`-adic filtration, which needs
subtraction, whereas the coefficient induction used for `eq_of_wEquation` works at the
`CommSemiring` generality of everything in this file except the substitution lemmas, which are
`CommRing` for the projective-point identity and because Mathlib's `PowerSeries.subst` is.

The multivariate uniqueness statement `eq_of_wEquation_mvPowerSeries` is adapted from the same
project's `EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean`, declarations `mvWStepAt` and
`eq_of_mvWStepAt_fixed`. Two things there are deliberately not ported. Stoll's `mvWStepAt` is a
second copy of the equation; `wEquationRHS` is stated over an arbitrary `R`-algebra, so reading it
in `MvPowerSeries σ R` already *is* that definition. And Stoll's contraction argument for the
filtration by total degree, with its private predicate `LowVanish k f` and the lemmas around it,
is replaced by a unit argument that also drops the hypothesis on the parameter: the difference of
two solutions is killed by `1 - M`, for a series `M` with nilpotent constant coefficient.

Also from Stoll's `EllipticCurves` project (at the same commit):
* `nonsingular_of_wEquation` adapts `chord_point_nonsingular` from
  `EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean` (`FieldChord` section).
* `algebraMap_subst_formalW_wEquation` adapts `rho_weierstrass` from
  `EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean` (`Domain` section).
* `subst_formalW_ne_zero` (and its faithful-algebra-map companion
  `algebraMap_subst_formalW_ne_zero`) adapts `subst_wSeries_ne_zero` from
  `EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean` (`Domain` section), where Stoll's
  `wSeries` is renamed `formalW` here.

Changes from the AINTLIB source. Its convolution helpers `conv₂` and `conv₃`, and its
coefficient and truncation lemmas for them, are stated only for `formalW`, although none of
those proofs uses anything about that series. Generalised to an arbitrary series — and to a
`Semiring`, which is all they need — they are not elliptic-curve material at all, and live in
`TauCeti.RingTheory.PowerSeries.SelfConvolution`, which this file imports and which carries
their attribution.

The AINTLIB source works over a commutative ring. Nothing there needs additive inverses — the
equation, the recursion and both halves of IV.1.1(a) use only sums and products — so everything
here is stated over a `CommSemiring`, except the projective-point identity (which uses `-1`)
and the substitution lemmas (which need Mathlib's `PowerSeries.subst`), which require a
`CommRing`.

The AINTLIB source does **not** prove uniqueness: its closing note records that the factoring
step is blocked by a `PowerSeries` typeclass gap (`RightDistribClass` and `IsRightCancelAdd`
failing to synthesize), and names coefficient induction as the untried alternative. That is the
route `eq_formalW_of_wEquation` takes here. Stoll's project does prove uniqueness, by the
contraction route recorded above rather than by the coefficient induction used here for the
univariate statement.

The AINTLIB source's own generic formal-group scaffolding (`FormalGroupLaw`,
`bmul`, `binv`, `bpow`, `bcomp`) is deliberately not ported: it predates and duplicates Mathlib's
`Mathlib/RingTheory/FormalGroup/Basic.lean`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.1.
-/

public section

namespace WeierstrassCurve

variable {R : Type*} [CommSemiring R]

/-! ### The series `w(z)` -/

/-- One step of the recursion defining `formalWCoeff`: the coefficient of `z ^ n` in
`z ^ 3 + a₁ z w + a₂ z ^ 2 w + a₃ w ^ 2 + a₄ z w ^ 2 + a₆ w ^ 3`, given the earlier
coefficients `ih` of `w`.

This is the implementation of the strong recursion and is deliberately not part of the API;
`formalWCoeff_recurrence` is the recurrence to use downstream. -/
private def formalWStep (W : WeierstrassCurve R) (n : ℕ) (ih : ∀ m, m < n → R) : R :=
  if n < 3 then 0 else if n = 3 then 1 else
  let w : ℕ → R := fun m => if h : m < n then ih m h else 0
  W.a₁ * w (n - 1) + W.a₂ * w (n - 2) + W.a₃ * PowerSeries.selfConvTwo w n +
    W.a₄ * PowerSeries.selfConvTwo w (n - 1) + W.a₆ * PowerSeries.selfConvThree w n

/-- The coefficients of the `w`-expansion of `W`. -/
noncomputable def formalWCoeff (W : WeierstrassCurve R) : ℕ → R :=
  WellFoundedRelation.wf.fix (formalWStep W)

/-- The `w`-expansion `w(z)` of `W`, as a power series. -/
noncomputable def formalW (W : WeierstrassCurve R) : PowerSeries R :=
  PowerSeries.mk (formalWCoeff W)

/-- The coefficients of the unit part `u(z) = w(z) / z ^ 3` of the `w`-expansion. -/
noncomputable def formalUCoeff (W : WeierstrassCurve R) : ℕ → R :=
  fun n => formalWCoeff W (n + 3)

/-- The unit part `u(z) = w(z) / z ^ 3` of the `w`-expansion, as a power series. -/
noncomputable def formalU (W : WeierstrassCurve R) : PowerSeries R :=
  PowerSeries.mk (formalUCoeff W)

variable (W : WeierstrassCurve R)

/-- Unfolding `formalWCoeff` through its defining recursion. -/
private theorem formalWCoeff_eq_step (n : ℕ) :
    formalWCoeff W n = formalWStep W n fun m _ => formalWCoeff W m := by
  unfold formalWCoeff
  rw [WellFoundedRelation.wf.fix_eq]
  rfl

@[simp]
theorem formalWCoeff_zero : formalWCoeff W 0 = 0 := by
  rw [formalWCoeff_eq_step]; rfl

@[simp]
theorem formalWCoeff_one : formalWCoeff W 1 = 0 := by
  rw [formalWCoeff_eq_step]; rfl

@[simp]
theorem formalWCoeff_two : formalWCoeff W 2 = 0 := by
  rw [formalWCoeff_eq_step]; rfl

@[simp]
theorem formalWCoeff_three : formalWCoeff W 3 = 1 := by
  rw [formalWCoeff_eq_step]; rfl

/-- The `w`-expansion has no terms below degree `3`. -/
theorem formalWCoeff_eq_zero_of_lt {n : ℕ} (hn : n < 3) : formalWCoeff W n = 0 := by
  interval_cases n
  exacts [formalWCoeff_zero W, formalWCoeff_one W, formalWCoeff_two W]

/-- The recurrence characterising the coefficients of `w(z)` above the leading term: each is
determined by the strictly earlier ones. This is the coefficientwise form of
`formalW_wEquation`, and the intended way to compute with `formalWCoeff`. -/
theorem formalWCoeff_recurrence {n : ℕ} (hn : 3 < n) :
    formalWCoeff W n =
      W.a₁ * formalWCoeff W (n - 1) + W.a₂ * formalWCoeff W (n - 2) +
        W.a₃ * PowerSeries.selfConvTwo (formalWCoeff W) n +
        W.a₄ * PowerSeries.selfConvTwo (formalWCoeff W) (n - 1) +
        W.a₆ * PowerSeries.selfConvThree (formalWCoeff W) n := by
  have h1 : ¬ n < 3 := by omega
  have h2 : ¬ n = 3 := by omega
  have h5 : n - 1 < n := by omega
  have h6 : n - 2 < n := by omega
  rw [formalWCoeff_eq_step]
  unfold formalWStep
  dsimp only
  simp only [h1, h2, h5, h6, ite_true, ite_false, dite_eq_ite]
  rw [PowerSeries.selfConvTwo_truncate _ (formalWCoeff_zero W) n,
    PowerSeries.selfConvTwo_truncate_of_lt _ h5,
    PowerSeries.selfConvThree_truncate _ (formalWCoeff_zero W) n]

/-- The unit-part coefficients are the coefficients of `w(z)` shifted down by three. -/
@[simp]
theorem formalUCoeff_apply (n : ℕ) : formalUCoeff W n = formalWCoeff W (n + 3) := (rfl)

@[simp]
theorem coeff_formalW (n : ℕ) : PowerSeries.coeff n (formalW W) = formalWCoeff W n :=
  PowerSeries.coeff_mk n _

@[simp]
theorem coeff_formalU (n : ℕ) : PowerSeries.coeff n (formalU W) = formalUCoeff W n :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_formalW : PowerSeries.constantCoeff (formalW W) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalW, formalWCoeff_zero]

@[simp]
theorem constantCoeff_formalU : PowerSeries.constantCoeff (formalU W) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalU]
  exact formalWCoeff_three W

/-- The `w`-expansion factors through its unit part: `w(z) = z ^ 3 * u(z)`, where
`constantCoeff_formalU` gives `u(0) = 1`. -/
theorem formalW_eq_X_pow_mul_formalU : formalW W = PowerSeries.X ^ 3 * formalU W := by
  ext n
  rw [coeff_formalW, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_formalU, formalUCoeff_apply, Nat.sub_add_cancel h]
  · exact formalWCoeff_eq_zero_of_lt W (by omega)

/-- The `w`-expansion is nonzero over any nontrivial ring, since its `z ^ 3` coefficient is `1`. -/
@[simp]
theorem formalW_ne_zero [Nontrivial R] : formalW W ≠ 0 := by
  intro h
  have h3 := congrArg (PowerSeries.coeff 3) h
  rw [coeff_formalW, formalWCoeff_three, map_zero] at h3
  exact one_ne_zero h3

/-! ### The `w`-equation -/

/-- The right-hand side of the `w`-equation, with the parameter series `q` in place of `z` and
the unknown `v` in place of `w`:

`q ^ 3 + a₁ q v + a₂ q ^ 2 v + a₃ v ^ 2 + a₄ q v ^ 2 + a₆ v ^ 3`.

The `w`-expansion is the solution at the parameter `q = z`, but the formal group needs solutions
at other parameters — substituting a series into `w(z)` solves the equation at that series — so
the parameter is left free. Every occurrence of the unknown is multiplied by `q` or sits in a
square or a cube, which is what makes the solution unique (`eq_of_wEquation`).

Rewrite with `wEquationRHS_def` rather than unfolding this definition. -/
noncomputable def wEquationRHS {A : Type*} [CommSemiring A] [Algebra R A]
    (W : WeierstrassCurve R) (q v : A) : A :=
  q ^ 3 + algebraMap R A W.a₁ * q * v + algebraMap R A W.a₂ * q ^ 2 * v +
    algebraMap R A W.a₃ * v ^ 2 + algebraMap R A W.a₄ * q * v ^ 2 + algebraMap R A W.a₆ * v ^ 3

/-- The defining formula for `wEquationRHS`. -/
theorem wEquationRHS_def {A : Type*} [CommSemiring A] [Algebra R A] (W : WeierstrassCurve R)
    (q v : A) :
    wEquationRHS W q v =
      q ^ 3 + algebraMap R A W.a₁ * q * v + algebraMap R A W.a₂ * q ^ 2 * v +
        algebraMap R A W.a₃ * v ^ 2 + algebraMap R A W.a₄ * q * v ^ 2 +
        algebraMap R A W.a₆ * v ^ 3 :=
  (rfl)

/-- An algebra homomorphism carries the right-hand side of the `w`-equation to the same
expression at the images of its parameter and unknown. -/
@[simp]
theorem _root_.AlgHom.map_wEquationRHS {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (W : WeierstrassCurve R) (q v : A) :
    f (wEquationRHS W q v) = wEquationRHS W (f q) (f v) := by
  simp only [wEquationRHS_def, map_add, map_mul, map_pow, AlgHom.commutes]

/-- The right-hand side of the `w`-equation commutes with an algebra map, both the parameter and
the unknown being carried along. This is the element-level companion of `map_wEquationRHS`, which
transports series along a ring homomorphism; here the coefficients stay put and only the two
arguments move up the tower. -/
@[simp]
theorem algebraMap_wEquationRHS {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (q v : A) :
    algebraMap A B (wEquationRHS W q v) =
      wEquationRHS W (algebraMap A B q) (algebraMap A B v) :=
  AlgHom.map_wEquationRHS (IsScalarTower.toAlgHom R A B) W q v

section Equation

variable {O : Type*} [CommRing O] {K : Type*} [Field K] [Algebra O K]

/-- **The `w`-equation is the Weierstrass equation read in the coordinates `z = -x / y`,
`w = -1 / y`.** Clearing the denominators of `y ^ 2 + a₁ x y + a₃ y = x ^ 3 + a₂ x ^ 2 + a₄ x + a₆`
at `x = z / w`, `y = -1 / w` is what produces that equation in the first place; this is the
converse reading, from a point of the curve to a solution of the equation. For `y = 0` both sides
are `0`, by the convention `y⁻¹ = 0`.

The hypothesis is `Equation`, not `Nonsingular`: nothing here needs the point to be smooth. -/
theorem wEquation_of_equation (W : WeierstrassCurve O) {x y : K}
    (hxy : (W.baseChange K).toAffine.Equation x y) :
    -y⁻¹ = wEquationRHS W (-(x / y)) (-y⁻¹) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [wEquationRHS_def]
  rw [WeierstrassCurve.Affine.equation_iff] at hxy
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at hxy
  rw [wEquationRHS_def]
  field_simp
  linear_combination -hxy

end Equation

/-- The `w`-equation in `R⟦z⟧` itself, where the structure map is `PowerSeries.C`. This is the
spelling the coefficient lemmas below match against. -/
theorem wEquationRHS_powerSeries (W : WeierstrassCurve R) (q v : PowerSeries R) :
    wEquationRHS W q v =
      q ^ 3 + PowerSeries.C W.a₁ * q * v + PowerSeries.C W.a₂ * q ^ 2 * v +
        PowerSeries.C W.a₃ * v ^ 2 + PowerSeries.C W.a₄ * q * v ^ 2 +
        PowerSeries.C W.a₆ * v ^ 3 :=
  (rfl)

/-- The `n`-th coefficient of the right-hand side of the `w`-equation, for an arbitrary series
`w`, expressed through the coefficients of `w` itself. Every occurrence of `w` on the right is
multiplied by `X` or appears in a square or a cube. -/
private theorem coeff_wEquationRHS (w : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (wEquationRHS W PowerSeries.X w) =
      (if n = 3 then 1 else 0) +
        W.a₁ * (if 1 ≤ n then PowerSeries.coeff (n - 1) w else 0) +
        W.a₂ * (if 2 ≤ n then PowerSeries.coeff (n - 2) w else 0) +
        W.a₃ * PowerSeries.selfConvTwo (fun k => PowerSeries.coeff k w) n +
        W.a₄ * (if 1 ≤ n then
            PowerSeries.selfConvTwo (fun k => PowerSeries.coeff k w) (n - 1)
          else 0) +
        W.a₆ * PowerSeries.selfConvThree (fun k => PowerSeries.coeff k w) n := by
  rw [wEquationRHS_powerSeries]
  -- `PowerSeries.coeff_C_mul` and `PowerSeries.coeff_X_pow_mul'` each need their argument in the
  -- shape `C a * (X ^ d * f)`, so first reassociate the three products and write the bare `X` as
  -- `X ^ 1`. Rewriting `← pow_one` directly is not an option: it would also fire inside `X ^ 3`.
  have hX1 : ∀ (a : R) (f : PowerSeries R),
      PowerSeries.C a * PowerSeries.X * f = PowerSeries.C a * (PowerSeries.X ^ 1 * f) := by
    intro a f
    rw [pow_one, mul_assoc]
  have hX2 : ∀ (a : R) (f : PowerSeries R),
      PowerSeries.C a * PowerSeries.X ^ 2 * f = PowerSeries.C a * (PowerSeries.X ^ 2 * f) :=
    fun a f => mul_assoc _ _ _
  rw [hX1 W.a₁ w, hX2 W.a₂ w, hX1 W.a₄ (w ^ 2)]
  -- Two passes, and the order is load-bearing: `coeff_pow_three_eq_selfConvThree` also matches
  -- the leading `X ^ 3`, so that term must be resolved by `coeff_X_pow` before the convolution
  -- lemmas run.
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow]
  simp only [PowerSeries.coeff_pow_two_eq_selfConvTwo,
    PowerSeries.coeff_pow_three_eq_selfConvThree]

/-- **Silverman AEC IV.1.1(a), existence.** The `w`-expansion satisfies the equation obtained
from the Weierstrass equation of `W` by the substitution `x = z / w`, `y = -1 / w`. -/
theorem formalW_wEquation :
    formalW W =
      wEquationRHS W PowerSeries.X (formalW W) := by
  have hlow : ∀ k, k < 3 → formalWCoeff W k = 0 := fun _ hk => formalWCoeff_eq_zero_of_lt W hk
  have hc2 : ∀ m, m < 6 → PowerSeries.selfConvTwo (formalWCoeff W) m = 0 :=
    fun _ hm => PowerSeries.selfConvTwo_eq_zero hlow hm
  have hc3 : ∀ m, m < 9 → PowerSeries.selfConvThree (formalWCoeff W) m = 0 :=
    fun _ hm => PowerSeries.selfConvThree_eq_zero hlow hm
  ext n
  rw [coeff_wEquationRHS]
  simp only [coeff_formalW]
  rcases lt_trichotomy n 3 with h | h | h
  · interval_cases n <;> simp [hc2, hc3]
  · subst h
    simp [hc2, hc3]
  · have h2 : ¬ n = 3 := by omega
    have h3 : 1 ≤ n := by omega
    have h4 : 2 ≤ n := by omega
    rw [formalWCoeff_recurrence W h]
    simp only [h2, h3, h4, ite_true, ite_false]
    ring

/-! ### Uniqueness at a parameter with vanishing constant coefficient

The formal group needs uniqueness not only at the parameter `z` but at any parameter series
with vanishing constant coefficient, because the inverse and the group law are obtained by
substituting one series into another, and such a substitution solves the equation at the
substituted parameter rather than at `z`. Vanishing of the constant coefficient is exactly what
makes the equation determine its solution: it is what forces the `n`-th coefficient of the
right-hand side to depend only on the earlier coefficients of the unknown.
-/

/-- The `n`-th coefficient of the right-hand side of the `w`-equation depends only on the
coefficients of the unknown strictly below `n`. This is the whole content of uniqueness: every
occurrence of the unknown is multiplied by the parameter, which has vanishing constant
coefficient, or sits in a square or a cube of a series with vanishing constant coefficient. -/
private theorem coeff_wEquationRHS_congr {q v v' : PowerSeries R}
    (hq : PowerSeries.constantCoeff q = 0) (hv : PowerSeries.constantCoeff v = 0)
    (hv' : PowerSeries.constantCoeff v' = 0) {n : ℕ}
    (h : ∀ m, m < n → PowerSeries.coeff m v = PowerSeries.coeff m v') :
    PowerSeries.coeff n (wEquationRHS W q v) = PowerSeries.coeff n (wEquationRHS W q v') := by
  have hv0 : (fun k => PowerSeries.coeff k v) 0 = 0 := by
    simpa using hv
  have hv'0 : (fun k => PowerSeries.coeff k v') 0 = 0 := by
    simpa using hv'
  have hsq : ∀ m, m ≤ n → PowerSeries.coeff m (v ^ 2) = PowerSeries.coeff m (v' ^ 2) := by
    intro m hm
    rw [PowerSeries.coeff_pow_two_eq_selfConvTwo, PowerSeries.coeff_pow_two_eq_selfConvTwo]
    exact PowerSeries.selfConvTwo_congr hv0 hv'0 fun k hk => h k (by omega)
  have hcb : PowerSeries.coeff n (v ^ 3) = PowerSeries.coeff n (v' ^ 3) := by
    rw [PowerSeries.coeff_pow_three_eq_selfConvThree,
      PowerSeries.coeff_pow_three_eq_selfConvThree]
    exact PowerSeries.selfConvThree_congr hv0 hv'0 h
  have hq2 : PowerSeries.constantCoeff (q ^ 2) = 0 := by
    rw [map_pow, hq]
    simp
  rw [wEquationRHS_powerSeries, wEquationRHS_powerSeries]
  simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_mul_congr hq h, PowerSeries.coeff_mul_congr hq2 h, hsq n le_rfl,
    PowerSeries.coeff_mul_congr hq fun m hm => hsq m hm.le, hcb]

/-- **Uniqueness of the solution of the `w`-equation.** Two power series with vanishing constant
coefficient that satisfy the `w`-equation at the same parameter series `q` are equal, provided
`q` too has vanishing constant coefficient.

The hypothesis on `q` is what drives the induction: it is exactly what makes the `n`-th
coefficient of the right-hand side depend only on the coefficients of the unknown strictly below
`n`, so that the equation determines its solution one coefficient at a time.

`eq_formalW_of_wEquation` is the case `q = z`, where the solution is moreover identified as
`formalW W`. -/
theorem eq_of_wEquation {q v v' : PowerSeries R} (hq : PowerSeries.constantCoeff q = 0)
    (hv : PowerSeries.constantCoeff v = 0) (hv' : PowerSeries.constantCoeff v' = 0)
    (h : v = wEquationRHS W q v) (h' : v' = wEquationRHS W q v') : v = v' := by
  ext n
  -- Each coefficient is determined by the strictly earlier ones, by `coeff_wEquationRHS_congr`.
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hL := congrArg (PowerSeries.coeff n) h
    have hR := congrArg (PowerSeries.coeff n) h'
    rw [hL, hR]
    exact coeff_wEquationRHS_congr W hq hv hv' ih

/-- **Silverman AEC IV.1.1(a), uniqueness.** A power series with vanishing constant coefficient
that satisfies the `w`-equation is `formalW W`. Together with `formalW_wEquation` this is the
full statement of Silverman AEC IV.1.1(a): `formalW W` is *the* such series.

Only `constantCoeff w = 0` is assumed: the equation at degrees `1` and `2` then forces those two
coefficients to vanish as well, because every occurrence of `w` on its right-hand side is
multiplied by `X` or sits in a square or a cube. -/
theorem eq_formalW_of_wEquation (w : PowerSeries R)
    (h0 : PowerSeries.constantCoeff w = 0)
    (hw : w = wEquationRHS W PowerSeries.X w) :
    w = formalW W :=
  eq_of_wEquation W (by simp) h0 (by simp) hw (formalW_wEquation W)

/-! ### Uniqueness over a multivariate power series ring

`eq_of_wEquation` argues by strong induction on the coefficient index, which needs that index to be
linearly ordered. Over `MvPowerSeries σ S` no such order is available, so the argument is a unit
argument instead: the difference of two solutions is killed by `1 - M`, where `M` has nilpotent
constant coefficient, hence `1 - M` is a unit. That argument needs additive inverses in the
*coefficient algebra* `S`, and only there, which is why `[CommRing S]` appears below while the
curve's base ring `R` stays a `CommSemiring`; the two uniqueness statements are siblings and
neither subsumes the other.
-/

/-- **Uniqueness of the solution of the `w`-equation over a multivariate power series ring.** Two
series with vanishing constant coefficient that satisfy the `w`-equation at the same parameter `q`
are equal.

No hypothesis on `q` is needed: the constant coefficient of the equation at a series `v` with
vanishing constant coefficient reads `q₀ ^ 3 = 0`, so `q` has nilpotent constant coefficient. The
difference of two solutions is then killed by `1 - M`, where `M` has nilpotent constant
coefficient, and `1 - M` is a unit.

The coefficients are taken in an arbitrary `R`-algebra `S`, matching `wEquationRHS` itself and the
substitution lemmas, so the statement survives scalar extension of the curve's base ring.

This is `eq_of_wEquation` one index type up. It is not a generalisation of it: the argument here
subtracts, so it needs `[CommRing S]` on the coefficient algebra, whereas the univariate statement
needs no inverses at all. The base ring `R` is a `CommSemiring` in both.
-/
theorem eq_of_wEquation_mvPowerSeries {σ S : Type*} [CommRing S] [Algebra R S]
    {q v v' : MvPowerSeries σ S} (hv : MvPowerSeries.constantCoeff v = 0)
    (hv' : MvPowerSeries.constantCoeff v' = 0) (h : v = wEquationRHS W q v)
    (h' : v' = wEquationRHS W q v') : v = v' := by
  -- The constant coefficient of the equation forces `q₀ ^ 3 = 0`.
  have hq : IsNilpotent (MvPowerSeries.constantCoeff q) := by
    refine ⟨3, ?_⟩
    have := congrArg MvPowerSeries.constantCoeff h
    simpa [wEquationRHS_def, hv] using this.symm
  -- The difference is `M * (v - v')`, for a series `M` with nilpotent constant coefficient.
  set M : MvPowerSeries σ S :=
    algebraMap R (MvPowerSeries σ S) W.a₁ * q + algebraMap R (MvPowerSeries σ S) W.a₂ * (q * q) +
      algebraMap R (MvPowerSeries σ S) W.a₃ * (v + v') +
      algebraMap R (MvPowerSeries σ S) W.a₄ * (q * (v + v')) +
      algebraMap R (MvPowerSeries σ S) W.a₆ * (v * v + v * v' + v' * v') with hM
  have hdiff : (1 - M) * (v - v') = 0 := by
    have := congrArg₂ (· - ·) h h'
    rw [wEquationRHS_def, wEquationRHS_def] at this
    rw [hM]
    linear_combination this
  have hMnil : IsNilpotent (MvPowerSeries.constantCoeff M) := by
    have : MvPowerSeries.constantCoeff M =
        algebraMap R S W.a₁ * MvPowerSeries.constantCoeff q +
          algebraMap R S W.a₂ *
            (MvPowerSeries.constantCoeff q * MvPowerSeries.constantCoeff q) := by
      simp [hM, hv, hv', MvPowerSeries.algebraMap_apply]
    rw [this]
    exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_left hq)
      ((Commute.all _ _).isNilpotent_mul_left ((Commute.all _ _).isNilpotent_mul_left hq))
  have hunit : IsUnit (1 - M) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one]
    exact hMnil.isUnit_one_sub
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hdiff)

/-! ### Substituting into the equation

Substituting a series into the `w`-equation gives the equation at the substituted parameters. The
`w`-equation makes sense in any commutative `R`-algebra, and substitution is an `R`-algebra map, so
this is just the statement that `wEquationRHS` is built from `+`, `*`, `^` and the structure map.

With `constantCoeff q = 0` — strictly stronger than `PowerSeries.HasSubst q`, which asks only that
the constant coefficient be nilpotent — this combines with `eq_of_wEquation` to identify the
substituted solution, which is `eq_subst_formalW_of_wEquation`.

Mathlib's `PowerSeries.subst` is defined only over a `CommRing`, so this section is stated there;
everything above needs no such hypothesis and keeps the `CommSemiring` of the rest of this file.
-/

section CommRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- For `q` and `v` in a commutative `R`-algebra, the projective Weierstrass equation at
`[q : -1 : v]` is equivalent to the `w`-equation
`v = q ^ 3 + a₁ q v + a₂ q ^ 2 v + a₃ v ^ 2 + a₄ q v ^ 2 + a₆ v ^ 3` (`wEquationRHS`).
`wEquation_of_equation` is the implication from left to right for a solution `(x, y)` of the
affine Weierstrass equation over a field, where for `y ≠ 0` we have
`[x : y : 1] = [-x / y : -1 : -1 / y]`; for `y = 0` the implication holds only because
`q = v = 0` under `y⁻¹ = 0`. -/
theorem Projective.equation_neg_one_iff_wEquation (W' : Projective R) {S : Type*} [CommRing S]
    [Algebra R S] (q v : S) :
    (W'.map (algebraMap R S)).Equation ![q, -1, v] ↔ v = wEquationRHS W' q v := by
  rw [Projective.equation_iff, wEquationRHS_def]
  simp only [Matrix.cons_val, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

/-- **The converse reading of `wEquation_of_equation`**, with smoothness: if `(q, w)` satisfies
the `w`-equation over a field `F` with `w ≠ 0` and `W.Δ ≠ 0`, then `(q / w, -1 / w)` is a
nonsingular affine point of `W`. -/
theorem nonsingular_of_wEquation {F : Type*} [Field F] (W : WeierstrassCurve F) {q w : F}
    (hw : w = wEquationRHS W q w) (hw0 : w ≠ 0) (hΔ : W.Δ ≠ 0) :
    W.toAffine.Nonsingular (q / w) (-1 / w) := by
  have heq : W.toProjective.Equation ![q, -1, w] := by
    have h := (W.toProjective.equation_neg_one_iff_wEquation q w).mpr hw
    rwa [Algebra.algebraMap_self, Projective.map, WeierstrassCurve.map_id] at h
  exact (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    ((Projective.equation_of_Z_ne_zero (P := ![q, -1, w]) hw0).mp heq)

/-- The `w`-expansion gives a point of the projective Weierstrass equation
in the chart with second coordinate `-1`. -/
theorem equation_formalW_point :
    (W.map (PowerSeries.C : R →+* PowerSeries R)).toProjective.Equation
      ![PowerSeries.X, -1, formalW W] :=
  (W.toProjective.equation_neg_one_iff_wEquation PowerSeries.X (formalW W)).mpr
    (formalW_wEquation W)

/-- Substitution passes through the `w`-equation, carrying both the parameter and the unknown with
it. Both sides are read in the target algebra, which is why `wEquationRHS` is stated for an
arbitrary `R`-algebra: substituting a one-variable series into it lands in `MvPowerSeries τ S`. -/
theorem subst_wEquationRHS {τ S : Type*} [CommRing S] [Algebra R S] {a : MvPowerSeries τ S}
    (ha : PowerSeries.HasSubst a) (q v : PowerSeries R) :
    PowerSeries.subst a (wEquationRHS W q v) =
      wEquationRHS W (PowerSeries.subst a q) (PowerSeries.subst a v) := by
  simp only [← PowerSeries.coe_substAlgHom ha, AlgHom.map_wEquationRHS]

/-- The `w`-expansion composed with a substitutable series `a` solves the `w`-equation at `a`. -/
theorem subst_formalW_wEquation {τ S : Type*} [CommRing S] [Algebra R S] {a : MvPowerSeries τ S}
    (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst a (formalW W) = wEquationRHS W a (PowerSeries.subst a (formalW W)) := by
  conv_lhs => rw [formalW_wEquation W]
  rw [subst_wEquationRHS W ha, PowerSeries.subst_X ha]

/-- A ring homomorphism compatible with a base-ring homomorphism `φ : R →+* S` carries the
right-hand side of the `w`-equation of `W` to that of `W.map φ` at the images of its parameter
and unknown. -/
theorem _root_.RingHom.map_wEquationRHS {S A B : Type*} [CommRing S] [CommSemiring A]
    [CommSemiring B] [Algebra R A] [Algebra S B] (f : A →+* B) {φ : R →+* S}
    (hf : f.comp (algebraMap R A) = (algebraMap S B).comp φ) (W : WeierstrassCurve R)
    (q v : A) :
    f (wEquationRHS W q v) = wEquationRHS (W.map φ) (f q) (f v) := by
  have h : ∀ r : R, f (algebraMap R A r) = algebraMap S B (φ r) := RingHom.congr_fun hf
  simp only [wEquationRHS_def, map_add, map_mul, map_pow, h,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]

/-- Pushing the substituted `w`-expansion into any commutative `MvPowerSeries τ S`-algebra `T`
gives a solution of the `w`-equation of `W` base-changed to `T`. -/
theorem algebraMap_subst_formalW_wEquation {τ S T : Type*} [CommRing S] [Algebra R S]
    [CommRing T] [Algebra (MvPowerSeries τ S) T] {a : MvPowerSeries τ S}
    (ha : PowerSeries.HasSubst a) :
    algebraMap (MvPowerSeries τ S) T (PowerSeries.subst a (formalW W)) =
      wEquationRHS
        (W.map ((algebraMap (MvPowerSeries τ S) T).comp (algebraMap R (MvPowerSeries τ S))))
        (algebraMap (MvPowerSeries τ S) T a)
        (algebraMap (MvPowerSeries τ S) T (PowerSeries.subst a (formalW W))) := by
  conv_lhs => rw [subst_formalW_wEquation W ha]
  exact (algebraMap (MvPowerSeries τ S) T).map_wEquationRHS rfl W _ _

/-- **The substituted `w`-expansion is the unique solution at the substituted parameter.** For a
parameter `q` with vanishing constant coefficient, any series with vanishing constant coefficient
solving the `w`-equation at `q` is `w(q)`.

This is the composite the formal group consumes: `subst_formalW_wEquation` supplies a solution and
`eq_of_wEquation` says there is only one. Note the hypothesis is `constantCoeff q = 0` rather than
`PowerSeries.HasSubst q`; the latter asks only for a nilpotent constant coefficient, which is not
enough for uniqueness. -/
theorem eq_subst_formalW_of_wEquation {q v : PowerSeries R}
    (hq : PowerSeries.constantCoeff q = 0) (hv : PowerSeries.constantCoeff v = 0)
    (h : v = wEquationRHS W q v) : v = PowerSeries.subst q (formalW W) := by
  have ha : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' hq
  refine eq_of_wEquation W hq hv ?_ h (subst_formalW_wEquation W ha)
  exact PowerSeries.constantCoeff_subst_eq_zero hq (formalW W) (constantCoeff_formalW W)

/-- Over any commutative ring, the `w`-expansion at a substitutable parameter vanishes if and only
if the cube of the parameter vanishes: `w(q) = q ^ 3 * u(q)` where `u(q)` is a unit. -/
@[simp]
theorem subst_formalW_eq_zero_iff {σ S : Type*} [CommRing S] [Algebra R S]
    {q : MvPowerSeries σ S} (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q (formalW W) = 0 ↔ q ^ 3 = 0 := by
  have hu : IsUnit (formalU W) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_formalU]; exact isUnit_one)
  have hsu : IsUnit (PowerSeries.subst q (formalU W)) := by
    simpa only [PowerSeries.coe_substAlgHom] using
      hu.map (PowerSeries.substAlgHom (R := R) (S := S) hq)
  have hw : PowerSeries.subst q (formalW W) = q ^ 3 * PowerSeries.subst q (formalU W) := by
    rw [formalW_eq_X_pow_mul_formalU, ← PowerSeries.coe_substAlgHom hq, map_mul, map_pow,
      PowerSeries.substAlgHom_X]
  rw [hw, hsu.mul_left_eq_zero]

/-- The `w`-expansion at a substitutable parameter vanishes after being pushed into a commutative
algebra `T` on which `MvPowerSeries σ S` acts faithfully if and only if `q ^ 3 = 0`. -/
theorem algebraMap_subst_formalW_eq_zero_iff {σ S T : Type*} [CommRing S] [Algebra R S]
    [CommRing T] [Algebra (MvPowerSeries σ S) T] [FaithfulSMul (MvPowerSeries σ S) T]
    {q : MvPowerSeries σ S} (hq : PowerSeries.HasSubst q) :
    algebraMap (MvPowerSeries σ S) T (PowerSeries.subst q (formalW W)) = 0 ↔ q ^ 3 = 0 := by
  rw [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (MvPowerSeries σ S) T),
    W.subst_formalW_eq_zero_iff hq]

/-- Over a ring without zero divisors, the `w`-expansion at a nonzero substitutable parameter is
itself nonzero. -/
theorem subst_formalW_ne_zero {σ S : Type*} [CommRing S] [Algebra R S] [NoZeroDivisors S]
    {q : MvPowerSeries σ S} (hq : PowerSeries.HasSubst q) (hq0 : q ≠ 0) :
    PowerSeries.subst q (formalW W) ≠ 0 := by
  rw [ne_eq, W.subst_formalW_eq_zero_iff hq]
  exact pow_ne_zero 3 hq0

/-- The `w`-expansion at a nonzero parameter with vanishing constant coefficient stays nonzero
after being pushed into a reduced ring `KK` on which `MvPowerSeries σ R` acts faithfully. -/
theorem algebraMap_subst_formalW_ne_zero {σ KK : Type*} [CommRing KK] [IsReduced KK]
    [Algebra (MvPowerSeries σ R) KK] [FaithfulSMul (MvPowerSeries σ R) KK]
    {q : MvPowerSeries σ R} (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0) :
    algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q (formalW W)) ≠ 0 := by
  have hinj := FaithfulSMul.algebraMap_injective (MvPowerSeries σ R) KK
  have := isReduced_of_injective (algebraMap (MvPowerSeries σ R) KK) hinj
  rw [ne_eq, W.algebraMap_subst_formalW_eq_zero_iff (PowerSeries.HasSubst.of_constantCoeff_zero hq)]
  exact pow_ne_zero 3 hq0

/-! ### Base change

Every coefficient of the `w`-expansion is a polynomial in `a₁, …, a₆`, so it commutes with base
change along a ring homomorphism. This is what lets an identity between `w`-expansions be proved
once over the universal Weierstrass curve and specialised to any curve.
-/

section BaseChange

variable {S : Type*} [CommRing S] (φ : R →+* S)

/-- Base change passes through the right-hand side of the `w`-equation, carrying the parameter
and the unknown with it. -/
@[simp]
theorem map_wEquationRHS (q v : PowerSeries R) :
    wEquationRHS (W.map φ) (PowerSeries.map φ q) (PowerSeries.map φ v) =
      PowerSeries.map φ (wEquationRHS W q v) :=
  ((PowerSeries.map φ).map_wEquationRHS (by ext; simp) W q v).symm

/-- **The `w`-expansion commutes with base change.** Both sides have vanishing constant
coefficient and solve the `w`-equation of `W.map φ`, and that solution is unique. -/
@[simp]
theorem map_formalW : formalW (W.map φ) = PowerSeries.map φ (formalW W) := by
  refine (eq_formalW_of_wEquation (W.map φ) _ ?_ ?_).symm
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_formalW, map_zero]
  · conv_lhs => rw [formalW_wEquation W]
    rw [← map_wEquationRHS W φ, PowerSeries.map_X]

end BaseChange

end CommRing

end WeierstrassCurve
