/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps
public import TauCeti.FieldTheory.FunctionField.PlaneCurve.KleinQuartic.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.FieldTheory.FunctionField.Differential.Weierstrass.TotalWeight
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Norm
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.Norm.Minpoly

/-!
# The Weierstrass points of the Klein quartic

Let `F = k(x, y)` be the function field of the Klein quartic, with `x` transcendental over an
algebraically closed field `k` and `x³ y + y³ + x = 0`. Away from characteristic `7` it has genus
`3` (`TauCeti.genus_eq_three_of_pow_three_mul_add_pow_three_add_eq_zero`). This file proves that
every place has Weierstrass weight at most `1` when moreover `2, 3 ≠ 0` in `k`, and deduces that
in characteristic `0` or at least `5`, other than `7`, exactly `24 = 3³ - 3` places are
Weierstrass points, each of weight `1`. Classically these are the `24` inflection points of the
plane quartic.

In genus `3`, a rational place has weight at most `1` exactly when `5` is not a gap
(`TauCeti.Place.weierstrassWeight_le_one_iff_not_isGap_five`). Each place lies on one of the affine
charts `(x, y)`, `(y / x, 1 / x)` and `(1 / y, x / y)` with regular first coordinate, and each
chart `(u, v)` satisfies `u³ v + v³ + u = 0` again, by the cyclic symmetry of the Klein quartic.
On such a chart the divisor `H = (u)_∞ ⊔ (v)_∞` cut out by the line at infinity is canonical with
`L(H)` spanned by `1, u, v`
(`TauCeti.riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous`), and `H`
vanishes at the place `P` considered. So `5` is not a gap at `P` once no nonzero `α + β u + γ v`
vanishes to order `4` at `P`.

This is a statement about lines meeting the quartic, and it is checked with the norm to `k(u)`.
The minimal polynomial of `v` over `k(u)` is `Y³ + u³ Y + u`, so the norm of `v - (m u + n)` is,
up to sign, `u³ (m u + n) + (m u + n)³ + u`, and the norm of `α + β u` is `(α + β u)³`. The order
of a norm at a place of `k(u)` bounds the order at each place above it, and neither polynomial has
a root of multiplicity `4`: for the cube this is a matter of degree, and for the line it is
`TauCeti.not_X_sub_C_pow_four_dvd_kleinQuartic_line`, a computation with the coefficients which
reduces to `7 a² = 0`. So the Klein quartic has no hyperflexes.

The count then follows from the total weight `g³ - g = 24`
(`TauCeti.finsum_weierstrassWeight`), which needs the gaps to stay distinct in `k`.

## Main results

* `TauCeti.not_X_sub_C_pow_four_dvd_kleinQuartic_line`: no line `y = m x + n` meets the affine
  Klein quartic in a single point with multiplicity four.
* `TauCeti.Place.weierstrassWeight_le_one_of_pow_three_mul_add_pow_three_add_eq_zero`: every place
  of the Klein quartic has Weierstrass weight at most `1`.
* `TauCeti.Place.ncard_setOf_weierstrassWeight_ne_zero_of_pow_three_mul_add_pow_three_add_eq_zero`:
  **the Klein quartic has `24` Weierstrass points**.

## References

* F. Klein, *Ueber die Transformation siebenter Ordnung der elliptischen Functionen*, Math. Ann.
  14 (1878), 428–471.
* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., GTM 71, Springer, 1992, Section III.5,
  for Weierstrass points and the total weight `g³ - g`.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 3.1, for the places of `F` over those of `k(u)`.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti

open AlgebraicGeometry

section Line

variable {k : Type*} [Field k]

/-- The restriction of the affine Klein quartic `x³ y + y³ + x` to the line `y = m x + n`. -/
private theorem kleinQuartic_line_eq (m n : k) :
    (X ^ 3 * (C m * X + C n) + (C m * X + C n) ^ 3 + X : k[X]) =
      C m * X ^ 4 + C (n + m ^ 3) * X ^ 3 + C (3 * m ^ 2 * n) * X ^ 2 +
        C (3 * m * n ^ 2 + 1) * X + C (n ^ 3) := by
  simp only [C_add, C_mul, C_pow, C_1, C_ofNat]
  ring

/-- The expansion of `(x - a)⁴ c`. -/
private theorem X_sub_C_pow_four_mul_C_eq (a c : k) :
    ((X - C a) ^ 4 * C c : k[X]) =
      C c * X ^ 4 + C (-4 * a * c) * X ^ 3 + C (6 * a ^ 2 * c) * X ^ 2 +
        C (-4 * a ^ 3 * c) * X + C (a ^ 4 * c) := by
  simp only [C_mul, C_pow, C_neg, C_ofNat]
  ring

/-- **No line meets the Klein quartic in a single point with multiplicity four**: away from
characteristics `2`, `3` and `7`, the restriction `x³ (m x + n) + (m x + n)³ + x` of the affine
Klein quartic to a line `y = m x + n` is not divisible by `(x - a)⁴`. -/
theorem not_X_sub_C_pow_four_dvd_kleinQuartic_line (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (h7 : (7 : k) ≠ 0) (m n a : k) :
    ¬ (X - C a) ^ 4 ∣ (X ^ 3 * (C m * X + C n) + (C m * X + C n) ^ 3 + X : k[X]) := by
  rintro ⟨q, hq⟩
  -- The quotient is a constant, by degrees.
  have hq0 : q = C (q.coeff 0) := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    refine eq_C_of_natDegree_eq_zero ?_
    have hdeg : (X ^ 3 * (C m * X + C n) + (C m * X + C n) ^ 3 + X : k[X]).natDegree ≤ 4 := by
      compute_degree
    rw [hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hq0, natDegree_pow,
      natDegree_X_sub_C] at hdeg
    omega
  rw [hq0, kleinQuartic_line_eq, X_sub_C_pow_four_mul_C_eq] at hq
  set c := q.coeff 0
  have e : ∀ i, (C m * X ^ 4 + C (n + m ^ 3) * X ^ 3 + C (3 * m ^ 2 * n) * X ^ 2 +
      C (3 * m * n ^ 2 + 1) * X + C (n ^ 3) : k[X]).coeff i =
      (C c * X ^ 4 + C (-4 * a * c) * X ^ 3 + C (6 * a ^ 2 * c) * X ^ 2 +
        C (-4 * a ^ 3 * c) * X + C (a ^ 4 * c) : k[X]).coeff i := fun i ↦ by rw [hq]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at e0 e1 e2 e3 e4
  norm_num at e0 e1 e2 e3 e4
  -- Now `c = m`, and the remaining coefficients force `7 a² = 0`.
  subst e4
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc] at e1
    norm_num at e1
  have hcn : c * n = 2 * a ^ 2 := by
    have h : (3 * c) * (c * n - 2 * a ^ 2) = 0 := by linear_combination e2
    linear_combination (mul_eq_zero.mp h).resolve_left (mul_ne_zero h3 hc)
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl : n = 0 := by simpa [hc] using hcn
    norm_num at e1
  have hc4 : c ^ 4 = 8 * a ^ 2 := by
    have h : a ^ 4 * (c ^ 4 - 8 * a ^ 2) = 0 := by
      linear_combination (c ^ 2 * n ^ 2 + 2 * a ^ 2 * c * n + 4 * a ^ 4) * hcn - c ^ 3 * e0
    linear_combination (mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 ha)
  have h5 : 5 * a + 2 * c ^ 2 = 0 := by
    have h : (2 * a) * (5 * a + 2 * c ^ 2) = 0 := by linear_combination c * e3 - hcn - hc4
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero h2 ha)
  have h7a : 7 * a ^ 2 = 0 := by linear_combination (-(5 * a - 2 * c ^ 2)) * h5 - 4 * hc4
  exact mul_ne_zero h7 (pow_ne_zero 2 ha) h7a

end Line

section RatFunc

variable {k : Type*} [Field k]

/-- Over `k(X)`, the affine Klein quartic `Y³ + X³ Y + X` is irreducible as a polynomial in `Y`:
a root would be integral over `k[X]`, hence a polynomial `p` with `p³ + X³ p + X = 0`, and
evaluating at `X = 0` twice rules this out. -/
private theorem irreducible_kleinQuartic_ratFunc :
    Irreducible (X ^ 3 + C (RatFunc.X ^ 3) * X + C RatFunc.X : (RatFunc k)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ ?_
  · have : (X ^ 3 + C (RatFunc.X ^ 3) * X + C RatFunc.X : (RatFunc k)[X]).natDegree = 3 := by
      compute_degree!
    rw [this]
    decide
  -- The root `r` is a polynomial `p`, by the integral root theorem.
  have hmon : (X ^ 3 + C (X ^ 3) * X + C X : k[X][X]).Monic := by monicity!
  have hr' : aeval r (X ^ 3 + C (X ^ 3) * X + C X : k[X][X]) = 0 := by
    simpa [RatFunc.algebraMap_X] using hr
  obtain ⟨p, rfl⟩ := isInteger_of_is_root_of_monic hmon hr'
  have hp : p ^ 3 + X ^ 3 * p + X = 0 := by
    apply IsFractionRing.injective k[X] (RatFunc k)
    simpa using hr'
  -- Evaluating at `0` shows `X ∣ p`, and then `X ∣ 1`.
  have h0 : p.coeff 0 = 0 := by
    simpa [coeff_zero_eq_eval_zero] using congrArg (eval 0) hp
  obtain ⟨q, rfl⟩ := X_dvd_iff.mpr h0
  have hq : X * (X ^ 2 * q ^ 3 + X ^ 3 * q + 1) = 0 := by linear_combination hp
  simpa using congrArg (eval 0) ((mul_eq_zero.mp hq).resolve_left X_ne_zero)

end RatFunc

namespace Place

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F]

/-- On the affine Klein quartic `x³ y + y³ + x = 0`, `y` is regular wherever `x` is. -/
private theorem ord_nonneg_of_pow_three_mul_add_pow_three_add_eq_zero {x y : F}
    (h : x ^ 3 * y + y ^ 3 + x = 0) (P : Place k F) (hx : 0 ≤ P.ord x) : 0 ≤ P.ord y := by
  by_contra! hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hsum : x ^ 3 * y + x ≠ 0 := by
    rw [show x ^ 3 * y + x = -y ^ 3 by linear_combination h]
    exact neg_ne_zero.mpr (pow_ne_zero 3 hy0)
  -- `ord (y³) = 3 ord y`, while `ord (x³ y + x) ≥ min (ord y) 0 = ord y`.
  have hmin := P.min_ord_le_ord_add hsum
  rw [show x ^ 3 * y + x = -y ^ 3 by linear_combination h, P.ord_neg, P.ord_pow] at hmin
  rcases eq_or_ne x 0 with rfl | hx0
  · simp at hmin
    omega
  rw [P.ord_mul (pow_ne_zero 3 hx0) hy0, P.ord_pow] at hmin
  omega

/-- On the affine Klein quartic, every `α + β x + γ y` is regular wherever `x` is. -/
private theorem ord_smul_add_smul_add_smul_nonneg {x y : F} (h : x ^ 3 * y + y ^ 3 + x = 0)
    (P : Place k F) (hx : 0 ≤ P.ord x) (α β γ : k) : 0 ≤ P.ord (α • (1 : F) + β • x + γ • y) := by
  have hy := ord_nonneg_of_pow_three_mul_add_pow_three_add_eq_zero h P hx
  have hc : ∀ c : k, algebraMap k F c ∈ P.integers := fun c ↦
    P.mem_integers_iff_ord_nonneg.mpr (P.ord_algebraMap c).ge
  rw [← P.mem_integers_iff_ord_nonneg] at hx hy ⊢
  simp only [Algebra.smul_def, mul_one]
  exact add_mem (add_mem (hc α) (mul_mem (hc β) hx)) (mul_mem (hc γ) hy)

/-- A place of `k(X)` at which `X` is regular is the place of some `X - a`, when `k` is
algebraically closed. -/
private theorem exists_eq_adicOfIrreducible_of_ord_X_nonneg [IsAlgClosed k]
    {P : Place k (RatFunc k)} (hP : 0 ≤ P.ord RatFunc.X) :
    ∃ a : k, P = adicOfIrreducible (irreducible_X_sub_C a) := by
  refine (eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
    (degree_eq_one_of_isAlgClosed_of_isFunctionField _ (IsFunctionField.ratFunc k))).resolve_left
    fun hinf ↦ ?_
  rw [hinf, ord_infty, RatFunc.intDegree_X] at hP
  omega

variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]

/-- The order of `z` at `P` is at most the order of its norm to `k(X)` at the place below, when
`z` is regular at every place over that place. -/
private theorem ord_le_ord_norm (P : Place k F) {z : F}
    (hz : ∀ Q : Place k F, Q.restrict k (RatFunc k) = P.restrict k (RatFunc k) → 0 ≤ Q.ord z) :
    P.ord z ≤ (P.restrict k (RatFunc k)).ord (Algebra.norm (RatFunc k) z) := by
  set s := (finite_setOf_restrict_eq k (RatFunc k) (P.restrict k (RatFunc k)) :
    {Q : Place k F | Q.restrict k (RatFunc k) = P.restrict k (RatFunc k)}.Finite).toFinset
  have hs : ∀ Q : Place k F, Q ∈ s ↔ Q.restrict k (RatFunc k) = P.restrict k (RatFunc k) :=
    fun Q ↦ by simp [s]
  rw [ord_norm_of_isFunctionField (IsFunctionField.ratFunc k) _ hs z]
  have hf : (1 : ℤ) ≤ relativeDegree k (RatFunc k) P := by
    exact_mod_cast one_le_relativeDegree k (RatFunc k) P
  refine le_trans ?_ (Finset.single_le_sum (fun Q hQ ↦
    mul_nonneg (Nat.cast_nonneg _) (hz Q ((hs Q).mp hQ))) ((hs P).mpr rfl))
  nlinarith [hz P rfl]

/-- If `X` acts as `u`, then `u` is regular at `P` exactly when `X` is regular at the place
below `P`. -/
private theorem ord_restrict_X_nonneg_iff {u : F} (hX : algebraMap (RatFunc k) F RatFunc.X = u)
    (P : Place k F) : 0 ≤ (P.restrict k (RatFunc k)).ord RatFunc.X ↔ 0 ≤ P.ord u := by
  rw [← hX, ord_algebraMap_restrict k (RatFunc k) P]
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast ramificationIdx_pos (RatFunc k) P)).symm

end Place

section Norm

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra (RatFunc k) F] {u v : F}

/-- If `X` acts as `u` and `u³ v + v³ + u = 0`, then the minimal polynomial of `v` over `k(X)` is
the affine Klein quartic `Y³ + X³ Y + X`. -/
private theorem minpoly_eq_of_pow_three_mul_add_pow_three_add_eq_zero
    (hX : algebraMap (RatFunc k) F RatFunc.X = u) (h : u ^ 3 * v + v ^ 3 + u = 0) :
    minpoly (RatFunc k) v = X ^ 3 + C (RatFunc.X ^ 3) * X + C RatFunc.X :=
  (minpoly.eq_of_irreducible_of_monic irreducible_kleinQuartic_ratFunc
    (by simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, hX]; linear_combination h)
    (by monicity!)).symm

/-- If moreover `v` generates `F` over `k(X)`, then `F / k(X)` has degree `3`. -/
private theorem finrank_eq_three_of_pow_three_mul_add_pow_three_add_eq_zero
    (hX : algebraMap (RatFunc k) F RatFunc.X = u) (hgen : (RatFunc k)⟮v⟯ = ⊤)
    (h : u ^ 3 * v + v ^ 3 + u = 0) : Module.finrank (RatFunc k) F = 3 := by
  have hmin := minpoly_eq_of_pow_three_mul_add_pow_three_add_eq_zero hX h
  have hv : IsIntegral (RatFunc k) v :=
    minpoly.ne_zero_iff.mp (by rw [hmin]; exact Monic.ne_zero (by monicity!))
  rw [← IntermediateField.finrank_top', ← hgen, IntermediateField.adjoin.finrank hv, hmin]
  compute_degree!

/-- If `X` acts as `u`, `v` generates `F` over `k(X)` and `u³ v + v³ + u = 0`, then the norm of
`v - c` to `k(X)` is `-(c³ + X³ c + X)`, the value at `c` of minus the minimal polynomial. -/
private theorem norm_sub_algebraMap_of_pow_three_mul_add_pow_three_add_eq_zero
    (hX : algebraMap (RatFunc k) F RatFunc.X = u) (hgen : (RatFunc k)⟮v⟯ = ⊤)
    (h : u ^ 3 * v + v ^ 3 + u = 0) (c : RatFunc k) :
    Algebra.norm (RatFunc k) (v - algebraMap (RatFunc k) F c) =
      -(c ^ 3 + RatFunc.X ^ 3 * c + RatFunc.X) := by
  have hfin := finrank_eq_three_of_pow_three_mul_add_pow_three_add_eq_zero hX hgen h
  have : FiniteDimensional (RatFunc k) F := Module.finite_of_finrank_pos (by omega)
  rw [Algebra.norm_eq_coeff_zero_minpoly_pow, minpoly.sub_algebraMap,
    minpoly_eq_of_pow_three_mul_add_pow_three_add_eq_zero hX h]
  have hdeg : ((X ^ 3 + C (RatFunc.X ^ 3) * X + C RatFunc.X).comp (X + C c)).natDegree = 3 := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
    compute_degree!
  rw [hdeg, hfin, coeff_zero_eq_eval_zero, eval_comp]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, zero_add]
  ring

omit [Algebra (RatFunc k) F] in
/-- `k(u, v)` with `u` transcendental and `u³ v + v³ + u = 0` is an algebraic function field. -/
private theorem isFunctionField_of_pow_three_mul_add_pow_three_add_eq_zero [Algebra k F]
    (hu : Transcendental k u) (hgen : k⟮u, v⟯ = ⊤) (h : u ^ 3 * v + v ^ 3 + u = 0) :
    IsFunctionField k F := by
  let _ := ratFuncAlgebraOfTranscendental hu
  have := isScalarTower_ratFuncAlgebraOfTranscendental hu
  have : FiniteDimensional (RatFunc k) F := Module.finite_of_finrank_pos (by
    rw [finrank_eq_three_of_pow_three_mul_add_pow_three_add_eq_zero
      (algebraMap_ratFuncAlgebraOfTranscendental_X hu)
      (adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hu (by rwa [Set.pair_comm])) h]
    omega)
  exact (IsFunctionField.ratFunc k).finite_extension

end Norm

namespace Place

variable {k : Type*} [Field k] {F : Type*} [Field F] [Algebra k F]

/-- **No element of `L(H)` vanishes to order four on the Klein quartic**: let `X` act on `F` as
`u`, with `v` generating `F` over `k(X)` and `u³ v + v³ + u = 0`. At a place where `u` is regular,
no nonzero `α + β u + γ v` has order at least `4`. The norm of such an element to `k(X)` is,
up to a constant, either a polynomial of degree at most `3` in `X` or the restriction of the
affine Klein quartic to a line, and by
`TauCeti.not_X_sub_C_pow_four_dvd_kleinQuartic_line` neither has a root of multiplicity four. -/
private theorem ord_lt_four_of_pow_three_mul_add_pow_three_add_eq_zero [IsAlgClosed k]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (h2 : (2 : k) ≠ 0)
    (h3 : (3 : k) ≠ 0) (h7 : (7 : k) ≠ 0) {u v : F}
    (hX : algebraMap (RatFunc k) F RatFunc.X = u) (hgen : (RatFunc k)⟮v⟯ = ⊤)
    (h : u ^ 3 * v + v ^ 3 + u = 0) {P : Place k F} (hu : 0 ≤ P.ord u) {α β γ : k}
    (hf : α • (1 : F) + β • u + γ • v ≠ 0) : P.ord (α • (1 : F) + β • u + γ • v) < 4 := by
  have hfin := finrank_eq_three_of_pow_three_mul_add_pow_three_add_eq_zero hX hgen h
  have : FiniteDimensional (RatFunc k) F := Module.finite_of_finrank_pos (by omega)
  set f := α • (1 : F) + β • u + γ • v with hfdef
  -- The place below `P` is the place of some `X - a`, and `f` is regular over it.
  have hX₀ := (ord_restrict_X_nonneg_iff hX P).mpr hu
  obtain ⟨a, ha⟩ := exists_eq_adicOfIrreducible_of_ord_X_nonneg hX₀
  have hreg : ∀ Q : Place k F, Q.restrict k (RatFunc k) = P.restrict k (RatFunc k) →
      0 ≤ Q.ord f := fun Q hQ ↦
    ord_smul_add_smul_add_smul_nonneg h Q ((ord_restrict_X_nonneg_iff hX Q).mp (hQ ▸ hX₀)) α β γ
  -- It suffices to write the norm of `f` as a polynomial without a root of multiplicity four.
  suffices ∃ ψ : k[X], Algebra.norm (RatFunc k) f = algebraMap k[X] (RatFunc k) ψ ∧
      ¬ (X - C a) ^ 4 ∣ ψ by
    obtain ⟨ψ, hN, hψ⟩ := this
    have hle := ord_le_ord_norm P hreg
    rw [hN, ha, ord_adicOfIrreducible_algebraMap] at hle
    by_contra! h4
    exact hψ (pow_dvd_of_le_multiplicity (by omega))
  have halg : ∀ c : k, algebraMap k F c = algebraMap (RatFunc k) F (RatFunc.C c) := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) F, RatFunc.algebraMap_eq_C]
  rcases eq_or_ne γ 0 with rfl | hγ
  · -- If `γ = 0`, then `f` lies in `k(X)` and its norm is its cube.
    have hfX : f = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (C β * X + C α)) := by
      simp [hfdef, Algebra.smul_def, halg, RatFunc.algebraMap_X, ← hX, add_comm]
    refine ⟨(C β * X + C α) ^ 3, by rw [hfX, Algebra.norm_algebraMap, hfin, map_pow], ?_⟩
    have hψ0 : (C β * X + C α : k[X]) ^ 3 ≠ 0 := by
      refine pow_ne_zero 3 fun h0 ↦ hf ?_
      rw [hfX, h0, map_zero, map_zero]
    intro hd
    have hdeg := natDegree_le_of_dvd hd hψ0
    have : ((C β * X + C α : k[X]) ^ 3).natDegree ≤ 3 := by compute_degree
    rw [natDegree_pow, natDegree_X_sub_C] at hdeg
    omega
  · -- If `γ ≠ 0`, then `f = γ (v - (m u + n))`, whose norm comes from the minimal polynomial.
    set m := -β / γ
    set n := -α / γ
    set c := algebraMap k[X] (RatFunc k) (C m * X + C n)
    have hfc : f = algebraMap (RatFunc k) F (RatFunc.C γ) * (v - algebraMap (RatFunc k) F c) := by
      simp only [hfdef, c, Algebra.smul_def, mul_one, map_add, map_mul, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, hX, ← halg, m, n, map_div₀, map_neg]
      have := (map_ne_zero (algebraMap k F)).mpr hγ
      field_simp
      ring
    refine ⟨-(C γ) ^ 3 * (X ^ 3 * (C m * X + C n) + (C m * X + C n) ^ 3 + X), ?_, ?_⟩
    · rw [hfc, map_mul, Algebra.norm_algebraMap, hfin,
        norm_sub_algebraMap_of_pow_three_mul_add_pow_three_add_eq_zero hX hgen h]
      simp only [c, map_add, map_mul, map_neg, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      ring
    · rw [(((isUnit_C.mpr (Ne.isUnit hγ)).pow 3).neg).dvd_mul_left]
      exact not_X_sub_C_pow_four_dvd_kleinQuartic_line h2 h3 h7 m n a

/-- The monomials `u ^ i v ^ j` with `i + j ≤ 1` are `1`, `u` and `v`. -/
private theorem span_pow_mul_pow_add_three_le_four_le (u v : F) :
    Submodule.span k ((fun p : ℕ × ℕ ↦ u ^ p.1 * v ^ p.2) '' {p | p.1 + p.2 + 3 ≤ 4}) ≤
      Submodule.span k {1, u, v} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, j⟩, hij, rfl⟩
  simp only [Set.mem_ofPred_eq] at hij
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨
      (i = 0 ∧ j = 1) := by omega
  all_goals exact Submodule.subset_span (by simp)

/-- **Five is not a gap on an affine chart of the Klein quartic**: let `F / k` be generated by a
transcendental `u` and an element `v` with `u³ v + v³ + u = 0`. At a place where `u` is regular,
`5` is not a gap. The divisor `H = (u)_∞ ⊔ (v)_∞` of the line at infinity is canonical, with
`L(H)` spanned by `1, u, v`, and since `H` vanishes at `P`, the space `L(H - 4P)` is zero by
`ord_lt_four_of_pow_three_mul_add_pow_three_add_eq_zero`. -/
private theorem not_isGap_five_of_ord_nonneg_of_pow_three_mul_add_pow_three_add_eq_zero
    [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h7 : (7 : k) ≠ 0) {u v : F}
    (hu : Transcendental k u) (hgen : k⟮u, v⟯ = ⊤) (h : u ^ 3 * v + v ^ 3 + u = 0)
    {P : Place k F} (hPu : 0 ≤ P.ord u) : ¬ P.IsGap 5 := by
  let _ := ratFuncAlgebraOfTranscendental hu
  have := isScalarTower_ratFuncAlgebraOfTranscendental hu
  have hX := algebraMap_ratFuncAlgebraOfTranscendental_X hu
  have hgenK : (RatFunc k)⟮v⟯ = ⊤ :=
    adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hu (by rwa [Set.pair_comm])
  have hF := isFunctionField_of_pow_three_mul_add_pow_three_add_eq_zero hu hgen h
  have hex := isIntegrallyClosedIn_of_pow_three_mul_add_pow_three_add_eq_zero h7 hu hgen h
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hu.ne_zero (by simpa using h)
  -- The canonical divisor `H = (u)_∞ ⊔ (v)_∞` and its Riemann–Roch space `span {1, u, v}`.
  have hK : MvPolynomial.aeval ![((Units.mk0 u hu.ne_zero : Fˣ) : F), (Units.mk0 v hv0 : Fˣ), 1]
      (kleinQuartic k) = 0 := by
    simpa using h
  have hsm := forall_exists_aeval_pderiv_kleinQuartic_ne_zero (AlgebraicClosure k) h7
  have hW := isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hF hex
    (divisorClass_sub_three_zsmul_sup_poles_eq_canonicalClass_of_isHomogeneous hF hex
      (isHomogeneous_kleinQuartic k) hsm hu hgen hK)
  have hspan := riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous hF
    (isHomogeneous_kleinQuartic k) hsm hu hgen hK
  set W := ((4 : ℕ) - 3 : ℤ) • (Divisor.poles hF (Units.mk0 u hu.ne_zero) ⊔
    Divisor.poles hF (Units.mk0 v hv0))
  have hWP : W.coeff P = 0 := by
    have hPv := ord_nonneg_of_pow_three_mul_add_pow_three_add_eq_zero h P hPu
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_eq_apply,
      Finsupp.sup_apply, ← WeilDivisor.coeff_eq_apply,
      ← WeilDivisor.coeff_eq_apply, Divisor.coeff_poles, Divisor.coeff_poles,
      Units.val_mk0, Units.val_mk0]
    omega
  rw [isGap_iff_dim_sub_lt hF hW (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF),
    not_lt]
  refine le_of_eq_of_le ?_ (Nat.zero_le _)
  suffices hbot : riemannRochSpace
      (W - ((5 - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) = ⊥ by
    rw [Divisor.dim_def, hbot, finrank_bot]
  -- A nonzero `f ∈ L(H - 4P)` is some `α + β u + γ v` of order at least `4` at `P`.
  refine eq_bot_iff.mpr fun f hf ↦ ?_
  rw [Submodule.mem_bot]
  by_contra hf0
  have hfW : f ∈ riemannRochSpace W := riemannRochSpace_mono (sub_le_self _ (zsmul_nonneg
    (WeilDivisor.ofPoint_nonneg P) (by omega))) hf
  obtain ⟨α, w, hw, rfl⟩ := Submodule.mem_span_insert.mp
    (span_pow_mul_pow_add_three_le_four_le u v (hspan ▸ hfW))
  obtain ⟨β, γ, rfl⟩ := Submodule.mem_span_pair.mp hw
  have hord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
  rw [WeilDivisor.coeff_sub, hWP, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_self, ← add_assoc] at hord
  have hlt := ord_lt_four_of_pow_three_mul_add_pow_three_add_eq_zero h2 h3 h7 hX hgenK h hPu
    (α := α) (β := β) (γ := γ) (by rwa [← add_assoc] at hf0)
  omega

/-- Over an algebraically closed field, an algebraic element is a constant. -/
private theorem exists_algebraMap_eq_of_isAlgebraic [IsAlgClosed k] {z : F}
    (hz : IsAlgebraic k z) : ∃ c : k, algebraMap k F c = z :=
  IsAlgClosed.isIntegral_iff_mem_range.mp hz.isIntegral

/-- **Five is not a gap on the Klein quartic**: let `F / k` be generated by a transcendental `x`
and an element `y` with `x³ y + y³ + x = 0`, over an algebraically closed field `k` in which
`2`, `3` and `7` are nonzero. Then `5` is a pole number at every place. Each place lies in one of
the affine charts `(x, y)`, `(y / x, 1 / x)` and `(1 / y, x / y)` with regular first coordinate,
all three of which satisfy the same equation by the cyclic symmetry of the Klein quartic. -/
private theorem not_isGap_five_of_pow_three_mul_add_pow_three_add_eq_zero [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h7 : (7 : k) ≠ 0) {x y : F}
    (hx : Transcendental k x) (hgen : k⟮x, y⟯ = ⊤) (h : x ^ 3 * y + y ^ 3 + x = 0)
    (P : Place k F) : ¬ P.IsGap 5 := by
  have hx0 := hx.ne_zero
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa using h)
  -- A nonzero polynomial relation for `x` contradicts its transcendence.
  have hcoeff : ∀ p : k[X], p.coeff 0 = 1 ∨ p.coeff 1 = 1 → aeval x p ≠ 0 := fun p hp hpx ↦
    hx ⟨p, fun hp0 ↦ by simp [hp0] at hp, hpx⟩
  -- Each pair of coordinates generates `F` as soon as the original ones lie in its span.
  have hgen' : ∀ u v : F, x ∈ k⟮u, v⟯ → y ∈ k⟮u, v⟯ → k⟮u, v⟯ = ⊤ := fun u v hxuv hyuv ↦
    top_le_iff.mp (hgen ▸ IntermediateField.adjoin_le_iff.mpr (by
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hxuv, hyuv⟩))
  have hu : ∀ u v : F, u ∈ k⟮u, v⟯ ∧ v ∈ k⟮u, v⟯ := fun u v ↦
    ⟨IntermediateField.subset_adjoin k _ (by simp), IntermediateField.subset_adjoin k _ (by simp)⟩
  rcases le_or_gt 0 (P.ord x) with hPx | hPx
  · exact not_isGap_five_of_ord_nonneg_of_pow_three_mul_add_pow_three_add_eq_zero h2 h3 h7 hx hgen
      h hPx
  rcases le_or_gt (P.ord x) (P.ord y) with hPy | hPy
  · -- The chart `(y / x, 1 / x)`.
    have hxm : x ∈ k⟮y / x, 1 / x⟯ := by simpa using inv_mem (hu (y / x) (1 / x)).2
    refine not_isGap_five_of_ord_nonneg_of_pow_three_mul_add_pow_three_add_eq_zero
      (u := y / x) (v := 1 / x) h2 h3 h7 (fun hyx ↦ ?_) (hgen' _ _ hxm ?_)
      (by field_simp; linear_combination h)
      (by rw [P.ord_div hy0 hx0]; omega)
    · obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_isAlgebraic hyx
      refine hcoeff (C c * X ^ 3 + C (c ^ 3) * X ^ 2 + 1) (Or.inl (by simp)) ?_
      have hy : y = algebraMap k F c * x := by rw [hc, div_mul_cancel₀ y hx0]
      have hx3 : x * (algebraMap k F c * x ^ 3 + algebraMap k F c ^ 3 * x ^ 2 + 1) = 0 := by
        rw [hy] at h
        linear_combination h
      simpa using (mul_eq_zero.mp hx3).resolve_left hx0
    · simpa [div_mul_cancel₀ y hx0] using mul_mem (hu (y / x) (1 / x)).1 hxm
  · -- The chart `(1 / y, x / y)`.
    have hym : y ∈ k⟮1 / y, x / y⟯ := by simpa using inv_mem (hu (1 / y) (x / y)).1
    refine not_isGap_five_of_ord_nonneg_of_pow_three_mul_add_pow_three_add_eq_zero
      (u := 1 / y) (v := x / y) h2 h3 h7 (fun hy ↦ ?_) (hgen' _ _ ?_ hym)
      (by field_simp; linear_combination h)
      (by rw [one_div, P.ord_inv]; omega)
    · obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_isAlgebraic
        (IsAlgebraic.inv_iff.mp (by simpa only [one_div] using hy))
      refine hcoeff (C c * X ^ 3 + X + C (c ^ 3)) (Or.inr ?_) ?_
      · rw [coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_one, coeff_C]
        norm_num
      · simp only [map_add, map_mul, map_pow, aeval_C, aeval_X]
        rw [← hc] at h
        linear_combination h
    · simpa [div_mul_cancel₀ x hy0] using mul_mem (hu (1 / y) (x / y)).2 hym

/-- **The Klein quartic has no Weierstrass points of weight more than one**: let `F / k` be
generated by a transcendental `x` and an element `y` with `x³ y + y³ + x = 0`, over an
algebraically closed field `k` in which `2`, `3` and `7` are nonzero. Then every place of `F` has
Weierstrass weight at most `1`: its gaps are `1, 2, 3` or `1, 2, 4`. -/
theorem weierstrassWeight_le_one_of_pow_three_mul_add_pow_three_add_eq_zero [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (h7 : (7 : k) ≠ 0) {x y : F}
    (hx : Transcendental k x) (hgen : k⟮x, y⟯ = ⊤) (h : x ^ 3 * y + y ^ 3 + x = 0)
    (P : Place k F) : P.weierstrassWeight ≤ 1 := by
  have hF := isFunctionField_of_pow_three_mul_add_pow_three_add_eq_zero hx hgen h
  exact (weierstrassWeight_le_one_iff_not_isGap_five hF
    (genus_eq_three_of_pow_three_mul_add_pow_three_add_eq_zero h7 hx hgen h)
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)).mpr
    (not_isGap_five_of_pow_three_mul_add_pow_three_add_eq_zero h2 h3 h7 hx hgen h P)

/-- **The Klein quartic has `24` Weierstrass points**: let `F / k` be generated by a
transcendental `x` and an element `y` with `x³ y + y³ + x = 0`, over an algebraically closed
field `k` of characteristic `0` or at least `5`, other than `7`. Then exactly `24 = 3³ - 3`
places of `F` have nonzero Weierstrass weight, each of weight `1`
(`TauCeti.Place.weierstrassWeight_le_one_of_pow_three_mul_add_pow_three_add_eq_zero`): the total
weight `g³ - g` of a curve of genus `g = 3` is spread over places of weight one. -/
theorem ncard_setOf_weierstrassWeight_ne_zero_of_pow_three_mul_add_pow_three_add_eq_zero
    [IsAlgClosed k] (hk : ringChar k = 0 ∨ 5 ≤ ringChar k) (h7 : (7 : k) ≠ 0) {x y : F}
    (hx : Transcendental k x) (hgen : k⟮x, y⟯ = ⊤) (h : x ^ 3 * y + y ^ 3 + x = 0) :
    {P : Place k F | P.weierstrassWeight ≠ 0}.ncard = 24 := by
  have hF := isFunctionField_of_pow_three_mul_add_pow_three_add_eq_zero hx hgen h
  have hex := isIntegrallyClosedIn_of_pow_three_mul_add_pow_three_add_eq_zero h7 hx hgen h
  have hg := genus_eq_three_of_pow_three_mul_add_pow_three_add_eq_zero h7 hx hgen h
  -- Neither `2` nor `3` vanishes in `k`.
  have hn : ∀ n : ℕ, 0 < n → n < 5 → (n : k) ≠ 0 := fun n hn0 hn5 hn ↦ by
    have hdvd := (CharP.cast_eq_zero_iff k (ringChar k) n).mp hn
    rcases hk with hk | hk
    · rw [hk, zero_dvd_iff] at hdvd
      omega
    · have := Nat.le_of_dvd hn0 hdvd
      omega
  have hw := weierstrassWeight_le_one_of_pow_three_mul_add_pow_three_add_eq_zero
    (by exact_mod_cast hn 2 (by norm_num) (by norm_num))
    (by exact_mod_cast hn 3 (by norm_num) (by norm_num)) h7 hx hgen h
  have hsum := finsum_weierstrassWeight hF hex fun P ↦
    P.natCast_injOn_weierstrassGaps (by rw [hg]; omega)
  rw [hg] at hsum
  rw [← finsum_one, finsum_mem_def]
  refine (finsum_congr fun P ↦ ?_).trans (hsum.trans (by norm_num))
  have := hw P
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> omega

end Place

end TauCeti
