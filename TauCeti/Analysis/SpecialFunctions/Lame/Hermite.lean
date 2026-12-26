/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Order
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.RationalFunction

/-!
# Hermite's product solution of Lamé's equation

For a period pair `L` with Weierstrass function `℘`, Lamé's equation in Weierstrass form is
`Λ′′ = (n(n + 1)℘ + B)Λ`. The product of two of its solutions solves the third-order equation

`X′′′ - 4(n(n + 1)℘ + B)X′ - 2n(n + 1)℘′X = 0`

(`PeriodPair.IsLameProductSolution`). Hermite observed that for every `B` this equation has exactly
one solution of the form `X = F(℘)` with `F` a monic polynomial of degree `n`
(`PeriodPair.lameHermitePoly`), and that for it

`X′² - 2XX′′ + 4(n(n + 1)℘ + B)X²`

is a constant (`PeriodPair.lameHermiteInvariant`). For two solutions `Λ₁`, `Λ₂` with product `X`
the same expression is the square of their Wronskian. As a function of `B`, the invariant is a
polynomial of degree `2n + 1` whose zeros correspond to the Lamé polynomials of order `n`
(Whittaker–Watson §23.7); this is what makes the Lamé potential finite-gap.

Everything is reduced to polynomial algebra in `℘`. With `℘′² = 4℘³ - g₂℘ - g₃` and
`℘′′ = 6℘² - g₂/2`, the left side of the product equation at `X = F(℘)` is `℘′ · (D F)(℘)` for an
explicit linear operator `D = PeriodPair.lameProductOperator` on `ℂ[X]`. On coefficients, `D` is
the four-term rule `PeriodPair.coeff_lameProductOperator`, whose diagonal entry
`2(2j + 1)(j(j + 1) - n(n + 1))` vanishes only at `j = n`; so `D` is invertible on the polynomials
of degree `< n` and kills exactly one monic polynomial of degree `n`. Likewise the invariant is the
polynomial `PeriodPair.lameInvariantPoly` evaluated at `℘`, and its derivative is `-2F · D F`.

## Main definitions

* `PeriodPair.IsLameProductSolutionOn`, `PeriodPair.IsLameProductSolution`: `X` solves the
  product equation on a set, or everywhere off the lattice.
* `PeriodPair.IsLameWeierstrassSolution`: `Λ` solves Lamé's equation in Weierstrass form on a set.
* `PeriodPair.lameInvariant`: the expression `X′² - 2XX′′ + 4(n(n + 1)℘ + B)X²` at a point.
* `PeriodPair.lameProductOperator`: the operator `D` on `ℂ[X]`.
* `PeriodPair.lameInvariantPoly`: the invariant of `X = F(℘)`, as a polynomial in `℘`.
* `PeriodPair.lameHermitePoly`: Hermite's polynomial `F`.
* `PeriodPair.lameHermiteInvariant`: the constant value of the invariant of `F(℘)`.

## Main results

* `PeriodPair.IsLameWeierstrassSolution.isLameProductSolutionOn_mul`: the product of two solutions
  of Lamé's equation solves the product equation.
* `PeriodPair.IsLameWeierstrassSolution.lameInvariant_mul`: its invariant is the square of the
  Wronskian.
* `PeriodPair.isLameProductSolution_eval_weierstrassP_iff`: `F(℘)` solves the product equation
  if and only if `D F = 0`.
* `PeriodPair.existsUnique_monic_lameProductOperator_eq_zero`: for every `B` exactly one monic `F`
  of degree `n` has `D F = 0`.
* `PeriodPair.eq_lameHermitePoly_iff`: `F` is Hermite's polynomial if and only if it is monic of
  degree `n` and `F(℘)` solves the product equation.
* `PeriodPair.lameInvariant_lameHermitePoly`: the invariant of Hermite's solution takes the value
  `PeriodPair.lameHermiteInvariant` everywhere off the lattice.
* `PeriodPair.lameHermitePoly_one`, `PeriodPair.lameHermiteInvariant_one`,
  `PeriodPair.lameHermitePoly_two`, `PeriodPair.lameHermiteInvariant_two`: for `n = 1`,
  `F = X - B` with invariant `4B³ - g₂B - g₃`; for `n = 2`, `F = X² - (B/3)X + B²/9 - g₂/4` with
  invariant `(B² - 3g₂)(4B³ - 9g₂B + 27g₃)/81`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §23.7, pp. 570–572.
* F. Gesztesy and H. Holden, *Soliton Equations and Their Algebro-Geometric Solutions*, Vol. I,
  Cambridge University Press, 2003, §1.2, (1.12)–(1.14), and Example 1.32.
-/

public section

open Filter Polynomial
open scoped Topology

namespace PeriodPair

variable (L : PeriodPair) (n : ℕ) (B : ℂ)

/-- The product equation of Lamé's equation in Weierstrass form on a set `U`: `X` satisfies
`X′′′ - 4(n(n + 1)℘ + B)X′ - 2n(n + 1)℘′X = 0` at every point of `U`. The product of two solutions
of `Λ′′ = (n(n + 1)℘ + B)Λ` on an open set off the lattice satisfies it there
(`PeriodPair.IsLameWeierstrassSolution.isLameProductSolutionOn_mul`). -/
def IsLameProductSolutionOn (X : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ u ∈ U, iteratedDeriv 3 X u - 4 * ((n * (n + 1) : ℂ) * ℘[L] u + B) * deriv X u -
    2 * (n * (n + 1) : ℂ) * ℘'[L] u * X u = 0

theorem isLameProductSolutionOn_def {X : ℂ → ℂ} {U : Set ℂ} :
    L.IsLameProductSolutionOn n B X U ↔
      ∀ u ∈ U, iteratedDeriv 3 X u - 4 * ((n * (n + 1) : ℂ) * ℘[L] u + B) * deriv X u -
        2 * (n * (n + 1) : ℂ) * ℘'[L] u * X u = 0 := Iff.rfl

/-- The product equation `X′′′ - 4(n(n + 1)℘ + B)X′ - 2n(n + 1)℘′X = 0` of Lamé's equation in
Weierstrass form, at every point off the lattice (Whittaker–Watson §23.7). -/
def IsLameProductSolution (X : ℂ → ℂ) : Prop :=
  L.IsLameProductSolutionOn n B X L.latticeᶜ

theorem isLameProductSolution_def {X : ℂ → ℂ} :
    L.IsLameProductSolution n B X ↔ L.IsLameProductSolutionOn n B X L.latticeᶜ := Iff.rfl

/-- The invariant `X′² - 2XX′′ + 4(n(n + 1)℘ + B)X²` of `X` at `u`. For the product of two solutions
`Λ₁`, `Λ₂` of Lamé's equation it is the square of their Wronskian
(`PeriodPair.IsLameWeierstrassSolution.lameInvariant_mul`), and for Hermite's solution it is
constant off the lattice (`PeriodPair.lameInvariant_lameHermitePoly`). -/
noncomputable def lameInvariant (X : ℂ → ℂ) (u : ℂ) : ℂ :=
  deriv X u ^ 2 - 2 * X u * deriv (deriv X) u + 4 * ((n * (n + 1) : ℂ) * ℘[L] u + B) * X u ^ 2

theorem lameInvariant_def (X : ℂ → ℂ) (u : ℂ) :
    L.lameInvariant n B X u = deriv X u ^ 2 - 2 * X u * deriv (deriv X) u +
      4 * ((n * (n + 1) : ℂ) * ℘[L] u + B) * X u ^ 2 := (rfl)

/-- The operator `D` on `ℂ[X]` with `X′′′ - 4(n(n + 1)℘ + B)X′ - 2n(n + 1)℘′X = ℘′ · (D F)(℘)` for
`X = F(℘)`:

`D F = (4X³ - g₂X - g₃)F′′′ + (18X² - 3g₂/2)F′′ + ((12 - 4n(n + 1))X - 4B)F′ - 2n(n + 1)F`. -/
noncomputable def lameProductOperator : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun F := (C 4 * X ^ 3 - C L.g₂ * X - C L.g₃) * derivative (derivative (derivative F)) +
    (C 18 * X ^ 2 - C (3 * L.g₂ / 2)) * derivative (derivative F) +
    (C (12 - 4 * (n * (n + 1) : ℂ)) * X - C (4 * B)) * derivative F -
    C (2 * (n * (n + 1) : ℂ)) * F
  map_add' F G := by simp only [map_add]; ring
  map_smul' c F := by simp only [smul_eq_C_mul, derivative_C_mul, RingHom.id_apply]; ring

theorem lameProductOperator_apply (F : ℂ[X]) :
    L.lameProductOperator n B F =
      (C 4 * X ^ 3 - C L.g₂ * X - C L.g₃) * derivative (derivative (derivative F)) +
        (C 18 * X ^ 2 - C (3 * L.g₂ / 2)) * derivative (derivative F) +
        (C (12 - 4 * (n * (n + 1) : ℂ)) * X - C (4 * B)) * derivative F -
        C (2 * (n * (n + 1) : ℂ)) * F := (rfl)

/-- **The recurrence of the product operator.** The `j`-th coefficient of `D F` involves the
coefficients `j, …, j + 3` of `F`; the diagonal entry `2(2j + 1)(j(j + 1) - n(n + 1))` vanishes
only at `j = n` (Whittaker–Watson §23.7, p. 571). -/
theorem coeff_lameProductOperator (F : ℂ[X]) (j : ℕ) :
    (L.lameProductOperator n B F).coeff j =
      2 * (2 * j + 1) * (j * (j + 1) - n * (n + 1)) * F.coeff j -
        4 * B * (j + 1) * F.coeff (j + 1) -
        L.g₂ * (j + 1) * (j + 2) * (2 * j + 3) / 2 * F.coeff (j + 2) -
        L.g₃ * (j + 1) * (j + 2) * (j + 3) * F.coeff (j + 3) := by
  rw [lameProductOperator_apply]
  simp only [sub_mul, add_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul]
  rcases j with _ | _ | _ | j <;>
    simp [coeff_X_pow_mul', coeff_X_mul, coeff_derivative] <;> ring

/-- `D` does not raise the degree. -/
theorem degree_lameProductOperator_le (F : ℂ[X]) :
    (L.lameProductOperator n B F).degree ≤ F.degree := by
  refine degree_le_iff_coeff_zero _ _ |>.2 fun m hm ↦ ?_
  have h (i : ℕ) : F.coeff (m + i) = 0 :=
    coeff_eq_zero_of_degree_lt (hm.trans_le (by exact_mod_cast Nat.le_add_right m i))
  have h₀ := h 0
  rw [add_zero] at h₀
  rw [coeff_lameProductOperator, h₀, h 1, h 2, h 3]
  ring

/-- The coefficient of `D F` in the degree of `F` is `2(2d + 1)(d(d + 1) - n(n + 1))` times the
leading coefficient of `F`, where `d` is the degree of `F`. -/
theorem coeff_lameProductOperator_natDegree (F : ℂ[X]) :
    (L.lameProductOperator n B F).coeff F.natDegree =
      2 * (2 * F.natDegree + 1) * (F.natDegree * (F.natDegree + 1) - n * (n + 1)) *
        F.leadingCoeff := by
  have h (i : ℕ) : F.coeff (F.natDegree + (i + 1)) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_lameProductOperator, h 0, h 1, h 2, leadingCoeff]
  ring

/-- A nonzero polynomial killed by `D` has degree `n`. -/
theorem natDegree_eq_of_lameProductOperator_eq_zero {F : ℂ[X]} (hF : F ≠ 0)
    (h : L.lameProductOperator n B F = 0) : F.natDegree = n := by
  have hc := L.coeff_lameProductOperator_natDegree n B F
  rw [h, coeff_zero, eq_comm] at hc
  simp only [mul_eq_zero, leadingCoeff_eq_zero, hF, or_false] at hc
  rcases hc with (hc | hc) | hc
  · norm_num at hc
  · exact absurd hc (by norm_cast)
  · have : F.natDegree * (F.natDegree + 1) = n * (n + 1) := by exact_mod_cast sub_eq_zero.1 hc
    rcases lt_trichotomy F.natDegree n with hlt | heq | hgt
    · exact absurd this (Nat.mul_lt_mul'' hlt (by omega)).ne
    · exact heq
    · exact absurd this (Nat.mul_lt_mul'' hgt (by omega)).ne'

/-- `D` kills no nonzero polynomial of degree `< n`. -/
theorem eq_zero_of_lameProductOperator_eq_zero {F : ℂ[X]} (hF : F.degree < n)
    (h : L.lameProductOperator n B F = 0) : F = 0 := by
  by_contra hF₀
  have := L.natDegree_eq_of_lameProductOperator_eq_zero n B hF₀ h
  rw [degree_eq_natDegree hF₀, this] at hF
  exact lt_irrefl _ hF

/-- `D (Xⁿ)` has degree `< n`. -/
private theorem degree_lameProductOperator_X_pow_lt :
    (L.lameProductOperator n B (X ^ n)).degree < n := by
  refine degree_lt_iff_coeff_zero _ _ |>.2 fun m hm ↦ ?_
  rw [coeff_lameProductOperator]
  simp only [coeff_X_pow]
  rcases hm.eq_or_lt with rfl | hm
  · simp
  · simp [hm.ne', (hm.trans (Nat.lt_succ_self m)).ne', (hm.trans (by omega : m < m + 2)).ne',
      (hm.trans (by omega : m < m + 3)).ne']

/-- **Hermite's polynomial exists and is unique.** For every `B` there is exactly one monic
polynomial `F` of degree `n` killed by the product operator `D`. -/
theorem existsUnique_monic_lameProductOperator_eq_zero :
    ∃! F : ℂ[X], F.Monic ∧ F.natDegree = n ∧ L.lameProductOperator n B F = 0 := by
  set D := L.lameProductOperator n B
  have hmaps : ∀ G ∈ degreeLT ℂ n, D G ∈ degreeLT ℂ n := fun G hG ↦ by
    rw [mem_degreeLT] at hG ⊢
    exact (L.degree_lameProductOperator_le n B G).trans_lt hG
  have : FiniteDimensional ℂ (degreeLT ℂ n) := (degreeLTEquiv ℂ n).symm.finiteDimensional
  have hinj : Function.Injective (D.restrict hmaps) := by
    refine (injective_iff_map_eq_zero _).2 fun G hG ↦ Subtype.ext ?_
    exact L.eq_zero_of_lameProductOperator_eq_zero n B (mem_degreeLT.1 G.property)
      (congrArg Subtype.val hG)
  have hX : -D (X ^ n) ∈ degreeLT ℂ n := by
    rw [mem_degreeLT, degree_neg]
    exact L.degree_lameProductOperator_X_pow_lt n B
  obtain ⟨G, hG⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨_, hX⟩
  have hGdeg : (G : ℂ[X]).degree < n := mem_degreeLT.1 G.property
  have hGD : D G = -D (X ^ n) := congrArg Subtype.val hG
  have hmon : (X ^ n + (G : ℂ[X])).Monic := monic_X_pow_add hGdeg
  have hnat : (X ^ n + (G : ℂ[X])).natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt (p := (X ^ n : ℂ[X])) (by rwa [degree_X_pow]),
      natDegree_X_pow]
  refine ⟨X ^ n + (G : ℂ[X]), ⟨hmon, hnat, by rw [map_add, hGD, add_neg_cancel]⟩, ?_⟩
  · rintro F ⟨hF, hFn, hDF⟩
    have hdeg : F.degree = (X ^ n + (G : ℂ[X])).degree := by
      rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree hmon.ne_zero, hFn, hnat]
    rw [← sub_eq_zero]
    refine L.eq_zero_of_lameProductOperator_eq_zero n B ?_ (by
      rw [map_sub, hDF, map_add, hGD, add_neg_cancel, sub_zero])
    have := degree_sub_lt_left hdeg hF.ne_zero (by rw [hF.leadingCoeff, hmon.leadingCoeff])
    rwa [degree_eq_natDegree hF.ne_zero, hFn] at this

/-! ### Polynomials in `℘` -/

/-- The cubic `4X³ - g₂X - g₃` with `℘′² = 4℘³ - g₂℘ - g₃`. -/
private noncomputable def cubic : ℂ[X] := C 4 * X ^ 3 - C L.g₂ * X - C L.g₃

/-- The polynomial `F′′ · (4X³ - g₂X - g₃) + F′ · (6X² - g₂/2)`, which is `(F(℘))′′` in terms of
`℘`. -/
private noncomputable def secondDeriv (F : ℂ[X]) : ℂ[X] :=
  derivative (derivative F) * L.cubic + derivative F * (C 6 * X ^ 2 - C (L.g₂ / 2))

private theorem eval_cubic {u : ℂ} (hu : u ∉ L.lattice) :
    L.cubic.eval (℘[L] u) = ℘'[L] u ^ 2 := by
  simp [cubic, L.derivWeierstrassP_sq u hu]

private theorem hasDerivAt_eval_weierstrassP (F : ℂ[X]) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt (fun v ↦ F.eval (℘[L] v)) ((derivative F).eval (℘[L] u) * ℘'[L] u) u :=
  (F.hasDerivAt _).comp u (L.hasDerivAt_weierstrassP hu)

private theorem hasDerivAt_eval_weierstrassP_mul (F : ℂ[X]) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt (fun v ↦ (derivative F).eval (℘[L] v) * ℘'[L] v)
      ((L.secondDeriv F).eval (℘[L] u)) u := by
  convert (L.hasDerivAt_eval_weierstrassP (derivative F) hu).mul
    (L.hasDerivAt_derivWeierstrassP hu) using 1
  rw [secondDeriv, eval_add, eval_mul, eval_mul, L.eval_cubic hu]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  ring

private theorem deriv_eval_weierstrassP_eventuallyEq (F : ℂ[X]) {u : ℂ} (hu : u ∉ L.lattice) :
    deriv (fun v ↦ F.eval (℘[L] v)) =ᶠ[𝓝 u]
      fun v ↦ (derivative F).eval (℘[L] v) * ℘'[L] v := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hu] with v hv
  exact (L.hasDerivAt_eval_weierstrassP F hv).deriv

private theorem deriv_deriv_eval_weierstrassP_eventuallyEq (F : ℂ[X]) {u : ℂ}
    (hu : u ∉ L.lattice) :
    deriv (deriv fun v ↦ F.eval (℘[L] v)) =ᶠ[𝓝 u] fun v ↦ (L.secondDeriv F).eval (℘[L] v) := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hu] with v hv
  rw [(L.deriv_eval_weierstrassP_eventuallyEq F hv).deriv_eq]
  exact (L.hasDerivAt_eval_weierstrassP_mul F hv).deriv

/-- The left side of the product equation at `X = F(℘)` is `℘′ · (D F)(℘)`. -/
private theorem productEquation_eval_weierstrassP (F : ℂ[X]) {u : ℂ} (hu : u ∉ L.lattice) :
    iteratedDeriv 3 (fun v ↦ F.eval (℘[L] v)) u -
        4 * ((n * (n + 1) : ℂ) * ℘[L] u + B) * deriv (fun v ↦ F.eval (℘[L] v)) u -
        2 * (n * (n + 1) : ℂ) * ℘'[L] u * F.eval (℘[L] u) =
      ℘'[L] u * (L.lameProductOperator n B F).eval (℘[L] u) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    (L.deriv_deriv_eval_weierstrassP_eventuallyEq F hu).deriv_eq,
    (L.hasDerivAt_eval_weierstrassP (L.secondDeriv F) hu).deriv,
    (L.hasDerivAt_eval_weierstrassP F hu).deriv, lameProductOperator_apply, secondDeriv, cubic]
  simp only [derivative_add, derivative_mul, derivative_sub, derivative_C, derivative_X,
    derivative_X_pow, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_zero, eval_one]
  push_cast
  ring

/-- `F(℘)` solves the product equation if and only if the product operator kills `F`. -/
theorem isLameProductSolution_eval_weierstrassP_iff (F : ℂ[X]) :
    L.IsLameProductSolution n B (fun u ↦ F.eval (℘[L] u)) ↔ L.lameProductOperator n B F = 0 := by
  refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
  · by_contra hD
    have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ),
        (L.lameProductOperator n B F).eval (℘[L] u) ≠ 0 ∧ ℘'[L] u ≠ 0 ∧ u ∉ L.lattice :=
      ((L.eventually_codiscrete_eval_weierstrassP_ne_zero hD).filter_mono
        (nhdsNE_le_codiscrete 0)).and
        ((L.eventually_derivWeierstrassP_ne_zero 0).and (L.eventually_notMem_lattice 0))
    obtain ⟨u, hD', h℘', hu⟩ := hev.exists
    have := h u hu
    rw [L.productEquation_eval_weierstrassP n B F hu] at this
    exact mul_ne_zero h℘' hD' this
  · rw [L.productEquation_eval_weierstrassP n B F hu, h, eval_zero, mul_zero]

/-! ### The invariant -/

/-- The invariant `X′² - 2XX′′ + 4(n(n + 1)℘ + B)X²` of `X = F(℘)`, written as a polynomial in `℘`:

`(4X³ - g₂X - g₃)F′² - 2F((4X³ - g₂X - g₃)F′′ + (6X² - g₂/2)F′) + 4(n(n + 1)X + B)F²`. -/
noncomputable def lameInvariantPoly (F : ℂ[X]) : ℂ[X] :=
  (C 4 * X ^ 3 - C L.g₂ * X - C L.g₃) * derivative F ^ 2 -
    2 * F * ((C 4 * X ^ 3 - C L.g₂ * X - C L.g₃) * derivative (derivative F) +
      (C 6 * X ^ 2 - C (L.g₂ / 2)) * derivative F) +
    4 * (C (n * (n + 1) : ℂ) * X + C B) * F ^ 2

theorem lameInvariantPoly_def (F : ℂ[X]) :
    L.lameInvariantPoly n B F =
      (C 4 * X ^ 3 - C L.g₂ * X - C L.g₃) * derivative F ^ 2 -
        2 * F * ((C 4 * X ^ 3 - C L.g₂ * X - C L.g₃) * derivative (derivative F) +
          (C 6 * X ^ 2 - C (L.g₂ / 2)) * derivative F) +
        4 * (C (n * (n + 1) : ℂ) * X + C B) * F ^ 2 := (rfl)

private theorem lameInvariantPoly_eq (F : ℂ[X]) :
    L.lameInvariantPoly n B F = L.cubic * derivative F ^ 2 - 2 * F * L.secondDeriv F +
      4 * (C (n * (n + 1) : ℂ) * X + C B) * F ^ 2 := by
  rw [lameInvariantPoly_def, secondDeriv, cubic]
  ring

/-- The derivative of the invariant is `-2F · D F`; so the invariant of a solution of the product
equation is constant. -/
theorem derivative_lameInvariantPoly (F : ℂ[X]) :
    derivative (L.lameInvariantPoly n B F) = -2 * F * L.lameProductOperator n B F := by
  refine Polynomial.funext fun x ↦ ?_
  simp [lameInvariantPoly_def, lameProductOperator_apply, derivative_mul, derivative_pow]
  ring

/-- At a point `u` off the lattice, the invariant `X′² - 2XX′′ + 4(n(n + 1)℘ + B)X²` of `X = F(℘)`
is the invariant polynomial evaluated at `℘(u)`. -/
theorem lameInvariant_eval_weierstrassP (F : ℂ[X]) {u : ℂ} (hu : u ∉ L.lattice) :
    L.lameInvariant n B (fun v ↦ F.eval (℘[L] v)) u =
      (L.lameInvariantPoly n B F).eval (℘[L] u) := by
  rw [lameInvariant_def, (L.deriv_deriv_eval_weierstrassP_eventuallyEq F hu).eq_of_nhds,
    (L.hasDerivAt_eval_weierstrassP F hu).deriv, lameInvariantPoly_eq]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat,
    L.eval_cubic hu]
  ring

/-! ### Hermite's polynomial and its invariant -/

/-- **Hermite's polynomial** `F`: the monic polynomial of degree `n` such that `F(℘)` solves the
product equation `X′′′ - 4(n(n + 1)℘ + B)X′ - 2n(n + 1)℘′X = 0` (Whittaker–Watson §23.7). -/
noncomputable def lameHermitePoly : ℂ[X] :=
  (L.existsUnique_monic_lameProductOperator_eq_zero n B).exists.choose

theorem monic_lameHermitePoly : (L.lameHermitePoly n B).Monic :=
  (L.existsUnique_monic_lameProductOperator_eq_zero n B).exists.choose_spec.1

@[simp]
theorem natDegree_lameHermitePoly : (L.lameHermitePoly n B).natDegree = n :=
  (L.existsUnique_monic_lameProductOperator_eq_zero n B).exists.choose_spec.2.1

@[simp]
theorem lameProductOperator_lameHermitePoly :
    L.lameProductOperator n B (L.lameHermitePoly n B) = 0 :=
  (L.existsUnique_monic_lameProductOperator_eq_zero n B).exists.choose_spec.2.2

/-- `F(℘)` solves the product equation for Hermite's polynomial `F`. -/
theorem isLameProductSolution_lameHermitePoly :
    L.IsLameProductSolution n B (fun u ↦ (L.lameHermitePoly n B).eval (℘[L] u)) :=
  (L.isLameProductSolution_eval_weierstrassP_iff n B _).2
    (L.lameProductOperator_lameHermitePoly n B)

/-- Hermite's polynomial is the only monic polynomial `F` of degree `n` killed by the product
operator. -/
theorem eq_lameHermitePoly_iff_lameProductOperator_eq_zero {F : ℂ[X]} :
    F = L.lameHermitePoly n B ↔
      F.Monic ∧ F.natDegree = n ∧ L.lameProductOperator n B F = 0 := by
  refine ⟨?_, fun hF ↦ (L.existsUnique_monic_lameProductOperator_eq_zero n B).unique hF
    ⟨L.monic_lameHermitePoly n B, L.natDegree_lameHermitePoly n B,
      L.lameProductOperator_lameHermitePoly n B⟩⟩
  rintro rfl
  exact ⟨L.monic_lameHermitePoly n B, L.natDegree_lameHermitePoly n B,
    L.lameProductOperator_lameHermitePoly n B⟩

/-- **Hermite's product.** A polynomial `F` is Hermite's polynomial if and only if it is monic of
degree `n` and `F(℘)` solves the product equation. -/
theorem eq_lameHermitePoly_iff {F : ℂ[X]} :
    F = L.lameHermitePoly n B ↔
      F.Monic ∧ F.natDegree = n ∧ L.IsLameProductSolution n B (fun u ↦ F.eval (℘[L] u)) := by
  rw [eq_lameHermitePoly_iff_lameProductOperator_eq_zero,
    isLameProductSolution_eval_weierstrassP_iff]

/-- **Hermite's invariant**: the constant value of `X′² - 2XX′′ + 4(n(n + 1)℘ + B)X²` for
`X = F(℘)`, `F` Hermite's polynomial (`4ℭ²` in Whittaker–Watson §23.7). -/
noncomputable def lameHermiteInvariant : ℂ :=
  (L.lameInvariantPoly n B (L.lameHermitePoly n B)).coeff 0

/-- The invariant polynomial of Hermite's polynomial is the constant `lameHermiteInvariant`. -/
theorem lameInvariantPoly_lameHermitePoly :
    L.lameInvariantPoly n B (L.lameHermitePoly n B) = C (L.lameHermiteInvariant n B) :=
  eq_C_of_derivative_eq_zero <| by
    rw [derivative_lameInvariantPoly, lameProductOperator_lameHermitePoly, mul_zero]

/-- **The invariant is constant.** For Hermite's solution `X = F(℘)`, the invariant
`X′² - 2XX′′ + 4(n(n + 1)℘ + B)X²` takes the value `lameHermiteInvariant L n B` at every point off
the lattice. -/
theorem lameInvariant_lameHermitePoly {u : ℂ} (hu : u ∉ L.lattice) :
    L.lameInvariant n B (fun v ↦ (L.lameHermitePoly n B).eval (℘[L] v)) u =
      L.lameHermiteInvariant n B := by
  rw [L.lameInvariant_eval_weierstrassP n B _ hu, lameInvariantPoly_lameHermitePoly, eval_C]

/-! ### Products of solutions of Lamé's equation -/

/-- Lamé's equation in Weierstrass form on `U`: `Λ` is differentiable on `U` and
`Λ′′ = (n(n + 1)℘ + B)Λ` at every point of `U` (Whittaker–Watson §23.4; DLMF 29.2.9 with
`B = -g`). -/
def IsLameWeierstrassSolution (Λ : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ Λ U ∧ ∀ u ∈ U, deriv (deriv Λ) u = ((n * (n + 1) : ℂ) * ℘[L] u + B) * Λ u

theorem isLameWeierstrassSolution_def {Λ : ℂ → ℂ} {U : Set ℂ} :
    L.IsLameWeierstrassSolution n B Λ U ↔ DifferentiableOn ℂ Λ U ∧
      ∀ u ∈ U, deriv (deriv Λ) u = ((n * (n + 1) : ℂ) * ℘[L] u + B) * Λ u := Iff.rfl

namespace IsLameWeierstrassSolution

variable {L n B} {Λ Λ₁ Λ₂ : ℂ → ℂ} {U : Set ℂ}

/-- On an open set, a solution and its derivative have the derivatives `Λ′` and
`(n(n + 1)℘ + B)Λ`. -/
private theorem hasDerivAt (h : L.IsLameWeierstrassSolution n B Λ U) (hU : IsOpen U) {v : ℂ}
    (hv : v ∈ U) : HasDerivAt Λ (deriv Λ v) v ∧
      HasDerivAt (deriv Λ) (((n * (n + 1) : ℂ) * ℘[L] v + B) * Λ v) v := by
  have ha := h.1.analyticOnNhd hU
  refine ⟨(ha v hv).differentiableAt.hasDerivAt, ?_⟩
  rw [← h.2 v hv]
  exact (ha.deriv v hv).differentiableAt.hasDerivAt

private theorem deriv_mul_eventuallyEq (h₁ : L.IsLameWeierstrassSolution n B Λ₁ U)
    (h₂ : L.IsLameWeierstrassSolution n B Λ₂ U) (hU : IsOpen U) {u : ℂ} (hu : u ∈ U) :
    deriv (Λ₁ * Λ₂) =ᶠ[𝓝 u] fun v ↦ deriv Λ₁ v * Λ₂ v + Λ₁ v * deriv Λ₂ v := by
  filter_upwards [hU.mem_nhds hu] with v hv
  exact ((h₁.hasDerivAt hU hv).1.mul (h₂.hasDerivAt hU hv).1).deriv

private theorem deriv_deriv_mul_eventuallyEq (h₁ : L.IsLameWeierstrassSolution n B Λ₁ U)
    (h₂ : L.IsLameWeierstrassSolution n B Λ₂ U) (hU : IsOpen U) {u : ℂ} (hu : u ∈ U) :
    deriv (deriv (Λ₁ * Λ₂)) =ᶠ[𝓝 u] fun v ↦
      2 * ((n * (n + 1) : ℂ) * ℘[L] v + B) * (Λ₁ v * Λ₂ v) + 2 * (deriv Λ₁ v * deriv Λ₂ v) := by
  filter_upwards [hU.mem_nhds hu] with v hv
  rw [(deriv_mul_eventuallyEq h₁ h₂ hU hv).deriv_eq]
  have d₁ := h₁.hasDerivAt hU hv
  have d₂ := h₂.hasDerivAt hU hv
  convert ((d₁.2.mul d₂.1).add (d₁.1.mul d₂.2)).deriv using 1
  ring

/-- **Products of solutions.** The product of two solutions of Lamé's equation in Weierstrass form
on an open set off the lattice solves the product equation there (Whittaker–Watson §23.7,
p. 570). -/
theorem isLameProductSolutionOn_mul (h₁ : L.IsLameWeierstrassSolution n B Λ₁ U)
    (h₂ : L.IsLameWeierstrassSolution n B Λ₂ U) (hU : IsOpen U) (hUL : Disjoint U L.lattice) :
    L.IsLameProductSolutionOn n B (Λ₁ * Λ₂) U := by
  intro u hu
  have hul : u ∉ L.lattice := Set.disjoint_left.1 hUL hu
  have d₁ := h₁.hasDerivAt hU hu
  have d₂ := h₂.hasDerivAt hU hu
  have hq : HasDerivAt (fun v ↦ 2 * ((n * (n + 1) : ℂ) * ℘[L] v + B))
      (2 * ((n * (n + 1) : ℂ) * ℘'[L] u)) u :=
    (((L.hasDerivAt_weierstrassP hul).const_mul _).add_const B).const_mul 2
  have h₃ : HasDerivAt (fun v ↦ 2 * ((n * (n + 1) : ℂ) * ℘[L] v + B) * (Λ₁ v * Λ₂ v) +
      2 * (deriv Λ₁ v * deriv Λ₂ v)) _ u :=
    (hq.mul (d₁.1.mul d₂.1)).add ((d₁.2.mul d₂.2).const_mul 2)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    (deriv_deriv_mul_eventuallyEq h₁ h₂ hU hu).deriv_eq, h₃.deriv,
    (deriv_mul_eventuallyEq h₁ h₂ hU hu).eq_of_nhds, Pi.mul_apply]
  ring

/-- **The invariant of a product is the squared Wronskian.** For two solutions `Λ₁`, `Λ₂` of
Lamé's equation in Weierstrass form on an open set, the invariant
`X′² - 2XX′′ + 4(n(n + 1)℘ + B)X²` of `X = Λ₁Λ₂` is `(Λ₁Λ₂′ - Λ₁′Λ₂)²` (Gesztesy–Holden
(1.294)). -/
theorem lameInvariant_mul (h₁ : L.IsLameWeierstrassSolution n B Λ₁ U)
    (h₂ : L.IsLameWeierstrassSolution n B Λ₂ U) (hU : IsOpen U) {u : ℂ} (hu : u ∈ U) :
    L.lameInvariant n B (Λ₁ * Λ₂) u = (Λ₁ u * deriv Λ₂ u - deriv Λ₁ u * Λ₂ u) ^ 2 := by
  rw [lameInvariant_def, (deriv_mul_eventuallyEq h₁ h₂ hU hu).eq_of_nhds,
    (deriv_deriv_mul_eventuallyEq h₁ h₂ hU hu).eq_of_nhds, Pi.mul_apply]
  ring

end IsLameWeierstrassSolution

/-! ### Orders `0`, `1` and `2` -/

/-- For `n = 0`, Hermite's polynomial is `1`. -/
@[simp]
theorem lameHermitePoly_zero : L.lameHermitePoly 0 B = 1 :=
  ((L.eq_lameHermitePoly_iff_lameProductOperator_eq_zero 0 B).2
    ⟨monic_one, natDegree_one, by simp [lameProductOperator_apply]⟩).symm

/-- For `n = 0`, Hermite's invariant is `4B`. -/
@[simp]
theorem lameHermiteInvariant_zero : L.lameHermiteInvariant 0 B = 4 * B := by
  rw [lameHermiteInvariant, lameHermitePoly_zero, lameInvariantPoly_def]
  simp

/-- For `n = 1`, Hermite's polynomial is `X - B`, so that `X = ℘ - B`. -/
@[simp]
theorem lameHermitePoly_one : L.lameHermitePoly 1 B = X - C B := by
  refine ((L.eq_lameHermitePoly_iff_lameProductOperator_eq_zero 1 B).2
    ⟨monic_X_sub_C B, natDegree_X_sub_C B, ?_⟩).symm
  refine Polynomial.funext fun x ↦ ?_
  simp [lameProductOperator_apply]
  ring

/-- For `n = 1`, Hermite's invariant is the Weierstrass cubic `4B³ - g₂B - g₃`. -/
@[simp]
theorem lameHermiteInvariant_one :
    L.lameHermiteInvariant 1 B = 4 * B ^ 3 - L.g₂ * B - L.g₃ := by
  rw [lameHermiteInvariant, lameHermitePoly_one, coeff_zero_eq_eval_zero, lameInvariantPoly_def]
  simp
  ring

/-- For `n = 2`, Hermite's polynomial is `X² - (B/3)X + B²/9 - g₂/4`. -/
theorem lameHermitePoly_two :
    L.lameHermitePoly 2 B = X ^ 2 + (C (-(B / 3)) * X + C (B ^ 2 / 9 - L.g₂ / 4)) := by
  have hlt : (C (-(B / 3)) * X + C (B ^ 2 / 9 - L.g₂ / 4)).degree < ((2 : ℕ) : WithBot ℕ) :=
    degree_linear_lt
  refine ((L.eq_lameHermitePoly_iff_lameProductOperator_eq_zero 2 B).2
    ⟨monic_X_pow_add hlt, ?_, ?_⟩).symm
  · rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · refine Polynomial.funext fun x ↦ ?_
    simp [lameProductOperator_apply]
    ring

/-- For `n = 2`, Hermite's invariant is `(B² - 3g₂)(4B³ - 9g₂B + 27g₃)/81`, a polynomial of degree
`5` in `B` with leading coefficient `4/3⁴`. -/
theorem lameHermiteInvariant_two : L.lameHermiteInvariant 2 B =
    (B ^ 2 - 3 * L.g₂) * (4 * B ^ 3 - 9 * L.g₂ * B + 27 * L.g₃) / 81 := by
  rw [lameHermiteInvariant, lameHermitePoly_two, coeff_zero_eq_eval_zero, lameInvariantPoly_def]
  simp
  ring

end PeriodPair
