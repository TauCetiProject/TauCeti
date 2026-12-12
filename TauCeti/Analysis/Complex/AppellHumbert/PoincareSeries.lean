/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Positive
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Positive Appell–Humbert data have nonzero theta functions

Let `D = (B, χ)` be an Appell–Humbert datum for a full lattice `L` in a finite-dimensional complex
normed space `V`, with Riemann form `E` (`TauCeti.AppellHumbertData`). This file shows that the
theta functions of a datum with positive Riemann form (`TauCeti.AppellHumbertData.IsPositive`) do
not all vanish (`TauCeti.AppellHumbertData.IsPositive.exists_mem_thetaSpace_ne_zero`), the first
step of Frobenius' dimension formula. It uses the decomposition of `B` into its complex bilinear
part `B₁` (`TauCeti.AppellHumbertData.complexBilinearPart`) and the rest `B - B₁`
(`TauCeti.AppellHumbertData.hermitianPart`), whose real part on the diagonal is
`π E (i u, u)`; for a positive datum this grows like `‖u‖²`.

**Poincaré series.** For a linear form `ξ`, the series
`P_ξ (y) = ∑_{l ∈ L} e_l (y)⁻¹ exp (B₁ (y + l, y + l) / 2 + ξ (y + l))`, with `e` the factor of
automorphy, converges normally on compact sets (its terms decay like `exp (-c ‖l‖²)`) and is a
theta function of `D` by the cocycle law
(`TauCeti.AppellHumbertData.poincareSeries_mem_thetaSpace`). On the diagonal `ξ = (B - B₁) (y, ·)`
it is, up to a nowhere vanishing factor, the Fourier series
`∑_{l ∈ L} χ (l)⁻¹ exp (-(B - B₁) (l, l) / 2) exp (2πi E (l, y))` on the torus `V ⧸ L`, whose
constant coefficient is `1`; so it is not identically zero.

## Main declarations

* `TauCeti.AppellHumbertData.poincareSeries`: the Poincaré series `P_ξ`.
* `TauCeti.AppellHumbertData.poincareSeries_mem_thetaSpace`: `P_ξ` is a theta function.
* `TauCeti.AppellHumbertData.poincareSeries_hermitianPart_swap`: Hermitian symmetry
  `G (y, x) = conj G (x, y)` of `G (x, y) = exp (-B₁ (y, y) / 2) P_{(B - B₁) (x, ·)} (y)`.
* `TauCeti.AppellHumbertData.IsPositive.exists_norm_semichar_inv_mul_exp_le`: a Gaussian bound
  for the terms of the Poincaré series deformed by a real linear map `Q` close to the
  identity.
* `TauCeti.AppellHumbertData.IsPositive.continuous_poincareSeries`: `P_ξ (y)` is jointly
  continuous in `ξ` and `y`.
* `TauCeti.AppellHumbertData.IsPositive.exists_poincareSeries_hermitianPart_ne_zero`: on the
  diagonal `ξ = (B - B₁) (y, ·)` the Poincaré series does not vanish at some `y`.
* `TauCeti.AppellHumbertData.IsPositive.exists_mem_thetaSpace_ne_zero`: a positive datum has a
  nonzero theta function.

## Provenance

The construction is adapted from `New.IsAppellHumbert.summable_and_analyticAt_tsum`,
`New.IsAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean` and
`New.IsAppellHumbert.exists_mem_thetaSpace_ne_zero`
(file `src/Lib/Shimura/ComplexTheta/DimensionFormula.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
There the series is summed for the Hermitian form `B - B₁` and carried to `B` by an exponential
factor, and the constant Fourier coefficient is read off with a mean over the torus `V ⧸ L`; here
the factor `exp (B₁ (y, y) / 2)` is built into the series, which is then a theta function of `D`
directly, and the coefficient is read off with Mathlib's Fourier analysis on `ℝᵈ / ℤᵈ` in the
coordinates of a basis of `L`. `TauCeti.AppellHumbertData.poincareSeries_hermitianPart_swap`
generalises `New.ThetaTori.IsHermitianAction.poincareSeries_eq_conj_poincareSeries_star` (file
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean`, same repository and commit) from the
Poincaré series of a Hermitian action at the pairs `(F (star c) x, F c x)` to arbitrary data and
arbitrary pairs of points.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapter 3 (classical factors) and Section 4.1.
* D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research, 1970, Chapter I, §3.
-/

public section

open Complex Filter Metric Topology
open scoped Real ComplexConjugate

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  (D : AppellHumbertData L)

/-! ### Poincaré series -/

/-- The **Poincaré series** `P_ξ (y) = ∑_{l ∈ L} e_l (y)⁻¹ exp (B₁ (y + l, y + l) / 2 + ξ (y + l))`
of an Appell–Humbert datum, for a linear form `ξ`, where `e` is the factor of automorphy and `B₁`
the complex bilinear part of `B`. For a positive datum it converges and is a theta function
(`TauCeti.AppellHumbertData.poincareSeries_mem_thetaSpace`). -/
noncomputable def poincareSeries (ξ : V →L[ℂ] ℂ) (y : V) : ℂ :=
  ∑' l : L, (D.factor l y)⁻¹ * exp (D.complexBilinearPart (y + l) (y + l) / 2 + ξ (y + l))

/-- The Poincaré series as its sum. -/
theorem poincareSeries_def (ξ : V →L[ℂ] ℂ) (y : V) :
    D.poincareSeries ξ y =
      ∑' l : L, (D.factor l y)⁻¹ * exp (D.complexBilinearPart (y + l) (y + l) / 2 + ξ (y + l)) :=
  (rfl)

/-- The terms of the Poincaré series, rearranged: the exponent is
`B₁ (y, y) / 2 + ξ y - (B - B₁) (l, y) - (B - B₁) (l, l) / 2 + ξ l`. -/
theorem factor_inv_mul_exp_eq (ξ : V →L[ℂ] ℂ) (y : V) (l : L) :
    (D.factor l y)⁻¹ * exp (D.complexBilinearPart (y + l) (y + l) / 2 + ξ (y + l)) =
      (D.semichar l : ℂ)⁻¹ * exp (D.complexBilinearPart y y / 2 + ξ y +
        (-D.hermitianPart l y - D.hermitianPart l l / 2 + ξ l)) := by
  rw [factor_def, mul_inv, mul_assoc, ← exp_neg, ← exp_add]
  congr 2
  simp only [map_add, _root_.add_apply, hermitianPart_apply,
    D.complexBilinearPart_comm y (l : V)]
  ring

/-- Translation law for the Poincaré series: `P_ξ (y + l) = e_l (y) P_ξ (y)` for `l ∈ L`,
without positivity, finite-dimensionality, or discreteness assumptions. -/
theorem poincareSeries_add (ξ : V →L[ℂ] ℂ) (y : V) (l : L) :
    D.poincareSeries ξ (y + l) = D.factor l y * D.poincareSeries ξ y :=
  D.tsum_factor_inv_mul_add (fun u ↦ exp (D.complexBilinearPart u u / 2 + ξ u)) y l

/-- Hermitian symmetry of the Poincaré series on the forms `ξ = (B - B₁) (x, ·)`: the function
`G (x, y) = exp (-B₁ (y, y) / 2) P_{(B - B₁) (x, ·)} (y)` satisfies `G (y, x) = conj G (x, y)`.
This needs no convergence assumption. -/
theorem poincareSeries_hermitianPart_swap (x y : V) :
    exp (-(D.complexBilinearPart x x / 2)) * D.poincareSeries (D.hermitianPart y) x =
      conj (exp (-(D.complexBilinearPart y y / 2)) * D.poincareSeries (D.hermitianPart x) y) := by
  have hterm (x y : V) (l : L) :
      exp (-(D.complexBilinearPart y y / 2)) * ((D.factor l y)⁻¹ *
        exp (D.complexBilinearPart (y + l) (y + l) / 2 + D.hermitianPart x (y + l))) =
      (D.semichar l : ℂ)⁻¹ * exp (D.hermitianPart x y - D.hermitianPart l y -
        D.hermitianPart l l / 2 + D.hermitianPart x l) := by
    rw [factor_inv_mul_exp_eq, mul_left_comm, ← exp_add]
    congr 2
    ring
  simp only [poincareSeries_def, ← tsum_mul_left, hterm]
  rw [conj_tsum, ← (Equiv.neg L).tsum_eq]
  refine tsum_congr fun l ↦ ?_
  rw [Equiv.neg_apply, map_mul, ← exp_conj, semichar_apply_neg, Circle.coe_inv, inv_inv,
    ← Circle.coe_inv, Circle.coe_inv_eq_conj, conj_conj]
  congr 2
  simp only [map_sub, map_add, map_div₀, map_ofNat, conj_hermitianPart_apply,
    NegMemClass.coe_neg, map_neg, _root_.neg_apply]
  ring

variable {D}

/-- On the ball of radius `R`, the real part of `B₁ (y, y) / 2` is at most `‖B₁‖ R² / 2`. -/
private theorem re_complexBilinearPart_div_two_le {y : V} {R : ℝ} (hy : ‖y‖ ≤ R) :
    (D.complexBilinearPart y y / 2).re ≤ ‖D.complexBilinearPart‖ * R ^ 2 / 2 := by
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  have := (D.complexBilinearPart y y).re_le_norm.trans (D.complexBilinearPart.le_opNorm₂ y y)
  rw [div_ofNat_re]
  nlinarith [norm_nonneg y, norm_nonneg D.complexBilinearPart,
    mul_le_mul hy hy (norm_nonneg y) hR]

/-- On the ball of radius `R`, the real part of `-(B - B₁) (v, y)` is at most
`‖B - B₁‖ R ‖v‖`. -/
private theorem re_neg_hermitianPart_le (v : V) {y : V} {R : ℝ} (hy : ‖y‖ ≤ R) :
    (-D.hermitianPart v y).re ≤ ‖D.hermitianPart‖ * R * ‖v‖ := by
  have h0 := (abs_le.mp (abs_re_le_norm (D.hermitianPart v y))).1
  have h1 := (D.hermitianPart v).le_opNorm y
  have h2 := D.hermitianPart.le_opNorm v
  rw [neg_re]
  calc -(D.hermitianPart v y).re ≤ ‖D.hermitianPart v‖ * ‖y‖ := by linarith
    _ ≤ (‖D.hermitianPart‖ * ‖v‖) * R := by gcongr
    _ = _ := by ring

/-- The terms of the Poincaré series are dominated, uniformly for `y` in a ball and for `ξ` of norm
at most `r`, by a Gaussian `K exp (-c ‖l‖²)` in `l`, where `c` does not depend on `r` and the
radius. -/
theorem IsPositive.exists_norm_factor_inv_mul_exp_le [FiniteDimensional ℂ V] (hD : D.IsPositive) :
    ∃ c > 0, ∀ r R : ℝ, ∃ K : ℝ, ∀ ξ : V →L[ℂ] ℂ, ‖ξ‖ ≤ r → ∀ y ∈ closedBall (0 : V) R, ∀ l : L,
      ‖(D.factor l y)⁻¹ * exp (D.complexBilinearPart (y + l) (y + l) / 2 + ξ (y + l))‖ ≤
        K * Real.exp (-c * ‖(l : V)‖ ^ 2) := by
  obtain ⟨c, hc, hle⟩ := hD.exists_pos_mul_sq_le
  refine ⟨π * c / 4, by positivity, fun r R ↦ ?_⟩
  set A := ‖D.hermitianPart‖ * R + r
  set c' := π * c / 4
  have hc' : 0 < c' := by positivity
  refine ⟨Real.exp (‖D.complexBilinearPart‖ * R ^ 2 / 2 + r * R + A ^ 2 / c'),
    fun ξ hξ y hy l ↦ ?_⟩
  have hy' : ‖y‖ ≤ R := by simpa using hy
  have hr : 0 ≤ r := (norm_nonneg ξ).trans hξ
  set t := ‖(l : V)‖
  rw [factor_inv_mul_exp_eq, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul, norm_exp,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  -- Bound each piece of the real part of the exponent.
  have h1 := re_complexBilinearPart_div_two_le (D := D) hy'
  have h2 : (ξ y).re ≤ r * R :=
    (ξ y).re_le_norm.trans ((ξ.le_opNorm y).trans (mul_le_mul hξ hy' (norm_nonneg y) hr))
  have h3 : (-D.hermitianPart l y).re ≤ ‖D.hermitianPart‖ * R * t :=
    re_neg_hermitianPart_le (l : V) hy'
  have h4 : (ξ l).re ≤ r * t :=
    (ξ l).re_le_norm.trans ((ξ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hξ (norm_nonneg _)))
  have h5 : (D.hermitianPart l l / 2).re ≥ π * c * t ^ 2 / 2 := by
    rw [div_ofNat_re, re_hermitianPart_self]
    have := hle l
    nlinarith [Real.pi_pos]
  have h6 : A * t ≤ c' * t ^ 2 + A ^ 2 / c' := by
    have : 0 ≤ (c' * t - A / 2) ^ 2 / c' := by positivity
    field_simp at this ⊢
    nlinarith [sq_nonneg (c' * t - A / 2)]
  have hA : A * t = ‖D.hermitianPart‖ * R * t + r * t := by simp only [A]; ring
  have key : π * c * t ^ 2 / 2 = 2 * (c' * t ^ 2) := by simp only [c']; ring
  simp only [add_re, sub_re]
  linarith [hA, key]


/-! ### Deformed Poincaré series

For a real linear map `Q` of `V` close to the identity, the terms
`χ (l)⁻¹ exp (-(B (l, y) + B (l, Q l) / 2) + B₁ (y + Q l, y + Q l) / 2 + ξ (y + Q l))`
are those of the Poincaré series (`TauCeti.AppellHumbertData.factor_inv_mul_exp_eq`) times the
exponential of a correction that is `O (‖Q - 1‖ (‖l‖² + ‖l‖))`, so they are still dominated by a
Gaussian. Such terms arise when the lattice and the form are moved by `Q`, as for the members of
an analytic family of theta tori. -/

/-- The exponent of a deformed term, split into the exponent of the Poincaré series
(`TauCeti.AppellHumbertData.factor_inv_mul_exp_eq`) and a correction that vanishes for
`Q = 1`. -/
private theorem deformedExponent_eq (ξ : V →L[ℂ] ℂ) (Q : V →L[ℝ] V) (y m : V) :
    -(D.form m y + D.form m (Q m) / 2) +
        (D.complexBilinearPart (y + Q m) (y + Q m) / 2 + ξ (y + Q m)) =
      D.complexBilinearPart y y / 2 + ξ y +
          (-D.hermitianPart m y - D.hermitianPart m m / 2 + ξ m) +
        (-(D.form m ((Q - 1) m) / 2) + D.complexBilinearPart y ((Q - 1) m) +
          D.complexBilinearPart m ((Q - 1) m) +
          D.complexBilinearPart ((Q - 1) m) ((Q - 1) m) / 2 + ξ ((Q - 1) m)) := by
  have hQ : Q m = m + (Q - 1) m := by simp
  rw [hQ]
  simp only [map_add, _root_.add_apply, hermitianPart_apply, D.complexBilinearPart_comm m y,
    D.complexBilinearPart_comm ((Q - 1) m) y, D.complexBilinearPart_comm ((Q - 1) m) m]
  ring

/-- The correction of `deformedExponent_eq` is at most `δ (M ‖m‖² + (‖B₁‖ R + ‖ξ‖) ‖m‖)`,
`M = ‖B‖ + 2 ‖B₁‖`, when `‖Q - 1‖ ≤ δ ≤ 1` and `‖y‖ ≤ R`. -/
private theorem norm_correction_le (ξ : V →L[ℂ] ℂ) {Q : V →L[ℝ] V} {δ R : ℝ} (hδ : δ ≤ 1)
    (hQ : ‖Q - 1‖ ≤ δ) {y : V} (hy : ‖y‖ ≤ R) (m : V) :
    ‖-(D.form m ((Q - 1) m) / 2) + D.complexBilinearPart y ((Q - 1) m) +
        D.complexBilinearPart m ((Q - 1) m) +
        D.complexBilinearPart ((Q - 1) m) ((Q - 1) m) / 2 + ξ ((Q - 1) m)‖ ≤
      δ * ((‖D.form‖ + 2 * ‖D.complexBilinearPart‖) * ‖m‖ ^ 2 +
        (‖D.complexBilinearPart‖ * R + ‖ξ‖) * ‖m‖) := by
  set d := (Q - 1) m
  set B₁ := D.complexBilinearPart
  have hd : ‖d‖ ≤ δ * ‖m‖ := (Q - 1).le_opNorm m |>.trans (by gcongr)
  have h0 : 0 ≤ δ := (norm_nonneg _).trans hQ
  have hB := norm_nonneg D.form
  have hB₁ := norm_nonneg B₁
  have hm := norm_nonneg m
  have hdd : ‖d‖ * ‖d‖ ≤ δ * ‖m‖ ^ 2 := calc
    ‖d‖ * ‖d‖ ≤ (δ * ‖m‖) * (δ * ‖m‖) := mul_le_mul hd hd (norm_nonneg _) (by positivity)
    _ = δ * δ * ‖m‖ ^ 2 := by ring
    _ ≤ 1 * δ * ‖m‖ ^ 2 := by gcongr
    _ = δ * ‖m‖ ^ 2 := by ring
  have e1 : ‖D.form m d‖ ≤ δ * ‖D.form‖ * ‖m‖ ^ 2 :=
    ((D.form m).le_opNorm d).trans <| (mul_le_mul_of_nonneg_right (D.form.le_opNorm m)
      (norm_nonneg _)).trans (by nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hB hm)])
  have e2 : ‖B₁ y d‖ ≤ δ * (‖B₁‖ * R) * ‖m‖ := (B₁.le_opNorm₂ y d).trans (by
    nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hB₁ (norm_nonneg y)),
      mul_le_mul_of_nonneg_left hy (mul_nonneg hB₁ (mul_nonneg h0 hm))])
  have e3 : ‖B₁ m d‖ ≤ δ * ‖B₁‖ * ‖m‖ ^ 2 :=
    (B₁.le_opNorm₂ m d).trans (by nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hB₁ hm)])
  have e4 : ‖B₁ d d‖ ≤ δ * ‖B₁‖ * ‖m‖ ^ 2 :=
    (B₁.le_opNorm₂ d d).trans (by nlinarith [mul_le_mul_of_nonneg_left hdd hB₁])
  have e5 : ‖ξ d‖ ≤ δ * ‖ξ‖ * ‖m‖ :=
    (ξ.le_opNorm d).trans (by nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg ξ)])
  calc _ ≤ ‖D.form m d‖ / 2 + ‖B₁ y d‖ + ‖B₁ m d‖ + ‖B₁ d d‖ / 2 + ‖ξ d‖ := by
        have t1 := norm_add_le (-(D.form m d / 2) + B₁ y d + B₁ m d + B₁ d d / 2) (ξ d)
        have t2 := norm_add_le (-(D.form m d / 2) + B₁ y d + B₁ m d) (B₁ d d / 2)
        have t3 := norm_add_le (-(D.form m d / 2) + B₁ y d) (B₁ m d)
        have t4 := norm_add_le (-(D.form m d / 2)) (B₁ y d)
        simp only [norm_neg, norm_div, RCLike.norm_ofNat] at t1 t2 t3 t4
        linarith
    _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg h0 hB) (sq_nonneg ‖m‖),
          mul_nonneg (mul_nonneg h0 hB₁) (sq_nonneg ‖m‖)]

/-- **Gaussian bound for deformed Poincaré series.** For a positive datum there are `c, δ > 0`
such that, for every `R`, the terms
`χ (l)⁻¹ exp (-(B (l, y) + B (l, Q l) / 2) + B₁ (y + Q l, y + Q l) / 2 + ξ (y + Q l))`
are at most `K exp (-c ‖l‖²)` for all real linear `Q` with `‖Q - 1‖ ≤ δ` and all `‖y‖ ≤ R`.
For `Q = 1` these are the terms of the Poincaré series `P_ξ`. -/
theorem IsPositive.exists_norm_semichar_inv_mul_exp_le [FiniteDimensional ℂ V] (hD : D.IsPositive)
    (ξ : V →L[ℂ] ℂ) :
    ∃ c > 0, ∃ δ > 0, ∀ R : ℝ, ∃ K : ℝ, ∀ Q : V →L[ℝ] V, ‖Q - 1‖ ≤ δ → ∀ y : V, ‖y‖ ≤ R →
      ∀ l : L, ‖(D.semichar l : ℂ)⁻¹ * exp (-(D.form l y + D.form l (Q l) / 2) +
        (D.complexBilinearPart (y + Q l) (y + Q l) / 2 + ξ (y + Q l)))‖ ≤
          K * Real.exp (-c * ‖(l : V)‖ ^ 2) := by
  obtain ⟨c, hc, hK⟩ := hD.exists_norm_factor_inv_mul_exp_le
  set M := ‖D.form‖ + 2 * ‖D.complexBilinearPart‖
  set δ := min 1 (c / (2 * (M + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ * M ≤ c / 2 := by
    have h := min_le_right 1 (c / (2 * (M + 1)))
    rw [← hδ, le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨c / 4, by positivity, δ, hδ0, fun R ↦ ?_⟩
  obtain ⟨K, hK⟩ := hK ‖ξ‖ R
  set a := ‖D.complexBilinearPart‖ * R + ‖ξ‖
  refine ⟨K * Real.exp (a ^ 2 / c), fun Q hQ y hy l ↦ ?_⟩
  -- The deformed term is the Poincaré term times `exp` of the correction.
  have h0 := hK ξ le_rfl y (mem_closedBall_zero_iff.mpr hy) l
  rw [factor_inv_mul_exp_eq] at h0
  have hK0 : 0 ≤ K := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp ((norm_nonneg _).trans h0)
  have hcorr :=
    (re_le_norm _).trans (norm_correction_le (D := D) ξ hδ1 hQ hy (l : V))
  rw [deformedExponent_eq (D := D), exp_add, ← mul_assoc, norm_mul, norm_exp]
  have ht := norm_nonneg (l : V)
  have ha0 : 0 ≤ a :=
    add_nonneg (mul_nonneg (norm_nonneg D.complexBilinearPart) ((norm_nonneg y).trans hy))
      (norm_nonneg ξ)
  have hexp : -c * ‖(l : V)‖ ^ 2 + δ * (M * ‖(l : V)‖ ^ 2 + a * ‖(l : V)‖) ≤
      a ^ 2 / c + -(c / 4) * ‖(l : V)‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hδM (sq_nonneg ‖(l : V)‖)
    have h2 := mul_le_of_le_one_left (mul_nonneg ha0 ht) hδ1
    have h3 : a * ‖(l : V)‖ ≤ c / 4 * ‖(l : V)‖ ^ 2 + a ^ 2 / c := by
      rw [← sub_nonneg]
      have : c / 4 * ‖(l : V)‖ ^ 2 + a ^ 2 / c - a * ‖(l : V)‖ =
          (c * ‖(l : V)‖ / 2 - a) ^ 2 / c := by
        field_simp
        ring
      rw [this]
      positivity
    nlinarith
  calc _ ≤ K * Real.exp (-c * ‖(l : V)‖ ^ 2) *
        Real.exp (δ * (M * ‖(l : V)‖ ^ 2 + a * ‖(l : V)‖)) :=
      mul_le_mul h0 (Real.exp_le_exp.mpr hcorr) (Real.exp_pos _).le
        (mul_nonneg hK0 (Real.exp_pos _).le)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hK0

/-- A term of the Poincaré series is an entire function of `y`. -/
theorem differentiable_factor_inv_mul_exp (ξ : V →L[ℂ] ℂ) (l : L) :
    Differentiable ℂ fun y : V ↦
      (D.factor l y)⁻¹ * exp (D.complexBilinearPart (y + l) (y + l) / 2 + ξ (y + l)) := by
  have h : (fun y : V ↦
        (D.factor l y)⁻¹ * exp (D.complexBilinearPart (y + l) (y + l) / 2 + ξ (y + l)))
      = fun y ↦ (D.semichar l : ℂ)⁻¹ * exp (-(D.form l y + D.form l l / 2) +
        (D.complexBilinearPart (y + l) (y + l) / 2 + ξ (y + l))) := by
    funext y
    rw [factor_def, mul_inv, ← exp_neg, mul_assoc, ← exp_add]
  have hB₁ : Differentiable ℂ fun y : V ↦ D.complexBilinearPart (y + l) (y + l) :=
    D.complexBilinearPart.differentiable_apply_self.comp (differentiable_id.add_const _)
  rw [h]
  fun_prop

/-- On the diagonal `ξ = (B - B₁) (y, ·)`, the Poincaré series is a nowhere vanishing factor times
the Fourier series `∑_{l ∈ L} χ (l)⁻¹ exp (-(B - B₁) (l, l) / 2) exp (2πi E (l, y))`. -/
theorem poincareSeries_hermitianPart (y : V) :
    D.poincareSeries (D.hermitianPart y) y =
      exp (D.complexBilinearPart y y / 2 + D.hermitianPart y y) *
        ∑' l : L, (D.semichar l : ℂ)⁻¹ * exp (-(D.hermitianPart l l / 2)) *
          exp (2 * π * I * D.riemannForm l y) := by
  rw [poincareSeries_def, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  rw [factor_inv_mul_exp_eq, ← mul_assoc, mul_comm (exp _), mul_assoc, mul_assoc, ← exp_add,
    ← exp_add]
  congr 2
  linear_combination D.hermitianPart_sub_hermitianPart l y

variable [FiniteDimensional ℂ V] [DiscreteTopology L]

/-- For a positive datum the terms of the Poincaré series are summable. -/
theorem IsPositive.summable_factor_inv_mul_exp (hD : D.IsPositive) (ξ : V →L[ℂ] ℂ) (y : V) :
    Summable fun l : L ↦
      (D.factor l y)⁻¹ * exp (D.complexBilinearPart (y + l) (y + l) / 2 + ξ (y + l)) := by
  obtain ⟨c, hc, hK⟩ := hD.exists_norm_factor_inv_mul_exp_le
  obtain ⟨K, hK⟩ := hK ‖ξ‖ ‖y‖
  refine Summable.of_norm_bounded ((ZLattice.summable_exp_neg_mul_norm_add_sq L hc 0).mul_left K)
    fun l ↦ ?_
  simpa using hK ξ le_rfl y (by simp) l

/-- **The Poincaré series is a theta function.** For a positive datum and every linear form `ξ`,
the series `P_ξ` converges to an entire function with `P_ξ (y + l) = e_l (y) P_ξ (y)`. -/
theorem IsPositive.poincareSeries_mem_thetaSpace (hD : D.IsPositive) (ξ : V →L[ℂ] ℂ) :
    D.poincareSeries ξ ∈ D.thetaSpace := by
  refine (mem_thetaSpace_iff _).mpr ⟨fun y₀ ↦ ?_, fun m y ↦ D.poincareSeries_add ξ y m⟩
  -- On a ball round `y₀` the series converges uniformly, by the Gaussian bound.
  obtain ⟨c, hc, hK⟩ := hD.exists_norm_factor_inv_mul_exp_le
  obtain ⟨K, hK⟩ := hK ‖ξ‖ (‖y₀‖ + 1)
  have hu : Summable fun l : L ↦ K * Real.exp (-c * ‖(l : V)‖ ^ 2) := by
    simpa using (ZLattice.summable_exp_neg_mul_norm_add_sq L hc 0).mul_left K
  have htend := tendstoUniformlyOn_tsum hu (s := ball (0 : V) (‖y₀‖ + 1))
    (f := fun l y ↦
      (D.factor l y)⁻¹ * exp (D.complexBilinearPart (y + l) (y + l) / 2 + ξ (y + l)))
    fun l y hy ↦ hK ξ le_rfl y (ball_subset_closedBall hy) l
  have hdiff : DifferentiableOn ℂ (D.poincareSeries ξ) (ball (0 : V) (‖y₀‖ + 1)) :=
    htend.differentiableOn (.of_forall fun t ↦ (Differentiable.fun_sum fun l _ ↦
      D.differentiable_factor_inv_mul_exp ξ l).differentiableOn) isOpen_ball
  exact hdiff.differentiableAt (isOpen_ball.mem_nhds (by simp))

/-- For a positive datum the Poincaré series `P_ξ (y)` is jointly continuous in `ξ` and `y`. -/
theorem IsPositive.continuous_poincareSeries (hD : D.IsPositive) :
    Continuous fun p : (V →L[ℂ] ℂ) × V ↦ D.poincareSeries p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  -- On a product of balls round `p₀` the series converges uniformly, by the Gaussian bound.
  obtain ⟨c, hc, hK⟩ := hD.exists_norm_factor_inv_mul_exp_le
  obtain ⟨K, hK⟩ := hK (‖p₀.1‖ + 1) (‖p₀.2‖ + 1)
  have hu : Summable fun l : L ↦ K * Real.exp (-c * ‖(l : V)‖ ^ 2) := by
    simpa using (ZLattice.summable_exp_neg_mul_norm_add_sq L hc 0).mul_left K
  have hterm (l : L) : Continuous fun p : (V →L[ℂ] ℂ) × V ↦ (D.factor l p.2)⁻¹ *
      exp (D.complexBilinearPart (p.2 + l) (p.2 + l) / 2 + p.1 (p.2 + l)) := by
    simp only [factor_def, mul_inv, ← exp_neg]
    fun_prop
  have hcont : ContinuousOn (fun p : (V →L[ℂ] ℂ) × V ↦ D.poincareSeries p.1 p.2)
      (ball p₀.1 1 ×ˢ ball 0 (‖p₀.2‖ + 1)) := by
    simp only [poincareSeries_def]
    exact continuousOn_tsum (fun l ↦ (hterm l).continuousOn) hu fun l p hp ↦
      hK p.1 (norm_le_of_mem_closedBall (ball_subset_closedBall hp.1)) p.2
        (ball_subset_closedBall hp.2) l
  exact hcont.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
    ⟨mem_ball_self one_pos, by simp⟩)

/-- For a positive datum the Fourier coefficients `χ (l)⁻¹ exp (-(B - B₁) (l, l) / 2)` of the
Poincaré series on the diagonal are absolutely summable. -/
theorem IsPositive.summable_norm_semichar_inv_mul_exp (hD : D.IsPositive) :
    Summable fun l : L ↦ ‖(D.semichar l : ℂ)⁻¹ * exp (-(D.hermitianPart l l / 2))‖ := by
  obtain ⟨c₀, hc₀, hle⟩ := hD.exists_pos_mul_sq_le
  have hg := ZLattice.summable_exp_neg_mul_norm_add_sq L (show 0 < π * c₀ / 2 by positivity) 0
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) (by simpa using hg)
  simp only [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul, norm_exp, neg_re,
    div_ofNat_re, re_hermitianPart_self]
  exact Real.exp_le_exp.mpr (by nlinarith [hle l, Real.pi_pos])

/-- **The Poincaré series does not vanish on the diagonal.** For a positive datum,
`P_ξ (y) ≠ 0` for some `y`, with `ξ = (B - B₁) (y, ·)`: on the diagonal the series is a Fourier
series on the torus `V ⧸ L` with constant coefficient `1`. -/
theorem IsPositive.exists_poincareSeries_hermitianPart_ne_zero [IsZLattice ℝ L]
    (hD : D.IsPositive) : ∃ y : V, D.poincareSeries (D.hermitianPart y) y ≠ 0 := by
  by_contra! h_zero
  set a : L → ℂ := fun l ↦ (D.semichar l : ℂ)⁻¹ * exp (-(D.hermitianPart l l / 2))
  have h_sum (y : V) : ∑' l : L, a l * exp (2 * π * I * D.riemannForm l y) = 0 := by
    simpa [poincareSeries_hermitianPart, exp_ne_zero] using h_zero y
  -- In the coordinates of a basis `b` of `L`, the characters `exp (2πi E (l, ·))` are the
  -- monomials `mFourier (n l)` of the torus, with `n l i = E (l, b i)`.
  let b := Module.Free.chooseBasis ℤ L
  let bR := b.ofZLatticeBasis ℝ L
  have h_int (l : L) (i : Module.Free.ChooseBasisIndex ℤ L) :
      ∃ k : ℤ, D.riemannForm l (bR i) = k := by
    simpa [bR] using D.exists_riemannForm_eq_intCast l (b i)
  choose n hn using h_int
  have h_char (l : L) (φ : Module.Free.ChooseBasisIndex ℤ L → ℝ) :=
    UnitAddTorus.exp_two_pi_I_mul_equivFun_symm_eq_mFourier bR (D.riemannForm l) (hn l) φ
  have hn_inj : Function.Injective n := by
    intro l l' h
    have h_zero : ∀ i, D.riemannForm ((l : V) - l') (bR i) = 0 := fun i ↦ by
      rw [map_sub, LinearMap.sub_apply, hn, hn, h]
      simp
    have : D.riemannForm ((l : V) - l') = 0 := bR.ext fun i ↦ by simpa using h_zero i
    exact Subtype.ext (sub_eq_zero.mp (hD.nondegenerate.1 _ fun v ↦ by simp [this]))
  have hn_zero : n 0 = 0 := by
    funext i
    have := hn 0 i
    simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply] at this
    exact_mod_cast this.symm
  -- The coefficients, extended by zero to all of `ℤ^ι`, are absolutely summable.
  set c : (Module.Free.ChooseBasisIndex ℤ L → ℤ) → ℂ := Function.extend n a 0
  have hc_n (l : L) : c (n l) = a l := hn_inj.extend_apply a 0 l
  have hc_out {m} (hm : m ∉ Set.range n) : c m = 0 := by
    simp [c, Function.extend_apply' _ _ _ hm]
  have hc_sum : Summable fun m ↦ ‖c m‖ :=
    (hn_inj.summable_iff fun m hm ↦ by simp [hc_out hm]).mp
      (by simpa only [Function.comp_def, hc_n] using hD.summable_norm_semichar_inv_mul_exp)
  -- The trigonometric series with coefficients `c` vanishes on the torus.
  have hF (θ : UnitAddTorus (Module.Free.ChooseBasisIndex ℤ L)) :
      ∑' m, c m • UnitAddTorus.mFourier m θ = 0 := by
    choose φ hφ using fun i ↦ QuotientAddGroup.mk_surjective (θ i)
    have hθ : θ = fun i ↦ (φ i : UnitAddCircle) := funext fun i ↦ (hφ i).symm
    rw [← hn_inj.tsum_eq fun m hm ↦ by_contra fun h ↦ hm (by simp [hc_out h])]
    simpa [hc_n, hθ, ← h_char] using h_sum (bR.equivFun.symm φ)
  -- But its constant Fourier coefficient is `c 0 = a 0 = 1`.
  have h_coeff := UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hc_sum 0
  rw [show (fun z ↦ ∑' m, c m • UnitAddTorus.mFourier m z) = 0 from funext hF,
    UnitAddTorus.mFourierCoeff_zero, ← hn_zero, hc_n] at h_coeff
  simp [a] at h_coeff

/-- **A positive datum has a nonzero theta function.** If the Riemann form of `D` is positive, some
theta function of `D` does not vanish identically. -/
theorem IsPositive.exists_mem_thetaSpace_ne_zero [IsZLattice ℝ L] (hD : D.IsPositive) :
    ∃ f ∈ D.thetaSpace, f ≠ 0 := by
  -- The Poincaré series `P_ξ` at `ξ = (B - B₁) (y, ·)` does not vanish at some `y`.
  obtain ⟨y, hy⟩ := hD.exists_poincareSeries_hermitianPart_ne_zero
  exact ⟨_, hD.poincareSeries_mem_thetaSpace _, fun h ↦ hy (congrFun h y)⟩

end TauCeti.AppellHumbertData
