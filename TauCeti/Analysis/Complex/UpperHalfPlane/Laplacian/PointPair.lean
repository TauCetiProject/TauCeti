/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Basic
public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comp

/-!
# Radial functions on the upper half-plane and the point-pair invariant `g_s`

A function of two points of `ℍ` that depends only on their hyperbolic distance is invariant under
the simultaneous action of every isometry. This file computes the hyperbolic Laplacian
`Δ = -y² (∂ₓ² + ∂ᵧ²)` of such a function in one variable: in the variable
`t = cosh d(z, w) = 1 + |z - w|² / (2 y y')`,

`Δ_z F(cosh d(z, w)) = -((t² - 1) F''(t) + 2 t F'(t))`,

so that `Δ` acts on radial functions as minus the Legendre operator `((t² - 1) F')'`.

For a complex `s` with `0 < re s`, the point-pair invariant of Gross and Zagier is

`g_s(z, w) = -2 Q_{s-1}(cosh d(z, w)) = -2 Q_{s-1}(1 + |z - w|² / (2 y y'))`,

where `Q_{s-1}` is the Legendre function of the second kind (`Complex.legendreQ`). It is invariant
under the simultaneous action of every isometry, symmetric, and, off the diagonal, an eigenfunction
of the hyperbolic Laplacian in each variable: `Δ g_s = s (1 - s) g_s`, that is
`Δ_GZ g_s = s (s - 1) g_s` for Gross and Zagier's Laplacian `Δ_GZ = y² (∂ₓ² + ∂ᵧ²)`. This
follows from the radial formula and Legendre's equation (`Complex.legendreQ_ode`). At `s = 1` it is
the logarithm `g_1(z, w) = log (|z - w|² / |z - conj w|²)`, by
`Q₀(t) = ½ log ((t + 1) / (t - 1))`.

Summed over a congruence subgroup `Γ₀(N)` for `1 < re s`, the point-pair invariant gives the
automorphic Green function of level `N`, the resolvent kernel of the hyperbolic Laplacian on
`Γ₀(N) \ ℍ`.

## Main results

* `TauCeti.UpperHalfPlane.hyperbolicLaplacian_comp_cosh_dist`: the hyperbolic Laplacian of
  `z ↦ F(cosh d(z, w))` is `-((t² - 1) F''(t) + 2 t F'(t))` at `t = cosh d(z, w)`, for every `F`
  that is `C²` at `t`.
* `TauCeti.UpperHalfPlane.pointPairInvariant`: the point-pair invariant `g_s(z, w)`, with
  `TauCeti.UpperHalfPlane.pointPairInvariant_eq_legendreQ` giving the formula of Gross and Zagier.
* `TauCeti.UpperHalfPlane.pointPairInvariant_smul`,
  `TauCeti.UpperHalfPlane.pointPairInvariant_comm`: invariance under isometries and symmetry.
* `TauCeti.UpperHalfPlane.pointPairInvariant_one`: `g_1(z, w) = log (|z - w|² / |z - conj w|²)`.
* `TauCeti.UpperHalfPlane.hyperbolicLaplacian_pointPairInvariant_left`,
  `TauCeti.UpperHalfPlane.hyperbolicLaplacian_pointPairInvariant_right`: `Δ g_s = s (1 - s) g_s`
  off the diagonal, in either variable.

## Implementation notes

In the coordinates `ζ = x + iy` of `ℂ`, `cosh d(ζ, w) = ((x - a)² + y² + b²) / (2 b y)` for
`w = a + ib` (`UpperHalfPlane.cosh_dist'`). Write `q` for this function. The chain rule for the
Laplacian (`ContDiffAt.laplacian_fun_comp`) gives
`Δ (F ∘ q) = F''(q) (∂ₓq² + ∂ᵧq²) + F'(q) Δq`, and a direct computation gives
`y² (∂ₓq² + ∂ᵧq²) = q² - 1` and `y² Δq = 2 q`.

## References

* B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986),
  Chapter II, §2, (2.4)–(2.9).
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Section 1.8 (point-pair
  invariants and the Laplacian of a radial function).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian Topology
open UpperHalfPlane hiding I

namespace TauCeti.UpperHalfPlane

/-! ### The Laplacian of a radial function -/

section Radial

/-- `cosh d(ζ, w)` in the coordinates `ζ = x + iy` of `ℂ`, a smooth function on `y ≠ 0`. -/
private def coshDistTo (w : ℍ) (ζ : ℂ) : ℝ :=
  ((ζ.re - w.re) ^ 2 + ζ.im ^ 2 + w.im ^ 2) / (2 * ζ.im * w.im)

/-- `∂ₓ cosh d(ζ, w)`. -/
private def coshDistToRe (w : ℍ) (ζ : ℂ) : ℝ :=
  (ζ.re - w.re) / (w.im * ζ.im)

/-- `∂ᵧ cosh d(ζ, w)`. -/
private def coshDistToIm (w : ℍ) (ζ : ℂ) : ℝ :=
  (1 - ((ζ.re - w.re) ^ 2 + w.im ^ 2) / ζ.im ^ 2) / (2 * w.im)

/-- Read through `ofComplex`, a radial function about `w` is `F ∘ coshDistTo w` near every point
of `ℍ`. -/
private theorem comp_ofComplex_eventuallyEq_coshDistTo (F : ℝ → ℂ) (w z : ℍ) :
    (fun τ : ℍ ↦ F (Real.cosh (dist τ w))) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun ζ ↦ F (coshDistTo w ζ) := by
  rw [← isOpenEmbedding_coe.map_nhds_eq, eventuallyEq_map]
  filter_upwards with τ
  simp [cosh_dist', coshDistTo]

/-- The gradient of `cosh d(·, w)` is `(∂ₓ, ∂ᵧ) = (coshDistToRe w, coshDistToIm w)`. -/
private theorem hasFDerivAt_coshDistTo (w : ℍ) {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    HasFDerivAt (coshDistTo w)
      (coshDistToRe w ζ • reCLM + coshDistToIm w ζ • imCLM) ζ := by
  have hb := w.im_ne_zero
  have hN : HasFDerivAt (fun ζ : ℂ ↦ (ζ.re - w.re) ^ 2 + ζ.im ^ 2 + w.im ^ 2)
      (((2 : ℕ) • (ζ.re - w.re) ^ (2 - 1)) • reCLM + ((2 : ℕ) • ζ.im ^ (2 - 1)) • imCLM) ζ :=
    ((reCLM.hasFDerivAt.sub_const w.re).pow 2).add (imCLM.hasFDerivAt.pow 2) |>.add_const _
  have hI : HasFDerivAt (fun ζ : ℂ ↦ ζ.im⁻¹) _ ζ :=
    (hasDerivAt_inv hζ).comp_hasFDerivAt ζ imCLM.hasFDerivAt
  have h := (hN.fun_mul hI).mul_const (2 * w.im)⁻¹
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_)).congr_fderiv ?_
  · simp only [coshDistTo]
    ring
  · ext v
    simp only [mul_inv_rev, _root_.neg_smul, smul_neg, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
      Nat.cast_ofNat, smul_add, add_apply, neg_apply, smul_apply, imCLM_apply, smul_eq_mul,
      reCLM_apply, coshDistToRe, coshDistToIm]
    field_simp
    ring

/-- The derivative of `∂ₓ cosh d(·, w)`. -/
private theorem hasFDerivAt_coshDistToRe (w : ℍ) {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    HasFDerivAt (coshDistToRe w)
      (((w.im * ζ.im)⁻¹) • reCLM - ((ζ.re - w.re) / (w.im * ζ.im ^ 2)) • imCLM) ζ := by
  have hb := w.im_ne_zero
  have hI : HasFDerivAt (fun ζ : ℂ ↦ ζ.im⁻¹) _ ζ :=
    (hasDerivAt_inv hζ).comp_hasFDerivAt ζ imCLM.hasFDerivAt
  have h := ((reCLM.hasFDerivAt.sub_const w.re).fun_mul hI).mul_const
    w.im⁻¹
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_)).congr_fderiv ?_
  · simp only [coshDistToRe, reCLM_apply]
    ring
  · ext v
    simp only [reCLM_apply, _root_.neg_smul, smul_neg, smul_add, add_apply, neg_apply, smul_apply,
      imCLM_apply, smul_eq_mul, mul_inv_rev, sub_apply]
    field_simp
    ring

/-- The derivative of `∂ᵧ cosh d(·, w)`. -/
private theorem hasFDerivAt_coshDistToIm (w : ℍ) {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    HasFDerivAt (coshDistToIm w)
      ((-(ζ.re - w.re) / (w.im * ζ.im ^ 2)) • reCLM +
        (((ζ.re - w.re) ^ 2 + w.im ^ 2) / (w.im * ζ.im ^ 3)) • imCLM) ζ := by
  have hb := w.im_ne_zero
  have hN : HasFDerivAt (fun ζ : ℂ ↦ (ζ.re - w.re) ^ 2 + w.im ^ 2)
      (((2 : ℕ) • (ζ.re - w.re) ^ (2 - 1)) • reCLM) ζ :=
    ((reCLM.hasFDerivAt.sub_const w.re).pow 2).add_const _
  have hI : HasFDerivAt (fun ζ : ℂ ↦ ζ.im⁻¹) _ ζ :=
    (hasDerivAt_inv hζ).comp_hasFDerivAt ζ imCLM.hasFDerivAt
  have h := (((hN.fun_mul (hI.pow 2)).const_mul (-1)).const_add 1).mul_const
    (2 * w.im)⁻¹
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_)).congr_fderiv ?_
  · simp only [coshDistToIm]
    ring
  · ext v
    simp only [mul_inv_rev, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
      _root_.neg_smul, smul_neg, inv_pow, smul_add, one_smul, neg_neg, add_apply, smul_apply,
      imCLM_apply, smul_eq_mul, neg_apply, reCLM_apply, neg_sub]
    field_simp
    ring

/-- On `y ≠ 0`, `cosh d(·, w)` is smooth. -/
private theorem contDiffAt_coshDistTo (w : ℍ) {ζ : ℂ} (hζ : ζ.im ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (coshDistTo w) ζ := by
  have hb := w.im_ne_zero
  have hre : ContDiff ℝ n fun ζ : ℂ ↦ ζ.re := reCLM.contDiff
  have him : ContDiff ℝ n fun ζ : ℂ ↦ ζ.im := imCLM.contDiff
  exact (((hre.sub contDiff_const).pow 2).add (him.pow 2) |>.add contDiff_const).contDiffAt.div
    ((contDiff_const.mul him).mul contDiff_const).contDiffAt (by simp [hζ, hb])

/-- The Euclidean Laplacian of `cosh d(·, w)` is `2 cosh d(·, w) / y²`. -/
private theorem laplacian_coshDistTo (w : ℍ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    Δ (coshDistTo w) ζ = 2 * coshDistTo w ζ / ζ.im ^ 2 := by
  have hb := w.im_ne_zero
  have hev : ∀ᶠ ξ in 𝓝 ζ, ξ.im ≠ 0 :=
    (continuous_im.continuousAt.eventually (lt_mem_nhds hζ)).mono fun ξ hξ ↦ hξ.ne'
  have h1 : (fun ξ ↦ fderiv ℝ (coshDistTo w) ξ 1) =ᶠ[𝓝 ζ] coshDistToRe w :=
    hev.mono fun ξ hξ ↦ by simp [(hasFDerivAt_coshDistTo w hξ).fderiv]
  have hI : (fun ξ ↦ fderiv ℝ (coshDistTo w) ξ I) =ᶠ[𝓝 ζ] coshDistToIm w :=
    hev.mono fun ξ hξ ↦ by simp [(hasFDerivAt_coshDistTo w hξ).fderiv]
  rw [laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      (((contDiffAt_coshDistTo w hζ.ne' (n := 2)).fderiv_right (m := 1) (by norm_num)
        ).differentiableAt (by norm_num)),
    h1.fderiv_eq, hI.fderiv_eq, (hasFDerivAt_coshDistToRe w hζ.ne').fderiv,
    (hasFDerivAt_coshDistToIm w hζ.ne').fderiv]
  simp only [coshDistTo, add_apply, sub_apply, smul_apply, reCLM_apply, imCLM_apply, one_re,
    one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  field_simp
  ring

/-- **The Laplacian of a radial function.** For `F : ℝ → ℂ` that is `C²` at `t = cosh d(z, w)`,
the hyperbolic Laplacian of `τ ↦ F(cosh d(τ, w))` at `z` is `-((t² - 1) F''(t) + 2 t F'(t))`. In
particular, `Δ` acts on functions of `cosh d(·, w)` as minus the Legendre operator
`F ↦ ((t² - 1) F')'`. -/
theorem hyperbolicLaplacian_comp_cosh_dist {F : ℝ → ℂ} {z w : ℍ}
    (hF : ContDiffAt ℝ 2 F (Real.cosh (dist z w))) :
    hyperbolicLaplacian (fun τ ↦ F (Real.cosh (dist τ w))) z =
      -(((Real.cosh (dist z w) : ℂ) ^ 2 - 1) * deriv^[2] F (Real.cosh (dist z w)) +
        2 * Real.cosh (dist z w) * deriv F (Real.cosh (dist z w))) := by
  have hq : coshDistTo w z = Real.cosh (dist z w) := by
    simp [coshDistTo, cosh_dist']
  have hy := z.im_pos
  have hb := w.im_ne_zero
  have hF' : ContDiffAt ℝ 2 F (coshDistTo w z) := hq ▸ hF
  have hΔ := hF'.laplacian_fun_comp (contDiffAt_coshDistTo w hy.ne') orthonormalBasisOneI
  -- The chain rule, with the second derivatives of `F` in the directions `∂ₓq` and `∂ᵧq`.
  simp only [Complex.coe_orthonormalBasisOneI, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two,
    fderiv_eq_smul_deriv, iteratedDeriv_eq_iterate, (hasFDerivAt_coshDistTo w hy.ne').fderiv,
    laplacian_coshDistTo w hy, add_apply, smul_apply, reCLM_apply, imCLM_apply, one_re, one_im,
    Complex.I_re, Complex.I_im, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
    Fin.isValue] at hΔ
  rw [hyperbolicLaplacian_apply,
    (laplacian_congr_nhds (comp_ofComplex_eventuallyEq_coshDistTo F w z)).self_of_nhds, hΔ, ← hq]
  simp only [coshDistTo, coshDistToRe, coshDistToIm, coe_im, real_smul]
  push_cast
  field_simp [hb]
  ring

end Radial

/-! ### The point-pair invariant `g_s` -/

section PointPair

variable {s : ℂ} {z w : ℍ}

/-- The **point-pair invariant** `g_s(z, w) = -2 Q_{s-1}(cosh d(z, w))` of Gross and Zagier, for
`0 < re s`, where `Q_{s-1}` is the Legendre function of the second kind and `d` the hyperbolic
distance. It equals `-2 Q_{s-1}(1 + |z - w|² / (2 y y'))`
(`TauCeti.UpperHalfPlane.pointPairInvariant_eq_legendreQ`). Off the diagonal it is an
eigenfunction of the hyperbolic Laplacian in each variable with eigenvalue `s (1 - s)`; on the
diagonal it has a logarithmic singularity, and the value there carries no meaning. -/
def pointPairInvariant (s : ℂ) (z w : ℍ) : ℂ :=
  -2 * legendreQ (s - 1) (Real.cosh (dist z w))

/-- Unfolds `TauCeti.UpperHalfPlane.pointPairInvariant`. -/
theorem pointPairInvariant_def (s : ℂ) (z w : ℍ) :
    pointPairInvariant s z w = -2 * legendreQ (s - 1) (Real.cosh (dist z w)) :=
  (rfl)

/-- The formula of Gross and Zagier: `g_s(z, w) = -2 Q_{s-1}(1 + |z - w|² / (2 y y'))`. -/
theorem pointPairInvariant_eq_legendreQ (s : ℂ) (z w : ℍ) :
    pointPairInvariant s z w =
      -2 * legendreQ (s - 1) (1 + dist (z : ℂ) w ^ 2 / (2 * z.im * w.im)) := by
  rw [pointPairInvariant_def, cosh_dist]

/-- The point-pair invariant is symmetric. -/
theorem pointPairInvariant_comm (s : ℂ) (z w : ℍ) :
    pointPairInvariant s z w = pointPairInvariant s w z := by
  rw [pointPairInvariant_def, pointPairInvariant_def, dist_comm]

/-- The point-pair invariant is invariant under the simultaneous action of every group acting on
`ℍ` by isometries, such as `SL(2, ℝ)`, `GL(2, ℝ)`, `SL(2, ℤ)` and its subgroups. -/
@[simp]
theorem pointPairInvariant_smul {G : Type*} [SMul G ℍ] [IsIsometricSMul G ℍ] (g : G) (s : ℂ)
    (z w : ℍ) : pointPairInvariant s (g • z) (g • w) = pointPairInvariant s z w := by
  rw [pointPairInvariant_def, pointPairInvariant_def, dist_smul]

/-- At `s = 1` the point-pair invariant is the logarithm
`g_1(z, w) = log (|z - w|² / |z - conj w|²)` (Gross–Zagier (2.4)). -/
theorem pointPairInvariant_one (z w : ℍ) :
    pointPairInvariant 1 z w =
      Real.log (dist (z : ℂ) w ^ 2 / dist (z : ℂ) (starRingEnd ℂ w) ^ 2) := by
  -- On the diagonal both sides are junk values `0`: Heine's integral diverges at `t = 1`.
  rcases eq_or_ne z w with rfl | hzw
  · simp [pointPairInvariant_def]
  have hy := z.im_ne_zero
  have hb := w.im_ne_zero
  have ht : 1 < Real.cosh (dist z w) := Real.one_lt_cosh.2 (dist_pos.2 hzw).ne'
  rw [pointPairInvariant_def, sub_self, legendreQ_zero ht, cosh_dist']
  have hc : dist (z : ℂ) (starRingEnd ℂ w) ^ 2 = (z.re - w.re) ^ 2 + (z.im + w.im) ^ 2 := by
    simp only [Complex.dist_eq, Complex.sq_norm, normSq_apply, sub_re, coe_re, conj_re, sub_im,
      coe_im, conj_im, sub_neg_eq_add]
    ring
  have hd2 : dist (z : ℂ) w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    simp only [Complex.dist_eq, Complex.sq_norm, normSq_apply, sub_re, coe_re, sub_im, coe_im]
    ring
  -- `cosh d ± 1` are `|z - conj w|² / (2 y y')` and `|z - w|² / (2 y y')`.
  have hplus : ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) + 1 =
      dist (z : ℂ) (starRingEnd ℂ w) ^ 2 / (2 * z.im * w.im) := by
    rw [hc]
    field_simp [hy, hb]
    ring
  have hminus : ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) - 1 =
      dist (z : ℂ) w ^ 2 / (2 * z.im * w.im) := by
    rw [hd2]
    field_simp [hy, hb]
    ring
  rw [hplus, hminus, div_div_div_cancel_right₀ (by simp [hy, hb]), ← inv_div (dist (z : ℂ) w ^ 2),
    Real.log_inv]
  push_cast
  ring

/-- **The point-pair invariant is an eigenfunction of the hyperbolic Laplacian** in its first
variable: for `0 < re s` and `z ≠ w`, `Δ_z g_s(z, w) = s (1 - s) g_s(z, w)`, that is
`Δ_GZ g_s = s (s - 1) g_s` for Gross and Zagier's Laplacian `Δ_GZ = -Δ`. -/
theorem hyperbolicLaplacian_pointPairInvariant_left (hs : 0 < s.re) (hzw : z ≠ w) :
    hyperbolicLaplacian (fun τ ↦ pointPairInvariant s τ w) z =
      s * (1 - s) * pointPairInvariant s z w := by
  have hν : -1 < (s - 1).re := by simp; linarith
  have ht : 1 < Real.cosh (dist z w) := Real.one_lt_cosh.2 (dist_pos.2 hzw).ne'
  have hQ : ContDiffAt ℝ 2 (fun t ↦ -2 * legendreQ (s - 1) t) (Real.cosh (dist z w)) :=
    contDiffAt_const.mul (contDiffAt_legendreQ 2 hν ht)
  have hode := legendreQ_ode hν ht
  simp only [pointPairInvariant_def]
  refine (hyperbolicLaplacian_comp_cosh_dist hQ).trans ?_
  rw [Function.iterate_succ_apply', Function.iterate_one] at hode ⊢
  simp only [deriv_const_mul_field']
  linear_combination (-2 : ℂ) * hode

/-- **The point-pair invariant is an eigenfunction of the hyperbolic Laplacian** in its second
variable: for `0 < re s` and `z ≠ w`, `Δ_w g_s(z, w) = s (1 - s) g_s(z, w)`. -/
theorem hyperbolicLaplacian_pointPairInvariant_right (hs : 0 < s.re) (hzw : z ≠ w) :
    hyperbolicLaplacian (fun τ ↦ pointPairInvariant s z τ) w =
      s * (1 - s) * pointPairInvariant s z w := by
  simp_rw [pointPairInvariant_comm s z]
  exact hyperbolicLaplacian_pointPairInvariant_left hs hzw.symm

end PointPair

end TauCeti.UpperHalfPlane
