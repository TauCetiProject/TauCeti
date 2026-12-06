/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ProductLogNorm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.InnerProductSpace.ReInner
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# The indicator of a sector does not give `C^{1,1}` solutions of Poisson's equation

A bounded Laplacian gives `W^{2,p}` regularity for every finite `p`, but not `C^{1,1}`:
`TauCeti.PDE.not_exists_lipschitzOnWith_fderiv_integral_laplacian_smul_eq_laplacianProductLogNorm`.
Whether an indicator datum `f = 1_D` already fails depends on the shape of `D`. For a disc the
Newtonian potential of `1_D` is `C^{1,1}`, its second derivatives merely jumping across the circle
(`TauCeti.lipschitzWith_fderiv_setIntegral_ball_planarNewtonianKernel_sub`). A corner is enough to
break the endpoint: this file shows that for the right-angled sector

`S = {z : ℂ | |im z| < re z}`

and any open set `Ω` containing its vertex, no distributional solution of `Δv = 1_S` on `Ω` is
differentiable with Lipschitz derivative near the origin
(`TauCeti.PDE.not_exists_lipschitzOnWith_fderiv_integral_laplacian_smul_eq_indicator`). Solutions
exist: `TauCeti.PDE.sectorPotential`, equal to `‖z‖² / 4 + Re (z² log z) / (4π)` on the closed
sector and to `Re (z² log (-z)) / (4π)` off it, is continuous and solves `Δu = 1_S` on the whole
plane (`TauCeti.PDE.integral_laplacian_smul_sectorPotential`).

## The argument

In polar coordinates `z = r e^{iθ}` the datum `1_S` depends only on `θ`, and a solution homogeneous
of degree two, `r² G(θ)`, needs `G'' + 4G = 1_S` on the circle. That is solvable except for the
resonant modes `cos 2θ` and `sin 2θ`, and `1_S` has the resonant component `cos 2θ / π`. Take it
out: the corrector

* `w(z) = ‖z‖² / 4 - arg z · Im (z²) / (4π)` on the closed sector `|im z| ≤ re z`,
* `w(z) = -arg (-z) · Im (z²) / (4π)` off it,

has `Δw = 1_S - cos 2θ / π` away from the edges, with `cos 2θ = (x² - y²) / (x² + y²)`. Each piece
is smooth near its closed region minus the origin, where the branch of the argument it uses is
smooth. On the upper half-plane the two pieces differ by `(re z - im z)² / 4`, and on the lower
one by `(re z + im z)² / 4`, so they agree to first order on the edges `|im z| = re z`, and `w` is
`C¹` on the whole plane. Its second derivatives are bounded by `2` on the three convex open pieces
`S`, `{re z < im z}` and `{re z < -im z}`, so its derivative is `2`-Lipschitz on their closures,
and gluing across the lines bounding them, on the whole plane. A function with Lipschitz
derivative has the almost everywhere second derivative as weak second derivative, so the
distributional Laplacian of `w` is `1_S - cos 2θ / π`.

The resonant part is the Laplacian `TauCeti.PDE.laplacianProductLogNorm e / (2π)` of
`TauCeti.PDE.productLogNorm e / (2π)` for the orthonormal pair `e = ((1 + i) / √2, (1 - i) / √2)`,
whose product of coordinates is `(x² - y²) / 2`. So if `v` solved `Δv = 1_S` with Lipschitz
derivative near the origin, then `2π (v - w)` would solve `Δu = laplacianProductLogNorm e` with
Lipschitz derivative near the origin, which is impossible. The explicit solution is
`w + productLogNorm e / (2π)`.

## Main declarations

* `TauCeti.PDE.not_exists_lipschitzOnWith_fderiv_integral_laplacian_smul_eq_indicator`: no solution
  of `Δv = 1_S` near the vertex of the sector has a Lipschitz derivative.
* `TauCeti.PDE.sectorPotential`: an explicit continuous solution of `Δu = 1_S`, with
  `TauCeti.PDE.continuous_sectorPotential` and
  `TauCeti.PDE.integral_laplacian_smul_sectorPotential`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 9 (the `Lᵖ` theory of strong solutions and its endpoints).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Complex InnerProductSpace MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped Laplacian Distributions Gradient NNReal Real

/-! ### The functionals `h ↦ Im (h c)` -/

/-- The real-linear functional `h ↦ Im (h c)`, as a continuous linear function of `c`. -/
private def imMul : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ ℂ ℂ ℝ imCLM ∘L (ContinuousLinearMap.mul ℝ ℂ).flip

private theorem imMul_apply (c h : ℂ) : imMul c h = (h * c).im := rfl

/-! ### The two pieces and their derivatives -/

/-- The piece of the corrector on the closed sector `|im z| ≤ re z`. -/
private def pieceIn (z : ℂ) : ℝ := ‖z‖ ^ 2 / 4 - arg z * (z ^ 2).im / (4 * π)

/-- The piece of the corrector off the open sector. -/
private def pieceOut (z : ℂ) : ℝ := -(arg (-z) * (z ^ 2).im) / (4 * π)

/-- The derivative of `pieceIn`. -/
private def dPieceIn (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • reInnerCLM z - (4 * π)⁻¹ • ((z ^ 2).im • imMul z⁻¹ + arg z • imMul (2 * z))

/-- The derivative of `pieceOut`. -/
private def dPieceOut (z : ℂ) : ℂ →L[ℝ] ℝ :=
  -((4 * π)⁻¹ • ((z ^ 2).im • imMul z⁻¹ + arg (-z) • imMul (2 * z)))

@[simp] private theorem dPieceIn_zero : dPieceIn 0 = 0 := by
  ext h
  simp [dPieceIn]

@[simp] private theorem dPieceOut_zero : dPieceOut 0 = 0 := by
  ext h
  simp [dPieceOut]

private theorem hasFDerivAt_im_sq (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ (w ^ 2).im) (imMul (2 * z)) z := by
  refine (imCLM.hasFDerivAt.comp z
    ((hasDerivAt_pow 2 z).hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
  ext h
  simp [imMul_apply]

private theorem hasFDerivAt_arg {z : ℂ} (hz : z ∈ slitPlane) :
    HasFDerivAt (fun w : ℂ ↦ arg w) (imMul z⁻¹) z := by
  refine ((hasDerivAt_id z).hasFDerivAt_arg hz).congr_fderiv ?_
  ext h
  simp [imMul_apply]

private theorem hasFDerivAt_arg_neg {z : ℂ} (hz : -z ∈ slitPlane) :
    HasFDerivAt (fun w : ℂ ↦ arg (-w)) (imMul z⁻¹) z := by
  refine ((hasDerivAt_neg z).hasFDerivAt_arg hz).congr_fderiv ?_
  ext h
  simp [imMul_apply, div_neg, neg_div]

private theorem hasFDerivAt_pieceIn {z : ℂ} (hz : z ∈ slitPlane) :
    HasFDerivAt pieceIn (dPieceIn z) z := by
  have h := (HasFDerivAt.norm_sq (hasFDerivAt_id z)).const_mul (1 / 4 : ℝ) |>.sub
    (((hasFDerivAt_arg hz).mul (hasFDerivAt_im_sq z)).const_mul (4 * π)⁻¹)
  have e : pieceIn = fun w ↦ 1 / 4 * ‖id w‖ ^ 2 - (4 * π)⁻¹ * (arg w * (w ^ 2).im) := by
    funext w
    simp only [pieceIn, id]
    ring
  rw [e]
  refine h.congr_fderiv ?_
  ext h
  simp only [dPieceIn, ContinuousLinearMap.comp_id, sub_apply, add_apply, smul_apply, smul_eq_mul,
    nsmul_eq_mul, coe_innerSL_apply, reInnerCLM_apply, RCLike.inner_apply, Complex.inner, id_eq]
  rw [mul_comm h]
  ring

private theorem hasFDerivAt_pieceOut {z : ℂ} (hz : -z ∈ slitPlane) :
    HasFDerivAt pieceOut (dPieceOut z) z := by
  have h := ((hasFDerivAt_arg_neg hz).mul (hasFDerivAt_im_sq z)).const_mul (-(4 * π)⁻¹)
  have e : pieceOut = fun w ↦ -(4 * π)⁻¹ * (arg (-w) * (w ^ 2).im) := by
    funext w
    simp only [pieceOut]
    ring
  rw [e]
  refine h.congr_fderiv ?_
  ext h
  simp [dPieceOut]

/-! ### Second derivatives -/

/-- The second derivative of `w ↦ θ(w) Im (w²)` at `z`, where the angle `θ` has derivative
`imMul z⁻¹` and value `θ` at `z`. Both pieces use it, with `θ = arg z` and `θ = arg (-z)`. -/
private def d2Terms (θ : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (z ^ 2).im • (imMul ∘L (ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ)
    + (imMul (2 * z)).smulRight (imMul z⁻¹)
    + (θ • (2 : ℝ) • imMul + (imMul z⁻¹).smulRight (imMul (2 * z)))

/-- The second derivative of `pieceIn`. -/
private def d2PieceIn (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • reInnerCLM - (4 * π)⁻¹ • d2Terms (arg z) z

/-- The second derivative of `pieceOut`. -/
private def d2PieceOut (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  -((4 * π)⁻¹ • d2Terms (arg (-z)) z)

private theorem d2Terms_apply (θ : ℝ) (z k h : ℂ) : d2Terms θ z k h =
    (z ^ 2).im * (h * (k * -(z ^ 2)⁻¹)).im + (k * (2 * z)).im * (h * z⁻¹).im
      + (θ * (h * (2 * k)).im + (k * z⁻¹).im * (h * (2 * z)).im) := by
  simp only [d2Terms, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smulRight_apply, imMul_apply, smul_eq_mul, mul_im, mul_re, re_ofNat,
    im_ofNat]
  ring

private theorem d2PieceIn_apply (z k h : ℂ) :
    d2PieceIn z k h = inner ℝ k h / 2 - (4 * π)⁻¹ * d2Terms (arg z) z k h := by
  simp only [d2PieceIn, sub_apply, smul_apply, smul_eq_mul, reInnerCLM_apply, RCLike.inner_apply,
    Complex.inner]
  rw [mul_comm h]
  ring

private theorem d2PieceOut_apply (z k h : ℂ) :
    d2PieceOut z k h = -((4 * π)⁻¹ * d2Terms (arg (-z)) z k h) := by
  simp [d2PieceOut]

private theorem hasFDerivAt_imMul_inv {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ ↦ imMul w⁻¹)
      (imMul ∘L (ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)).restrictScalars ℝ) z :=
  imMul.hasFDerivAt.comp z ((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ)

private theorem hasFDerivAt_imMul_two_mul (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ imMul (2 * w)) ((2 : ℝ) • imMul) z := by
  have e : (fun w : ℂ ↦ imMul (2 * w)) = fun w ↦ (2 : ℝ) • imMul w := by
    funext w
    rw [← map_smul, real_smul, ofReal_ofNat]
  rw [e]
  exact imMul.hasFDerivAt.const_smul (2 : ℝ)

private theorem hasFDerivAt_dPieceIn {z : ℂ} (hz : z ∈ slitPlane) :
    HasFDerivAt dPieceIn (d2PieceIn z) z := by
  have h := (reInnerCLM.hasFDerivAt (x := z)).const_smul (1 / 2 : ℝ) |>.sub
    ((((hasFDerivAt_im_sq z).smul (hasFDerivAt_imMul_inv (slitPlane_ne_zero hz))).add
      ((hasFDerivAt_arg hz).smul (hasFDerivAt_imMul_two_mul z))).const_smul (4 * π)⁻¹)
  refine h.congr_fderiv ?_
  ext k h
  simp [d2PieceIn, d2Terms]

private theorem hasFDerivAt_dPieceOut {z : ℂ} (hz : -z ∈ slitPlane) :
    HasFDerivAt dPieceOut (d2PieceOut z) z := by
  have hz0 : z ≠ 0 := fun h ↦ slitPlane_ne_zero hz (by simp [h])
  have h := ((((hasFDerivAt_im_sq z).smul (hasFDerivAt_imMul_inv hz0)).add
      ((hasFDerivAt_arg_neg hz).smul (hasFDerivAt_imMul_two_mul z))).const_smul (4 * π)⁻¹).neg
  refine h.congr_fderiv ?_
  ext k h
  simp [d2PieceOut, d2Terms]

/-! ### Bounds on the second derivatives -/

private theorem abs_im_mul_le (a b : ℂ) : |(a * b).im| ≤ ‖a‖ * ‖b‖ :=
  (abs_im_le_norm _).trans (norm_mul a b).le

/-- The four terms `d2Terms θ z k h` shared by the second derivatives of the two pieces are
bounded by `(5 + 2π) ‖k‖ ‖h‖` when the angle `θ` is at most `π` in absolute value. -/
private theorem abs_d2Terms_le {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hθ : |θ| ≤ π) (k h : ℂ) :
    |d2Terms θ z k h| ≤ (5 + 2 * π) * (‖k‖ * ‖h‖) := by
  rw [d2Terms_apply]
  have h1 : |(z ^ 2).im * (h * (k * -(z ^ 2)⁻¹)).im| ≤ ‖k‖ * ‖h‖ := by
    calc _ = |(z ^ 2).im| * |(h * (k * -(z ^ 2)⁻¹)).im| := abs_mul _ _
      _ ≤ ‖z ^ 2‖ * (‖h‖ * (‖k‖ * ‖-(z ^ 2)⁻¹‖)) := by
          gcongr
          · exact abs_im_le_norm _
          · exact (abs_im_mul_le _ _).trans (by gcongr; exact (norm_mul _ _).le)
      _ = ‖k‖ * ‖h‖ := by
          rw [norm_neg, norm_inv, norm_pow]
          field_simp
  -- The second and fourth terms are the same bound with the roles of `k` and `h` swapped.
  have h2 : ∀ a b : ℂ, |(a * (2 * z)).im * (b * z⁻¹).im| ≤ 2 * (‖a‖ * ‖b‖) := fun a b ↦ by
    calc _ = |(a * (2 * z)).im| * |(b * z⁻¹).im| := abs_mul _ _
      _ ≤ (‖a‖ * (2 * ‖z‖)) * (‖b‖ * ‖z‖⁻¹) := by
          gcongr
          · exact (abs_im_mul_le _ _).trans (by rw [norm_mul, Complex.norm_two])
          · exact (abs_im_mul_le _ _).trans (by rw [norm_inv])
      _ = 2 * (‖a‖ * ‖b‖) := by field_simp
  have h3 : |θ * (h * (2 * k)).im| ≤ 2 * π * (‖k‖ * ‖h‖) := by
    calc _ = |θ| * |(h * (2 * k)).im| := abs_mul _ _
      _ ≤ π * (‖h‖ * (2 * ‖k‖)) := by
          gcongr
          exact (abs_im_mul_le _ _).trans (by rw [norm_mul, Complex.norm_two])
      _ = 2 * π * (‖k‖ * ‖h‖) := by ring
  have h4 : |(k * z⁻¹).im * (h * (2 * z)).im| ≤ 2 * (‖k‖ * ‖h‖) := by
    rw [mul_comm, mul_comm ‖k‖]
    exact h2 h k
  calc _ ≤ |(z ^ 2).im * (h * (k * -(z ^ 2)⁻¹)).im| + |(k * (2 * z)).im * (h * z⁻¹).im|
        + (|θ * (h * (2 * k)).im| + |(k * z⁻¹).im * (h * (2 * z)).im|) :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    _ ≤ _ := by linarith [h2 k h]

private theorem inv_four_pi_mul_le (a : ℝ) (ha : 0 ≤ a) :
    (4 * π)⁻¹ * ((5 + 2 * π) * a) ≤ 9 / 8 * a := by
  have hπ := Real.two_le_pi
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

private theorem norm_d2PieceIn_le {z : ℂ} (hz : z ≠ 0) : ‖d2PieceIn z‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun k ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [d2PieceIn_apply, Real.norm_eq_abs]
  have hS := abs_d2Terms_le hz (abs_arg_le_pi z) k h
  have hc := inv_four_pi_mul_le (‖k‖ * ‖h‖) (by positivity)
  have hI : |inner ℝ k h| ≤ ‖k‖ * ‖h‖ := abs_real_inner_le_norm k h
  calc _ ≤ |inner ℝ k h / 2| + |(4 * π)⁻¹ * _| := abs_sub _ _
    _ ≤ ‖k‖ * ‖h‖ / 2 + (4 * π)⁻¹ * ((5 + 2 * π) * (‖k‖ * ‖h‖)) := by
        rw [abs_div, abs_two, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 * π)⁻¹)]
        gcongr
    _ ≤ 2 * ‖k‖ * ‖h‖ := by nlinarith [mul_nonneg (norm_nonneg k) (norm_nonneg h)]

private theorem norm_d2PieceOut_le {z : ℂ} (hz : z ≠ 0) : ‖d2PieceOut z‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun k ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [d2PieceOut_apply, Real.norm_eq_abs, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (4 * π)⁻¹)]
  have hS := abs_d2Terms_le hz (abs_arg_le_pi (-z)) k h
  have hc := inv_four_pi_mul_le (‖k‖ * ‖h‖) (by positivity)
  calc _ ≤ (4 * π)⁻¹ * ((5 + 2 * π) * (‖k‖ * ‖h‖)) := by gcongr
    _ ≤ 2 * ‖k‖ * ‖h‖ := by nlinarith [mul_nonneg (norm_nonneg k) (norm_nonneg h)]

/-! ### The traces of the second derivatives -/

/-- The trace of `d2Terms θ z` does not depend on the angle `θ`. -/
private theorem d2Terms_trace (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    d2Terms θ z 1 1 + d2Terms θ z I I = 4 * (z.re ^ 2 - z.im ^ 2) / normSq z := by
  have hn : normSq z ≠ 0 := normSq_eq_zero.not.2 hz
  rw [d2Terms_apply, d2Terms_apply]
  -- The `(z²)⁻¹` terms in the directions `1` and `I` cancel, so the inverse can be treated as an
  -- opaque `w`.
  generalize (z ^ 2)⁻¹ = w
  simp only [mul_im, mul_re, neg_im, neg_re, inv_re, inv_im, one_re, one_im, I_re, I_im, re_ofNat,
    im_ofNat, normSq_apply] at hn ⊢
  field_simp
  ring

private theorem d2PieceIn_trace {z : ℂ} (hz : z ≠ 0) :
    d2PieceIn z 1 1 + d2PieceIn z I I = 1 - (z.re ^ 2 - z.im ^ 2) / (π * normSq z) := by
  have hn : normSq z ≠ 0 := normSq_eq_zero.not.2 hz
  have h1 : inner ℝ (1 : ℂ) 1 = 1 := by simp
  have hI : inner ℝ I I = 1 := by simp
  rw [d2PieceIn_apply, d2PieceIn_apply, h1, hI]
  calc _ = 1 - (4 * π)⁻¹ * (d2Terms (arg z) z 1 1 + d2Terms (arg z) z I I) := by ring
    _ = _ := by
        rw [d2Terms_trace _ hz]
        field_simp

private theorem d2PieceOut_trace {z : ℂ} (hz : z ≠ 0) :
    d2PieceOut z 1 1 + d2PieceOut z I I = -((z.re ^ 2 - z.im ^ 2) / (π * normSq z)) := by
  have hn : normSq z ≠ 0 := normSq_eq_zero.not.2 hz
  rw [d2PieceOut_apply, d2PieceOut_apply]
  calc _ = -((4 * π)⁻¹ * (d2Terms (arg (-z)) z 1 1 + d2Terms (arg (-z)) z I I)) := by ring
    _ = _ := by
        rw [d2Terms_trace _ hz]
        field_simp

/-! ### Matching the pieces on the edges of the sector -/

private theorem mem_slitPlane_of_abs_im_le_re {z : ℂ} (hz : |z.im| ≤ z.re) (h0 : z ≠ 0) :
    z ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inl (lt_of_le_of_ne ((abs_nonneg _).trans hz) fun h ↦ h0 ?_))
  have : z.im = 0 := abs_nonpos_iff.1 (h ▸ hz)
  exact Complex.ext h.symm this

private theorem neg_mem_slitPlane_of_re_le_abs_im {z : ℂ} (hz : z.re ≤ |z.im|) (h0 : z ≠ 0) :
    -z ∈ slitPlane := by
  rw [mem_slitPlane_iff, neg_re, neg_im, neg_ne_zero]
  by_cases him : z.im = 0
  · refine Or.inl (neg_pos.2 (lt_of_le_of_ne (by simpa [him] using hz) fun h ↦ h0 ?_))
    exact Complex.ext h him
  · exact Or.inr him

/-- The two branches `arg z` and `arg (-z)` of the argument differ by `π` off the real axis, with
the sign of `-im z`. Both identities below encode this without a case split. -/
private theorem arg_sub_arg_neg_mul_im (z : ℂ) : (arg z - arg (-z)) * z.im = π * |z.im| := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [arg_neg_eq_arg_add_pi_of_im_neg h, abs_of_neg h]
    ring
  · simp [h]
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos h, abs_of_pos h]
    ring

private theorem arg_sub_arg_neg_mul_abs_im (z : ℂ) : (arg z - arg (-z)) * |z.im| = π * z.im := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [arg_neg_eq_arg_add_pi_of_im_neg h, abs_of_neg h]
    ring
  · simp [h]
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos h, abs_of_pos h]
    ring

/-- On the edges `|im z| = re z` of the sector the two pieces of the corrector agree. -/
private theorem pieceIn_eq_pieceOut {z : ℂ} (hz : |z.im| = z.re) : pieceIn z = pieceOut z := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h := arg_sub_arg_neg_mul_im z
  have hsq : z.im * z.im = z.re * z.re := by rw [← abs_mul_abs_self, hz]
  rw [pieceIn, pieceOut, Complex.sq_norm, normSq_apply]
  simp only [sq, mul_im]
  field_simp
  linear_combination (-2 * z.re) * h + π * hsq - 2 * z.re * π * hz

/-- On the edges of the sector the derivatives of the two pieces agree. -/
private theorem dPieceIn_eq_dPieceOut {z : ℂ} (hz : |z.im| = z.re) : dPieceIn z = dPieceOut z := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h₁ := arg_sub_arg_neg_mul_im z
  have h₂ := arg_sub_arg_neg_mul_abs_im z
  ext h
  simp only [dPieceIn, dPieceOut, sub_apply, smul_apply, add_apply, neg_apply, smul_eq_mul,
    reInnerCLM_apply, RCLike.inner_apply, imMul_apply, mul_re, mul_im, conj_re, conj_im, re_ofNat,
    im_ofNat, ← hz]
  field_simp
  linear_combination (-4 * h.re) * h₁ - 4 * h.im * h₂

/-! ### The corrector -/

/-- The corrector `w`, equal to `pieceIn` on the closed sector `|im z| ≤ re z` and to `pieceOut`
off it. -/
private def corrector (z : ℂ) : ℝ := if |z.im| ≤ z.re then pieceIn z else pieceOut z

/-- The derivative of the corrector. -/
private def dCorrector (z : ℂ) : ℂ →L[ℝ] ℝ := if |z.im| ≤ z.re then dPieceIn z else dPieceOut z

/-- The second derivative of the corrector, away from the edges of the sector. -/
private def d2Corrector (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  if |z.im| ≤ z.re then d2PieceIn z else d2PieceOut z

private theorem corrector_of_abs_im_le_re {z : ℂ} (h : |z.im| ≤ z.re) :
    corrector z = pieceIn z := by
  rw [corrector, ite_eq_left h]

private theorem corrector_of_re_lt_abs_im {z : ℂ} (h : z.re < |z.im|) :
    corrector z = pieceOut z := by
  rw [corrector, ite_eq_right (not_le.2 h)]

private theorem dCorrector_of_abs_im_le_re {z : ℂ} (h : |z.im| ≤ z.re) :
    dCorrector z = dPieceIn z := by
  rw [dCorrector, ite_eq_left h]

private theorem dCorrector_of_re_lt_abs_im {z : ℂ} (h : z.re < |z.im|) :
    dCorrector z = dPieceOut z := by
  rw [dCorrector, ite_eq_right (not_le.2 h)]

private theorem d2Corrector_of_abs_im_le_re {z : ℂ} (h : |z.im| ≤ z.re) :
    d2Corrector z = d2PieceIn z := by
  rw [d2Corrector, ite_eq_left h]

private theorem d2Corrector_of_re_lt_abs_im {z : ℂ} (h : z.re < |z.im|) :
    d2Corrector z = d2PieceOut z := by
  rw [d2Corrector, ite_eq_right (not_le.2 h)]

private theorem isOpen_setOf_abs_im_lt_re : IsOpen {z : ℂ | |z.im| < z.re} :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_re

private theorem isOpen_setOf_re_lt_abs_im : IsOpen {z : ℂ | z.re < |z.im|} :=
  isOpen_lt continuous_re (continuous_abs.comp continuous_im)

private theorem corrector_eventuallyEq_pieceIn {z : ℂ} (hz : |z.im| < z.re) :
    corrector =ᶠ[𝓝 z] pieceIn :=
  Filter.mem_of_superset (isOpen_setOf_abs_im_lt_re.mem_nhds hz) fun _ hx ↦
    corrector_of_abs_im_le_re (le_of_lt hx)

private theorem corrector_eventuallyEq_pieceOut {z : ℂ} (hz : z.re < |z.im|) :
    corrector =ᶠ[𝓝 z] pieceOut :=
  Filter.mem_of_superset (isOpen_setOf_re_lt_abs_im.mem_nhds hz) fun _ hx ↦
    corrector_of_re_lt_abs_im hx

private theorem dCorrector_eventuallyEq_dPieceIn {z : ℂ} (hz : |z.im| < z.re) :
    dCorrector =ᶠ[𝓝 z] dPieceIn :=
  Filter.mem_of_superset (isOpen_setOf_abs_im_lt_re.mem_nhds hz) fun _ hx ↦
    dCorrector_of_abs_im_le_re (le_of_lt hx)

private theorem dCorrector_eventuallyEq_dPieceOut {z : ℂ} (hz : z.re < |z.im|) :
    dCorrector =ᶠ[𝓝 z] dPieceOut :=
  Filter.mem_of_superset (isOpen_setOf_re_lt_abs_im.mem_nhds hz) fun _ hx ↦
    dCorrector_of_re_lt_abs_im hx

/-- The bound `|θ Im (z²)| ≤ π ‖z‖²` for an angle `|θ| ≤ π`, shared by both pieces. -/
private theorem abs_mul_im_sq_le {θ : ℝ} (hθ : |θ| ≤ π) (z : ℂ) :
    |θ * (z ^ 2).im| ≤ π * ‖z‖ ^ 2 := by
  rw [abs_mul, ← norm_pow]
  exact mul_le_mul hθ (abs_im_le_norm _) (abs_nonneg _) Real.pi_pos.le

private theorem abs_pieceIn_le (z : ℂ) : |pieceIn z| ≤ ‖z‖ ^ 2 / 2 := by
  have h1 := abs_mul_im_sq_le (abs_arg_le_pi z) z
  have h2 : |arg z * (z ^ 2).im / (4 * π)| ≤ ‖z‖ ^ 2 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * π), div_le_iff₀ (by positivity)]
    linarith
  rw [pieceIn]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity)]
  linarith

private theorem abs_pieceOut_le (z : ℂ) : |pieceOut z| ≤ ‖z‖ ^ 2 / 2 := by
  have hπ := Real.pi_pos
  have h1 := abs_mul_im_sq_le (abs_arg_le_pi (-z)) z
  rw [pieceOut, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * π),
    div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖z‖]

private theorem abs_corrector_le (z : ℂ) : |corrector z| ≤ ‖z‖ ^ 2 / 2 := by
  unfold corrector
  split_ifs
  exacts [abs_pieceIn_le z, abs_pieceOut_le z]

@[simp] private theorem dCorrector_zero : dCorrector 0 = 0 := by
  simp [dCorrector]

private theorem corrector_zero : corrector 0 = 0 := by
  simpa using abs_corrector_le 0

/-- The corrector is differentiable everywhere, with derivative `dCorrector`. -/
private theorem hasFDerivAt_corrector (z : ℂ) : HasFDerivAt corrector (dCorrector z) z := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [dCorrector_zero, hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, corrector_zero, sub_zero, zero_apply]
    refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_norm_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound (1 / 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, norm_pow, norm_norm]
    linarith [abs_corrector_le x]
  rcases lt_trichotomy (|z.im|) z.re with h | h | h
  · rw [dCorrector_of_abs_im_le_re h.le]
    exact (hasFDerivAt_pieceIn (mem_slitPlane_of_abs_im_le_re h.le h0)).congr_of_eventuallyEq
      (corrector_eventuallyEq_pieceIn h)
  · -- On an edge, `corrector` agrees with `pieceIn` on the closed sector and with `pieceOut` off
    -- it, and the two pieces have the same value and derivative there.
    rw [dCorrector_of_abs_im_le_re h.le]
    have hin := (hasFDerivAt_pieceIn (mem_slitPlane_of_abs_im_le_re h.le h0)).hasFDerivWithinAt
      (s := {x : ℂ | |x.im| ≤ x.re})
    have hout := (dPieceIn_eq_dPieceOut h ▸
      hasFDerivAt_pieceOut (neg_mem_slitPlane_of_re_le_abs_im h.ge h0)).hasFDerivWithinAt
      (s := {x : ℂ | |x.im| ≤ x.re}ᶜ)
    have hz := corrector_of_abs_im_le_re h.le
    have h := (hin.congr (fun x hx ↦ corrector_of_abs_im_le_re hx) hz).union
      (hout.congr (fun x hx ↦ corrector_of_re_lt_abs_im (not_le.1 hx))
        (hz.trans (pieceIn_eq_pieceOut h)))
    rw [union_compl_self, hasFDerivWithinAt_univ] at h
    exact h
  · rw [dCorrector_of_re_lt_abs_im h]
    exact (hasFDerivAt_pieceOut (neg_mem_slitPlane_of_re_le_abs_im h.le h0)).congr_of_eventuallyEq
      (corrector_eventuallyEq_pieceOut h)

/-! ### The derivative of the corrector is Lipschitz -/

/-- The two terms shared by the derivatives of the two pieces, weighted by `(4π)⁻¹`, are bounded
by `(5 / 8) ‖z‖ ‖h‖` when the angle `θ` is at most `π` in absolute value. -/
private theorem abs_d_terms_le {θ : ℝ} (hθ : |θ| ≤ π) (z h : ℂ) :
    |(4 * π)⁻¹ * ((z ^ 2).im * (h * z⁻¹).im + θ * (h * (2 * z)).im)| ≤ 5 / 8 * (‖z‖ * ‖h‖) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hπ := Real.two_le_pi
  have h1 : |(z ^ 2).im * (h * z⁻¹).im| ≤ ‖z‖ * ‖h‖ := by
    calc _ = |(z ^ 2).im| * |(h * z⁻¹).im| := abs_mul _ _
      _ ≤ ‖z ^ 2‖ * (‖h‖ * ‖z⁻¹‖) := by gcongr; exacts [abs_im_le_norm _, abs_im_mul_le _ _]
      _ = ‖z‖ * ‖h‖ := by rw [norm_inv, norm_pow]; field_simp
  have h2 : |θ * (h * (2 * z)).im| ≤ π * (2 * ‖z‖ * ‖h‖) := by
    calc _ = |θ| * |(h * (2 * z)).im| := abs_mul _ _
      _ ≤ π * (‖h‖ * (2 * ‖z‖)) := by
          gcongr
          exact (abs_im_mul_le _ _).trans (by rw [norm_mul, Complex.norm_two])
      _ = π * (2 * ‖z‖ * ‖h‖) := by ring
  have h12 := (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 * π)⁻¹), inv_mul_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ ‖z‖ * ‖h‖)]

private theorem norm_dPieceIn_apply_le (z h : ℂ) : |dPieceIn z h| ≤ 2 * ‖z‖ * ‖h‖ := by
  have hd := abs_d_terms_le (abs_arg_le_pi z) z h
  have hI : |re (inner ℂ z h)| ≤ ‖z‖ * ‖h‖ := (abs_re_le_norm _).trans (norm_inner_le_norm z h)
  simp only [dPieceIn, sub_apply, smul_apply, add_apply, reInnerCLM_apply, imMul_apply,
    smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg h)]

private theorem norm_dPieceOut_apply_le (z h : ℂ) : |dPieceOut z h| ≤ 2 * ‖z‖ * ‖h‖ := by
  have hd := abs_d_terms_le (abs_arg_le_pi (-z)) z h
  simp only [dPieceOut, neg_apply, smul_apply, add_apply, imMul_apply, smul_eq_mul, abs_neg]
  nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg h)]

/-- Away from the edges of the sector, `dCorrector` is differentiable with derivative
`d2Corrector`. -/
private theorem hasFDerivAt_dCorrector {z : ℂ} (hz : |z.im| ≠ z.re) :
    HasFDerivAt dCorrector (d2Corrector z) z := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  rcases hz.lt_or_gt with h | h
  · rw [d2Corrector_of_abs_im_le_re h.le]
    exact (hasFDerivAt_dPieceIn (mem_slitPlane_of_abs_im_le_re h.le h0)).congr_of_eventuallyEq
      (dCorrector_eventuallyEq_dPieceIn h)
  · rw [d2Corrector_of_re_lt_abs_im h]
    exact (hasFDerivAt_dPieceOut (neg_mem_slitPlane_of_re_le_abs_im h.le h0)).congr_of_eventuallyEq
      (dCorrector_eventuallyEq_dPieceOut h)

private theorem norm_d2Corrector_le {z : ℂ} (hz : z ≠ 0) : ‖d2Corrector z‖ ≤ 2 := by
  rw [d2Corrector]
  split_ifs
  exacts [norm_d2PieceIn_le hz, norm_d2PieceOut_le hz]

private theorem norm_dPieceIn_le (z : ℂ) : ‖dPieceIn z‖ ≤ 2 * ‖z‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ by
    rw [Real.norm_eq_abs]
    exact norm_dPieceIn_apply_le z h

private theorem norm_dPieceOut_le (z : ℂ) : ‖dPieceOut z‖ ≤ 2 * ‖z‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ by
    rw [Real.norm_eq_abs]
    exact norm_dPieceOut_apply_le z h

private theorem continuous_dCorrector : Continuous dCorrector := by
  refine continuous_if (fun z hz ↦ ?_) (fun z hz ↦ ?_) fun z hz ↦ ?_
  · -- On the frontier of the closed sector the two derivatives agree.
    have hz : |z.im| = z.re := frontier_le_subset_eq (by fun_prop) (by fun_prop) hz
    exact dPieceIn_eq_dPieceOut hz
  · rw [(isClosed_le (by fun_prop) (by fun_prop)).closure_eq] at hz
    rcases eq_or_ne z 0 with rfl | h0
    · simpa [ContinuousWithinAt] using ((Asymptotics.isBigO_of_le' (g := id) (𝓝 0)
        norm_dPieceIn_le).trans_tendsto tendsto_id).mono_left nhdsWithin_le_nhds
    · exact (hasFDerivAt_dPieceIn (mem_slitPlane_of_abs_im_le_re hz h0)).continuousAt
        |>.continuousWithinAt
  · have hz : z.re ≤ |z.im| := closure_lt_subset_le (by fun_prop) (by fun_prop)
      (closure_mono (fun x hx ↦ not_le.1 hx) hz)
    rcases eq_or_ne z 0 with rfl | h0
    · simpa [ContinuousWithinAt] using ((Asymptotics.isBigO_of_le' (g := id) (𝓝 0)
        norm_dPieceOut_le).trans_tendsto tendsto_id).mono_left nhdsWithin_le_nhds
    · exact (hasFDerivAt_dPieceOut (neg_mem_slitPlane_of_re_le_abs_im hz h0)).continuousAt
        |>.continuousWithinAt

private theorem contDiff_one_corrector : ContDiff ℝ 1 corrector :=
  contDiff_one_iff_hasFDerivAt.2 ⟨dCorrector, continuous_dCorrector, hasFDerivAt_corrector⟩

private theorem continuous_corrector : Continuous corrector :=
  contDiff_one_corrector.continuous

/-- `dCorrector` is `2`-Lipschitz on a convex set avoiding the origin and the edges. -/
private theorem lipschitzOnWith_dCorrector_of_convex {s : Set ℂ} (hs : Convex ℝ s)
    (h : ∀ z ∈ s, |z.im| ≠ z.re) : LipschitzOnWith 2 dCorrector s := by
  refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := d2Corrector)
    (fun z hz ↦ (hasFDerivAt_dCorrector (h z hz)).hasFDerivWithinAt) (fun z hz ↦ by
      have h0 : z ≠ 0 := fun h0 ↦ h z hz (by simp [h0])
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact norm_d2Corrector_le h0) hs

/-- `dCorrector` is `2`-Lipschitz on a set `t` whose points `z` have all their translates `z + r c`,
`r > 0`, in a convex set avoiding the origin and the edges. -/
private theorem lipschitzOnWith_dCorrector_of_add_smul_mem {s t : Set ℂ} (hs : Convex ℝ s)
    (h : ∀ z ∈ s, |z.im| ≠ z.re) {c : ℂ} (hst : ∀ z ∈ t, ∀ r : ℝ, 0 < r → z + r • c ∈ s) :
    LipschitzOnWith 2 dCorrector t := by
  refine ((lipschitzOnWith_dCorrector_of_convex hs h).closure
    continuous_dCorrector.continuousOn).mono fun z hz ↦ closure_mono ?_
      (segment_subset_closure_openSegment (left_mem_segment ℝ z (z + c)))
  rw [openSegment_eq_image']
  rintro _ ⟨r, hr, rfl⟩
  simpa using hst z hz r hr.1

private theorem convex_setOf_abs_im_lt_re : Convex ℝ {z : ℂ | |z.im| < z.re} := by
  have e : {z : ℂ | |z.im| < z.re} =
      {z | (imCLM - reCLM) z < 0} ∩ {z | (-imCLM - reCLM) z < 0} := by
    ext z
    simp only [mem_inter_iff, Set.mem_ofPred_eq, sub_apply, neg_apply, imCLM_apply, reCLM_apply,
      abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [e]
  exact (convex_halfSpace_lt (imCLM - reCLM).toLinearMap.isLinear 0).inter
    (convex_halfSpace_lt (-imCLM - reCLM).toLinearMap.isLinear 0)

/-- **The derivative of the corrector is `2`-Lipschitz.** -/
private theorem lipschitzWith_dCorrector : LipschitzWith 2 dCorrector := by
  -- Lipschitz bounds on the three closed pieces: the closed sector and two closed half-planes.
  have hP₀ : LipschitzOnWith 2 dCorrector {z | |z.im| ≤ z.re} :=
    lipschitzOnWith_dCorrector_of_add_smul_mem convex_setOf_abs_im_lt_re
      (fun z hz ↦ hz.ne) (c := 1) fun z hz t ht ↦ by
        simp only [Set.mem_ofPred_eq] at hz ⊢
        simp only [add_im, add_re, real_smul, mul_one, ofReal_re, ofReal_im, add_zero]
        linarith
  have hP₁ : LipschitzOnWith 2 dCorrector {z | z.re ≤ z.im} := by
    refine lipschitzOnWith_dCorrector_of_add_smul_mem (s := {z | (reCLM - imCLM) z < 0})
      (convex_halfSpace_lt (reCLM - imCLM).toLinearMap.isLinear 0) (fun z hz ↦ ?_) (c := -1)
      fun z hz t ht ↦ ?_
    · simp only [Set.mem_ofPred_eq, sub_apply, reCLM_apply, imCLM_apply] at hz
      exact (lt_of_lt_of_le (by linarith) (le_abs_self _)).ne'
    · simp only [Set.mem_ofPred_eq] at hz ⊢
      simp only [sub_apply, reCLM_apply, imCLM_apply, add_im, add_re, real_smul, mul_neg,
        mul_one, neg_re, neg_im, ofReal_re, ofReal_im, neg_zero, add_zero]
      linarith
  have hP₂ : LipschitzOnWith 2 dCorrector {z | z.re ≤ -z.im} := by
    refine lipschitzOnWith_dCorrector_of_add_smul_mem (s := {z | (reCLM + imCLM) z < 0})
      (convex_halfSpace_lt (reCLM + imCLM).toLinearMap.isLinear 0) (fun z hz ↦ ?_) (c := -1)
      fun z hz t ht ↦ ?_
    · simp only [Set.mem_ofPred_eq, add_apply, reCLM_apply, imCLM_apply] at hz
      exact (lt_of_lt_of_le (by linarith) (neg_le_abs _)).ne'
    · simp only [Set.mem_ofPred_eq] at hz ⊢
      simp only [add_apply, reCLM_apply, imCLM_apply, add_im, add_re, real_smul, mul_neg,
        mul_one, neg_re, neg_im, ofReal_re, ofReal_im, neg_zero, add_zero]
      linarith
  -- The three closed pieces cover the plane.
  refine lipschitzOnWith_univ.1 (convex_univ.lipschitzOnWith_of_finite_closed_cover
    ![{z | |z.im| ≤ z.re}, {z | z.re ≤ z.im}, {z | z.re ≤ -z.im}]
    (fun i ↦ by fin_cases i <;> exact isClosed_le (by fun_prop) (by fun_prop))
    (fun z _ ↦ ?_) fun i ↦ by
      fin_cases i
      exacts [hP₀.mono inter_subset_right, hP₁.mono inter_subset_right,
        hP₂.mono inter_subset_right])
  simp only [mem_iUnion, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.exists_fin_zero, Set.mem_ofPred_eq]
  rcases le_or_gt (|z.im|) z.re with h | h
  · exact Or.inl h
  · rcases le_total 0 z.im with hi | hi
    · exact Or.inr (Or.inl (by rw [abs_of_nonneg hi] at h; exact h.le))
    · exact Or.inr (Or.inr (Or.inl (by rw [abs_of_nonpos hi] at h; exact h.le)))

/-! ### The diagonal frame -/

/-- The orthonormal pair `((1 + i) / √2, (1 - i) / √2)` along the edges of the sector, written in
coordinates as `(√2 / 2) (1 ± i)`. -/
private def diag : Fin 2 → ℂ := ![⟨√2 / 2, √2 / 2⟩, ⟨√2 / 2, -(√2 / 2)⟩]

private theorem inner_diag_zero (x : ℂ) : inner ℝ (diag 0) x = √2 / 2 * (x.re + x.im) := by
  simp only [diag, Matrix.cons_val_zero, Complex.inner, mul_re, conj_re, conj_im]
  ring

private theorem inner_diag_one (x : ℂ) : inner ℝ (diag 1) x = √2 / 2 * (x.re - x.im) := by
  simp only [diag, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.inner, mul_re, conj_re,
    conj_im]
  ring

private theorem sqrt_two_div_two_mul_self : √2 / 2 * (√2 / 2) = 1 / 2 := by
  rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two]
  norm_num

/-- The product of the coordinates in the diagonal frame is `(x² - y²) / 2`. -/
private theorem inner_diag_zero_mul_inner_diag_one (x : ℂ) :
    inner ℝ (diag 0) x * inner ℝ (diag 1) x = (x.re ^ 2 - x.im ^ 2) / 2 := by
  rw [inner_diag_zero, inner_diag_one, show √2 / 2 * (x.re + x.im) * (√2 / 2 * (x.re - x.im)) =
    √2 / 2 * (√2 / 2) * ((x.re + x.im) * (x.re - x.im)) by ring, sqrt_two_div_two_mul_self]
  ring

private theorem orthonormal_diag : Orthonormal ℝ diag := by
  rw [orthonormal_iff_ite]
  simp only [Fin.forall_fin_two, inner_diag_zero, inner_diag_one]
  norm_num [diag, div_mul_eq_mul_div, Real.mul_self_sqrt]

private theorem laplacianProductLogNorm_diag (x : ℂ) :
    laplacianProductLogNorm diag x = 2 * (x.re ^ 2 - x.im ^ 2) / normSq x := by
  rw [laplacianProductLogNorm_apply, inner_diag_zero_mul_inner_diag_one,
    Complex.finrank_real_complex, Complex.sq_norm]
  push_cast
  ring

private theorem productLogNorm_diag (x : ℂ) :
    productLogNorm diag x = (x ^ 2).re / 2 * Real.log ‖x‖ := by
  rw [productLogNorm_apply, inner_diag_zero_mul_inner_diag_one]
  simp only [sq, mul_re]

/-! ### The resonant term -/

/-- The resonant part `cos 2θ / π = (x² - y²) / (π (x² + y²))` of the Laplacian of the corrector. -/
private def resonantTerm (x : ℂ) : ℝ := (x.re ^ 2 - x.im ^ 2) / (π * normSq x)

private theorem measurable_resonantTerm : Measurable resonantTerm := by
  unfold resonantTerm
  fun_prop

private theorem laplacianProductLogNorm_diag_eq (x : ℂ) :
    laplacianProductLogNorm diag x = 2 * π * resonantTerm x := by
  rw [laplacianProductLogNorm_diag, resonantTerm]
  rcases eq_or_ne (normSq x) 0 with hx | hx
  · simp [hx]
  field_simp

private theorem abs_resonantTerm_le (x : ℂ) : |resonantTerm x| ≤ π⁻¹ := by
  have h := abs_laplacianProductLogNorm_le orthonormal_diag x
  rw [laplacianProductLogNorm_diag_eq, Complex.finrank_real_complex, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  norm_num at h
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * π)
  rw [mul_assoc 2 π π⁻¹, mul_inv_cancel₀ Real.pi_ne_zero]
  linarith

private theorem memLp_top_indicator {μ : Measure ℂ} :
    MemLp ({z : ℂ | |z.im| < z.re}.indicator (1 : ℂ → ℝ)) ⊤ μ :=
  (memLp_top_const (1 : ℝ)).indicator isOpen_setOf_abs_im_lt_re.measurableSet.nullMeasurableSet

private theorem memLp_top_resonantTerm {μ : Measure ℂ} : MemLp resonantTerm ⊤ μ :=
  memLp_top_of_bound measurable_resonantTerm.aestronglyMeasurable π⁻¹
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (abs_resonantTerm_le x))

/-! ### The distributional Laplacian of the corrector -/

section Distribution

variable {μ : Measure ℂ} [μ.IsAddHaarMeasure] {Ω : Opens ℂ}

/-- The edges of the sector form a null set. -/
private theorem ae_abs_im_ne_re : ∀ᵐ z ∂μ, |z.im| ≠ z.re := by
  have hnull : ∀ ℓ : ℂ →L[ℝ] ℝ, ℓ 1 ≠ 0 → μ (LinearMap.ker ℓ.toLinearMap : Set ℂ) = 0 :=
    fun ℓ hℓ ↦ Measure.addHaar_submodule μ _ fun h ↦ hℓ <| by
      simpa using (h ▸ Submodule.mem_top : (1 : ℂ) ∈ LinearMap.ker ℓ.toLinearMap)
  refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null (hnull (imCLM - reCLM) (by simp))
    (hnull (imCLM + reCLM) (by simp)))
  have hz : |z.im| = z.re := by simpa using hz
  simp only [mem_union, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, add_apply, imCLM_apply, reCLM_apply]
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h] at hz
    exact Or.inl (by linarith)
  · rw [abs_of_nonpos h] at hz
    exact Or.inr (by linarith)

/-- In each direction `b`, the component `x ↦ dCorrector x b` has the weak derivative
`x ↦ d2Corrector x b b` in the direction `b`. -/
private theorem hasWeakLineDerivOn_dCorrector_apply (b : ℂ) :
    HasWeakLineDerivOn μ Ω (fun x ↦ dCorrector x b) (fun x ↦ d2Corrector x b b) b := by
  have hL : LipschitzWith (‖ContinuousLinearMap.apply ℝ ℝ b‖₊ * 2) fun x ↦ dCorrector x b :=
    (ContinuousLinearMap.apply ℝ ℝ b).lipschitzWith.comp lipschitzWith_dCorrector
  refine hL.locallyLipschitz.locallyLipschitzOn.hasWeakLineDerivOn
    (ae_abs_im_ne_re.mono fun x hx _ ↦ ?_)
  have := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x
    (hasFDerivAt_dCorrector hx)).hasLineDerivAt b
  simpa [Function.comp_def] using this

/-- The distributional Laplacian of the corrector is `1_S - (x² - y²) / (π (x² + y²))`. -/
private theorem integral_laplacian_smul_corrector (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : ℂ → ℝ) x • corrector x ∂μ = ∫ x, (φ : ℂ → ℝ) x •
      ({z : ℂ | |z.im| < z.re}.indicator 1 x - resonantTerm x) ∂μ := by
  have hw : HasWeakFDerivOn μ Ω corrector dCorrector :=
    contDiff_one_corrector.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn
      (Eventually.of_forall fun x _ ↦ hasFDerivAt_corrector x)
  have hloc : ∀ b : ℂ, LocallyIntegrableOn (fun x ↦ dCorrector x b) Ω μ := fun b ↦
    ((ContinuousLinearMap.apply ℝ ℝ b).continuous.comp continuous_dCorrector).continuousOn
      |>.locallyIntegrableOn Ω.isOpen.measurableSet
  have hparts : ∀ b : ℂ, ∫ x, fderiv ℝ (φ : ℂ → ℝ) x b • dCorrector x b ∂μ =
      -∫ x, (φ : ℂ → ℝ) x • d2Corrector x b b ∂μ := fun b ↦ by
    simpa only [φ.lineDeriv_eq_fderiv le_top] using
      (hasWeakLineDerivOn_dCorrector_apply (μ := μ) (Ω := Ω) b)
        |>.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hint₁ : ∀ b : ℂ, Integrable (fun x ↦ fderiv ℝ (φ : ℂ → ℝ) x b • dCorrector x b) μ :=
    fun b ↦ by
      simpa only [φ.lineDeriv_eq_fderiv le_top] using
        integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc b) φ b
  have hint₂ : ∀ b : ℂ, Integrable (fun x ↦ (φ : ℂ → ℝ) x • d2Corrector x b b) μ := fun b ↦
    TestFunction.integrable_smul φ
      (hasWeakLineDerivOn_dCorrector_apply (μ := μ) (Ω := Ω) b).locallyIntegrableOn_deriv
  rw [hw.integral_laplacian_smul_eq_neg_integral_apply_gradient φ]
  have hsplit : ∀ x, dCorrector x (∇ (φ : ℂ → ℝ) x) =
      fderiv ℝ (φ : ℂ → ℝ) x 1 • dCorrector x 1 + fderiv ℝ (φ : ℂ → ℝ) x I • dCorrector x I := by
    intro x
    rw [← re_gradient_eq_fderiv_apply_one, ← im_gradient_eq_fderiv_apply_I, ← map_smul, ← map_smul,
      ← map_add]
    congr 1
    apply Complex.ext <;> simp
  simp_rw [hsplit]
  rw [integral_add (hint₁ 1) (hint₁ I), hparts, hparts]
  simp only [neg_add, neg_neg]
  rw [← integral_add (hint₂ 1) (hint₂ I)]
  refine integral_congr_ae (ae_abs_im_ne_re.mono fun x hx ↦ ?_)
  have h0 : x ≠ 0 := by rintro rfl; simp at hx
  simp only [← smul_add]
  congr 1
  rcases hx.lt_or_gt with h | h
  · rw [resonantTerm, d2Corrector_of_abs_im_le_re h.le, d2PieceIn_trace h0,
      indicator_of_mem (show x ∈ {z : ℂ | |z.im| < z.re} from h), Pi.one_apply]
  · rw [resonantTerm, d2Corrector_of_re_lt_abs_im h, d2PieceOut_trace h0,
      indicator_of_notMem (show x ∉ {z : ℂ | |z.im| < z.re} from fun h' ↦ lt_asymm h h'),
      zero_sub]

private theorem integrable_laplacian_smul_corrector (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ Δ (φ : ℂ → ℝ) x • corrector x) μ :=
  φ.integrable_laplacian_smul le_top
    (continuous_corrector.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)

end Distribution

/-! ### An explicit solution -/

/-- **An explicit solution of `Δu = 1_S`** for the right-angled sector `S = {z | |im z| < re z}`:

* `u(z) = ‖z‖² / 4 + Re (z² log z) / (4π)` on the closed sector `|im z| ≤ re z`;
* `u(z) = Re (z² log (-z)) / (4π)` off it.

It is continuous (`TauCeti.PDE.continuous_sectorPotential`) and solves `Δu = 1_S` in the sense of
distributions on the whole plane (`TauCeti.PDE.integral_laplacian_smul_sectorPotential`). By
`TauCeti.PDE.not_exists_lipschitzOnWith_fderiv_integral_laplacian_smul_eq_indicator` its gradient,
like that of every other solution, is not Lipschitz near the vertex. -/
def sectorPotential (z : ℂ) : ℝ :=
  if |z.im| ≤ z.re then ‖z‖ ^ 2 / 4 + (z ^ 2 * log z).re / (4 * π)
  else (z ^ 2 * log (-z)).re / (4 * π)

/-- Unfolds `TauCeti.PDE.sectorPotential`. -/
theorem sectorPotential_apply (z : ℂ) :
    sectorPotential z = if |z.im| ≤ z.re then ‖z‖ ^ 2 / 4 + (z ^ 2 * log z).re / (4 * π)
      else (z ^ 2 * log (-z)).re / (4 * π) :=
  (rfl)

/-- On the closed sector `|im z| ≤ re z`, `TauCeti.PDE.sectorPotential` is
`‖z‖² / 4 + Re (z² log z) / (4π)`. -/
theorem sectorPotential_of_abs_im_le_re {z : ℂ} (hz : |z.im| ≤ z.re) :
    sectorPotential z = ‖z‖ ^ 2 / 4 + (z ^ 2 * log z).re / (4 * π) := by
  rw [sectorPotential, ite_eq_left hz]

/-- Off the closed sector, `TauCeti.PDE.sectorPotential` is `Re (z² log (-z)) / (4π)`. -/
theorem sectorPotential_of_re_lt_abs_im {z : ℂ} (hz : z.re < |z.im|) :
    sectorPotential z = (z ^ 2 * log (-z)).re / (4 * π) := by
  rw [sectorPotential, ite_eq_right (not_le.2 hz)]

/-- The explicit solution is the corrector plus `(2π)⁻¹` times the function
`TauCeti.PDE.productLogNorm diag`, whose Laplacian is the resonant part of `1_S`. -/
private theorem sectorPotential_eq (x : ℂ) :
    sectorPotential x = corrector x + (2 * π)⁻¹ * productLogNorm diag x := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [sectorPotential, corrector, productLogNorm_diag]
  split_ifs
  · rw [pieceIn, mul_re, log_re, log_im]
    field_simp
    ring
  · rw [pieceOut, mul_re, log_re, log_im, norm_neg]
    field_simp
    ring

/-- The explicit solution `TauCeti.PDE.sectorPotential` is continuous. -/
theorem continuous_sectorPotential : Continuous sectorPotential := by
  rw [funext sectorPotential_eq]
  exact continuous_corrector.add (continuous_const.mul (continuous_productLogNorm diag))

/-- **The explicit solution solves `Δu = 1_S`** in the sense of distributions, on every open set
and for every Haar measure. -/
theorem integral_laplacian_smul_sectorPotential (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    {Ω : Opens ℂ} (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : ℂ → ℝ) x • sectorPotential x ∂μ =
      ∫ x, (φ : ℂ → ℝ) x • {z : ℂ | |z.im| < z.re}.indicator 1 x ∂μ := by
  have hiw := integrable_laplacian_smul_corrector (μ := μ) φ
  have hip : Integrable (fun x ↦ Δ (φ : ℂ → ℝ) x • productLogNorm diag x) μ :=
    φ.integrable_laplacian_smul le_top
      ((continuous_productLogNorm diag).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
  have hr := φ.integrable_smul_of_memLp (memLp_top_resonantTerm (μ := μ))
  have hSr : Integrable (fun x ↦ (φ : ℂ → ℝ) x •
      ({z : ℂ | |z.im| < z.re}.indicator 1 x - resonantTerm x)) μ :=
    φ.integrable_smul_of_memLp (memLp_top_indicator.sub memLp_top_resonantTerm)
  have hpLN := integral_laplacian_smul_productLogNorm μ orthonormal_diag φ
  simp_rw [laplacianProductLogNorm_diag_eq] at hpLN
  calc ∫ x, Δ (φ : ℂ → ℝ) x • sectorPotential x ∂μ
      = ∫ x, Δ (φ : ℂ → ℝ) x • corrector x ∂μ +
          (2 * π)⁻¹ * ∫ x, Δ (φ : ℂ → ℝ) x • productLogNorm diag x ∂μ := by
        rw [← integral_const_mul, ← integral_add hiw (hip.const_mul _)]
        congr 1
        funext x
        rw [sectorPotential_eq]
        simp only [smul_eq_mul]
        ring
    _ = ∫ x, (φ : ℂ → ℝ) x • ({z : ℂ | |z.im| < z.re}.indicator 1 x - resonantTerm x) ∂μ +
          ∫ x, (φ : ℂ → ℝ) x • resonantTerm x ∂μ := by
        rw [integral_laplacian_smul_corrector, hpLN, ← integral_const_mul]
        congr 2
        funext x
        simp only [smul_eq_mul]
        field_simp
    _ = ∫ x, (φ : ℂ → ℝ) x • {z : ℂ | |z.im| < z.re}.indicator 1 x ∂μ := by
        rw [← integral_add hSr hr]
        congr 1
        funext x
        simp only [smul_eq_mul]
        ring

/-! ### No solution with Lipschitz gradient -/

/-- If `v` solves `Δv = 1_S` on `B`, then `2π (v - w)` solves `Δu = laplacianProductLogNorm diag`
there. -/
private theorem integral_laplacian_smul_mul_sub_corrector {μ : Measure ℂ} [μ.IsAddHaarMeasure]
    {B : Opens ℂ} {v : ℂ → ℝ} (hvB : LocallyIntegrableOn v B μ) (φ : 𝓓(B, ℝ))
    (h₁ : ∫ x, Δ (φ : ℂ → ℝ) x • v x ∂μ =
      ∫ x, (φ : ℂ → ℝ) x • {z : ℂ | |z.im| < z.re}.indicator 1 x ∂μ) :
    ∫ x, Δ (φ : ℂ → ℝ) x • (2 * π * (v x - corrector x)) ∂μ =
      ∫ x, (φ : ℂ → ℝ) x • laplacianProductLogNorm diag x ∂μ := by
  have hiv : Integrable (fun x ↦ Δ (φ : ℂ → ℝ) x • v x) μ := φ.integrable_laplacian_smul le_top hvB
  have hiw := integrable_laplacian_smul_corrector (μ := μ) φ
  have hS := φ.integrable_smul_of_memLp (memLp_top_indicator (μ := μ))
  have hSg : Integrable (fun x ↦ (φ : ℂ → ℝ) x •
      ({z : ℂ | |z.im| < z.re}.indicator 1 x - resonantTerm x)) μ :=
    φ.integrable_smul_of_memLp (memLp_top_indicator.sub memLp_top_resonantTerm)
  calc ∫ x, Δ (φ : ℂ → ℝ) x • (2 * π * (v x - corrector x)) ∂μ
      = 2 * π * (∫ x, Δ (φ : ℂ → ℝ) x • v x ∂μ - ∫ x, Δ (φ : ℂ → ℝ) x • corrector x ∂μ) := by
        rw [← integral_sub hiv hiw, ← integral_const_mul]
        congr 1
        funext x
        simp only [smul_eq_mul]
        ring
    _ = 2 * π * ∫ x, (φ : ℂ → ℝ) x • resonantTerm x ∂μ := by
        rw [h₁, integral_laplacian_smul_corrector, ← integral_sub hS hSg]
        congr 2
        funext x
        simp only [smul_eq_mul]
        ring
    _ = ∫ x, (φ : ℂ → ℝ) x • laplacianProductLogNorm diag x ∂μ := by
        rw [← integral_const_mul]
        congr 1
        funext x
        rw [laplacianProductLogNorm_diag_eq, smul_eq_mul, smul_eq_mul]
        ring

/-- The derivative of `2π (v - w)` at a point where `v` has derivative `v'`. -/
private theorem hasFDerivAt_mul_sub_corrector {v : ℂ → ℝ} {v' : ℂ →L[ℝ] ℝ} {x : ℂ}
    (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun x ↦ 2 * π * (v x - corrector x)) ((2 * π) • (v' - dCorrector x)) x :=
  (hv.sub (hasFDerivAt_corrector x)).const_mul (2 * π)

/-- If `v` is differentiable on the open set `U` with `K`-Lipschitz derivative, then the derivative
of `2π (v - w)` is `2π (K + 2)`-Lipschitz on `U`. -/
private theorem lipschitzOnWith_fderiv_mul_sub_corrector {U : Set ℂ} (hU : IsOpen U)
    {v : ℂ → ℝ} {K : ℝ≥0} (hvd : DifferentiableOn ℝ v U) (hvL : LipschitzOnWith K (fderiv ℝ v) U) :
    LipschitzOnWith (⟨2 * π, by positivity⟩ * (K + 2))
      (fderiv ℝ fun x ↦ 2 * π * (v x - corrector x)) U := by
  have hfd : ∀ x ∈ U, fderiv ℝ (fun x ↦ 2 * π * (v x - corrector x)) x =
      (2 * π) • (fderiv ℝ v x - dCorrector x) := fun x hx ↦
    (hasFDerivAt_mul_sub_corrector (hvd.differentiableAt (hU.mem_nhds hx)).hasFDerivAt).fderiv
  have h := (lipschitzWith_smul (2 * π : ℝ)).comp_lipschitzOnWith
    (hvL.sub (lipschitzWith_dCorrector.lipschitzOnWith (s := U)))
  rw [Real.nnNorm_of_nonneg (by positivity)] at h
  intro x hx y hy
  rw [hfd x hx, hfd y hy]
  exact h hx hy

variable (μ : Measure ℂ) [μ.IsAddHaarMeasure]

/-- **The indicator of a sector does not give `C^{1,1}` solutions of Poisson's equation.** Let
`S = {z | |im z| < re z}` be the open right-angled sector bisected by the positive real axis. If
`Ω` is an open set containing its vertex `0`, no distributional solution `v` of `Δv = 1_S` on `Ω` is
differentiable with Lipschitz derivative on a neighbourhood of the origin. Solutions exist, for
instance `TauCeti.PDE.sectorPotential`. -/
theorem not_exists_lipschitzOnWith_fderiv_integral_laplacian_smul_eq_indicator
    {Ω : Opens ℂ} (h0 : (0 : ℂ) ∈ Ω) :
    ¬ ∃ v : ℂ → ℝ, (∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : ℂ → ℝ) x • v x ∂μ =
        ∫ x, (φ : ℂ → ℝ) x • {z : ℂ | |z.im| < z.re}.indicator 1 x ∂μ) ∧
      ∃ K : ℝ≥0, ∃ U ∈ 𝓝 (0 : ℂ), DifferentiableOn ℝ v U ∧ LipschitzOnWith K (fderiv ℝ v) U := by
  rintro ⟨v, hv, K, U, hU, hvd, hvL⟩
  -- A ball `B` around the origin inside `Ω` and the interior of `U`.
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1
    (inter_mem (Ω.isOpen.mem_nhds h0) (interior_mem_nhds.2 hU))
  let B : Opens ℂ := ⟨ball 0 ρ, isOpen_ball⟩
  have hvU : DifferentiableOn ℝ v (interior U) := hvd.mono interior_subset
  have hvB : ContinuousOn v B := hvU.continuousOn.mono fun x hx ↦ (hρU hx).2
  -- Then `2π (v - w)` would be a solution of `Δu = laplacianProductLogNorm diag` near the origin
  -- with Lipschitz derivative.
  refine not_exists_lipschitzOnWith_fderiv_integral_laplacian_smul_eq_laplacianProductLogNorm μ
    orthonormal_diag (Ω := B) (mem_ball_self hρ)
    ⟨fun x ↦ 2 * π * (v x - corrector x), fun φ ↦ ?_, _, interior U, interior_mem_nhds.2 hU,
      fun x hx ↦ ?_, lipschitzOnWith_fderiv_mul_sub_corrector isOpen_interior hvU
        (hvL.mono interior_subset)⟩
  · let ψ : 𝓓(Ω, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans fun x hx ↦ (hρU hx).1⟩
    have hψ : (ψ : ℂ → ℝ) = φ := TestFunction.coe_mk
    have h₁ := hv ψ
    rw [hψ] at h₁
    exact integral_laplacian_smul_mul_sub_corrector
      (hvB.locallyIntegrableOn B.isOpen.measurableSet) φ h₁
  · exact (hasFDerivAt_mul_sub_corrector (hvU.differentiableAt
      (isOpen_interior.mem_nhds hx)).hasFDerivAt).differentiableAt.differentiableWithinAt

end TauCeti.PDE
