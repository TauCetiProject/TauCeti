/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.Calculus.BumpFunction.UniformCutoff
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.WeakHessian

/-!
# Integral bounds for the Hessian of a Monge–Ampère solution on sections

Let `u` be convex on an open set `Ω` with `λ μ ≤ MA_u ≤ Λ μ`, and let `S(x, h) ⊆ S(x, 2h)` be two
concentric sections, the larger one compactly contained in `Ω`. Subtracting the supporting plane at
`x` gives a convex function with values in `[0, 2h)` on `S(x, 2h)` and the same second
derivatives. Let `T` be an affine equivalence that maps `S(x, 2h)` onto a set lying between two
balls about the origin. Since chords ending in `S(x, h)` can be extended inside `S(x, 2h)`
(`TauCeti.exists_forall_add_smul_sub_mem_convexSection_two_mul`), the image of `S(x, h)` has a fixed
distance from the boundary of the image of `S(x, 2h)`. A cutoff between the two images has second
derivatives bounded by a constant depending only on that distance.

Testing the nonnegative distributional Hessian of `u` against this cutoff bounds the integral of
the pointwise Hessian, and the total variation of the gradient, over `S(x, h)`. The bound is
`h ‖T.linear‖² μ(S(x, 2h))` up to a constant. The Monge–Ampère equation enters only through the
position of `S(x, h)` in `S(x, 2h)`.

## Main statements

* `TauCeti.exists_forall_hessian_bounds_convexSection`: the bounds for the Hessian and for the total
  variation of the gradient on `S(x, h)`.

## References

* G. De Philippis, A. Figalli and O. Savin, *A note on interior `W^{2,1+ε}` estimates for the
  Monge–Ampère equation*, Math. Ann. 357 (2013), 11–22.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580, §2.
-/

public section

namespace TauCeti

open MeasureTheory Set Module Metric TopologicalSpace LineDeriv
open scoped ENNReal NNReal Distributions ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The line derivative of a function composed with an affine equivalence. -/
private theorem lineDeriv_comp_affineEquiv (T : E ≃ᵃ[ℝ] E) (χ : E → ℝ) (x e : E) :
    lineDeriv ℝ (fun y => χ (T y)) x e = lineDeriv ℝ χ (T x) (T.linear e) := by
  have h (t : ℝ) : T (x + t • e) = T x + t • T.linear e := by
    rw [add_comm x, ← vadd_eq_add, T.map_vadd, map_smul, vadd_eq_add, add_comm]
  simp only [lineDeriv, h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second derivative of a cutoff read in the coordinates of an affine equivalence. -/
private theorem abs_lineDerivOp_lineDerivOp_le {S : Opens E} {T : E ≃ᵃ[ℝ] E} {χ : E → ℝ}
    {D : ℝ} (hχ : ContDiff ℝ ∞ χ) (hD : ∀ y, ‖iteratedFDeriv ℝ 2 χ y‖ ≤ D) (ψ : 𝓓(S, ℝ))
    (hψ : ∀ y, ψ y = χ (T y)) (e x : E) :
    |∂_{e} (∂_{e} ψ) x| ≤ D * ‖T.linear e‖ ^ 2 := by
  have h1 : ⇑(∂_{e} ψ : 𝓓(S, ℝ)) = fun y => fderiv ℝ χ (T y) (T.linear e) := by
    ext y
    rw [TestFunction.lineDerivOp_apply, show ⇑ψ = fun y => χ (T y) from funext hψ,
      lineDeriv_comp_affineEquiv, (hχ.differentiable (by simp) _).lineDeriv_eq_fderiv]
  have hχ' : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have h2 : ∂_{e} (∂_{e} ψ) x = iteratedFDeriv ℝ 2 χ (T x) ![T.linear e, T.linear e] := by
    have hd := (hχ'.differentiable one_ne_zero (T x)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (T.linear e) (T x))
    rw [TestFunction.lineDerivOp_apply, h1,
      lineDeriv_comp_affineEquiv T (fun y => fderiv ℝ χ y (T.linear e)),
      (hd.hasLineDerivAt _).lineDeriv, iteratedFDeriv_two_apply]
    simp
  rw [h2, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 χ (T x)).le_opNorm _).trans ?_
  rw [Fin.prod_univ_two, sq]
  simpa using mul_le_mul_of_nonneg_right (hD (T x)) (by positivity)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
variable {μ} in
/-- The second distributional derivative of a function of size at most `h`, tested against a cutoff
in normalized coordinates. -/
private theorem integral_lineDerivOp_lineDerivOp_mul_le {S : Opens E} {T : E ≃ᵃ[ℝ] E}
    {χ v : E → ℝ} {D h : ℝ} (hχ : ContDiff ℝ ∞ χ) (hD : ∀ y, ‖iteratedFDeriv ℝ 2 χ y‖ ≤ D)
    (ψ : 𝓓(S, ℝ)) (hψ : ∀ y, ψ y = χ (T y)) (hS : μ S ≠ ⊤) (hv : ∀ y ∈ S, |v y| ≤ h) (e : E) :
    ∫ x, ∂_{e} (∂_{e} ψ) x * v x ∂μ ≤ D * ‖T.linear e‖ ^ 2 * h * μ.real S := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hsupp : ∀ x ∉ (S : Set E), ∂_{e} (∂_{e} ψ) x * v x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (f := ⇑(∂_{e} (∂_{e} ψ) : 𝓓(S, ℝ))) fun h =>
        hx ((∂_{e} (∂_{e} ψ) : 𝓓(S, ℝ)).tsupport_subset h),
      zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const hS.lt_top fun x hx => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul (abs_lineDerivOp_lineDerivOp_le hχ hD ψ hψ e x) (hv x hx) (abs_nonneg _)
    (by positivity)

variable {μ} in
/-- The two Hessian bounds for a convex function `v` of size at most `h` on an open set `S`, on a
subset `W` where a cutoff in the coordinates of an affine equivalence is at least `1`. -/
private theorem hessian_bounds_of_cutoff {S W : Opens E} (hWS : W ≤ S) {T : E ≃ᵃ[ℝ] E}
    {χ v : E → ℝ} {D h : ℝ} (hχ : ContDiff ℝ ∞ χ) (hD : ∀ y, ‖iteratedFDeriv ℝ 2 χ y‖ ≤ D)
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y ∈ W, 1 ≤ χ (T y)) (ψ : 𝓓(S, ℝ)) (hψ : ∀ y, ψ y = χ (T y))
    (hS : μ S ≠ ⊤) (hv : ConvexOn ℝ S v) (hvd : DifferentiableOn ℝ v S) (hvh : ∀ y ∈ S, |v y| ≤ h) :
    (∀ e, ∫⁻ y in W, ENNReal.ofReal (fderiv ℝ (fderiv ℝ v) y e e) ∂μ ≤
      ENNReal.ofReal (D * h * ‖T.linear e‖ ^ 2) * μ S) ∧
    ∀ e, ‖e‖ ≤ 1 → totalVariationOn μ W (fun y => fderiv ℝ v y e) ≤
      ENNReal.ofReal (finrank ℝ E * (D * h *
        ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2)) * μ S := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hψ0 (y) : 0 ≤ ψ y := hψ y ▸ hχ0 _
  have hψ1 (y) (hy : y ∈ W) : 1 ≤ ψ y := hψ y ▸ hχ1 y hy
  have hI (e : E) : ∫ x, ∂_{e} (∂_{e} ψ) x * v x ∂μ ≤ D * h * ‖T.linear e‖ ^ 2 * μ.real S :=
    (integral_lineDerivOp_lineDerivOp_mul_le hχ hD ψ hψ hS hvh e).trans_eq (by ring)
  have hofReal {a : ℝ} : ENNReal.ofReal (a * μ.real S) = ENNReal.ofReal a * μ S := by
    rw [ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal hS]
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · calc ∫⁻ y in W, ENNReal.ofReal (fderiv ℝ (fderiv ℝ v) y e e) ∂μ
        ≤ ∫⁻ y in W, ENNReal.ofReal (ψ y * fderiv ℝ (fderiv ℝ v) y e e) ∂μ := by
          refine setLIntegral_mono' W.isOpen.measurableSet fun y hy => ENNReal.ofReal_le_ofReal ?_
          exact le_mul_of_one_le_left (hv.fderiv_fderiv_self_nonneg (S.isOpen.mem_nhds (hWS hy))
            (hvd.eventually_differentiableAt (S.isOpen.mem_nhds (hWS hy))) e) (hψ1 y hy)
      _ ≤ ∫⁻ y, ENNReal.ofReal (ψ y * fderiv ℝ (fderiv ℝ v) y e e) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal (∫ x, ∂_{e} (∂_{e} ψ) x * v x ∂μ) :=
          hv.lintegral_ofReal_mul_fderiv_fderiv_le ψ e hvd hψ0
      _ ≤ _ := (ENNReal.ofReal_le_ofReal (hI e)).trans_eq hofReal
  · set N := ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖
    have hN (w : E) (hw : ‖w‖ ≤ 1) :
        ∫ x, ∂_{w} (∂_{w} ψ) x * v x ∂μ ≤ D * h * N ^ 2 * μ.real S := by
      rcases (S : Set E).eq_empty_or_nonempty with hS0 | ⟨y, hy⟩
      · simpa [hS0, measureReal_def] using hI w
      have hh : 0 ≤ h := (abs_nonneg _).trans (hvh y hy)
      have hTw : ‖T.linear w‖ ≤ N :=
        ((T.linear.toContinuousLinearEquiv : E →L[ℝ] E).le_opNorm_of_le hw).trans_eq (mul_one _)
      exact (hI w).trans (by gcongr)
    refine (hv.totalVariationOn_fderiv_apply_le hvd hWS hψ0 hψ1 (stdOrthonormalBasis ℝ E) e).trans
      ((ENNReal.ofReal_le_ofReal ?_).trans_eq hofReal)
    calc 2⁻¹ * ∑ i, (∫ x, ∂_{stdOrthonormalBasis ℝ E i} (∂_{stdOrthonormalBasis ℝ E i} ψ) x *
            v x ∂μ + ∫ x, ∂_{e} (∂_{e} ψ) x * v x ∂μ)
        ≤ 2⁻¹ * ∑ _i : Fin (finrank ℝ E),
            (D * h * N ^ 2 * μ.real S + D * h * N ^ 2 * μ.real S) := by
          gcongr with i
          · exact hN _ (by simp)
          · exact hN e he
      _ = finrank ℝ E * (D * h * N ^ 2) * μ.real S := by simp; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- A compactly supported smooth function in the coordinates of an affine equivalence is a test
function. -/
private theorem exists_testFunction_comp_affineEquiv {S : Opens E} (T : E ≃ᵃ[ℝ] E) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχS : tsupport χ ⊆ T '' S) :
    ∃ ψ : 𝓓(S, ℝ), ∀ y, ψ y = χ (T y) := by
  let e : E ≃ᴬ[ℝ] E := T.toContinuousAffineEquiv
  refine ⟨⟨fun y => χ (e y), hχ.comp e.toContinuousAffineMap.contDiff,
    hχc.comp_homeomorph e.toHomeomorph, ?_⟩, fun y => rfl⟩
  refine ((tsupport_comp_eq_preimage χ e.toHomeomorph).le).trans fun y hy => ?_
  exact (T.injective.mem_set_image).1 (hχS hy)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Subtracting an affine function changes the derivative by a constant and does not change the
second derivative. -/
private theorem fderiv_add_linearMap_add_const {S : Set E} (hS : IsOpen S) {u : E → ℝ}
    (hu : DifferentiableOn ℝ u S) (L : E →ₗ[ℝ] ℝ) (c : ℝ) :
    DifferentiableOn ℝ (fun y => u y + L y + c) S ∧
    (∀ y ∈ S, ∀ e, fderiv ℝ (fun y => u y + L y + c) y e = fderiv ℝ u y e + L e) ∧
    ∀ y ∈ S, fderiv ℝ (fderiv ℝ fun y => u y + L y + c) y = fderiv ℝ (fderiv ℝ u) y := by
  have hd (y) (hy : y ∈ S) : HasFDerivAt (fun y => u y + L y + c)
      (fderiv ℝ u y + L.toContinuousLinearMap) y :=
    ((hu.differentiableAt (hS.mem_nhds hy)).hasFDerivAt.add
      L.toContinuousLinearMap.hasFDerivAt).add_const c
  refine ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt,
    fun y hy e => by rw [(hd y hy).fderiv]; rfl, fun y hy => ?_⟩
  have heq : fderiv ℝ (fun y => u y + L y + c) =ᶠ[nhds y]
      fun y => fderiv ℝ u y + L.toContinuousLinearMap := by
    filter_upwards [hS.mem_nhds hy] with z hz using (hd z hz).fderiv
  rw [heq.fderiv_eq, fderiv_add_const]

/-- **Integral bounds for the Hessian on a section.** For every `κ` and `r > 0` there is a constant
`M`, depending only on `E`, `μ`, `κ` and `r`, with the following property. Let `u` be convex on an
open set `Ω`, with `λ μ ≤ MA_u ≤ Λ μ` on `Ω` for the Monge–Ampère measure of `u` extended by `⊤`
off `Ω`, where `0 < λ` and `Λ ≤ κ λ`. Let `ℓ` be a supporting slope of `u` at `x` and `h > 0`,
let the section `S(x, 2h)` be bounded with closure inside `Ω`, let `u` be differentiable on it, and
let the affine equivalence `T` satisfy `B(0, r) ⊆ T '' S(x, 2h) ⊆ B(0, 1)`. Then

* `∫_{S(x, h)} D²u(e, e) ≤ M h ‖T.linear e‖² μ(S(x, 2h))` for every vector `e`, where `D²u` is
  the derivative of the derivative of `u`, and `0` where that does not exist;
* the total variation of `∂_e u` on `S(x, h)` is at most `M h ‖T.linear‖² μ(S(x, 2h))` for
  `‖e‖ ≤ 1`.

No absolute continuity of the second distributional derivative is claimed here. -/
theorem exists_forall_hessian_bounds_convexSection (κ : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ≥0, ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ) (h : ℝ)
      (lam Lam : ℝ≥0) (T : E ≃ᵃ[ℝ] E) (W : Opens E), 0 < h → IsOpen Ω → ConvexOn ℝ Ω u →
      (∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y) →
      Bornology.IsBounded (convexSection Ω u x ℓ (2 * h)) →
      closure (convexSection Ω u x ℓ (2 * h)) ⊆ Ω → 0 < lam → Lam ≤ κ * lam →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) →
      mongeAmpereMeasure μ (fun y => if y ∈ Ω then u y else ⊤) ≤ (Lam : ℝ≥0∞) • μ.restrict Ω →
      DifferentiableOn ℝ u (convexSection Ω u x ℓ (2 * h)) →
      ball 0 r ⊆ T '' convexSection Ω u x ℓ (2 * h) →
      T '' convexSection Ω u x ℓ (2 * h) ⊆ ball 0 1 → (W : Set E) = convexSection Ω u x ℓ h →
      (∀ e, ∫⁻ y in convexSection Ω u x ℓ h, ENNReal.ofReal (fderiv ℝ (fderiv ℝ u) y e e) ∂μ ≤
        ENNReal.ofReal (M * h * ‖T.linear e‖ ^ 2) * μ (convexSection Ω u x ℓ (2 * h))) ∧
      ∀ e, ‖e‖ ≤ 1 → totalVariationOn μ W (fun y => fderiv ℝ u y e) ≤
        ENNReal.ofReal (M * h * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2) *
          μ (convexSection Ω u x ℓ (2 * h)) := by
  obtain ⟨t, ht0, -, hchord⟩ := exists_forall_add_smul_sub_mem_convexSection_two_mul μ κ
  have hδ : 0 < t * r / (1 + t) := by positivity
  obtain ⟨D, hD0, hcut⟩ :=
    (isBounded_ball (x := (0 : E)) (r := 1)).exists_forall_contDiff_cutoff_thickening hδ 2
  set n := finrank ℝ E
  refine ⟨((n + 1) * D * 2).toNNReal, fun Ω _ u x ℓ h lam Lam T W hh hΩ hu hℓ hSb hSΩ hlam hκ
    hlo hhi hd hrT hT1 hW => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hSo : IsOpen (convexSection Ω u x ℓ (2 * h)) :=
    isOpen_convexSection hΩ (hu.continuousOn hΩ) ℓ.continuous_of_finiteDimensional
  let S : Opens E := ⟨convexSection Ω u x ℓ (2 * h), hSo⟩
  have hWS : W ≤ S := fun y hy =>
    convexSection_mono_height (by linarith) (hW ▸ hy : y ∈ convexSection Ω u x ℓ h)
  obtain ⟨χ, hχ, hχc, hχ0, hχ1, hχs, hχD⟩ := hcut (T '' W) ((image_mono hWS).trans hT1)
  have hthick : thickening (t * r / (1 + t)) (T '' W) ⊆ T '' S := by
    intro p hp
    obtain ⟨_, ⟨y, hy, rfl⟩, hpy⟩ := mem_thickening_iff.1 hp
    exact (convex_convexSection hu).ball_subset_image_affineEquiv_of_forall_add_smul_sub_mem hr
      ht0.le hrT (hchord Ω u x ℓ h lam Lam hΩ hu hℓ hSb hSΩ hlam hκ hlo hhi y (hW ▸ hy)) hpy
  obtain ⟨ψ, hψ⟩ := exists_testFunction_comp_affineEquiv (S := S) T hχ hχc (hχs.trans hthick)
  obtain ⟨hvd, hv1, hv2⟩ := fderiv_add_linearMap_add_const hSo hd (-ℓ) (ℓ x - u x)
  have hvh (y) (hy : y ∈ S) : |u y + (-ℓ) y + (ℓ x - u x)| ≤ 2 * h := by
    have h1 := hℓ y (convexSection_subset hy)
    have h2 := (mem_convexSection_iff.1 hy).2
    rw [map_sub] at h2
    rw [abs_le, LinearMap.neg_apply]
    constructor <;> linarith
  obtain ⟨hb1, hb2⟩ := hessian_bounds_of_cutoff (μ := μ) (h := 2 * h) hWS hχ (hχD 2 le_rfl) hχ0
    (fun y hy => hχ1 _ (mem_image_of_mem T hy)) ψ hψ hSb.measure_lt_top.ne
    (convexOn_convexSection_add_linearMap hu (-ℓ) (ℓ x - u x)) hvd hvh
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · rw [← hW, setLIntegral_congr_fun W.isOpen.measurableSet
      fun y hy => by rw [← hv2 y (hWS hy)]]
    refine (hb1 e).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    nlinarith [show 0 ≤ D * h * ‖T.linear e‖ ^ 2 * n by positivity]
  · have hae : (fun y => fderiv ℝ (fun y => u y + (-ℓ) y + (ℓ x - u x)) y e) =ᵐ[μ.restrict W]
        fun y => fderiv ℝ u y e + (-ℓ) e :=
      (ae_restrict_mem W.isOpen.measurableSet).mono fun y hy => hv1 y (hWS hy) e
    rw [← totalVariationOn_add_const ((-ℓ) e), ← totalVariationOn_congr_ae hae]
    refine (hb2 e he).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have : 0 ≤ D * h * ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖ ^ 2 := by positivity
    nlinarith

end TauCeti
