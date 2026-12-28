/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.WeakHessian
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Integral bounds for the Hessian of a Monge–Ampère solution on sections

Let `u` be convex on an open set `Ω` with `λ μ ≤ MA_u ≤ Λ μ`, and let `S(x, h) ⊆ S(x, 2h)` be two
concentric sections, the larger one compactly contained in `Ω`. Subtracting the supporting plane at
`x` gives a convex function with values in `[0, 2h)` on `S(x, 2h)` and the same second
derivatives. Let `T` be an affine equivalence that maps `S(x, 2h)` onto a set lying between two
balls about the origin. Since chords ending in `S(x, h)` can be extended inside `S(x, 2h)`
(`MeasureTheory.Measure.exists_forall_add_smul_sub_mem_convexSection_two_mul`), the image of
`S(x, h)` has a fixed distance from the boundary of the image of `S(x, 2h)`. A cutoff between the
two images has second derivatives bounded by a constant depending only on that distance.

Testing the nonnegative distributional Hessian of `u` against this cutoff bounds the integral of
the pointwise Hessian, and the total variation of the gradient, over `S(x, h)`. The bound is
`h ‖T.linear‖² μ(S(x, 2h))` up to a constant. The Monge–Ampère equation enters only through the
position of `S(x, h)` in `S(x, 2h)`.

## Main statements

* `Measure.exists_forall_setLIntegral_ofReal_fderiv_fderiv_le_and_totalVariationOn_le`:
  the bounds for the Hessian and for the total variation of the gradient on `S(x, h)`.

## References

* G. De Philippis, A. Figalli and O. Savin, *A note on interior `W^{2,1+ε}` estimates for the
  Monge–Ampère equation*, Math. Ann. 357 (2013), 11–22.
* G. De Philippis and A. Figalli, *The Monge–Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527–580, §2.
-/

public section

namespace MeasureTheory.Measure

open TauCeti Set Module Metric TopologicalSpace LineDeriv
open scoped ENNReal NNReal Distributions ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Subtracting the supporting plane at `x` from `u` gives a convex function `v` with `|v| ≤ k` on
the section `S(x, k)`. Its derivative differs from that of `u` by a constant, and its second
derivative is that of `u`. -/
private theorem exists_convexOn_abs_le_of_convexSection {Ω : Set E} {u : E → ℝ} {x : E}
    {ℓ : E →ₗ[ℝ] ℝ} {k : ℝ} (hu : ConvexOn ℝ Ω u) (hℓ : ∀ y ∈ Ω, u x + (ℓ y - ℓ x) ≤ u y)
    (hSo : IsOpen (convexSection Ω u x ℓ k)) (hd : DifferentiableOn ℝ u (convexSection Ω u x ℓ k)) :
    ∃ v : E → ℝ, ConvexOn ℝ (convexSection Ω u x ℓ k) v ∧
      ∀ y ∈ convexSection Ω u x ℓ k, |v y| ≤ k ∧ (∀ e, fderiv ℝ v y e = fderiv ℝ u y e + -ℓ e) ∧
        fderiv ℝ (fderiv ℝ v) y = fderiv ℝ (fderiv ℝ u) y := by
  set L : E →L[ℝ] ℝ := ℓ.toContinuousLinearMap
  have hdu (y) (hy : y ∈ convexSection Ω u x ℓ k) : DifferentiableAt ℝ u y :=
    hd.differentiableAt (hSo.mem_nhds hy)
  refine ⟨fun y => u y - L y + (ℓ x - u x), (convexOn_convexSection_add_linearMap hu (-ℓ)
    (ℓ x - u x)).congr fun y _ => by simp [L, sub_eq_add_neg], fun y hy => ⟨?_, fun e => ?_, ?_⟩⟩
  · have h1 := hℓ y (convexSection_subset hy)
    have h2 := (mem_convexSection_iff.1 hy).2
    rw [map_sub] at h2
    simp only [L, LinearMap.coe_toContinuousLinearMap']
    rw [abs_le]
    constructor <;> linarith
  · rw [fderiv_add_const, fderiv_fun_sub (hdu y hy) L.differentiableAt, L.fderiv]
    simp [L, sub_eq_add_neg]
  · rw [show (fderiv ℝ fun y => u y - L y + (ℓ x - u x)) = fderiv ℝ fun y => u y - L y from
      funext fun _ => fderiv_add_const _]
    exact fderiv_fderiv_sub_clm (Filter.eventually_of_mem (hSo.mem_nhds hy) hdu) _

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
theorem exists_forall_setLIntegral_ofReal_fderiv_fderiv_le_and_totalVariationOn_le
    (κ : ℝ≥0) {r : ℝ} (hr : 0 < r) :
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
  obtain ⟨t, ht0, -, hchord⟩ := μ.exists_forall_add_smul_sub_mem_convexSection_two_mul κ
  have hδ : 0 < t * r / (1 + t) := by positivity
  obtain ⟨D, hD0, hcut⟩ :=
    (isBounded_ball (x := (0 : E)) (r := 1)).exists_forall_testFunction_cutoff_affineEquiv
      (E := E) hδ
  set n := finrank ℝ E
  refine ⟨((n + 1) * D * 2).toNNReal, fun Ω _ u x ℓ h lam Lam T W hh hΩ hu hℓ hSb hSΩ hlam hκ
    hlo hhi hd hrT hT1 hW => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  let S : Opens E := ⟨convexSection Ω u x ℓ (2 * h), hu.isOpen_convexSection hΩ⟩
  have hWS : W ≤ S := fun y hy =>
    convexSection_mono_height (by linarith) (hW ▸ hy : y ∈ convexSection Ω u x ℓ h)
  -- Chords ending in the smaller section extend, so there is room for a cutoff.
  obtain ⟨ψ, hψ0, hψ1, hψD⟩ := hcut T W S ((image_mono hWS).trans hT1) fun z hz => by
    obtain ⟨_, ⟨y, hy, rfl⟩, hzy⟩ := mem_thickening_iff.1 hz
    have hball := (convex_convexSection hu).ball_subset_image_affineMap_of_forall_add_smul_sub_mem
      (T := T.toAffineMap) hr ht0.le (by rwa [AffineEquiv.coe_toAffineMap])
      (hchord Ω u x ℓ h lam Lam hΩ hu hℓ hSb hSΩ hlam hκ hlo hhi y (hW ▸ hy))
    rw [AffineEquiv.coe_toAffineMap] at hball
    exact hball hzy
  obtain ⟨v, hv, hvS⟩ := exists_convexOn_abs_le_of_convexSection hu hℓ S.isOpen hd
  have hvh (y) (hy : y ∈ S) : |v y| ≤ 2 * h := (hvS y hy).1
  have hSfin : μ S ≠ ⊤ := hSb.measure_lt_top.ne
  refine ⟨fun e => ?_, fun e he => ?_⟩
  · rw [← hW, setLIntegral_congr_fun W.isOpen.measurableSet
      fun y hy => by rw [← (hvS y (hWS hy)).2.2]]
    refine (hv.setLIntegral_ofReal_fderiv_fderiv_le_of_cutoff hSfin W.isOpen.measurableSet hψ0 hψ1
      (hψD e) hvh).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    nlinarith [show 0 ≤ D * h * ‖T.linear e‖ ^ 2 * n by positivity]
  · have hae : (fun y => fderiv ℝ v y e) =ᵐ[μ.restrict W] fun y => fderiv ℝ u y e + -ℓ e :=
      (ae_restrict_mem W.isOpen.measurableSet).mono fun y hy => (hvS y (hWS hy)).2.1 e
    set N := ‖(T.linear.toContinuousLinearEquiv : E →L[ℝ] E)‖
    have hN (w : E) (hw : ‖w‖ ≤ 1) (y : E) : |∂_{w} (∂_{w} ψ) y| ≤ D * N ^ 2 := by
      have hTw : ‖T.linear w‖ ≤ N := by
        simpa using (T.linear.toContinuousLinearEquiv : E →L[ℝ] E).le_opNorm_of_le hw
      exact (hψD w y).trans (by gcongr)
    rw [← totalVariationOn_add_const (-ℓ e), ← totalVariationOn_congr_ae hae]
    refine (hv.totalVariationOn_fderiv_apply_le_of_cutoff hSfin hWS hψ0 hψ1 hN hvh he).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have : 0 ≤ D * h * N ^ 2 := by positivity
    nlinarith

end MeasureTheory.Measure
