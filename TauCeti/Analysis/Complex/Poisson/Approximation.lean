/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
public import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Planar Poisson integrals of approximations from above

Let `g : ℂ → [-∞, ∞)` be given on the circle `∂B(c, R)`, and let `w k : ℂ → ℝ` be
circle-integrable functions with `g ≤ w k ≤ M` on the circle that converge to `g` there in
`EReal`. The mollifications of an upper semicontinuous subharmonic function by radial kernels are
the motivating example: they lie above the function, are bounded above near the circle and
converge to it at every point, also where it is `-∞`.

Nothing makes `g` integrable on the circle a priori. This file shows that it suffices that the
Poisson integrals `P[w k](x₀)` stay bounded below along a subsequence at a single point `x₀` of
the open disk. Then `g` is finite almost everywhere on the circle, its real part is circle
integrable (`TauCeti.circleIntegrable_toReal_of_tendsto`), and the Poisson integrals converge,
`P[w k](x) → P[g](x)` at every point `x` off the circle
(`TauCeti.tendsto_planarPoissonIntegral_of_le_of_tendsto`). Integrability comes from Fatou's lemma
for the nonnegative functions `K(x₀, ·)(M - w k)`, whose integrals are `2π (M - P[w k](x₀))`,
together with Harnack's lower bound `(|R| - ‖x₀ - c‖) / (|R| + ‖x₀ - c‖) ≤ K` on the circle
(`le_re_herglotzRieszKernel`, as `K` is the real part of the Herglotz–Riesz kernel by
`poissonKernel_eq_re_herglotzRieszKernel`); the convergence is then dominated convergence with the
bound `|K(x, ·)| (|g| + |M|)`.

In the Riesz representation of a subharmonic function `u` on a disk, Green's representation of the
mollifications gives `P[w k](x₀) = w k (x₀) + (a Green potential)`, which converges at almost every
`x₀`, so this file supplies both the integrability of `u` on the circle and the convergence of the
Poisson integrals.

## Main declarations

* `TauCeti.circleIntegrable_toReal_of_tendsto`: `g` is circle integrable.
* `TauCeti.tendsto_planarPoissonIntegral_of_le_of_tendsto`: the Poisson integrals of the `w k`
  converge to that of `g`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.22,
  the Riesz representation on balls).
-/

public section

namespace TauCeti

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Interval Topology

variable {c : ℂ} {R M C : ℝ} {g : ℂ → EReal} {w : ℕ → ℂ → ℝ} {x₀ : ℂ}

/-- Along the circle, the integral of `K(x₀, ·)(M - f)` is `2π (M - P[f](x₀))`, for `f` circle
integrable and `x₀` in the open disk. -/
private theorem integral_poissonKernel_mul_sub_eq {f : ℂ → ℝ} (hf : CircleIntegrable f c R)
    (hx₀ : x₀ ∈ ball c |R|) :
    ∫ θ in Ι 0 (2 * π), poissonKernel c x₀ (circleMap c R θ) * (M - f (circleMap c R θ)) =
      2 * π * (M - planarPoissonIntegral f c R x₀) := by
  have h := planarPoissonIntegral_sub_const hf hx₀ M
  simp only [circleAverage_def, smul_eq_mul] at h
  have h' : ∫ θ in 0..2 * π, poissonKernel c x₀ (circleMap c R θ) * (f (circleMap c R θ) - M) =
      2 * π * (planarPoissonIntegral f c R x₀ - M) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ two_pi_pos.ne', one_mul]
  rw [uIoc_of_le two_pi_pos.le, ← intervalIntegral.integral_of_le two_pi_pos.le]
  simp_rw [show ∀ a b : ℝ, a * (M - b) = -(a * (b - M)) from fun a b ↦ by ring]
  rw [intervalIntegral.integral_neg, h', neg_mul_eq_mul_neg, neg_sub]

/-- By Harnack's lower bound `(|R| - ‖x₀ - c‖) / (|R| + ‖x₀ - c‖) ≤ K(x₀, ·)` on the circle, for
`x₀` in the open disk, a function `f ≥ 0` along the circle has finite integral once `K(x₀, ·) f`
does. -/
private theorem lintegral_ne_top_of_lintegral_poissonKernel_mul_ne_top {f : ℝ → ℝ≥0∞}
    (hx₀ : x₀ ∈ ball c |R|)
    (h : ∫⁻ θ in Ι 0 (2 * π), ENNReal.ofReal (poissonKernel c x₀ (circleMap c R θ)) * f θ ≠ ∞) :
    ∫⁻ θ in Ι 0 (2 * π), f θ ≠ ∞ := by
  have hκ : 0 < (|R| - ‖x₀ - c‖) / (|R| + ‖x₀ - c‖) := by
    have := mem_ball_iff_norm.1 hx₀
    exact div_pos (by linarith) (by linarith [norm_nonneg (x₀ - c)])
  have hle : ENNReal.ofReal ((|R| - ‖x₀ - c‖) / (|R| + ‖x₀ - c‖)) * ∫⁻ θ in Ι 0 (2 * π), f θ ≤
      ∫⁻ θ in Ι 0 (2 * π), ENNReal.ofReal (poissonKernel c x₀ (circleMap c R θ)) * f θ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun θ ↦ mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    simpa only [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
      herglotzRieszKernel_def] using le_re_herglotzRieszKernel (circleMap_mem_sphere' c R θ) hx₀
  exact (ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt h.lt_top).ne
    (ENNReal.ofReal_pos.2 hκ).ne').ne

/-- The core estimate, for approximations satisfying their bounds at every index: `g` is
measurable along the circle and `∫ (M - g) < ∞` there, by Fatou's lemma. -/
private theorem aemeasurable_and_lintegral_toENNReal_sub_ne_top_of_forall
    (hw : ∀ k, CircleIntegrable (w k) c R) (hM : ∀ k, ∀ y ∈ sphere c |R|, w k y ≤ M)
    (hlim : ∀ y ∈ sphere c |R|, Tendsto (fun k ↦ (w k y : EReal)) atTop (𝓝 (g y)))
    (hx₀ : x₀ ∈ ball c |R|) (hC : ∃ᶠ k in atTop, C ≤ planarPoissonIntegral (w k) c R x₀) :
    AEMeasurable (fun θ ↦ g (circleMap c R θ)) (volume.restrict (Ι 0 (2 * π))) ∧
      ∫⁻ θ in Ι 0 (2 * π), ((M : EReal) - g (circleMap c R θ)).toENNReal ≠ ∞ := by
  set K : ℝ → ℝ := fun θ ↦ poissonKernel c x₀ (circleMap c R θ)
  have hK0 (θ : ℝ) : 0 ≤ K θ :=
    poissonKernel_nonneg ((mem_ball_iff_norm.1 hx₀).le.trans
      (mem_sphere_iff_norm.1 (circleMap_mem_sphere' c R θ)).ge)
  have hKc : ContinuousOn K [[0, 2 * π]] :=
    (continuousOn_poissonKernel (Set.disjoint_right.mp sphere_disjoint_ball hx₀)).comp_continuous
      (continuous_circleMap c R) (circleMap_mem_sphere' c R) |>.continuousOn
  -- The measurability of `g` along the circle: it is a pointwise limit of measurable functions.
  have hmeas : AEMeasurable (fun θ ↦ g (circleMap c R θ)) (volume.restrict (Ι 0 (2 * π))) :=
    aemeasurable_of_tendsto_metrizable_ae' (f := fun k θ ↦ (w k (circleMap c R θ) : EReal))
      (fun k ↦ measurable_coe_real_ereal.comp_aemeasurable
        ((intervalIntegrable_iff.1 (hw k)).aestronglyMeasurable.aemeasurable))
      (.of_forall fun θ ↦ hlim _ (circleMap_mem_sphere' c R θ))
  refine ⟨hmeas, ?_⟩
  -- The functions `F k = K (M - w k)` are nonnegative along the circle, with integral
  -- `2π (M - P[w k](x₀))`, and tend to `K (M - g)` in `[0, ∞]`.
  set F : ℕ → ℝ → ℝ := fun k θ ↦ K θ * (M - w k (circleMap c R θ))
  have hFi (k : ℕ) : IntegrableOn (F k) (Ι 0 (2 * π)) :=
    intervalIntegrable_iff.1 ((intervalIntegrable_const.sub (hw k)).continuousOn_mul hKc)
  have hFl (k : ℕ) : ∫⁻ θ in Ι 0 (2 * π), ENNReal.ofReal (F k θ) =
      ENNReal.ofReal (2 * π * (M - planarPoissonIntegral (w k) c R x₀)) := by
    rw [← integral_poissonKernel_mul_sub_eq (hw k) hx₀, ofReal_integral_eq_lintegral_ofReal (hFi k)
      (.of_forall fun θ ↦ mul_nonneg (hK0 θ) (sub_nonneg.2 (hM k _ (circleMap_mem_sphere' c R θ))))]
  set G : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (K θ) * ((M : EReal) - g (circleMap c R θ)).toENNReal
  have hFG (θ : ℝ) : Tendsto (fun k ↦ ENNReal.ofReal (F k θ)) atTop (𝓝 (G θ)) := by
    have h := ((EReal.continuous_toENNReal.comp (EReal.continuous_coe_sub M)).tendsto _).comp
      (hlim _ (circleMap_mem_sphere' c R θ))
    simp only [Function.comp_def, ← EReal.coe_sub, EReal.real_coe_toENNReal] at h
    simpa only [F, ENNReal.ofReal_mul (hK0 θ)] using
      ENNReal.Tendsto.const_mul h (.inr ENNReal.ofReal_ne_top)
  -- Fatou's lemma bounds `∫ K (M - g)` by `2π (M - C)`.
  have hfatou : ∫⁻ θ in Ι 0 (2 * π), G θ ≤ ENNReal.ofReal (2 * π * (M - C)) := by
    calc ∫⁻ θ in Ι 0 (2 * π), G θ
        = ∫⁻ θ in Ι 0 (2 * π), liminf (fun k ↦ ENNReal.ofReal (F k θ)) atTop :=
          lintegral_congr fun θ ↦ ((hFG θ).liminf_eq).symm
      _ ≤ liminf (fun k ↦ ∫⁻ θ in Ι 0 (2 * π), ENNReal.ofReal (F k θ)) atTop :=
          lintegral_liminf_le' fun k ↦ (hFi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (2 * π * (M - C)) := by
          simp only [hFl]
          refine liminf_le_of_frequently_le' (hC.mono fun k hk ↦ ?_)
          gcongr
  -- Harnack's lower bound for `K` turns this into a bound for `∫ (M - g)`.
  exact lintegral_ne_top_of_lintegral_poissonKernel_mul_ne_top hx₀
    (hfatou.trans_lt ENNReal.ofReal_lt_top).ne

/-- The core estimate of `TauCeti.aemeasurable_and_lintegral_toENNReal_sub_ne_top_of_forall`, for
approximations satisfying their bounds from some index on. -/
private theorem aemeasurable_and_lintegral_toENNReal_sub_ne_top
    (hw : ∀ᶠ k in atTop, CircleIntegrable (w k) c R)
    (hM : ∀ᶠ k in atTop, ∀ y ∈ sphere c |R|, w k y ≤ M)
    (hlim : ∀ y ∈ sphere c |R|, Tendsto (fun k ↦ (w k y : EReal)) atTop (𝓝 (g y)))
    (hx₀ : x₀ ∈ ball c |R|) (hC : ∃ᶠ k in atTop, C ≤ planarPoissonIntegral (w k) c R x₀) :
    AEMeasurable (fun θ ↦ g (circleMap c R θ)) (volume.restrict (Ι 0 (2 * π))) ∧
      ∫⁻ θ in Ι 0 (2 * π), ((M : EReal) - g (circleMap c R θ)).toENNReal ≠ ∞ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hw.and hM)
  refine aemeasurable_and_lintegral_toENNReal_sub_ne_top_of_forall (w := fun k ↦ w (k + N)) (C := C)
    (fun k ↦ (hN _ (Nat.le_add_left N k)).1) (fun k ↦ (hN _ (Nat.le_add_left N k)).2)
    (fun y hy ↦ (hlim y hy).comp (tendsto_add_atTop_nat N)) hx₀ ?_
  rw [frequently_atTop] at hC ⊢
  intro a
  obtain ⟨b, hb, hCb⟩ := hC (a + N)
  exact ⟨b - N, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- A limit of functions bounded above by `M` is bounded above by `M`. -/
private theorem le_coe_of_tendsto (hM : ∀ᶠ k in atTop, ∀ y ∈ sphere c |R|, w k y ≤ M)
    (hlim : ∀ y ∈ sphere c |R|, Tendsto (fun k ↦ (w k y : EReal)) atTop (𝓝 (g y)))
    {y : ℂ} (hy : y ∈ sphere c |R|) : g y ≤ M :=
  le_of_tendsto (hlim y hy) (hM.mono fun _ hk ↦ EReal.coe_le_coe_iff.2 (hk y hy))

/-- **Integrability on the circle of a limit of approximations from above.** Let `w k` be
circle-integrable on the circle of radius `|R|` about `c`, bounded above by `M` there from some
index on, and converging in `EReal` to `g` at every point of the circle. If at some point `x₀` of
the open disk the Poisson integrals `P[w k](x₀)` are frequently at least `C`, then the real part of
`g` is circle integrable. -/
theorem circleIntegrable_toReal_of_tendsto (hw : ∀ᶠ k in atTop, CircleIntegrable (w k) c R)
    (hM : ∀ᶠ k in atTop, ∀ y ∈ sphere c |R|, w k y ≤ M)
    (hlim : ∀ y ∈ sphere c |R|, Tendsto (fun k ↦ (w k y : EReal)) atTop (𝓝 (g y)))
    (hx₀ : x₀ ∈ ball c |R|) (hC : ∃ᶠ k in atTop, C ≤ planarPoissonIntegral (w k) c R x₀) :
    CircleIntegrable (fun y ↦ (g y).toReal) c R := by
  obtain ⟨hmeas, hfin⟩ := aemeasurable_and_lintegral_toENNReal_sub_ne_top hw hM hlim hx₀ hC
  have hmeas' : AEMeasurable (fun θ ↦ ((M : EReal) - g (circleMap c R θ)).toENNReal)
      (volume.restrict (Ι 0 (2 * π))) :=
    (aemeasurable_const.sub hmeas).ereal_toENNReal
  refine intervalIntegrable_iff.2
    (((intervalIntegrable_iff.1 (intervalIntegrable_const (c := M))).sub
      (integrable_toReal_of_lintegral_ne_top hmeas' hfin)).congr ?_)
  filter_upwards [ae_lt_top' hmeas' hfin] with θ hθ
  have hle := le_coe_of_tendsto hM hlim (circleMap_mem_sphere' c R θ)
  have hbot : g (circleMap c R θ) ≠ ⊥ := fun h ↦ by simp [h] at hθ
  obtain ⟨t, ht⟩ : ∃ t : ℝ, g (circleMap c R θ) = t :=
    ⟨_, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) hle) hbot).symm⟩
  rw [ht, EReal.coe_le_coe_iff] at hle
  simp only [Pi.sub_apply, ht, ← EReal.coe_sub, EReal.real_coe_toENNReal,
    ENNReal.toReal_ofReal (sub_nonneg.2 hle), EReal.toReal_coe]
  ring

/-- **Poisson integrals of approximations from above.** Let `w k` be circle-integrable on the
circle of radius `|R|` about `c` and satisfy `g ≤ w k ≤ M` there from some index on, and let them
converge in `EReal` to `g` at every point of the circle. If at some point `x₀` of the open disk the
Poisson integrals `P[w k](x₀)` are frequently at least `C`, then `P[w k](x) → P[g](x)` at every
point `x` off the circle, where `P[g]` is the Poisson integral of the real part of `g`. -/
theorem tendsto_planarPoissonIntegral_of_le_of_tendsto
    (hw : ∀ᶠ k in atTop, CircleIntegrable (w k) c R)
    (hle : ∀ᶠ k in atTop, ∀ y ∈ sphere c |R|, g y ≤ w k y)
    (hM : ∀ᶠ k in atTop, ∀ y ∈ sphere c |R|, w k y ≤ M)
    (hlim : ∀ y ∈ sphere c |R|, Tendsto (fun k ↦ (w k y : EReal)) atTop (𝓝 (g y)))
    (hx₀ : x₀ ∈ ball c |R|) (hC : ∃ᶠ k in atTop, C ≤ planarPoissonIntegral (w k) c R x₀)
    {x : ℂ} (hx : x ∉ sphere c |R|) :
    Tendsto (fun k ↦ planarPoissonIntegral (w k) c R x) atTop
      (𝓝 (planarPoissonIntegral (fun y ↦ (g y).toReal) c R x)) := by
  obtain ⟨hmeas, hfin⟩ := aemeasurable_and_lintegral_toENNReal_sub_ne_top hw hM hlim hx₀ hC
  have hint := circleIntegrable_toReal_of_tendsto hw hM hlim hx₀ hC
  -- `g` is finite at almost every point of the circle.
  have hbot : ∀ᵐ θ, θ ∈ Ι 0 (2 * π) → g (circleMap c R θ) ≠ ⊥ := by
    rw [← ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_lt_top' (aemeasurable_const.sub hmeas).ereal_toENNReal hfin] with θ hθ h
    simp [h] at hθ
  have hK : ContinuousOn (poissonKernel c x) (sphere c |R|) := continuousOn_poissonKernel hx
  simp only [planarPoissonIntegral_def, circleAverage_def]
  -- Dominated convergence, with the bound `|K(x, ·)| (|g| + |M|)` on the circle.
  refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ ↦ ‖poissonKernel c x (circleMap c R θ)‖ * (|(g (circleMap c R θ)).toReal| + |M|))
    ?_ ?_ ?_ ?_).const_smul _
  · filter_upwards [hw] with k hk
    exact (intervalIntegrable_iff.1 (hk.continuousOn_smul hK)).aestronglyMeasurable
  · filter_upwards [hle, hM] with k hk hkM
    filter_upwards [hbot] with θ hθ hθI
    have hy := circleMap_mem_sphere' c R θ
    have hlo := hk _ hy
    rw [← EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (hlo.trans (EReal.coe_le_coe_iff.2 (hkM _ hy)))) (hθ hθI), EReal.coe_le_coe_iff] at hlo
    rw [smul_eq_mul, Pi.mul_apply, norm_mul]
    gcongr
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (g (circleMap c R θ)).toReal, le_abs_self M,
      abs_nonneg M, hkM _ hy, abs_nonneg (g (circleMap c R θ)).toReal]
  · exact (hint.abs.add (circleIntegrable_const |M| c R)).continuousOn_smul hK.norm
  · filter_upwards [hbot] with θ hθ hθI
    have hy := circleMap_mem_sphere' c R θ
    have h := hlim _ hy
    rw [← EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M)
      (le_coe_of_tendsto hM hlim hy)) (hθ hθI)] at h
    simpa only [smul_eq_mul, Pi.mul_apply] using (EReal.tendsto_coe.1 h).const_mul _

end TauCeti
