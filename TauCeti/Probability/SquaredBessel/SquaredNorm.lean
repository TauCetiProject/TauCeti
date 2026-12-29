/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Basic
public import TauCeti.Probability.SquaredBessel.Basic
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Kernel.Bessel

/-!
# Squared norms of Brownian motion are squared Bessel processes

For a `d`-dimensional Brownian motion `W = (W_1, …, W_d)` and a starting point `x ∈ ℝ^d`, the
squared distance to the origin `Z_h = ∑ᵢ (xᵢ + Wᵢ(h))²` of the Brownian motion started at `x` is
a squared Bessel process of dimension `d` started at `|x|²`, in the law-level sense of
`TauCeti.Probability.IsBESQLaw`. In dimension `2` this is the process against which Ray's
theorem compares the Brownian local time at the first hitting time of a level; in dimension `1`
it says that the square of a Brownian motion from `x` is a squared Bessel process of dimension
`1` from `x²`.

The Laplace transition comes from independence of increments: given the path up to time `a`,
the increments `Wᵢ(b) - Wᵢ(a)` are independent centred Gaussians of variance `k = b - a`,
independent of the past, and completing the square gives, for `y ∈ ℝ` and such an increment `ξ`,
`E exp(-λ(y + ξ)²) = (1 + 2λk)^{-1/2} exp(-λy² / (1 + 2λk))` in each coordinate.

## Main results

* `TauCeti.Probability.IsBrownianVector.isBESQLaw_sum_sq`: `h ↦ ∑ᵢ (xᵢ + Wᵢ(h))²` has the squared
  Bessel law of dimension `d` (the number of coordinates) from `∑ᵢ xᵢ²`, on the horizon `∞`.
* `ProbabilityTheory.IsBrownianReal.isBESQLaw_sq`: the one-dimensional case, `(x + B)²` for a
  real Brownian motion `B`.

## References

* Peter Mörters and Yuval Peres, *Brownian Motion*, Cambridge University Press, 2010:
  Lemma 12.16, and the transition used in the proof of Lemma 6.35 (dimension `2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}

/-- The Laplace transform of `‖c + ξ‖²` for a centred Gaussian vector `ξ` with independent
coordinates of variance `k`:
`E exp(-λ ∑ᵢ (cᵢ + ξᵢ)²) = (1 + 2λk)^{-d/2} exp(-λ ∑ᵢ cᵢ² / (1 + 2λk))`.
This is `integral_exp_neg_mul_sq_besselTransitionKernel` written in coordinates. -/
private theorem integral_exp_neg_mul_sum_add_sq_pi_gaussianReal [Fintype ι] (c : ι → ℝ)
    (k : ℝ≥0) {lam : ℝ} (hpos : 0 < 1 + 2 * lam * k) :
    ∫ z, Real.exp (-(lam * ∑ i, (c i + z i) ^ 2)) ∂Measure.pi (fun _ : ι ↦ gaussianReal 0 k) =
      (1 + 2 * lam * k) ^ (-((Fintype.card ι : ℝ) / 2)) *
        Real.exp (-(lam / (1 + 2 * lam * k) * ∑ i, c i ^ 2)) := by
  -- The norm of `c + ξ` in Euclidean coordinates follows the Bessel transition kernel.
  have hlaw : ((Measure.pi fun _ : ι ↦ gaussianReal 0 k).map (WithLp.toLp 2)).map
      (fun z ↦ ‖WithLp.toLp 2 c + z‖₊) =
      besselTransitionKernel (Fintype.card ι) k ‖WithLp.toLp 2 c‖₊ := by
    rw [map_toLp_pi_gaussianReal_zero, map_nnNorm_add_map_sqrt_smul_stdGaussian,
      finrank_euclideanSpace]
  have hsq (v : ι → ℝ) : ((‖WithLp.toLp 2 v‖₊ : ℝ≥0) : ℝ) ^ 2 = ∑ i, v i ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  calc _ = ∫ r : ℝ≥0, Real.exp (-(lam * (r : ℝ) ^ 2))
          ∂((Measure.pi fun _ : ι ↦ gaussianReal 0 k).map (WithLp.toLp 2)).map
            (fun z ↦ ‖WithLp.toLp 2 c + z‖₊) := by
        rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
        simp only [← WithLp.toLp_add, hsq, Pi.add_apply]
    _ = _ := by
        rw [hlaw, integral_exp_neg_mul_sq_besselTransitionKernel _ _ _ (by exact_mod_cast hpos),
          hsq]
        push_cast
        ring_nf

/-- The squared Bessel transition of the squared norm of a vector pre-Brownian motion started
at `x` that is measurable at every time: for `a ≤ b`, `λ ≥ 0` and a measurable functional
`G ≥ 0` of the path of `Z_h = ∑ᵢ (xᵢ + Wᵢ(h))²` on `[0, a]`,
`E[G e^{-λ Z_b}] = (1 + 2λ(b - a))^{-d/2} E[G exp(-λ Z_a / (1 + 2λ(b - a)))]`. -/
private theorem IsPreBrownianVector.lintegral_mul_exp_neg_mul_sum_sq [Fintype ι]
    (hW : IsPreBrownianVector W P) (hWm : ∀ i t, Measurable (W i t)) (x : ι → ℝ) {a b : ℝ≥0}
    (hab : a ≤ b) {lam : ℝ}
    (hlam : 0 ≤ lam) {G : (Set.Iic a → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (fun c : Set.Iic a ↦ ∑ i, (x i + W i c ω) ^ 2) *
        ENNReal.ofReal (Real.exp (-(lam * ∑ i, (x i + W i b ω) ^ 2))) ∂P =
      ENNReal.ofReal ((1 + 2 * lam * ((b : ℝ) - a)) ^ (-((Fintype.card ι : ℝ) / 2))) *
        ∫⁻ ω, G (fun c : Set.Iic a ↦ ∑ i, (x i + W i c ω) ^ 2) *
          ENNReal.ofReal (Real.exp (-(lam / (1 + 2 * lam * ((b : ℝ) - a)) *
            ∑ i, (x i + W i a ω) ^ 2))) ∂P := by
  have := hW.isProbabilityMeasure
  -- Split the path into its past `Y` up to time `a` and the increment `Δ` over `[a, b]`.
  let Y : Ω → ι → Set.Iic a → ℝ := fun ω i u ↦ W i u ω
  let Δ : Ω → ι → ℝ := fun ω i ↦ W i b ω - W i a ω
  have hY : Measurable Y := Measurable.of_eval fun i ↦ Measurable.of_eval fun u ↦ hWm i u
  have hΔ := hW.hasLaw_sub_pi hab
  let F : (ι → Set.Iic a → ℝ) × (ι → ℝ) → ℝ≥0∞ := fun p ↦
    G (fun c ↦ ∑ i, (x i + p.1 i c) ^ 2) *
      ENNReal.ofReal (Real.exp (-(lam * ∑ i, (x i + p.1 i ⟨a, le_rfl⟩ + p.2 i) ^ 2)))
  have hpast : Measurable fun y : ι → Set.Iic a → ℝ ↦ fun c ↦ ∑ i, (x i + y i c) ^ 2 :=
    Measurable.of_eval fun c ↦ by fun_prop
  have hF : Measurable F := (hG.comp (hpast.comp measurable_fst)).mul (by fun_prop)
  -- Integrating out the increment, whose law is Gaussian, leaves a functional of the past.
  let H : (ι → Set.Iic a → ℝ) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((1 + 2 * lam * ((b : ℝ) - a)) ^ (-((Fintype.card ι : ℝ) / 2))) *
      (G (fun c ↦ ∑ i, (x i + y i c) ^ 2) *
        ENNReal.ofReal (Real.exp (-(lam / (1 + 2 * lam * ((b : ℝ) - a)) *
          ∑ i, (x i + y i ⟨a, le_rfl⟩) ^ 2))))
  have hH : Measurable H := ((hG.comp hpast).mul (by fun_prop)).const_mul _
  have hpos : 0 < 1 + 2 * lam * ((b : ℝ) - a) := by nlinarith [NNReal.coe_le_coe.2 hab]
  have hFH (y : ι → Set.Iic a → ℝ) : ∫⁻ z, F (y, z) ∂P.map Δ = H y := by
    have hint := integral_exp_neg_mul_sum_add_sq_pi_gaussianReal
      (x + fun i ↦ y i ⟨a, le_rfl⟩) (b - a) (by rwa [NNReal.coe_sub hab])
    simp only [NNReal.coe_sub hab, Pi.add_apply] at hint
    simp only [F, H]
    rw [hΔ.map_eq, lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (by
        rw [hint]; exact mul_ne_zero (Real.rpow_pos_of_pos hpos _).ne' (Real.exp_pos _).ne'))
        (ae_of_all _ fun _ ↦ by positivity), hint,
      ENNReal.ofReal_mul (Real.rpow_pos_of_pos hpos _).le]
    ring
  calc _ = ∫⁻ ω, F (Y ω, Δ ω) ∂P := lintegral_congr fun ω ↦ by
          simp only [F, Y, Δ, add_add_sub_cancel]
    _ = ∫⁻ y, ∫⁻ z, F (y, z) ∂P.map Δ ∂P.map Y :=
      (hW.indepFun_sub_past hab).symm.lintegral_comp_prodMk_eq_lintegral_lintegral
        hY.aemeasurable hΔ.aemeasurable hF
    _ = ∫⁻ y, H y ∂P.map Y := lintegral_congr hFH
    _ = ∫⁻ ω, H (Y ω) ∂P := lintegral_map hH hY
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Squared norms of Brownian motion are squared Bessel processes.** For a Brownian motion `W`
with `d` coordinates and a starting point `x`, the squared norm `h ↦ ∑ᵢ (xᵢ + Wᵢ(h))²` of the
Brownian motion started at `x` has the squared Bessel law of dimension `d` from `∑ᵢ xᵢ²`, on the
horizon `∞`. -/
theorem IsBrownianVector.isBESQLaw_sum_sq [Fintype ι] (hW : IsBrownianVector W P) (x : ι → ℝ) :
    IsBESQLaw P (Fintype.card ι) (∑ i, x i ^ 2) ⊤ (fun h ω ↦ ∑ i, (x i + W i h ω) ^ 2) := by
  -- Pass to a version that is measurable at every time, continuous and starts at `0` everywhere.
  choose V hVm hVc hV0 _ hVW using fun i ↦
    (hW.isBrownianReal i).exists_stronglyMeasurable_continuous_indist
  have hV' : IsPreBrownianVector V P := (hW.congr_indist fun i ↦ (hVW i).symm).toIsPreBrownianVector
  refine IsBESQLaw.congr (Z := fun h ω ↦ ∑ i, (x i + V i h ω) ^ 2) ?_
    ((ae_all_iff.2 hVW).mono fun ω hω h _ ↦ by simp only [hω])
  exact
    { aemeasurable := fun h _ ↦ by fun_prop (disch := exact (hVm _ h).measurable)
      ae_continuousOn := ae_of_all _ fun ω ↦ Continuous.continuousOn <| by
        fun_prop (disch := exact hVc _ ω)
      ae_nonneg := fun _ _ ↦ ae_of_all _ fun _ ↦ by positivity
      ae_eq_start := ae_of_all _ fun ω ↦ by simp [hV0]
      lintegral_mul_exp := fun _ _ hab _ _ hlam _ hG ↦
        hV'.lintegral_mul_exp_neg_mul_sum_sq (fun i t ↦ (hVm i t).measurable) x hab hlam.le hG }

end TauCeti.Probability

namespace ProbabilityTheory.IsBrownianReal

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The square `h ↦ (x + B_h)²` of a real Brownian motion started at `x` has the squared Bessel
law of dimension `1` from `x²`, on the horizon `∞`. -/
theorem isBESQLaw_sq (hB : IsBrownianReal B P) (x : ℝ) :
    IsBESQLaw P 1 (x ^ 2) ⊤ (fun h ω ↦ (x + B h ω) ^ 2) := by
  simpa using (isBrownianVector_unique_iff (B := fun (_ : Unit) ↦ B) (P := P)).2 hB
    |>.isBESQLaw_sum_sq fun _ ↦ x

end ProbabilityTheory.IsBrownianReal
