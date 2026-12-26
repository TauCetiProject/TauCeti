/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Integrated distribution functions and nonincreasing convex test functions

For a measure `μ` on `ℝ` write `F_μ(t) = μ (-∞, t]` for its distribution function. This file
compares two measures `μ`, `ν` through their *integrated* distribution functions: the hypothesis

`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`

is exactly the inequality `∫ (T - t)₊ dμ ≤ ∫ (T - t)₊ dν` between the integrals of the hinges
`t ↦ (T - t)₊`, by Tonelli. For measures carried by `(0, ∞)` it implies

`∫ f dμ ≤ ∫ f dν`

for every function `f` that is convex on `(0, ∞)` and tends to `0` at `+∞`: such an `f` is
nonincreasing and is a positive superposition of hinges. Pointwise domination `F_μ ≤ F_ν` is not
needed; the integrated hypothesis is strictly weaker. For instance `μ = δ₁` and
`ν = (δ_{1/2} + δ_{3/2}) / 2` satisfy the integrated hypothesis, but `μ (0, t] > ν (0, t]` for
`1 ≤ t < 3/2`.

The integrated order is preserved by multiplicative convolution with any measure carried by
`(0, ∞)`, because the hinge `t ↦ (T - t y)₊` is `y` times the hinge `t ↦ (T / y - t)₊`. Hence it
passes to multiplicative convolutions of finitely many measures, one factor at a time.

All statements are about Lebesgue integrals of `ℝ≥0∞`-valued functions, so no finiteness of the
measures or of the integrals is assumed.

These comparisons are the positivity behind Oesterlé's form of Goldfeld's effective lower bound
for class numbers of imaginary quadratic fields: there the kernels are the inverse Mellin kernels,
equal to `x^{-a} (log (1/x))^{m-1} / (m-1)!` for `0 < x ≤ 1` and to `0` for all other `x`
(`TauCeti.logPowerKernel`), and the measures are lattice-point counting measures, compared with
explicit measures through their integrated distribution functions.

## Main results

* `MeasureTheory.Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio`: the hinge identity
  `∫ (u - t)₊ dμ = ∫_{s < u} μ (-∞, s] ds`.
* `ConvexOn.lintegral_ofReal_eq_lintegral_neg_derivWithin_mul_measure_Iic`: for `f` convex on
  `(0, ∞)` with limit `0` at `+∞` and `μ` carried by `(0, ∞)`, `∫ f dμ = ∫ (-f'₊(v)) μ (-∞, v] dv`.
* `TauCeti.setLIntegral_le_setLIntegral_of_isLowerSet`: integrated domination on all half-lines
  `(-∞, w)` gives integrated domination on every lower set.
* `TauCeti.lintegral_le_lintegral_of_convexOn`: the comparison of integrals of convex functions
  vanishing at `+∞`.
* `TauCeti.setLIntegral_Iio_mconv_le`, `TauCeti.setLIntegral_Iio_mconv_mconv_le`: the integrated
  order is preserved by multiplicative convolution.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1984), Astérisque 121–122 (1985), 309–323, §3.3, Lemma 3 and Examples 1–2,
  pp. 315–316.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

/-- **The hinge identity.** For every s-finite measure `μ` on `ℝ`,
`∫ (u - t)₊ dμ(t) = ∫_{s < u} μ (-∞, s] ds`. -/
theorem _root_.MeasureTheory.Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio (μ : Measure ℝ)
    [SFinite μ] (u : ℝ) : ∫⁻ t, ENNReal.ofReal (u - t) ∂μ = ∫⁻ s in Iio u, μ (Iic s) := by
  rw [lintegral_ofReal_sub_eq_lintegral_measure μ aemeasurable_id' aemeasurable_const,
    ← lintegral_indicator measurableSet_Iio]
  congr 1 with s
  by_cases hs : s < u <;> simp [hs, Iic_def]

/-- Domination of the integrals of two functions over every half-line `(-∞, w)` gives domination
of their integrals over every lower set of `ℝ`. -/
theorem setLIntegral_le_setLIntegral_of_isLowerSet {F₁ F₂ : ℝ → ℝ≥0∞}
    (h : ∀ w, ∫⁻ v in Iio w, F₁ v ≤ ∫⁻ v in Iio w, F₂ v) {S : Set ℝ} (hS : IsLowerSet S) :
    ∫⁻ v in S, F₁ v ≤ ∫⁻ v in S, F₂ v := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hbdd : BddAbove S
  · -- `S` lies between `(-∞, w)` and `(-∞, w]` for `w = sup S`
    set w := sSup S
    have hIio : Iio w ⊆ S := fun v hv ↦ by
      obtain ⟨y, hy, hvy⟩ := exists_lt_of_lt_csSup hne hv
      exact hS hvy.le hy
    have hIic : S ⊆ Iic w := fun v hv ↦ le_csSup hbdd hv
    calc ∫⁻ v in S, F₁ v ≤ ∫⁻ v in Iic w, F₁ v := lintegral_mono_set hIic
      _ = ∫⁻ v in Iio w, F₁ v := setLIntegral_congr Iio_ae_eq_Iic.symm
      _ ≤ ∫⁻ v in Iio w, F₂ v := h w
      _ ≤ ∫⁻ v in S, F₂ v := lintegral_mono_set hIio
  · -- an unbounded lower set is everything, and `(-∞, n)` exhausts `ℝ`
    have hS' : S = univ := eq_univ_of_forall fun v ↦ by
      obtain ⟨y, hy, hvy⟩ := not_bddAbove_iff.mp hbdd v
      exact hS hvy.le hy
    have hU : (⋃ n : ℕ, Iio (n : ℝ)) = univ :=
      iUnion_Iio_eq_univ_iff.mpr fun ⟨b, hb⟩ ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt b
        exact (hb ⟨n, rfl⟩).not_gt hn
    have hdir : Directed (· ⊆ ·) fun n : ℕ ↦ Iio (n : ℝ) :=
      Monotone.directed_le fun m n hmn ↦ Iio_subset_Iio (Nat.cast_le.mpr hmn)
    rw [hS', ← hU, setLIntegral_iUnion_of_directed _ hdir, setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_mono fun n ↦ h n

section Convex

variable {f : ℝ → ℝ}

/-- For a measure `μ` carried by `(0, ∞)` and `f` convex on `(0, ∞)` with limit `0` at `+∞`,
Tonelli gives `∫ f dμ = ∫ (-f'₊(v)) μ (-∞, v] dv`, where `f'₊` is the right derivative. -/
theorem _root_.ConvexOn.lintegral_ofReal_eq_lintegral_neg_derivWithin_mul_measure_Iic
    (hconv : ConvexOn ℝ (Ioi 0) f)
    (hlim : Tendsto f atTop (𝓝 0)) {μ : Measure ℝ} [SFinite μ] (hμ : μ (Iic 0) = 0) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂μ =
      ∫⁻ v, ENNReal.ofReal (-derivWithin f (Ioi v) v) * μ (Iic v) := by
  set G : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (-derivWithin f (Ioi v) v)
  have hG : Measurable G := by fun_prop
  set D : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_snd
  calc ∫⁻ t, ENNReal.ofReal (f t) ∂μ = ∫⁻ t, (∫⁻ v, D.indicator (fun p ↦ G p.2) (t, v)) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ ↦ not_le.mp] with t ht
        have : (fun v ↦ D.indicator (fun p ↦ G p.2) (t, v)) = (Ici t).indicator G := by
          ext v; simp [D, indicator_apply]
        rw [this, lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
          hconv.ofReal_eq_setLIntegral_Ioi_neg_derivWithin hlim ht]
    _ = ∫⁻ v, ∫⁻ t, D.indicator (fun p ↦ G p.2) (t, v) ∂μ :=
        lintegral_lintegral_swap (f := fun t v ↦ D.indicator (fun p ↦ G p.2) (t, v))
          ((hG.comp measurable_snd).indicator hD).aemeasurable
    _ = ∫⁻ v, G v * μ (Iic v) := by
        congr 1 with v
        have : (fun t ↦ D.indicator (fun p ↦ G p.2) (t, v)) = (Iic v).indicator fun _ ↦ G v := by
          ext t; simp [D, indicator_apply]
        rw [this, lintegral_indicator_const measurableSet_Iic]

/-- **Comparison of integrals of convex functions vanishing at infinity.** Let `μ` and `ν` be
measures carried by `(0, ∞)` whose integrated distribution functions satisfy
`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`. Then `∫ f dμ ≤ ∫ f dν` for every
function `f` that is convex on `(0, ∞)` and tends to `0` at `+∞` (such an `f` is nonincreasing and
nonnegative on `(0, ∞)`). -/
theorem lintegral_le_lintegral_of_convexOn {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : μ (Iic 0) = 0) (hν : ν (Iic 0) = 0)
    (h : ∀ T, ∫⁻ t in Iio T, μ (Iic t) ≤ ∫⁻ t in Iio T, ν (Iic t))
    (hconv : ConvexOn ℝ (Ioi 0) f) (hlim : Tendsto f atTop (𝓝 0)) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂μ ≤ ∫⁻ t, ENNReal.ofReal (f t) ∂ν := by
  set g : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (-derivWithin f (Ioi v) v)
  have hg : Measurable g := by fun_prop
  have hcdf (κ : Measure ℝ) : Measurable fun v ↦ κ (Iic v) :=
    Monotone.measurable fun _ _ hvw ↦ measure_mono (Iic_subset_Iic.mpr hvw)
  rw [hconv.lintegral_ofReal_eq_lintegral_neg_derivWithin_mul_measure_Iic hlim hμ,
    hconv.lintegral_ofReal_eq_lintegral_neg_derivWithin_mul_measure_Iic hlim hν,
    lintegral_mul_eq_lintegral_setLIntegral_ofReal_le _ hg.aemeasurable (hcdf μ).aemeasurable,
    lintegral_mul_eq_lintegral_setLIntegral_ofReal_le _ hg.aemeasurable (hcdf ν).aemeasurable]
  refine lintegral_mono fun r ↦ ?_
  -- adding `(-∞, 0]`, where both distribution functions vanish, gives a lower set
  have hadd (κ : Measure ℝ) (hκ : κ (Iic 0) = 0) :
      ∫⁻ v in {v | ENNReal.ofReal r ≤ g v}, κ (Iic v) =
        ∫⁻ v in {v | ENNReal.ofReal r ≤ g v} ∪ Iic 0, κ (Iic v) := by
    refine le_antisymm (lintegral_mono_set subset_union_left) ?_
    have h0 : ∫⁻ v in Iic 0, κ (Iic v) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic
        fun v (hv : v ≤ 0) ↦ measure_mono_null (Iic_subset_Iic.mpr hv) hκ, lintegral_zero]
    exact (lintegral_union_le (μ := volume) _ _ _).trans (by rw [h0, add_zero])
  rw [hadd μ hμ, hadd ν hν]
  refine setLIntegral_le_setLIntegral_of_isLowerSet h fun x y hyx hx ↦ ?_
  rcases le_or_gt y 0 with hy | hy
  · exact Or.inr hy
  have hx0 : 0 < x := hy.trans_le hyx
  have hxS : ENNReal.ofReal r ≤ g x := hx.resolve_right (not_le.mpr hx0)
  have hmono := hconv.monotoneOn_rightDeriv (by rwa [interior_Ioi]) (by rwa [interior_Ioi]) hyx
  exact Or.inl (hxS.trans (ENNReal.ofReal_le_ofReal (neg_le_neg hmono)))

end Convex

section Convolution

/-- **The integrated order is preserved by multiplicative convolution.** If
`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`, then the same holds for
`μ ∗ₘ ρ` and `ν ∗ₘ ρ`, for every measure `ρ` carried by `(0, ∞)`. -/
theorem setLIntegral_Iio_mconv_le {μ ν ρ : Measure ℝ} [SFinite μ] [SFinite ν] [SFinite ρ]
    (hρ : ρ (Iic 0) = 0) (h : ∀ T, ∫⁻ t in Iio T, μ (Iic t) ≤ ∫⁻ t in Iio T, ν (Iic t))
    (T : ℝ) : ∫⁻ t in Iio T, (μ ∗ₘ ρ) (Iic t) ≤ ∫⁻ t in Iio T, (ν ∗ₘ ρ) (Iic t) := by
  -- in hinge form, `∫ (T - z)₊ d(κ ∗ₘ ρ)(z) = ∫∫ (T - x y)₊ dκ(x) dρ(y)`
  have hhinge (κ : Measure ℝ) [SFinite κ] : ∫⁻ t in Iio T, (κ ∗ₘ ρ) (Iic t) =
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (T - x * y) ∂κ ∂ρ := by
    rw [← Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio,
      Measure.lintegral_mconv_symm (by fun_prop)]
  rw [hhinge μ, hhinge ν]
  refine lintegral_mono_ae ?_
  filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hρ).mono fun _ ↦ not_le.mp] with y hy
  -- for `y > 0`, `(T - x y)₊ = y (T / y - x)₊`
  have hscale (κ : Measure ℝ) : ∫⁻ x, ENNReal.ofReal (T - x * y) ∂κ =
      ENNReal.ofReal y * ∫⁻ x, ENNReal.ofReal (T / y - x) ∂κ := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    congr 1 with x
    rw [← ENNReal.ofReal_mul hy.le, mul_sub, mul_div_cancel₀ _ hy.ne', mul_comm y]
  rw [hscale μ, hscale ν, Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio,
    Measure.lintegral_ofReal_sub_eq_setLIntegral_Iio]
  exact mul_le_mul_right (h _) _

/-- The integrated order passes to multiplicative convolutions: if it holds between `μ₁` and `ν₁`
and between `μ₂` and `ν₂`, with `μ₂` and `ν₁` carried by `(0, ∞)`, then it holds between
`μ₁ ∗ₘ μ₂` and `ν₁ ∗ₘ ν₂`. -/
theorem setLIntegral_Iio_mconv_mconv_le {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    [SFinite ν₁] [SFinite ν₂] (hμ₂ : μ₂ (Iic 0) = 0) (hν₁ : ν₁ (Iic 0) = 0)
    (h₁ : ∀ T, ∫⁻ t in Iio T, μ₁ (Iic t) ≤ ∫⁻ t in Iio T, ν₁ (Iic t))
    (h₂ : ∀ T, ∫⁻ t in Iio T, μ₂ (Iic t) ≤ ∫⁻ t in Iio T, ν₂ (Iic t)) (T : ℝ) :
    ∫⁻ t in Iio T, (μ₁ ∗ₘ μ₂) (Iic t) ≤ ∫⁻ t in Iio T, (ν₁ ∗ₘ ν₂) (Iic t) := by
  refine (setLIntegral_Iio_mconv_le hμ₂ h₁ T).trans ?_
  rw [Measure.mconv_comm ν₁ μ₂, Measure.mconv_comm ν₁ ν₂]
  exact setLIntegral_Iio_mconv_le hν₁ h₂ T

end Convolution

end TauCeti
