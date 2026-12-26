/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.GaussWeierstrass
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.Calculus.FDeriv.Uncurry
import TauCeti.Analysis.PDE.HeatKernel.Determinacy
import TauCeti.Analysis.PDE.Parabolic.TychonoffRepresentation
import TauCeti.Analysis.PDE.Parabolic.Widder.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Widder's representation theorem for nonnegative solutions of the heat equation

Functions `u : ℝ → ℝ → ℝ` take the time first, and the heat equation `∂ₜu = ∂ₓ²u` on the line
reads `HasDerivAt (fun s ↦ u s x) (iteratedDeriv 2 (u t) x) t`.

Widder's uniqueness theorem (`TauCeti.PDE.eq_heatCauchyPotential_of_nonneg`) shows that a
nonnegative solution which is continuous up to time `0` is the heat flow of its initial values.
Without continuity at time `0` the initial values may be a measure rather than a function. For
instance the heat kernel `K_t(x)` is a nonnegative solution on `(0, ∞) × ℝ` whose initial values
are the Dirac mass at `0`. Widder's representation theorem says that this is the only thing that
can happen: a nonnegative solution on `(0, T) × ℝ`, `C²` in space with `∂ₓ²u` jointly continuous,
is the Gauss–Weierstrass integral `u(t, x) = ∫ K_t(x - y) dν(y)` of exactly one measure `ν` on `ℝ`
for which `y ↦ exp(-c y²)` is integrable for every `c > 1 / (4T)`.

## The argument

For `0 < s < T` the slice `u(s, ·)` is continuous, so the uniqueness theorem applied to
`u(s + ·, ·)` writes `u(t, ·)` as the heat flow of `u(s, ·)` for `s ≤ t < T`
(`TauCeti.PDE.eq_heatCauchyPotential_sub_of_nonneg`).

Fix `c` with `4cT > 1`. The finite measures `ρ_s = exp(-c y²) u(s, y) dy` have, for small `s`,
mass at most `(4πt₀)^(1/2) u(t₀, 0)` and tails `ρ_s(|y| > n) ≤ (4πt₀)^(1/2) u(t₀, 0) exp(-η n²)` for
fixed `t₀ < T` and `η > 0`, because `exp(-c y²)` is dominated by `exp(-η y²) K_{t₀ - s}(y)` up to
a constant and `∫ K_{t₀ - s}(y) u(s, y) dy = u(t₀, 0)`. By Prokhorov's theorem they lie in a
compact set of finite measures, so they have a cluster point `ρ` as `s → 0⁺`. For `4ct < 1` the
function `y ↦ K_t(x - y) exp(c y²)` is bounded and continuous, and its integral against `ρ_s` is
`u(t + s, x)`, which tends to `u(t, x)`. Hence `ν = exp(c y²) ρ` represents `u` for `4ct < 1`.

Measures of Gaussian growth are determined by one slice of their Gauss–Weierstrass integral
(`MeasureTheory.Measure.ext_of_gaussWeierstrass_eq`), so the measures obtained for different `c`
coincide; letting `c` decrease to `1 / (4T)` covers every time `t < T`, and the same fact gives
uniqueness.

## Main declarations

All declarations are in the `TauCeti.PDE` namespace.

* `eq_heatCauchyPotential_sub_of_nonneg`: a nonnegative solution is the heat flow of each of its
  earlier slices.
* `existsUnique_eq_gaussWeierstrass_of_nonneg`: **Widder's representation theorem**.
* `existsUnique_eq_gaussWeierstrass_Ioi_of_nonneg`: the representation theorem on `(0, ∞) × ℝ`.
* `contDiffOn_uncurry_of_hasDerivAt_iteratedDeriv_two_of_nonneg`: nonnegative solutions are smooth.

## References

* D. V. Widder, *Positive temperatures on an infinite rod*, Trans. Amer. Math. Soc. 55
  (1944), 85–95.
* N. Eldredge and L. Saloff-Coste, *Widder's representation theorem for symmetric local Dirichlet
  spaces*, arXiv:1204.1926, introduction.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Real Set Topology
open scoped ContDiff

variable {u : ℝ → ℝ → ℝ} {c s t T : ℝ}

/-- Shifting time by `s > 0` maps `[0, T - s)` into `(0, T)`. -/
private theorem add_mem_Ioo (hs : 0 < s) {r : ℝ} (hr : r ∈ Ico 0 (T - s)) : s + r ∈ Ioo 0 T :=
  ⟨add_pos_of_pos_of_nonneg hs hr.1, lt_sub_iff_add_lt'.mp hr.2⟩

section Slices

/-! ### Representation from a later slice -/

variable
    (hcd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hheat : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (Ioo 0 T ×ˢ univ))
    (hnn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ u r y)

include hcd hheat hreg in
private theorem continuousOn_shift (hs : 0 < s) :
    ContinuousOn (Function.uncurry fun r y ↦ u (s + r) y) (Ico 0 (T - s) ×ˢ univ) :=
  (continuousOn_uncurry_of_hasDerivAt isOpen_Ioo
    (fun _ hr y _ ↦ (hcd hr y).continuousAt.continuousWithinAt) (fun _ hr y _ ↦ hheat hr y)
    hreg).comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
    fun _ hp ↦ ⟨add_mem_Ioo hs hp.1, mem_univ _⟩

include hheat in
private theorem hasDerivAt_shift (hs : 0 < s) {r : ℝ} (hr : r ∈ Ioo 0 (T - s)) (y : ℝ) :
    HasDerivAt (fun q ↦ u (s + q) y) (iteratedDeriv 2 (u (s + r)) y) r :=
  (hheat (add_mem_Ioo hs (Ioo_subset_Ico_self hr)) y).comp_const_add s r

include hreg in
private theorem continuousOn_iteratedDeriv_shift (hs : 0 < s) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u (s + p.1)) p.2) (Ioo 0 (T - s) ×ˢ univ) :=
  hreg.comp (f := fun p : ℝ × ℝ ↦ (s + p.1, p.2))
    ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
    fun _ hp ↦ ⟨add_mem_Ioo hs (Ioo_subset_Ico_self hp.1), mem_univ _⟩

include hcd hheat hreg hnn in
/-- **A nonnegative solution is the heat flow of each earlier slice.** Let `u` be a nonnegative
solution of `∂ₜu = ∂ₓ²u` on `(0, T) × ℝ` which is `C²` in space with `∂ₓ²u` jointly continuous.
Then `u(t, ·)` is the heat flow of `u(s, ·)` over the time `t - s` whenever
`0 < s ≤ t < T`. No assumption is made at time `0`. -/
theorem eq_heatCauchyPotential_sub_of_nonneg (hs : 0 < s) (hst : s ≤ t) (ht : t < T) (x : ℝ) :
    u t x = heatCauchyPotential (u s) (t - s) x := by
  have h := eq_heatCauchyPotential_of_nonneg (u := fun r y ↦ u (s + r) y) (T := T - s)
    (continuousOn_shift hcd hheat hreg hs)
    (fun _ hr y ↦ hcd (add_mem_Ioo hs (Ioo_subset_Ico_self hr)) y)
    (fun _ hr y ↦ hasDerivAt_shift hheat hs hr y) (continuousOn_iteratedDeriv_shift hreg hs)
    (fun _ hr y ↦ hnn (add_mem_Ioo hs (Ioo_subset_Ico_self hr)) y)
    (t := t - s) ⟨sub_nonneg.2 hst, sub_lt_sub_right ht s⟩ x
  simpa only [add_zero, add_sub_cancel] using h

include hcd hheat hreg hnn in
/-- The slices of a nonnegative solution have Gaussian growth: `exp(-c y²) u(s, y)` is integrable
when `4c(T - s) > 1`. -/
private theorem integrable_exp_mul_slice (hs : s ∈ Ioo 0 T) (hc : 1 < 4 * c * (T - s)) :
    Integrable fun y ↦ exp (-c * y ^ 2) * u s y := by
  simpa only [add_zero] using integrable_exp_neg_mul_sq_mul_of_nonneg
    (u := fun r y ↦ u (s + r) y) (T := T - s) (continuousOn_shift hcd hheat hreg hs.1)
    (fun _ hr y ↦ hcd (add_mem_Ioo hs.1 (Ioo_subset_Ico_self hr)) y)
    (fun _ hr y ↦ (hasDerivAt_shift hheat hs.1 hr y).differentiableAt)
    (fun _ hr y ↦ (hasDerivAt_shift hheat hs.1 hr y).deriv.ge)
    (fun _ hr y ↦ hnn (add_mem_Ioo hs.1 (Ioo_subset_Ico_self hr)) y) (sub_pos.2 hs.2) hc

include hcd hheat hreg hnn in
/-- The heat integral of a slice of a nonnegative solution over a later time converges. -/
private theorem integrable_heatKernel_mul_slice (hs : 0 < s) (hst : s < t) (ht : t < T)
    (x : ℝ) : Integrable fun y ↦ heatKernel (t - s) (x - y) * u s y := by
  simpa only [add_zero, sub_zero] using (integrable_and_heatCauchyPotential_le_of_nonneg
    (u := fun r y ↦ u (s + r) y) (T := T - s) (continuousOn_shift hcd hheat hreg hs)
    (fun _ hr y ↦ hcd (add_mem_Ioo hs (Ioo_subset_Ico_self hr)) y)
    (fun _ hr y ↦ (hasDerivAt_shift hheat hs hr y).differentiableAt)
    (fun _ hr y ↦ (hasDerivAt_shift hheat hs hr y).deriv.ge)
    (fun _ hr y ↦ hnn (add_mem_Ioo hs (Ioo_subset_Ico_self hr)) y) le_rfl (sub_pos.2 hst)
    (sub_lt_sub_right ht s) x).1

end Slices

/-! ### The weighted slices as finite measures -/

open scoped Classical in
/-- The weighted slice `exp(-c y²) u(s, y) dy` as a finite measure, or `0` if
`exp(-c y²) u(s, y)` is not integrable. -/
private def weightedSlice (u : ℝ → ℝ → ℝ) (c s : ℝ) : FiniteMeasure ℝ :=
  if h : Integrable fun y ↦ exp (-c * y ^ 2) * u s y then
    ⟨volume.withDensity fun y ↦ ENNReal.ofReal (exp (-c * y ^ 2) * u s y),
      isFiniteMeasure_withDensity_ofReal h.2⟩
  else 0

private theorem toMeasure_weightedSlice (h : Integrable fun y ↦ exp (-c * y ^ 2) * u s y) :
    (weightedSlice u c s : Measure ℝ) =
      volume.withDensity fun y ↦ ENNReal.ofReal (exp (-c * y ^ 2) * u s y) := by
  simp only [weightedSlice, h, ↓reduceDIte, FiniteMeasure.toMeasure_mk]

private theorem integral_weightedSlice (h : Integrable fun y ↦ exp (-c * y ^ 2) * u s y)
    (hnn : ∀ y, 0 ≤ u s y) (f : ℝ → ℝ) :
    ∫ y, f y ∂(weightedSlice u c s : Measure ℝ) = ∫ y, exp (-c * y ^ 2) * u s y * f y := by
  rw [toMeasure_weightedSlice h, TauCeti.MeasureTheory.integral_withDensity_ofReal
    h.1.aemeasurable (ae_of_all _ fun y ↦ mul_nonneg (exp_pos _).le (hnn y))]
  simp only [smul_eq_mul]

/-! ### Representation for a fixed Gaussian rate -/

/-- Splitting a Gaussian weight under the heat kernel: for `0 < r ≤ t₀` and `4 c₁ r ≥ 1`,
`exp(-c y²) ≤ exp(-(c - c₁) y²) (4πt₀)^(1/2) K_r(y)`. -/
private theorem exp_neg_mul_sq_le_mul_heatKernel_of_le {c₁ r t₀ : ℝ} (hr : 0 < r)
    (hrt₀ : r ≤ t₀) (hc₁ : 1 ≤ 4 * c₁ * r) (y : ℝ) :
    exp (-c * y ^ 2) ≤
      exp (-(c - c₁) * y ^ 2) * ((4 * π * t₀) ^ ((1 : ℝ) / 2) * heatKernel r y) := by
  have h1 : exp (-c * y ^ 2) = exp (-(c - c₁) * y ^ 2) * exp (-c₁ * y ^ 2) := by
    rw [← exp_add]; ring_nf
  rw [h1]
  refine mul_le_mul_of_nonneg_left ((exp_neg_mul_sq_le_mul_heatKernel_real hr hc₁ y).trans
    (mul_le_mul_of_nonneg_right ?_ (heatKernel_pos hr y).le)) (exp_pos _).le
  exact rpow_le_rpow (by nlinarith [pi_pos]) (by nlinarith [pi_pos]) (by norm_num)

section Rate

variable
    (hcd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hheat : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (Ioo 0 T ×ˢ univ))
    (hnn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ u r y)

include hcd hheat hreg hnn in
/-- **Tightness of the weighted slices.** Let `0 < s < t₀ < T`, `4 c₁ (t₀ - s) ≥ 1` and
`4c(T - s) > 1`. On a set `A` where `exp(-(c - c₁) y²) ≤ b`, the weighted slice
`exp(-c y²) u(s, y) dy` has mass at most `b (4πt₀)^(1/2) u(t₀, 0)`. -/
private theorem weightedSlice_apply_le {c₁ t₀ : ℝ} (hs : 0 < s) (hst₀ : s < t₀) (ht₀T : t₀ < T)
    (hc₁ : 1 ≤ 4 * c₁ * (t₀ - s)) (hcT : 1 < 4 * c * (T - s)) {A : Set ℝ}
    (hA : MeasurableSet A) {b : ℝ} (hb₀ : 0 ≤ b) (hb : ∀ y ∈ A, exp (-(c - c₁) * y ^ 2) ≤ b) :
    (weightedSlice u c s : Measure ℝ) A ≤
      ENNReal.ofReal (b * ((4 * π * t₀) ^ ((1 : ℝ) / 2) * u t₀ 0)) := by
  have hsT : s ∈ Ioo 0 T := ⟨hs, hst₀.trans ht₀T⟩
  have hr : 0 < t₀ - s := sub_pos.2 hst₀
  have hint := integrable_exp_mul_slice hcd hheat hreg hnn hsT hcT
  have hK := integrable_heatKernel_mul_slice hcd hheat hreg hnn hs hst₀ ht₀T 0
  have hrep := eq_heatCauchyPotential_sub_of_nonneg hcd hheat hreg hnn hs hst₀.le ht₀T 0
  rw [heatCauchyPotential_eq_integral _ hr] at hrep
  simp only [smul_eq_mul, zero_sub, heatKernel_neg] at hrep hK
  set P := (4 * π * t₀) ^ ((1 : ℝ) / 2)
  have hP : 0 ≤ P := rpow_nonneg (by nlinarith [pi_pos]) _
  have hpt (y : ℝ) (hy : y ∈ A) :
      exp (-c * y ^ 2) * u s y ≤ b * P * (heatKernel (t₀ - s) y * u s y) := by
    calc exp (-c * y ^ 2) * u s y
        ≤ exp (-(c - c₁) * y ^ 2) * (P * heatKernel (t₀ - s) y) * u s y :=
          mul_le_mul_of_nonneg_right
            (exp_neg_mul_sq_le_mul_heatKernel_of_le hr (by linarith) hc₁ y) (hnn hsT y)
      _ ≤ b * (P * heatKernel (t₀ - s) y) * u s y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb y hy)
            (mul_nonneg hP (heatKernel_pos hr y).le)) (hnn hsT y)
      _ = b * P * (heatKernel (t₀ - s) y * u s y) := by ring
  calc (weightedSlice u c s : Measure ℝ) A
      = ∫⁻ y in A, ENNReal.ofReal (exp (-c * y ^ 2) * u s y) := by
        rw [toMeasure_weightedSlice hint, withDensity_apply _ hA]
    _ ≤ ∫⁻ y in A, ENNReal.ofReal (b * P * (heatKernel (t₀ - s) y * u s y)) :=
        setLIntegral_mono' hA fun y hy ↦ ENNReal.ofReal_le_ofReal (hpt y hy)
    _ ≤ ∫⁻ y, ENNReal.ofReal (b * P * (heatKernel (t₀ - s) y * u s y)) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, b * P * (heatKernel (t₀ - s) y * u s y)) :=
        (ofReal_integral_eq_lintegral_ofReal (hK.const_mul _) (ae_of_all _ fun y ↦
          mul_nonneg (mul_nonneg hb₀ hP)
            (mul_nonneg (heatKernel_pos hr _).le (hnn hsT y)))).symm
    _ = ENNReal.ofReal (b * (P * u t₀ 0)) := by
        rw [integral_const_mul, ← hrep, mul_assoc]

include hcd hheat hreg hnn in
/-- The bounds of `weightedSlice_apply_le` on the whole line and on the complements of the
intervals `[-n, n]`: with `η = c - c₁ ≥ 0` and `M = (4πt₀)^(1/2) u(t₀, 0)`, the weighted slice has
mass at most `M` and gives mass at most `exp(-η n²) M` to `{|y| > n}`. -/
private theorem mass_le_and_compl_Icc_le_weightedSlice {c₁ t₀ : ℝ} (hs : 0 < s) (hst₀ : s < t₀)
    (ht₀T : t₀ < T) (hc₁ : 1 ≤ 4 * c₁ * (t₀ - s)) (hcT : 1 < 4 * c * (T - s))
    (hη : 0 ≤ c - c₁) :
    (weightedSlice u c s).mass ≤ ((4 * π * t₀) ^ ((1 : ℝ) / 2) * u t₀ 0).toNNReal ∧
      ∀ n : ℕ, weightedSlice u c s (Icc (-(n : ℝ)) n)ᶜ ≤
        (exp (-(c - c₁) * (n : ℝ) ^ 2) * ((4 * π * t₀) ^ ((1 : ℝ) / 2) * u t₀ 0)).toNNReal := by
  have hbound := fun {A : Set ℝ} (hA : MeasurableSet A) {b : ℝ} ↦
    weightedSlice_apply_le hcd hheat hreg hnn hs hst₀ ht₀T hc₁ hcT hA (b := b)
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.ofNNReal_toNNReal]
    refine (hbound MeasurableSet.univ zero_le_one fun y _ ↦ exp_le_one_iff.2 ?_).trans_eq
      (by rw [one_mul])
    nlinarith [sq_nonneg y]
  · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.ofNNReal_toNNReal]
    refine hbound measurableSet_Icc.compl (exp_pos _).le fun y hy ↦ exp_le_exp.2 ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hy2 : (n : ℝ) ^ 2 ≤ y ^ 2 := by
      rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h | h <;> nlinarith
    nlinarith

include hcd hheat hreg hnn in
/-- **Compactness of the weighted slices.** If `c > 0` and `4cT > 1`, there is `δ > 0` with
`4c(T - δ) > 1` such that the weighted slices `exp(-c y²) u(s, y) dy` have a cluster point among
the finite measures as `s → 0` in `(0, δ)`. -/
private theorem exists_clusterPt_weightedSlice (hc₀ : 0 < c) (hc : 1 < 4 * c * T) :
    ∃ δ > 0, 1 < 4 * c * (T - δ) ∧
      ∃ ρ : FiniteMeasure ℝ, ClusterPt ρ (map (weightedSlice u c) (𝓝[Ioo 0 δ] 0)) := by
  have hτT : 1 / (4 * c) < T := by rw [div_lt_iff₀ (by positivity)]; linarith
  -- Times `1 / (4c) < ε < t₀ < T`; the slices are taken at `s < δ = t₀ - ε`.
  obtain ⟨ε, hτε, hεT⟩ := exists_between hτT
  obtain ⟨t₀, hεt₀, ht₀T⟩ := exists_between hεT
  have hε : 0 < ε := (by positivity : (0 : ℝ) < 1 / (4 * c)).trans hτε
  have hcε {r : ℝ} (hr : ε ≤ r) : 1 < 4 * c * r := by
    have := (div_lt_iff₀ (by positivity)).1 hτε
    nlinarith
  have hc₁ {r : ℝ} (hr : ε ≤ r) : 1 ≤ 4 * (1 / (4 * ε)) * r := by
    rw [show 4 * (1 / (4 * ε)) * r = r / ε by field_simp]
    exact (one_le_div hε).2 hr
  set η := c - 1 / (4 * ε)
  have hη : 0 < η := by
    have := hcε le_rfl
    have : 1 / (4 * ε) < c := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  set M := (4 * π * t₀) ^ ((1 : ℝ) / 2) * u t₀ 0
  have hu : Tendsto (fun n : ℕ ↦ (exp (-η * (n : ℝ) ^ 2) * M).toNNReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ -η * (n : ℝ) ^ 2) atTop atBot :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg
        (neg_lt_zero.2 hη)
    have h2 := (tendsto_exp_atBot.comp h1).mul_const M
    rw [zero_mul] at h2
    have h3 := (continuous_real_toNNReal.tendsto 0).comp h2
    rwa [Real.toNNReal_zero] at h3
  -- Prokhorov: measures of mass at most `M` with Gaussian tails form a compact set.
  have hS := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    (K := fun n : ℕ ↦ Icc (-(n : ℝ)) n) M.toNNReal hu (fun _ ↦ isCompact_Icc)
    (Or.inl inferInstance)
  have hmem (s : ℝ) (hs : s ∈ Ioo 0 (t₀ - ε)) : weightedSlice u c s ∈
      {μ : FiniteMeasure ℝ | μ.mass ≤ M.toNNReal ∧
        ∀ n : ℕ, μ (Icc (-(n : ℝ)) n)ᶜ ≤ (exp (-η * (n : ℝ) ^ 2) * M).toNNReal} :=
    mass_le_and_compl_Icc_le_weightedSlice hcd hheat hreg hnn hs.1 (by linarith [hs.2])
      ht₀T (hc₁ (by linarith [hs.2])) (hcε (by linarith [hs.2])) hη.le
  have hδ : 0 < t₀ - ε := sub_pos.2 hεt₀
  have := left_nhdsWithin_Ioo_neBot hδ
  obtain ⟨ρ, -, hρ⟩ := hS (f := map (weightedSlice u c) (𝓝[Ioo 0 (t₀ - ε)] 0))
    (le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin hmem)))
  exact ⟨t₀ - ε, hδ, hcε (by linarith), ρ, hρ⟩

include hcd hheat hreg hnn in
/-- Tested against `y ↦ K_t(x - y) exp(c y²)`, the weighted slice at time `s` gives
`u(t + s, x)`. -/
private theorem integral_heatKernel_sub_mul_exp_weightedSlice (hs : 0 < s) (ht : 0 < t)
    (hts : t + s < T) (hcT : 1 < 4 * c * (T - s)) (x : ℝ) :
    ∫ y, heatKernel t (x - y) * exp (c * y ^ 2) ∂(weightedSlice u c s : Measure ℝ) =
      u (t + s) x := by
  have hsT : s ∈ Ioo 0 T := ⟨hs, by linarith⟩
  have hint := integrable_exp_mul_slice hcd hheat hreg hnn hsT hcT
  have hrep := eq_heatCauchyPotential_sub_of_nonneg hcd hheat hreg hnn hs
    (le_add_of_nonneg_left ht.le) hts x
  rw [add_sub_cancel_right, heatCauchyPotential_eq_integral _ ht] at hrep
  rw [integral_weightedSlice hint (hnn hsT), hrep]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  linear_combination (heatKernel t (x - y) * u s y) * exp_mul_sq_mul_exp_neg_mul_sq c y

include hcd hheat hreg hnn in
/-- **Representation for a fixed Gaussian rate.** If `4cT > 1`, a nonnegative solution on
`(0, T) × ℝ` is the Gauss–Weierstrass integral of a measure `ν` with `exp(-c y²)` integrable, at
all times `t > 0` with `4ct < 1`. -/
private theorem exists_eq_gaussWeierstrass_of_one_lt (hT : 0 < T) (hc : 1 < 4 * c * T) :
    ∃ ν : Measure ℝ, Integrable (fun y ↦ exp (-c * y ^ 2)) ν ∧
      ∀ ⦃t⦄, 0 < t → 4 * c * t < 1 → ∀ x, u t x = gaussWeierstrass ν t x := by
  have hc₀ : 0 < c := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hT.le]
  obtain ⟨δ, hδ, hcδ, ρ, hρ⟩ := exists_clusterPt_weightedSlice hcd hheat hreg hnn hc₀ hc
  -- The candidate is `ν = exp(c y²) ρ`.
  have hw : AEMeasurable (fun y : ℝ ↦ exp (c * y ^ 2)) ρ := by fun_prop
  have hw₀ : 0 ≤ᵐ[(ρ : Measure ℝ)] fun y : ℝ ↦ exp (c * y ^ 2) := ae_of_all _ fun _ ↦ (exp_pos _).le
  refine ⟨(ρ : Measure ℝ).withDensity fun y ↦ ENNReal.ofReal (exp (c * y ^ 2)), ?_, ?_⟩
  · rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hw hw₀]
    simpa only [smul_eq_mul, exp_mul_sq_mul_exp_neg_mul_sq] using integrable_const (1 : ℝ)
  intro t ht hct x
  have htδ : t < T - δ := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * c)]
  -- Integration against `y ↦ K_t(x - y) exp(c y²)` is continuous on finite measures.
  set G := fun μ : FiniteMeasure ℝ ↦ ∫ y, heatKernel t (x - y) * exp (c * y ^ 2) ∂(μ : Measure ℝ)
  have hG : Continuous G := FiniteMeasure.continuous_integral_of_continuous_of_norm_le _
    ((continuous_heatKernel_sub t x).mul (by fun_prop))
    (norm_heatKernel_sub_mul_exp_le_real ht hct x)
  -- Along the slices, `G` takes the values `u(t + s, x)`, which tend to `u(t, x)`.
  have hlim : Tendsto (fun s ↦ G (weightedSlice u c s)) (𝓝[Ioo 0 δ] 0) (𝓝 (u t x)) := by
    have hcu : ContinuousAt (Function.uncurry u) (t, x) :=
      (continuousOn_uncurry_of_hasDerivAt isOpen_Ioo
        (fun _ hr y _ ↦ (hcd hr y).continuousAt.continuousWithinAt) (fun _ hr y _ ↦ hheat hr y)
        hreg).continuousAt
        (prod_mem_nhds (Ioo_mem_nhds ht (by linarith)) univ_mem)
    have hpath : Tendsto (fun s : ℝ ↦ (t + s, x)) (𝓝 0) (𝓝 (t, x)) := by
      simpa using ((continuous_const.add continuous_id).prodMk continuous_const).tendsto (0 : ℝ)
    refine ((hcu.tendsto.comp hpath).mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hcT : 1 < 4 * c * (T - s) := by
      nlinarith [mul_lt_mul_of_pos_left (by linarith [hs.2] : T - δ < T - s)
        (by positivity : (0 : ℝ) < 4 * c)]
    exact (integral_heatKernel_sub_mul_exp_weightedSlice hcd hheat hreg hnn hs.1 ht
      (by linarith [hs.2]) hcT x).symm
  have hcl : ClusterPt (G ρ) (𝓝 (u t x)) :=
    (hρ.map hG.continuousAt tendsto_map).mono (by rw [map_map]; exact hlim)
  rw [← eq_of_nhds_neBot hcl.neBot, gaussWeierstrass_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hw hw₀]
  simp only [G, smul_eq_mul, mul_comm]

end Rate

/-- Two measures of Gaussian growth whose Gauss–Weierstrass integrals both equal `u` at all small
times are equal. -/
private theorem eq_of_forall_eq_gaussWeierstrass {c' : ℝ} {ν ν' : Measure ℝ}
    (hν : Integrable (fun y ↦ exp (-c * y ^ 2)) ν)
    (hν' : Integrable (fun y ↦ exp (-c' * y ^ 2)) ν')
    (h : ∀ ⦃t⦄, 0 < t → 4 * c * t < 1 → ∀ x, u t x = gaussWeierstrass ν t x)
    (h' : ∀ ⦃t⦄, 0 < t → 4 * c' * t < 1 → ∀ x, u t x = gaussWeierstrass ν' t x) : ν = ν' := by
  set d := max c c'
  set t := 1 / (4 * (|d| + 1)) with ht_def
  have ht : 0 < t := by positivity
  have hdt : 4 * d * t < 1 := by
    have : 4 * d * t = d / (|d| + 1) := by rw [ht_def]; field_simp
    rw [this, div_lt_one (by positivity)]
    linarith [le_abs_self d]
  have hct : 4 * c * t < 1 :=
    lt_of_le_of_lt (by gcongr; exact le_max_left c c') hdt
  have hc't : 4 * c' * t < 1 :=
    lt_of_le_of_lt (by gcongr; exact le_max_right c c') hdt
  have hmono {a : ℝ} {μ : Measure ℝ} (ha : a ≤ d) (hμ : Integrable (fun y ↦ exp (-a * y ^ 2)) μ) :
      Integrable (fun y : ℝ ↦ exp (-d * ‖y‖ ^ 2)) μ := by
    refine hμ.mono (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    simp only [Real.norm_eq_abs, sq_abs, abs_exp]
    exact exp_le_exp.2 (by nlinarith [sq_nonneg y])
  exact Measure.ext_of_gaussWeierstrass_eq ht hdt (hmono (le_max_left c c') hν)
    (hmono (le_max_right c c') hν')
    (Eventually.of_forall fun x ↦ (h ht hct x).symm.trans (h' ht hc't x))

/-- For `0 < t < T` there is a Gaussian rate `c` with `4cT > 1` and `4ct < 1`. -/
private theorem exists_one_lt_and_lt_one (ht : t ∈ Ioo 0 T) :
    ∃ c, 1 < 4 * c * T ∧ 4 * c * t < 1 := by
  obtain ⟨r, htr, hrT⟩ := exists_between ht.2
  have hr : 0 < r := ht.1.trans htr
  have h (q : ℝ) : 4 * (1 / (4 * r)) * q = q / r := by field_simp
  exact ⟨1 / (4 * r), by rwa [h, one_lt_div hr], by rwa [h, div_lt_one hr]⟩

/-- **Widder's representation theorem.** Let `T > 0` and let `u` be a nonnegative solution of
`∂ₜu = ∂ₓ²u` on `(0, T) × ℝ` which is `C²` in space with `∂ₓ²u` jointly continuous. Then there
is exactly one measure `ν` on `ℝ` such that `y ↦ exp(-c y²)` is `ν`-integrable for every
`c > 1 / (4T)` and `u(t, x) = ∫ K_t(x - y) dν(y)` for `0 < t < T`.

If `u` is jointly `C²` on `(0, T) × ℝ`, the continuity of `∂ₓ²u` is
`ContDiffOn.continuousOn_iteratedDerivWithin_prod_right`. Conversely, for every such `ν` the
integral is a nonnegative smooth solution on `(0, T) × ℝ`: apply `TauCeti.gaussWeierstrass_nonneg`,
`TauCeti.contDiffOn_gaussWeierstrass` and `TauCeti.hasDerivAt_gaussWeierstrass` with a rate `c`
satisfying `1 < 4cT` and `4ct < 1`. -/
theorem existsUnique_eq_gaussWeierstrass_of_nonneg
    (hcd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hheat : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (Ioo 0 T ×ˢ univ))
    (hnn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ u r y) (hT : 0 < T) :
    ∃! ν : Measure ℝ, (∀ c, 1 < 4 * c * T → Integrable (fun y ↦ exp (-c * y ^ 2)) ν) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, u t x = gaussWeierstrass ν t x := by
  have hc₀ : 1 < 4 * (1 / (2 * T)) * T := by
    have : 4 * (1 / (2 * T)) * T = 2 := by field_simp; ring
    rw [this]; norm_num
  obtain ⟨ν, hνi, hνr⟩ :=
    exists_eq_gaussWeierstrass_of_one_lt hcd hheat hreg hnn hT hc₀
  -- The measure does not depend on the Gaussian rate used to construct it.
  have hkey (c : ℝ) (hc : 1 < 4 * c * T) :
      Integrable (fun y ↦ exp (-c * y ^ 2)) ν ∧
        ∀ ⦃t⦄, 0 < t → 4 * c * t < 1 → ∀ x, u t x = gaussWeierstrass ν t x := by
    obtain ⟨ν', hν'i, hν'r⟩ :=
      exists_eq_gaussWeierstrass_of_one_lt hcd hheat hreg hnn hT hc
    obtain rfl := eq_of_forall_eq_gaussWeierstrass hν'i hνi hν'r hνr
    exact ⟨hν'i, hν'r⟩
  refine ⟨ν, ⟨fun c hc ↦ (hkey c hc).1, fun t ht x ↦ ?_⟩, ?_⟩
  · obtain ⟨c, hcT, hct⟩ := exists_one_lt_and_lt_one ht
    exact (hkey c hcT).2 ht.1 hct x
  · rintro ν' ⟨hν'i, hν'r⟩
    refine eq_of_forall_eq_gaussWeierstrass (hν'i _ hc₀) hνi (fun t ht hct x ↦ hν'r t ⟨ht, ?_⟩ x)
      hνr
    have : 4 * (1 / (2 * T)) * t = 2 * t / T := by field_simp; ring
    rw [this, div_lt_one hT] at hct
    linarith

/-- **Widder's representation theorem on `(0, ∞)`.** Let `u` be a nonnegative solution of
`∂ₜu = ∂ₓ²u` on `(0, ∞) × ℝ` which is `C²` in space with `∂ₓ²u` jointly continuous. Then there is
exactly one measure `ν` on `ℝ` such that `y ↦ exp(-c y²)` is `ν`-integrable for every `c > 0` and
`u(t, x) = ∫ K_t(x - y) dν(y)` for all `t > 0`. -/
theorem existsUnique_eq_gaussWeierstrass_Ioi_of_nonneg
    (hcd : ∀ ⦃r⦄, r ∈ Ioi 0 → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hheat : ∀ ⦃r⦄, r ∈ Ioi 0 → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (Ioi 0 ×ˢ univ))
    (hnn : ∀ ⦃r⦄, r ∈ Ioi 0 → ∀ y, 0 ≤ u r y) :
    ∃! ν : Measure ℝ, (∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) ν) ∧
      ∀ t > 0, ∀ x, u t x = gaussWeierstrass ν t x := by
  have hW {T : ℝ} (hT : 0 < T) := existsUnique_eq_gaussWeierstrass_of_nonneg (u := u) (T := T)
    (fun _ hr ↦ hcd hr.1) (fun _ hr ↦ hheat hr.1)
    (hreg.mono (prod_mono_left Ioo_subset_Ioi_self)) (fun _ hr ↦ hnn hr.1) hT
  obtain ⟨ν, ⟨-, -⟩, huniq⟩ := hW one_pos
  -- By uniqueness on `(0, 1)`, the measure representing `u` on `(0, T)` does not depend on `T ≥ 1`.
  have hkey {T : ℝ} (hT : 1 ≤ T) : (∀ c, 1 < 4 * c * T → Integrable (fun y ↦ exp (-c * y ^ 2)) ν) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, u t x = gaussWeierstrass ν t x := by
    obtain ⟨ν', hν', -⟩ := hW (one_pos.trans_le hT)
    obtain rfl := huniq ν' ⟨fun c hc ↦ hν'.1 c (by nlinarith),
      fun t ht ↦ hν'.2 t ⟨ht.1, ht.2.trans_le hT⟩⟩
    exact hν'
  refine ⟨ν, ⟨fun c hc ↦ ?_, fun t ht ↦ ?_⟩, fun ν' hν' ↦ huniq ν'
    ⟨fun c hc ↦ hν'.1 c (by linarith), fun t ht ↦ hν'.2 t ht.1⟩⟩
  · refine (hkey (le_max_left 1 (1 / c))).1 c ?_
    have h : 1 ≤ c * max 1 (1 / c) := by
      rw [← div_le_iff₀' hc]
      exact le_max_right _ _
    linarith
  · exact (hkey (le_add_of_nonneg_left (le_of_lt ht))).2 t ⟨ht, lt_add_one t⟩

/-- **Nonnegative solutions of the heat equation are smooth.** Let `J` be an open set of times and
let `u` be a nonnegative solution of `∂ₜu = ∂ₓ²u` on `J × ℝ` which is `C²` in space with `∂ₓ²u`
jointly continuous. Then `u` is jointly smooth on `J × ℝ`. -/
theorem contDiffOn_uncurry_of_hasDerivAt_iteratedDeriv_two_of_nonneg {J : Set ℝ} (hJ : IsOpen J)
    (hcd : ∀ ⦃r⦄, r ∈ J → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hheat : ∀ ⦃r⦄, r ∈ J → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hreg : ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) (J ×ˢ univ))
    (hnn : ∀ ⦃r⦄, r ∈ J → ∀ y, 0 ≤ u r y) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨htJ, -⟩
  obtain ⟨a, b, ⟨hat, htb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hJ.mem_nhds htJ)
  -- Start the clock at time `a`, and represent the solution on `(0, b - a)`.
  have hmem {r : ℝ} (hr : r ∈ Ioo 0 (b - a)) : a + r ∈ J :=
    hab ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨ν, ⟨hνi, hνr⟩, -⟩ := existsUnique_eq_gaussWeierstrass_of_nonneg
    (u := fun r ↦ u (a + r)) (T := b - a) (fun _ hr ↦ hcd (hmem hr))
    (fun _ hr y ↦ (hheat (hmem hr) y).comp_const_add a _)
    (hreg.comp (f := fun p : ℝ × ℝ ↦ (a + p.1, p.2)) (by fun_prop)
      fun _ hp ↦ ⟨hmem hp.1, mem_univ _⟩)
    (fun _ hr ↦ hnn (hmem hr)) (by linarith)
  have hta : t - a ∈ Ioo 0 (b - a) := ⟨by linarith, by linarith⟩
  obtain ⟨c, hcT, hct⟩ := exists_one_lt_and_lt_one hta
  have hsm : ContDiffAt ℝ ∞ (Function.uncurry (gaussWeierstrass ν)) (t - a, x) :=
    (contDiffOn_gaussWeierstrass (hνi c hcT)).contDiffAt
      (isOpen_setOf_fst_pos_and_mul_fst_lt_one.mem_nhds ⟨hta.1, hct⟩)
  have hshift : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 - a, p.2)) (t, x) := by fun_prop
  refine ((hsm.comp (t, x) hshift).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hat htb) univ_mem] with ⟨r, y⟩ hr
  simpa using hνr (r - a) ⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩ y

end TauCeti.PDE
