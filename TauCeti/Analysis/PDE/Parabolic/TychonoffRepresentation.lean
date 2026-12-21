/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.Parabolic.GaussianBlowUp
import TauCeti.MeasureTheory.Integral.Bochner.Fatou

/-!
# Representation of heat solutions in Tychonoff's class

On the line a solution with `|u(t, x)| ≤ C exp(a x²)` is the heat flow of each earlier
slice over steps of length `τ` with `4aτ < 1` (`TauCeti.PDE.eq_heatCauchyPotential_of_growth`).
The one-sided version `TauCeti.PDE.integrable_and_heatCauchyPotential_le_of_neg_le_mul_exp`
gives both convergence of the integral and a lower bound for a supersolution.
In particular, a nonnegative supersolution dominates the heat flow of any earlier slice,
with no restriction on the length of the step
(`TauCeti.PDE.integrable_and_heatCauchyPotential_le_of_nonneg`).

The argument uses Tychonoff's comparison principle
(`TauCeti.PDE.le_of_deriv_sub_iteratedDeriv_two_le_of_sub_le_mul_exp`) for bounded
truncations of nonnegative initial values. Fatou's lemma then removes the truncation.
For signed data, adding a multiple of `TauCeti.PDE.gaussianHeatSolution` makes the
supersolution nonnegative. The exact integral of this correction lets us subtract it again.

## References

* A. Tychonoff, *Théorèmes d'unicité pour l'équation de la chaleur*, Mat. Sb. 42 (1935),
  199–216.
* D. V. Widder, *Positive temperatures on an infinite rod*, Trans. Amer. Math. Soc. 55
  (1944), 85–95.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped ContDiff Convolution

variable {u : ℝ → ℝ → ℝ} {a C s t T : ℝ}

/-- The heat integral of `exp(a y²)` is the explicit Gaussian solution up to its blow-up
time. The formula also covers decaying Gaussians, for which every positive time is allowed. -/
theorem integral_heatKernel_sub_mul_exp_mul_sq (ht : 0 < t) (hat : 4 * a * t < 1) (x : ℝ) :
    ∫ y, heatKernel t (x - y) * exp (a * y ^ 2) = gaussianHeatSolution a t x := by
  set d := 1 - 4 * a * t with hd
  have hd₀ : 0 < d := sub_pos.mpr hat
  -- Completing the square leaves a kernel with centre x/d and time t/d.
  have h (y : ℝ) : heatKernel t (x - y) * exp (a * y ^ 2) =
      gaussianHeatSolution a t x * heatKernel (t / d) (x / d - y) := by
    have hsq : -(x - y) ^ 2 / (4 * t) + a * y ^ 2 =
        a * x ^ 2 / d + -(x / d - y) ^ 2 / (4 * (t / d)) := by
      field_simp
      rw [hd]
      ring
    have hnorm : d ^ (-(1 / 2 : ℝ)) * (4 * π * (t / d)) ^ (-(1 : ℝ) / 2) =
        (4 * π * t) ^ (-(1 : ℝ) / 2) := by
      rw [neg_div, ← Real.mul_rpow hd₀.le (by positivity), mul_left_comm d,
        mul_div_cancel₀ _ hd₀.ne']
    simp only [heatKernel_real_apply, gaussianHeatSolution_def, ← hd]
    rw [← hnorm, mul_assoc, ← exp_add, hsq, exp_add]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_left_eq_self, integral_heatKernel (by positivity), mul_one]

section Supersolution

variable
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hdiff : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, DifferentiableAt ℝ (fun q ↦ u q y) r)
    (hsup : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, iteratedDeriv 2 (u r) y ≤ deriv (fun q ↦ u q y) r)

include hcont hcd hdiff hsup

/-- A bounded continuous minorant of the initial values gives a lower bound at every
later time by evolving it with the heat kernel. -/
private theorem heatCauchyPotential_le_of_bounded_minorant
    (hnn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ u r y)
    {g : ℝ → ℝ} {M : ℝ} (hg : Continuous g) (hM : ∀ y, ‖g y‖ ≤ M) (hle : g ≤ u 0)
    (ht : t ∈ Ico 0 T) (x : ℝ) :
    heatCauchyPotential g t x ≤ u t x := by
  have hMae := ae_of_all (volume : Measure ℝ) hM
  have hw {r : ℝ} (hr : r ∈ Ioo 0 T) (y : ℝ) :=
    hasDerivAt_heatCauchyPotential_of_ae_norm_le hMae hr.1 y
  refine le_of_deriv_sub_iteratedDeriv_two_le_of_sub_le_mul_exp
    (u := heatCauchyPotential g) (a := 0) (C := M)
    (continuous_heatCauchyPotential hg hM).continuousOn hcont
    (fun r hr _ ↦ ((contDiff_heatCauchyPotential hMae hr.1).of_le (by simp)).contDiffAt)
    hcd (fun r hr y ↦ (hw hr y).differentiableAt) hdiff
    (fun r hr y ↦ ?_) (fun r hr y ↦ ?_) (fun y ↦ by simpa using hle y) ht x
  · rw [(hw hr y).deriv, laplacian_eq_iteratedDeriv_real, sub_self]
    exact sub_nonneg.mpr (hsup hr y)
  · simp only [zero_mul, exp_zero, mul_one]
    exact (sub_le_self _ (hnn hr y)).trans <|
      (le_abs_self _).trans (norm_heatCauchyPotential_le hM r y)

/-- Pass from bounded minorants to the full initial slice of a nonnegative supersolution. -/
private theorem integrable_and_integral_le_of_nonneg
    (hnn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ u r y)
    (ht : t ∈ Ioo 0 T) (x : ℝ) :
    Integrable (fun y ↦ heatKernel t (x - y) * u 0 y) ∧
      ∫ y, heatKernel t (x - y) * u 0 y ≤ u t x := by
  have hT := ht.1.trans ht.2
  have hc : Continuous (u 0) :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦
      ⟨left_mem_Ico.mpr hT, mem_univ y⟩
  have h₀ (y : ℝ) : 0 ≤ u 0 y := by
    have hy : ContinuousWithinAt (fun r ↦ u r y) (Ioo 0 T) 0 :=
      ((hcont.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦
        ⟨hr, mem_univ y⟩) 0 (left_mem_Ico.mpr hT)).mono Ioo_subset_Ico_self
    exact ContinuousWithinAt.closure_le (g := fun r ↦ u r y)
      (by simp [closure_Ioo hT.ne, hT.le]) continuousWithinAt_const hy
      fun _ hr ↦ hnn hr y
  let g (n : ℕ) (y : ℝ) := min (u 0 y) (n : ℝ)
  have hg (n : ℕ) : Continuous (g n) := hc.min continuous_const
  have hg₀ (n : ℕ) (y : ℝ) : 0 ≤ g n y := le_min (h₀ y) (by positivity)
  have hgM (n : ℕ) (y : ℝ) : ‖g n y‖ ≤ (n : ℝ) := by
    rw [Real.norm_of_nonneg (hg₀ n y)]
    exact min_le_right _ _
  let F (n : ℕ) (y : ℝ) := heatKernel t (x - y) * g n y
  have hi : ∀ᶠ n in atTop, Integrable (F n) := .of_forall fun n ↦
    ((integrable_heatKernel ht.1).comp_sub_left x).mul_bdd
      (hg n).aestronglyMeasurable (ae_of_all _ (hgM n))
  have hn : ∀ᶠ n in atTop, 0 ≤ᵐ[volume] F n := .of_forall fun n ↦
    ae_of_all _ fun y ↦ mul_nonneg (heatKernel_pos ht.1 _).le (hg₀ n y)
  have hlim : ∀ᵐ y, Tendsto (fun n ↦ F n y) atTop (𝓝 (heatKernel t (x - y) * u 0 y)) := by
    refine ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (u 0 y))]
      with n hn using by simp [F, g, min_eq_left hn]
  have hb : ∃ᶠ n in atTop, ∫ y, F n y ≤ u t x := by
    refine .of_forall fun n ↦ ?_
    have h := heatCauchyPotential_le_of_bounded_minorant hcont hcd hdiff hsup hnn (hg n)
      (hgM n) (fun y ↦ min_le_left _ _) (Ioo_subset_Ico_self ht) x
    simpa only [heatCauchyPotential_eq_convolution _ ht.1, convolution_lsmul_swap,
      smul_eq_mul, F] using h
  exact ⟨integrable_of_tendsto_of_integral_le hi hn hlim hb,
    integral_le_of_tendsto_of_integral_le hi hn hlim hb⟩

/-- Remove a Gaussian lower barrier by linearity of the heat equation and the integral. -/
private theorem integrable_and_integral_le_of_neg_le_gaussianHeatSolution
    (hT : ∀ ⦃r⦄, r ∈ Ico 0 T → 4 * a * r < 1)
    (hlower : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, -u r y ≤ C * gaussianHeatSolution a r y)
    (ht : t ∈ Ioo 0 T) (x : ℝ) :
    Integrable (fun y ↦ heatKernel t (x - y) * u 0 y) ∧
      ∫ y, heatKernel t (x - y) * u 0 y ≤ u t x := by
  have hG {r : ℝ} (hr : r ∈ Ioo 0 T) (y : ℝ) :=
    (hasDerivAt_gaussianHeatSolution (hT (Ioo_subset_Ico_self hr)) y).const_mul C
  have hGcd (r y : ℝ) : ContDiffAt ℝ 2 (fun z ↦ C * gaussianHeatSolution a r z) y :=
    contDiffAt_const.mul (contDiff_gaussianHeatSolution a r).contDiffAt
  have hP {r : ℝ} (hr : r ∈ Ioo 0 T) (y : ℝ) :
      iteratedDeriv 2 (fun z ↦ u r z + C * gaussianHeatSolution a r z) y ≤
        deriv (fun q ↦ u q y + C * gaussianHeatSolution a q y) r := by
    rw [iteratedDeriv_fun_add (hcd hr y) (hGcd r y), iteratedDeriv_const_mul_field,
      ((hdiff hr y).hasDerivAt.fun_add (hG hr y)).deriv]
    exact add_le_add_left (hsup hr y) _
  obtain ⟨hi, hle⟩ := integrable_and_integral_le_of_nonneg
    (u := fun r y ↦ u r y + C * gaussianHeatSolution a r y)
    (hcont.add (continuousOn_const.mul
      ((continuousOn_gaussianHeatSolution a).mono fun _ hp ↦ hT hp.1)))
    (fun r hr y ↦ (hcd hr y).add (hGcd r y))
    (fun r hr y ↦ (hdiff hr y).add (hG hr y).differentiableAt)
    (fun _ hr ↦ hP hr) (fun _ hr y ↦ neg_le_iff_add_nonneg'.mp (hlower hr y)) ht x
  -- The integral of the correction is finite and cancels its value at (t,x).
  have hat := hT (Ioo_subset_Ico_self ht)
  have heq := integral_heatKernel_sub_mul_exp_mul_sq ht.1 hat x
  have hGi := (Integrable.of_integral_ne_zero
    (heq.trans_ne (gaussianHeatSolution_pos hat x).ne')).const_mul C
  simp only [gaussianHeatSolution_zero, mul_add, mul_left_comm (heatKernel t _) C] at hi hle
  have hu := (integrable_add_iff_integrable_left' hGi).mp hi
  rw [integral_add hu hGi, integral_const_mul, heq] at hle
  exact ⟨hu, le_of_add_le_add_right hle⟩

/-- **Heat flow below a supersolution.** If `∂ₓ²u ≤ ∂ₜu` and `-u(r,y) ≤ C exp(a y²)`, then
the heat integral of the slice at `s` converges and is bounded by the value at `t` whenever
`0 ≤ s < t < T` and `4a(t - s) < 1`. For a nonnegative supersolution see
`integrable_and_heatCauchyPotential_le_of_nonneg`. -/
theorem integrable_and_heatCauchyPotential_le_of_neg_le_mul_exp
    (hgrowth : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, -u r y ≤ C * exp (a * y ^ 2))
    (hs : 0 ≤ s) (hst : s < t) (ht : t < T) (hshort : 4 * a * (t - s) < 1) (x : ℝ) :
    Integrable (fun y ↦ heatKernel (t - s) (x - y) * u s y) ∧
      heatCauchyPotential (u s) (t - s) x ≤ u t x := by
  set b := max a 0
  have hb : 0 ≤ 4 * b := mul_nonneg (by norm_num) (le_max_right _ _)
  have hτ : 0 < t - s := sub_pos.mpr hst
  have hbt : 4 * b * (t - s) < 1 := by
    rcases le_total a 0 with ha | ha
    · simp [b, max_eq_right ha]
    · simpa only [b, max_eq_left ha] using hshort
  -- Work slightly past the requested step, still before the Gaussian blows up.
  have hev : ∀ᶠ R in 𝓝[>] (t - s), R < T - s ∧ 4 * b * R < 1 :=
    ((gt_mem_nhds (sub_lt_sub_right ht s)).and
      ((continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds hbt))).filter_mono nhdsWithin_le_nhds
  obtain ⟨R, htR, hR, hbR⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hshift {r : ℝ} (hr : r ∈ Ioo 0 R) : s + r ∈ Ioo 0 T :=
    ⟨add_pos_of_nonneg_of_pos hs hr.1, lt_sub_iff_add_lt'.mp (hr.2.trans hR)⟩
  have htime {r : ℝ} (hr : r ∈ Ico 0 R) : 4 * b * r < 1 :=
    (mul_le_mul_of_nonneg_left hr.2.le hb).trans_lt hbR
  have hbound {r : ℝ} (hr : r ∈ Ioo 0 R) (y : ℝ) :
      -u (s + r) y ≤ |C| * gaussianHeatSolution b r y := by
    have hd := sub_pos.mpr (htime (Ioo_subset_Ico_self hr))
    have hd' : 1 - 4 * b * r ≤ 1 := sub_le_self _ (mul_nonneg hb hr.1.le)
    refine (hgrowth (hshift hr) y).trans <| mul_le_mul (le_abs_self C) ?_
      (exp_pos _).le (abs_nonneg _)
    rw [gaussianHeatSolution_def]
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le
      (one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' (by norm_num)))
    exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left a 0) (sq_nonneg y)).trans
      (le_div_self (by positivity) hd hd'))
  have h := integrable_and_integral_le_of_neg_le_gaussianHeatSolution
    (u := fun r y ↦ u (s + r) y)
    (hcont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨⟨add_nonneg hs hp.1.1, lt_sub_iff_add_lt'.mp (hp.1.2.trans hR)⟩, hp.2⟩)
    (fun _ hr ↦ hcd (hshift hr))
    (fun r hr y ↦ (hdiff (hshift hr) y).comp r ((hasDerivAt_id' r).const_add s).differentiableAt)
    (fun r hr y ↦ by
      rw [deriv_comp_const_add (fun q ↦ u q y) s r]
      exact hsup (hshift hr) y)
    (fun _ hr ↦ htime hr) (fun _ hr ↦ hbound hr) ⟨hτ, htR⟩ x
  simpa only [add_zero, add_sub_cancel, heatCauchyPotential_eq_convolution _ hτ,
    convolution_lsmul_swap, smul_eq_mul] using h

/-- **Heat flow below a nonnegative supersolution.** If `∂ₓ²u ≤ ∂ₜu` and `u ≥ 0` on
`(0, T) × ℝ`, then the heat integral of the slice at `s` converges and is bounded by the value at
`t` whenever `0 ≤ s < t < T`, with no restriction on the length of the step. -/
theorem integrable_and_heatCauchyPotential_le_of_nonneg
    (hnn : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, 0 ≤ u r y)
    (hs : 0 ≤ s) (hst : s < t) (ht : t < T) (x : ℝ) :
    Integrable (fun y ↦ heatKernel (t - s) (x - y) * u s y) ∧
      heatCauchyPotential (u s) (t - s) x ≤ u t x :=
  integrable_and_heatCauchyPotential_le_of_neg_le_mul_exp (a := 0) (C := 0) hcont hcd hdiff hsup
    (fun _ hr y ↦ by simpa using hnn hr y) hs hst ht (by simp) x

end Supersolution

/-- **Representation in Tychonoff's class.** Let `u` be continuous on `[0,T) × ℝ`, twice
continuously differentiable in space and a solution of `∂ₜu = ∂ₓ²u` on `(0,T) × ℝ`.
If `|u(r,y)| ≤ C exp(a y²)` there, then `u(t,·)` is the heat flow of `u(s,·)` whenever
`0 ≤ s < t < T` and `4a(t - s) < 1`. For `a ≤ 0` this allows all positive steps. -/
theorem eq_heatCauchyPotential_of_growth
    (hcont : ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hcd : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (u r) y)
    (hheat : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y,
      HasDerivAt (fun q ↦ u q y) (iteratedDeriv 2 (u r) y) r)
    (hgrowth : ∀ ⦃r⦄, r ∈ Ioo 0 T → ∀ y, |u r y| ≤ C * exp (a * y ^ 2))
    (hs : 0 ≤ s) (hst : s < t) (ht : t < T) (hshort : 4 * a * (t - s) < 1) (x : ℝ) :
    u t x = heatCauchyPotential (u s) (t - s) x := by
  refine le_antisymm ?_ (integrable_and_heatCauchyPotential_le_of_neg_le_mul_exp hcont hcd
    (fun _ hr y ↦ (hheat hr y).differentiableAt) (fun _ hr y ↦ (hheat hr y).deriv.ge)
    (fun _ hr y ↦ (neg_le_abs _).trans (hgrowth hr y)) hs hst ht hshort x).2
  have h := (integrable_and_heatCauchyPotential_le_of_neg_le_mul_exp
    (u := fun r y ↦ -u r y) hcont.neg (fun _ hr y ↦ (hcd hr y).neg)
    (fun _ hr y ↦ (hheat hr y).neg.differentiableAt)
    (fun _ hr y ↦ by rw [iteratedDeriv_fun_neg, (hheat hr y).fun_neg.deriv])
    (fun _ hr y ↦ by rw [neg_neg]; exact (le_abs_self _).trans (hgrowth hr y))
    hs hst ht hshort x).2
  have heq := heatCauchyPotential_smul (-1) (u s) (t - s) x
  simp only [neg_one_smul, Pi.neg_def] at heq
  rwa [heq, neg_le_neg_iff] at h

end TauCeti.PDE
