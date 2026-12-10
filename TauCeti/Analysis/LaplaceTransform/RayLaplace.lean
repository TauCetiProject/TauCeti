/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Contour.Cauchy.RayRotation
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.LaplaceTransform.Watson.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# Laplace integrals along rotated rays

Let `q` be complex differentiable in the sector `α₁ < arg t < α₂`, with `-π ≤ α₁` and `α₂ ≤ π`,
and suppose that in every closed subsector `α₁ + δ ≤ arg t ≤ α₂ - δ` it has the expansion
`q(t) ∼ ∑ c_s t^{α_s - 1}` as `t → 0` (with `Re α_s > 0`) and the bound `q(t) = O(e^{σ|t|})` as
`t → ∞`. For `θ ∈ (α₁, α₂)` the Laplace integral along the ray `arg t = θ`,

`J_θ(ζ) = rayLaplace q θ ζ = e^{iθ} ∫₀^∞ exp(-e^{ζ + iθ} r) q(r e^{iθ}) dr`,

is a function of the logarithmic coordinate `ζ` of the Laplace parameter `z = e^ζ`; for `θ = 0`
it is the Laplace integral `∫₀^∞ e^{-zt} q(t) dt` (`Asymptotics.rayLaplace_zero`). It is used on
the strip `S_θ = rayLaplaceDomain σ θ = {ζ | |Im ζ + θ| < π/2, Re e^{ζ + iθ} > σ}`. Working in `ζ`
rather than in `z` keeps apart the continuations around `0`: two rays more than `π` apart both
converge at points of the negative real axis of `z`, with different values, but they are used
at different points of the `ζ`-plane.

## Main definitions

* `Asymptotics.rayLaplace q θ ζ`: the Laplace integral along the ray `arg t = θ`, as a function
  of `ζ`.
* `Asymptotics.rayLaplaceDomain σ θ`: the strip `S_θ`.

## Main results

* `Asymptotics.rayLaplace_differentiableOn_and_eqOn`: each `J_θ` is holomorphic on `S_θ`, and
  `J_θ = J_θ'` on `S_θ ∩ S_θ'` (DLMF §2.4(i)). Only the leading bound `q(t) = O(|t|^{ρ-1})`,
  `ρ > 0`, is needed at `0`.
* `Asymptotics.exists_differentiableOn_rayLaplace`: the `J_θ` glue to one holomorphic function on
  `⋃_θ S_θ`, and `Asymptotics.exists_re_le_mem_iUnion_rayLaplaceDomain`: this union contains the
  part with large real part of every closed substrip of `-α₂ - π/2 < Im ζ < -α₁ + π/2`.
* `Asymptotics.hasAsymptoticExpansion_rayLaplace`: Watson's lemma along the ray, in logarithmic
  coordinates: `J_θ(ζ) ∼ ∑ Γ(α_s) c_s e^{-α_s ζ}` as `Re ζ → ∞` with `|Im ζ + θ| ≤ π/2 - δ`, for
  every `δ > 0` (DLMF 2.4.1 continued).
* `Asymptotics.rayLaplace_cpow_sub_one`: for `q(t) = t^{α - 1}` with `Re α > 0`,
  `J_θ(ζ) = Γ(α) e^{-αζ}` for every `θ ∈ (-π, π]`.

The holomorphy is that of a Laplace transform in its half-plane of convergence
(`TauCeti.differentiableOn_of_hasLaplace_re_gt`); the gluing is the rotation of the ray of
integration `Complex.integral_Ioi_eq_exp_smul_integral_Ioi_rotate` (Cauchy's theorem); the
expansion is Watson's lemma in a sector,
`Asymptotics.hasAsymptoticExpansion_laplace_sector_of_re_pos`, applied to the function
`r ↦ e^{iθ} q(r e^{iθ})` on the ray.

The definitions and proofs are adapted from B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, files `DLMFMathlib/Analysis/Integral/RayLaplace.lean`
(`rayLaplace`, `rayLaplaceDomain`, `rayLaplace_differentiableOn_and_eqOn`,
`exists_differentiableOn_rayLaplace`, `exists_re_ge_mem_iUnion_rayLaplaceDomain`,
`rayLaplace_cpow`) and `DLMF/AsymptoticApproximations/Integrals/RayLaplace.lean`
(`hasAsymptoticExpansion_rayLaplace`); there the bounds on `q` are assumed uniformly on closed
angular intervals, and here they are derived from the sector hypotheses.

## References

* NIST Digital Library of Mathematical Functions, §2.4(i), <https://dlmf.nist.gov/2.4.i>.
-/

public section

noncomputable section

open MeasureTheory Set Filter Finset Complex TauCeti
open scoped Topology Real Interval

namespace Asymptotics

/-- The Laplace integral along the ray `arg t = θ`, as a function of the logarithmic coordinate
`ζ` of the Laplace parameter `z = exp ζ`:
`rayLaplace q θ ζ = e^{iθ} ∫₀^∞ exp(-e^{ζ + iθ} r) q(r e^{iθ}) dr`. For `θ = 0` it is the Laplace
integral of `q` at `exp ζ` (`Asymptotics.rayLaplace_zero`). It is the junk value `0` where the
integrand is not integrable. -/
def rayLaplace (q : ℂ → ℂ) (θ : ℝ) (ζ : ℂ) : ℂ :=
  cexp (θ * I) * ∫ r in Ioi (0 : ℝ), cexp (-(cexp (ζ + θ * I) * r)) * q (r * cexp (θ * I))

theorem rayLaplace_def (q : ℂ → ℂ) (θ : ℝ) (ζ : ℂ) :
    rayLaplace q θ ζ =
      cexp (θ * I) * ∫ r in Ioi (0 : ℝ), cexp (-(cexp (ζ + θ * I) * r)) * q (r * cexp (θ * I)) := by
  rw [rayLaplace]

/-- The strip `S_θ = {ζ | |Im ζ + θ| < π/2, Re e^{ζ + iθ} > σ}` of logarithmic coordinates on
which `rayLaplace q θ` is used: the ray `arg t = θ` lies in the half-plane `Re (e^{ζ} t) > 0`, and
the exponential kernel decays faster than `e^{σ|t|}` along it. -/
def rayLaplaceDomain (σ θ : ℝ) : Set ℂ :=
  {ζ | |ζ.im + θ| < π / 2 ∧ σ < (cexp (ζ + θ * I)).re}

theorem mem_rayLaplaceDomain {σ θ : ℝ} {ζ : ℂ} :
    ζ ∈ rayLaplaceDomain σ θ ↔ |ζ.im + θ| < π / 2 ∧ σ < (cexp (ζ + θ * I)).re := by
  rw [rayLaplaceDomain, mem_ofPred_eq]

/-- Along the ray `θ = 0`, `rayLaplace q 0 ζ` is the Laplace integral of `q` at `exp ζ`. -/
@[simp]
theorem rayLaplace_zero (q : ℂ → ℂ) (ζ : ℂ) :
    rayLaplace q 0 ζ = ∫ t in Ioi (0 : ℝ), cexp (-(cexp ζ * t)) * q t := by
  simp [rayLaplace_def]

theorem isOpen_rayLaplaceDomain (σ θ : ℝ) : IsOpen (rayLaplaceDomain σ θ) := by
  rw [rayLaplaceDomain, ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))

/-- The real part of `e^{ζ + iu}` is `e^{Re ζ} cos (Im ζ + u)`. -/
private theorem re_cexp_add_mul_I (ζ : ℂ) (u : ℝ) :
    (cexp (ζ + u * I)).re = Real.exp ζ.re * Real.cos (ζ.im + u) := by
  simp [exp_re]

/-- For `σ ≤ 0` the strip is the whole strip `|Im ζ + θ| < π/2`, so it does not change when `σ`
is replaced by `max σ 0`. -/
private theorem rayLaplaceDomain_subset_max (σ θ : ℝ) :
    rayLaplaceDomain σ θ ⊆ rayLaplaceDomain (max σ 0) θ := fun ζ hζ => by
  rw [mem_rayLaplaceDomain] at hζ ⊢
  refine ⟨hζ.1, max_lt hζ.2 ?_⟩
  rw [re_cexp_add_mul_I]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hζ.1))

/-- The norm of `r e^{iy}` is `r` for `r > 0`. -/
private theorem norm_ofReal_mul_cexp {r : ℝ} (hr : 0 < r) (y : ℝ) :
    ‖(r : ℂ) * cexp (y * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]

/-- A point `r e^{iy}` with `r > 0` and `y ∈ (α₁, α₂)` lies in the sector `α₁ < arg t < α₂`, which
is a neighbourhood of it when `-π ≤ α₁` and `α₂ ≤ π`. -/
private theorem sector_mem_nhds {α₁ α₂ r y : ℝ} (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π) (hr : 0 < r)
    (hy : y ∈ Ioo α₁ α₂) :
    {t : ℂ | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂} ∈ 𝓝 ((r : ℂ) * cexp (y * I)) := by
  have harg : arg ((r : ℂ) * cexp (y * I)) = y := by
    rw [exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hne : (r : ℂ) * cexp (y * I) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
  have hc := continuousAt_arg (mem_slitPlane_iff_arg.mpr ⟨by linarith [hy.2], hne⟩)
  have hI : Ioo α₁ α₂ ∈ 𝓝 (arg ((r : ℂ) * cexp (y * I))) := by
    rw [harg]
    exact Ioo_mem_nhds hy.1 hy.2
  filter_upwards [isOpen_ne.mem_nhds hne, hc.eventually hI] with t ht ht'
  exact ⟨ht, ht'⟩

/-- A bound `O(e^{σ|t|})` gives the bound `O(e^{max σ 0 |t|})`. -/
private theorem isBigO_exp_max {l : Filter ℂ} {q : ℂ → ℂ} {σ : ℝ}
    (h : q =O[l] fun t => Real.exp (σ * ‖t‖)) : q =O[l] fun t => Real.exp (max σ 0 * ‖t‖) :=
  h.trans (isBigO_of_le _ fun t => by
    simp only [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))

/-- A function `q` complex differentiable on the open sector `α₁ < arg t < α₂`, with
`q(t) = O(|t|^{ρ-1})` as `t → 0` and `q(t) = O(e^{σ|t|})` as `t → ∞` in the closed subsector
`α₁ + δ ≤ arg t ≤ α₂ - δ`, is bounded by `C (r^{ρ-1} + e^{σ⁺r})`, `σ⁺ = max σ 0`, on the rays
`r e^{iy}` of the subsector, with one constant `C`. -/
private theorem exists_norm_le_of_isBigO {q : ℂ → ℂ} {α₁ α₂ σ ρ δ a b : ℝ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π) (hδ : 0 < δ) (ha : α₁ + δ ≤ min a b)
    (hb : max a b ≤ α₂ - δ) (hq : DifferentiableOn ℂ q {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂})
    (h0 : q =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0] fun t => ‖t‖ ^ (ρ - 1))
    (hinf : q =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}]
      fun t => Real.exp (σ * ‖t‖)) :
    ∃ C, ∀ r : ℝ, 0 < r → ∀ y ∈ [[a, b]],
      ‖q (r * cexp (y * I))‖ ≤ C * (r ^ (ρ - 1) + Real.exp (max σ 0 * r)) := by
  have hmem (y : ℝ) (hy : y ∈ [[a, b]]) : α₁ + δ ≤ y ∧ y ≤ α₂ - δ :=
    ⟨ha.trans hy.1, hy.2.trans hb⟩
  have harg (r y : ℝ) (hr : 0 < r) (hy : y ∈ [[a, b]]) : arg ((r : ℂ) * cexp (y * I)) = y := by
    rw [exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I hr ⟨by linarith [(hmem y hy).1], by linarith [(hmem y hy).2]⟩
  have hne (r y : ℝ) (hr : 0 < r) : (r : ℂ) * cexp (y * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
  -- the bounds near `0` and near `∞`
  obtain ⟨C₀, hC₀⟩ := h0.bound
  obtain ⟨ε, hε, hε0⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC₀)
  obtain ⟨C₁, hC₁⟩ := (isBigO_exp_max hinf).bound
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp
    (eventually_inf_principal.mp hC₁)
  -- the bound in between, by compactness
  set K := (fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I)) '' (Icc ε (max R ε) ×ˢ [[a, b]])
  have hK : K ⊆ {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂} := by
    rintro _ ⟨⟨r, y⟩, ⟨⟨hr, -⟩, hy⟩, rfl⟩
    have hr0 : 0 < r := hε.trans_le hr
    refine ⟨hne r y hr0, ?_, ?_⟩ <;> rw [harg r y hr0 hy] <;> linarith [hmem y hy]
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_uIcc).image
    (by fun_prop)).exists_bound_of_continuousOn (hq.continuousOn.mono hK)
  refine ⟨max (max C₀ C₁) (max M 0), fun r hr y hy => ?_⟩
  set C := max (max C₀ C₁) (max M 0)
  have hpow : 0 ≤ r ^ (ρ - 1) := Real.rpow_nonneg hr.le _
  have hexp : 0 < Real.exp (max σ 0 * r) := Real.exp_pos _
  have htS := hmem y hy
  rw [← harg r y hr hy] at htS
  rcases lt_or_ge r ε with hrε | hεr
  · have h := hε0 (by rwa [dist_zero_right, norm_ofReal_mul_cexp hr]) ⟨hne r y hr, htS⟩
    rw [norm_ofReal_mul_cexp hr, Real.norm_of_nonneg hpow] at h
    calc ‖q (r * cexp (y * I))‖ ≤ C * r ^ (ρ - 1) :=
          h.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hpow)
      _ ≤ C * (r ^ (ρ - 1) + Real.exp (max σ 0 * r)) := by gcongr; linarith
  rcases le_or_gt r (max R ε) with hrR | hRr
  · have h := hM _ ⟨(r, y), ⟨⟨hεr, hrR⟩, hy⟩, rfl⟩
    calc ‖q (r * cexp (y * I))‖ ≤ C * 1 :=
          h.trans (by rw [mul_one]; exact (le_max_left _ _).trans (le_max_right _ _))
      _ ≤ C * (r ^ (ρ - 1) + Real.exp (max σ 0 * r)) := by
          gcongr
          linarith [Real.one_le_exp (mul_nonneg (le_max_right σ 0) hr.le)]
  · have h := hR (show R ≤ ‖(r : ℂ) * cexp (y * I)‖ by
      rw [norm_ofReal_mul_cexp hr]; exact (le_max_left _ _).trans hRr.le) htS
    rw [norm_ofReal_mul_cexp hr, Real.norm_of_nonneg hexp.le] at h
    calc ‖q (r * cexp (y * I))‖ ≤ C * Real.exp (max σ 0 * r) :=
          h.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            hexp.le)
      _ ≤ C * (r ^ (ρ - 1) + Real.exp (max σ 0 * r)) := by gcongr; linarith

/-- The majorant `e^{-cr} C (r^{ρ-1} + e^{σr})` is integrable on `(0, ∞)` for `0 < ρ` and
`0 ≤ σ < c`. -/
private theorem integrableOn_majorant {ρ σ c C : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hc : σ < c) :
    IntegrableOn (fun r : ℝ => Real.exp (-c * r) * (C * (r ^ (ρ - 1) + Real.exp (σ * r))))
      (Ioi 0) := by
  have h1 := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < ρ - 1) one_pos
    (hσ.trans_lt hc)).const_mul C
  have h2 := (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hc)).const_mul C
  refine IntegrableOn.congr_fun (h1.add h2) (fun r _ => ?_) measurableSet_Ioi
  have he : Real.exp (-(c - σ) * r) = Real.exp (-c * r) * Real.exp (σ * r) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [Pi.add_apply, Real.rpow_one, he]
  ring

/-- Along a ray with the bound `C (r^{ρ-1} + e^{σr})`, `r ↦ e^{-cr} q(r e^{iθ})` is integrable on
`(0, ∞)` for `c > σ ≥ 0`. -/
private theorem integrableOn_exp_smul_ray {q : ℂ → ℂ} {σ ρ θ C c : ℝ} (hρ : 0 < ρ) (hσ : 0 ≤ σ)
    (hc : σ < c) (hcont : ContinuousOn (fun r : ℝ => q (r * cexp (θ * I))) (Ioi 0))
    (hb : ∀ r : ℝ, 0 < r → ‖q (r * cexp (θ * I))‖ ≤ C * (r ^ (ρ - 1) + Real.exp (σ * r))) :
    IntegrableOn (fun r : ℝ => Real.exp (-c * r) • q (r * cexp (θ * I))) (Ioi 0) := by
  refine (integrableOn_majorant (C := C) hρ hσ hc).mono' (((by fun_prop : Continuous fun r : ℝ =>
    Real.exp (-c * r)).continuousOn.smul hcont).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (hb r hr) (Real.exp_pos _).le

/-- Holomorphy of `rayLaplace q θ` on its strip, under the bound `C (r^{ρ-1} + e^{σ⁺r})`,
`σ⁺ = max σ 0`, on the ray. -/
private theorem differentiableOn_rayLaplace_of_norm_le {q : ℂ → ℂ} {σ ρ θ C : ℝ} (hρ : 0 < ρ)
    (hcont : ContinuousOn (fun r : ℝ => q (r * cexp (θ * I))) (Ioi 0))
    (hb : ∀ r : ℝ, 0 < r →
      ‖q (r * cexp (θ * I))‖ ≤ C * (r ^ (ρ - 1) + Real.exp (max σ 0 * r))) :
    DifferentiableOn ℂ (rayLaplace q θ) (rayLaplaceDomain σ θ) := by
  set Q : ℝ → ℂ := fun r => q (r * cexp (θ * I))
  have hL : DifferentiableOn ℂ (fun w : ℂ => ∫ t in Ioi (0 : ℝ), cexp (-w * t) • Q t)
      {w | max σ 0 < w.re} := by
    refine differentiableOn_of_hasLaplace_re_gt fun w hw => HasLaplace.intro ?_ rfl
    refine integrable_cexp_neg_mul_smul_of_re_le (s₀ := (w.re : ℂ)) ?_
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht) (by simp)
    refine (integrableOn_exp_smul_ray hρ (le_max_right σ 0) hw hcont hb).congr_fun (fun t _ => ?_)
      measurableSet_Ioi
    simp only [Q, ← Complex.coe_smul, ofReal_exp, ofReal_mul, ofReal_neg]
  have hmap : MapsTo (fun ζ : ℂ => cexp (ζ + θ * I)) (rayLaplaceDomain σ θ)
      {w | max σ 0 < w.re} := fun ζ hζ => (mem_rayLaplaceDomain.mp
    (rayLaplaceDomain_subset_max σ θ hζ)).2
  refine ((hL.comp (by fun_prop) hmap).const_mul (cexp (θ * I))).congr fun ζ _ => ?_
  simp only [rayLaplace_def, Function.comp_apply, neg_mul, smul_eq_mul, Q]

/-- For `ζ` in the strips `S_θ` and `S_θ'`, the real part of `e^{ζ + iu}` for `u` between `θ` and
`θ'` is at least the smaller of its values at `θ` and at `θ'`, by concavity of the cosine. -/
private theorem min_re_cexp_le {ζ : ℂ} {θ θ' u : ℝ} (hθ : |ζ.im + θ| < π / 2)
    (hθ' : |ζ.im + θ'| < π / 2) (hu : u ∈ [[θ, θ']]) :
    min (cexp (ζ + θ * I)).re (cexp (ζ + θ' * I)).re ≤ (cexp (ζ + u * I)).re := by
  have hmem (v : ℝ) (hv : |ζ.im + v| < π / 2) : ζ.im + v ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨(abs_lt.mp hv).1.le, (abs_lt.mp hv).2.le⟩
  have hseg : ζ.im + u ∈ segment ℝ (ζ.im + θ) (ζ.im + θ') := by
    rw [segment_eq_uIcc, Set.mem_uIcc]
    rcases Set.mem_uIcc.mp hu with h | h
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
  have h := strictConcaveOn_cos_Icc.concaveOn.min_le_of_mem_segment (hmem θ hθ) (hmem θ' hθ') hseg
  rw [re_cexp_add_mul_I, re_cexp_add_mul_I, re_cexp_add_mul_I, ← mul_min_of_nonneg _ _
    (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- Gluing of `rayLaplace q θ` and `rayLaplace q θ'` on `S_θ ∩ S_θ'`, under holomorphy of `q` and
the bound `C (r^{ρ-1} + e^{σ⁺r})`, `σ⁺ = max σ 0`, on the rays between `θ` and `θ'`. -/
private theorem rayLaplace_eq_of_norm_le {q : ℂ → ℂ} {σ ρ θ θ' C : ℝ} (hρ : 0 < ρ)
    (hd : ∀ r : ℝ, 0 < r → ∀ y ∈ [[θ, θ']], DifferentiableAt ℂ q (r * cexp (y * I)))
    (hb : ∀ r : ℝ, 0 < r → ∀ y ∈ [[θ, θ']],
      ‖q (r * cexp (y * I))‖ ≤ C * (r ^ (ρ - 1) + Real.exp (max σ 0 * r)))
    {ζ : ℂ} (hζ : ζ ∈ rayLaplaceDomain σ θ) (hζ' : ζ ∈ rayLaplaceDomain σ θ') :
    rayLaplace q θ ζ = rayLaplace q θ' ζ := by
  replace hζ := mem_rayLaplaceDomain.mp (rayLaplaceDomain_subset_max σ θ hζ)
  replace hζ' := mem_rayLaplaceDomain.mp (rayLaplaceDomain_subset_max σ θ' hζ')
  set c := min (cexp (ζ + θ * I)).re (cexp (ζ + θ' * I)).re
  have hangle (y : ℝ) (hy : y ∈ [[0, θ' - θ]]) : θ + y ∈ [[θ, θ']] := by
    rcases Set.mem_uIcc.mp hy with h | h
    · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
  set f : ℂ → ℂ := fun w => cexp (-(cexp (ζ + θ * I) * w)) * q (w * cexp (θ * I))
  have hpt (r y : ℝ) : (r : ℂ) * cexp (y * I) * cexp (θ * I) = r * cexp (↑(θ + y) * I) := by
    rw [mul_assoc, ← exp_add]
    push_cast
    ring_nf
  have hf (r y : ℝ) : f (r * cexp (y * I)) =
      cexp (-(cexp (ζ + ↑(θ + y) * I) * r)) * q (r * cexp (↑(θ + y) * I)) := by
    simp only [f, hpt]
    congr 3
    rw [ofReal_add, add_mul, ← add_assoc, exp_add (ζ + _)]
    ring
  have hrot := Complex.integral_Ioi_eq_exp_smul_integral_Ioi_rotate (f := f) (α := θ' - θ)
    (g := fun r => Real.exp (-c * r) * (C * (r ^ (ρ - 1) + Real.exp (max σ 0 * r))))
    (fun r hr y hy => by
      have hq := hd r hr _ (hangle y hy)
      rw [← hpt] at hq
      exact (by fun_prop : Differentiable ℂ fun w => cexp (-(cexp (ζ + θ * I) * w)))
        |>.differentiableAt.mul (hq.comp (f := fun w => w * cexp (θ * I)) _ (by fun_prop)))
    (fun r hr y hy => by
      rw [hf, norm_mul, norm_exp]
      have hre : (-(cexp (ζ + ↑(θ + y) * I) * r)).re = -((cexp (ζ + ↑(θ + y) * I)).re * r) := by
        simp
      rw [hre]
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hb r hr _ (hangle y hy)) (norm_nonneg _)
        (Real.exp_pos _).le
      nlinarith [min_re_cexp_le hζ.1 hζ'.1 (hangle y hy)])
    (integrableOn_majorant hρ (le_max_right σ 0) (lt_min hζ.2 hζ'.2))
  simp only [hf, add_sub_cancel] at hrot
  rw [rayLaplace_def, rayLaplace_def, hrot, smul_eq_mul, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- **Holomorphy and gluing of the rotated Laplace integrals** (DLMF §2.4(i)). Let `q` be complex
differentiable in the sector `α₁ < arg t < α₂`, with `-π ≤ α₁` and `α₂ ≤ π`, and suppose that in
every closed subsector `α₁ + δ ≤ arg t ≤ α₂ - δ`, `q(t) = O(|t|^{ρ-1})` as `t → 0`, with
`ρ > 0`, and `q(t) = O(e^{σ|t|})` as `t → ∞`. Then for `θ, θ' ∈ (α₁, α₂)`, `rayLaplace q θ` is
holomorphic on the strip `rayLaplaceDomain σ θ`, and `rayLaplace q θ = rayLaplace q θ'` on the
overlap of the two strips. The agreement is in the logarithmic coordinate `ζ`; as functions of
`z = e^ζ` the integrals along rays more than `π` apart are different continuations. -/
theorem rayLaplace_differentiableOn_and_eqOn {q : ℂ → ℂ} {α₁ α₂ σ ρ θ θ' : ℝ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hq : DifferentiableOn ℂ q {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂}) (hρ : 0 < ρ)
    (hzero : ∀ δ > 0,
      q =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0] fun t => ‖t‖ ^ (ρ - 1))
    (hgrowth : ∀ δ > 0,
      q =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}]
        fun t => Real.exp (σ * ‖t‖))
    (hθ : θ ∈ Ioo α₁ α₂) (hθ' : θ' ∈ Ioo α₁ α₂) :
    DifferentiableOn ℂ (rayLaplace q θ) (rayLaplaceDomain σ θ) ∧
      EqOn (rayLaplace q θ) (rayLaplace q θ') (rayLaplaceDomain σ θ ∩ rayLaplaceDomain σ θ') := by
  have hd (r : ℝ) (hr : 0 < r) (y : ℝ) (hy : y ∈ Ioo α₁ α₂) :
      DifferentiableAt ℂ q (r * cexp (y * I)) :=
    hq.differentiableAt (sector_mem_nhds hα₁ hα₂ hr hy)
  have hsub {a b : ℝ} (ha : a ∈ Ioo α₁ α₂) (hb : b ∈ Ioo α₁ α₂) : [[a, b]] ⊆ Ioo α₁ α₂ :=
    fun y hy => ⟨(lt_min ha.1 hb.1).trans_le hy.1, hy.2.trans_lt (max_lt ha.2 hb.2)⟩
  have hbound {a b : ℝ} (ha : a ∈ Ioo α₁ α₂) (hb : b ∈ Ioo α₁ α₂) : ∃ C, ∀ r : ℝ, 0 < r →
      ∀ y ∈ [[a, b]], ‖q (r * cexp (y * I))‖ ≤ C * (r ^ (ρ - 1) + Real.exp (max σ 0 * r)) := by
    set δ := min (min a b - α₁) (α₂ - max a b)
    have hδ : 0 < δ := lt_min (by linarith [lt_min ha.1 hb.1]) (by linarith [max_lt ha.2 hb.2])
    have h1 : δ ≤ min a b - α₁ := min_le_left _ _
    have h2 : δ ≤ α₂ - max a b := min_le_right _ _
    exact exists_norm_le_of_isBigO hα₁ hα₂ hδ (by linarith) (by linarith) hq (hzero _ hδ)
      (hgrowth _ hδ)
  refine ⟨?_, fun ζ hζ => ?_⟩
  · obtain ⟨C, hC⟩ := hbound hθ hθ
    refine differentiableOn_rayLaplace_of_norm_le hρ (fun r hr => ?_)
      fun r hr => hC r hr θ (by simp)
    exact ((hd r hr θ hθ).continuousAt.comp (f := fun r : ℝ => (r : ℂ) * cexp (θ * I))
      (by fun_prop)).continuousWithinAt
  · obtain ⟨C, hC⟩ := hbound hθ hθ'
    exact rayLaplace_eq_of_norm_le hρ (fun r hr y hy => hd r hr y (hsub hθ hθ' hy)) hC hζ.1 hζ.2

/-- **The continued Laplace transform.** Under the hypotheses of
`Asymptotics.rayLaplace_differentiableOn_and_eqOn`, the integrals `rayLaplace q θ` along the rays
`θ ∈ (α₁, α₂)` glue to one function holomorphic on the union of the strips
`rayLaplaceDomain σ θ`, equal to `rayLaplace q θ` on each strip. -/
theorem exists_differentiableOn_rayLaplace {q : ℂ → ℂ} {α₁ α₂ σ ρ : ℝ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hq : DifferentiableOn ℂ q {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂}) (hρ : 0 < ρ)
    (hzero : ∀ δ > 0,
      q =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0] fun t => ‖t‖ ^ (ρ - 1))
    (hgrowth : ∀ δ > 0,
      q =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}]
        fun t => Real.exp (σ * ‖t‖)) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (⋃ θ ∈ Ioo α₁ α₂, rayLaplaceDomain σ θ) ∧
      ∀ θ ∈ Ioo α₁ α₂, EqOn H (rayLaplace q θ) (rayLaplaceDomain σ θ) := by
  classical
  have h (θ : ℝ) (hθ : θ ∈ Ioo α₁ α₂) (θ' : ℝ) (hθ' : θ' ∈ Ioo α₁ α₂) :=
    rayLaplace_differentiableOn_and_eqOn hα₁ hα₂ hq hρ hzero hgrowth hθ hθ'
  set H : ℂ → ℂ := fun ζ => if hζ : ∃ θ ∈ Ioo α₁ α₂, ζ ∈ rayLaplaceDomain σ θ then
    rayLaplace q hζ.choose ζ else 0
  have key (θ : ℝ) (hθ : θ ∈ Ioo α₁ α₂) : EqOn H (rayLaplace q θ) (rayLaplaceDomain σ θ) :=
    fun ζ hζ => by
      have hadm : ∃ θ ∈ Ioo α₁ α₂, ζ ∈ rayLaplaceDomain σ θ := ⟨θ, hθ, hζ⟩
      simp only [H, hadm, ↓reduceDIte]
      exact (h _ hadm.choose_spec.1 θ hθ).2 ⟨hadm.choose_spec.2, hζ⟩
  refine ⟨H, fun ζ hζ => ?_, key⟩
  obtain ⟨θ, hθ, hζθ⟩ := mem_iUnion₂.mp hζ
  have hU := (isOpen_rayLaplaceDomain σ θ).mem_nhds hζθ
  exact (((h θ hθ θ hθ).1.differentiableAt hU).congr_of_eventuallyEq
    (eventually_of_mem hU (key θ hθ))).differentiableWithinAt

/-- The union of the strips `rayLaplaceDomain σ θ`, `θ ∈ (a, b)`, contains the part with large real
part of every closed substrip `L ≤ Im ζ ≤ U` of `-b - π/2 < Im ζ < -a + π/2`. -/
theorem exists_re_le_mem_iUnion_rayLaplaceDomain {σ a b L U : ℝ} (hab : a < b)
    (hL : -b - π / 2 < L) (hU : U < -a + π / 2) :
    ∃ R : ℝ, ∀ ζ : ℂ, R ≤ ζ.re → ζ.im ∈ Icc L U →
      ζ ∈ ⋃ θ ∈ Ioo a b, rayLaplaceDomain σ θ := by
  set δ := min (min ((b - a) / 4) (π / 4)) (min ((L + b + π / 2) / 2) ((-a + π / 2 - U) / 2))
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by positivity)) (lt_min (by linarith)
    (by linarith))
  have h1 : δ ≤ (b - a) / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : δ ≤ π / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : δ ≤ (L + b + π / 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : δ ≤ (-a + π / 2 - U) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (Real.tendsto_exp_atTop.eventually_gt_atTop (σ / Real.sin δ))
  refine ⟨R, fun ζ hζ hη => ?_⟩
  set θ := max (a + δ) (min (b - δ) (-ζ.im))
  have hθ1 : a + δ ≤ θ := le_max_left _ _
  have hθ2 : θ ≤ b - δ := max_le (by linarith) (min_le_left _ _)
  have hθ3 : min (b - δ) (-ζ.im) ≤ θ := le_max_right _ _
  have hlow : -(π / 2 - δ) ≤ ζ.im + θ := by
    rcases le_total (b - δ) (-ζ.im) with h | h
    · rw [min_eq_left h] at hθ3
      linarith [hη.1]
    · rw [min_eq_right h] at hθ3
      linarith [Real.pi_pos]
  have hup : ζ.im + θ ≤ π / 2 - δ := by
    rcases le_total (a + δ) (min (b - δ) (-ζ.im)) with h | h
    · rw [show θ = min (b - δ) (-ζ.im) from max_eq_right h]
      linarith [min_le_right (b - δ) (-ζ.im), Real.pi_pos]
    · rw [show θ = a + δ from max_eq_left h]
      linarith [hη.2]
  have hphase : |ζ.im + θ| ≤ π / 2 - δ := abs_le.mpr ⟨hlow, hup⟩
  have hcos : Real.sin δ ≤ Real.cos (ζ.im + θ) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (ζ.im + θ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hphase
  refine mem_iUnion₂.mpr ⟨θ, ⟨by linarith, by linarith⟩, ?_⟩
  refine mem_rayLaplaceDomain.mpr ⟨hphase.trans_lt (by linarith), ?_⟩
  rw [re_cexp_add_mul_I]
  calc σ < Real.exp ζ.re * Real.sin δ := (div_lt_iff₀ hsin).mp (hR ζ.re hζ)
    _ ≤ _ := mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le

/-- The expansion of `q` at `0` in a closed sector containing the ray `arg t = θ` gives the
expansion at `0+` of `t ↦ e^{iθ} q(t e^{iθ})`, with coefficients `c_s e^{iθα_s}`. -/
private theorem isBigO_ray_sub_sum {q : ℂ → ℂ} {α c : ℕ → ℂ} {a b θ x : ℝ} {N : ℕ}
    (hθπ : θ ∈ Ioc (-π) π) (ha : a ≤ θ) (hb : θ ≤ b)
    (hexp : (fun t => q t - ∑ s ∈ range N, c s * t ^ (α s - 1))
      =O[𝓝[{t | t ≠ 0 ∧ a ≤ arg t ∧ arg t ≤ b}] 0] fun t => ‖t‖ ^ x) :
    (fun t : ℝ => cexp (θ * I) * q (t * cexp (θ * I)) - ∑ s ∈ range N,
      (c s * cexp (θ * I * α s)) * (t : ℂ) ^ (α s - 1)) =O[𝓝[>] 0] fun t => t ^ x := by
  have htend : Tendsto (fun t : ℝ => (t : ℂ) * cexp (θ * I)) (𝓝[>] 0)
      (𝓝[{t | t ≠ 0 ∧ a ≤ arg t ∧ arg t ≤ b}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
    · simpa using ((continuous_ofReal.mul continuous_const).tendsto (0 : ℝ)
        (f := fun t : ℝ => (t : ℂ) * cexp (θ * I))).mono_left nhdsWithin_le_nhds
    · have harg : arg ((t : ℂ) * cexp (θ * I)) = θ := by
        rw [exp_mul_I]
        exact arg_mul_cos_add_sin_mul_I ht hθπ
      exact ⟨mul_ne_zero (ofReal_ne_zero.mpr (ne_of_gt ht)) (exp_ne_zero _), harg.symm ▸ ha,
        harg.symm ▸ hb⟩
  refine ((hexp.comp_tendsto htend).const_mul_left (cexp (θ * I))).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, mul_sub, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [ofReal_mul_cpow (le_of_lt ht), cpow_def_of_ne_zero (exp_ne_zero _),
      log_exp (by simpa using hθπ.1) (by simpa using hθπ.2)]
    have he : cexp (θ * I) * cexp (θ * I * (α s - 1)) = cexp (θ * I * α s) := by
      rw [← exp_add]
      ring_nf
    linear_combination (c s * (t : ℂ) ^ (α s - 1)) * he
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, norm_ofReal_mul_cexp ht]

/-- On the closed strip `|Im ζ + θ| ≤ π/2 - δ` with `δ > -π/2`, `Im (ζ + iθ) ∈ (-π, π]`. -/
private theorem eventually_im_mem {θ δ : ℝ} (hδ : -(π / 2) < δ) :
    ∀ᶠ ζ in comap Complex.re atTop ⊓ 𝓟 {ζ : ℂ | |ζ.im + θ| ≤ π / 2 - δ},
      -π < (ζ + θ * I).im ∧ (ζ + θ * I).im ≤ π := by
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with ζ hζ
  have := abs_le.mp (show |ζ.im + θ| ≤ π / 2 - δ from hζ)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one]
  constructor <;> linarith [Real.pi_pos]

/-- The map `ζ ↦ e^{ζ + iθ}` sends `Re ζ → ∞` in the strip `|Im ζ + θ| ≤ π/2 - δ` to `w → ∞` in
the sector `|arg w| ≤ π/2 - δ`. -/
private theorem tendsto_cexp_add_mul_I (θ δ : ℝ) :
    Tendsto (fun ζ => cexp (ζ + θ * I))
      (comap Complex.re atTop ⊓ 𝓟 {ζ : ℂ | |ζ.im + θ| ≤ π / 2 - δ})
      (Bornology.cobounded ℂ ⊓ 𝓟 {w | |arg w| ≤ π / 2 - δ}) := by
  refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
  · simpa [norm_exp] using tendsto_comap.mono_left inf_le_left
  rcases le_or_gt δ (-(π / 2)) with hδ | hδ
  · exact Eventually.of_forall fun ζ =>
      show _ ≤ _ from (abs_arg_le_pi (cexp (ζ + θ * I))).trans (by linarith)
  filter_upwards [eventually_im_mem hδ, mem_inf_of_right (mem_principal_self _)] with ζ hζ hζ'
  rw [← log_im, log_exp hζ.1 hζ.2]
  simpa using hζ'

/-- **Watson's lemma along a rotated ray**, in logarithmic coordinates (DLMF 2.4.1 and §2.4(i)).
Let `q` be complex differentiable in the sector `α₁ < arg t < α₂`, with `-π ≤ α₁` and `α₂ ≤ π`, and
suppose that in every closed subsector `α₁ + δ ≤ arg t ≤ α₂ - δ`,
`q(t) - ∑_{s<N} c_s t^{α_s - 1} = O(|t|^{Re α_N - 1})` as `t → 0` for every `N`, with
`Re α_s > 0`, and `q(t) = O(e^{σ|t|})` as `t → ∞`. Then for `θ ∈ (α₁, α₂)` and `δ > 0`,
`rayLaplace q θ ζ ∼ ∑ Γ(α_s) c_s e^{-α_s ζ}` as `Re ζ → ∞` with `|Im ζ + θ| ≤ π/2 - δ`: for every
`N` the remainder after `N` terms is `O(e^{-α_N ζ})`. This is an asymptotic expansion in DLMF's
sense when `Re α_s` is strictly increasing; for `δ ≥ π/2` the filter is trivial or the line
`Im ζ = -θ`. -/
theorem hasAsymptoticExpansion_rayLaplace {q : ℂ → ℂ} {α₁ α₂ σ θ δ : ℝ} {α c : ℕ → ℂ}
    (hα₁ : -π ≤ α₁) (hα₂ : α₂ ≤ π)
    (hq : DifferentiableOn ℂ q {t | t ≠ 0 ∧ α₁ < arg t ∧ arg t < α₂})
    (hα : ∀ s, 0 < (α s).re)
    (hexp : ∀ δ > 0, ∀ N, (fun t => q t - ∑ s ∈ range N, c s * t ^ (α s - 1))
      =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}] 0] fun t => ‖t‖ ^ ((α N).re - 1))
    (hgrowth : ∀ δ > 0,
      q =O[Bornology.cobounded ℂ ⊓ 𝓟 {t | α₁ + δ ≤ arg t ∧ arg t ≤ α₂ - δ}]
        fun t => Real.exp (σ * ‖t‖))
    (hθ : θ ∈ Ioo α₁ α₂) (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap Complex.re atTop ⊓ 𝓟 {ζ | |ζ.im + θ| ≤ π / 2 - δ})
      (fun s ζ => cexp (-(α s * ζ))) (fun s => Gamma (α s) * c s) (rayLaplace q θ) := by
  set δ₀ := min (θ - α₁) (α₂ - θ)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith [hθ.1]) (by linarith [hθ.2])
  have h1 : δ₀ ≤ θ - α₁ := min_le_left _ _
  have h2 : δ₀ ≤ α₂ - θ := min_le_right _ _
  have hθπ : θ ∈ Ioc (-π) π := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  -- the bound on the ray, and the integrability of the Laplace integrand
  have hzero : q =O[𝓝[{t | t ≠ 0 ∧ α₁ + δ₀ ≤ arg t ∧ arg t ≤ α₂ - δ₀}] 0]
      fun t => ‖t‖ ^ ((α 0).re - 1) := by
    simpa using hexp δ₀ hδ₀ 0
  obtain ⟨C, hC⟩ := exists_norm_le_of_isBigO (a := θ) (b := θ) hα₁ hα₂ hδ₀
    (by simp only [min_self]; linarith) (by simp only [max_self]; linarith) hq hzero
    (hgrowth δ₀ hδ₀)
  have hcont : ContinuousOn (fun r : ℝ => q (r * cexp (θ * I))) (Ioi 0) := fun r hr =>
    ((hq.differentiableAt (sector_mem_nhds hα₁ hα₂ hr hθ)).continuousAt.comp
      (f := fun r : ℝ => (r : ℂ) * cexp (θ * I)) (by fun_prop)).continuousWithinAt
  set Q : ℝ → ℂ := fun t => cexp (θ * I) * q (t * cexp (θ * I))
  have hint : IntegrableOn (fun t => Real.exp (-(max σ 0 + 1) * t) • Q t) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_smul_ray (hα 0) (le_max_right σ 0)
      (lt_add_one _) hcont fun r hr => hC r hr θ (by simp)).const_mul (cexp (θ * I)))
      (fun t _ => ?_) measurableSet_Ioi
    simp only [Q, Complex.real_smul]
    ring
  have hray (N : ℕ) := isBigO_ray_sub_sum (c := c) hθπ (by linarith) (by linarith)
    (hexp δ₀ hδ₀ N)
  -- Watson's lemma in a sector, pulled back along `ζ ↦ e^{ζ + iθ}`
  have hW := hasAsymptoticExpansion_laplace_sector_of_re_pos hα hδ hint hray
  have hL := eventually_im_mem (θ := θ) (by linarith [Real.pi_pos] : -(π / 2) < δ)
  have htend := tendsto_cexp_add_mul_I θ δ
  refine ((hW.comp_tendsto htend).smul_scale (ψ := fun s ζ => cexp (-(α s * ζ)))
    (κ := fun s => cexp (-(α s * (θ * I)))) fun s => ?_).congr_coeff (fun s => ?_) |>.congr' ?_
  · filter_upwards [hL] with ζ hζ
    rw [cpow_def_of_ne_zero (exp_ne_zero _), log_exp hζ.1 hζ.2, ← exp_add]
    ring_nf
  · have he : cexp (-(α s * (θ * I))) * cexp (θ * I * α s) = 1 := by
      rw [← exp_add, show -(α s * (θ * I)) + θ * I * α s = 0 by ring, exp_zero]
    rw [smul_eq_mul]
    linear_combination (Gamma (α s) * c s) * he
  · refine Eventually.of_forall fun ζ => ?_
    simp only [Function.comp_apply, rayLaplace_def, Q, ← integral_const_mul]
    congr 1
    funext r
    ring

/-- For `q(t) = t^{α - 1}` with `Re α > 0`, the Laplace integral along every ray `θ ∈ (-π, π]` is
`Γ(α) e^{-αζ}` on the strip `|Im ζ + θ| < π/2`: the value does not depend on `θ`, and the
expansion of `Asymptotics.hasAsymptoticExpansion_rayLaplace` has the single term
`Γ(α) e^{-αζ}`. -/
theorem rayLaplace_cpow_sub_one {α ζ : ℂ} {θ : ℝ} (hα : 0 < α.re) (hθ : θ ∈ Ioc (-π) π)
    (hζ : |ζ.im + θ| < π / 2) :
    rayLaplace (fun t => t ^ (α - 1)) θ ζ = Gamma α * cexp (-(α * ζ)) := by
  have hw : 0 < (cexp (ζ + θ * I)).re := by
    rw [re_cexp_add_mul_I]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hζ))
  have hlog : log (cexp (ζ + θ * I)) = ζ + θ * I := by
    apply log_exp <;> simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero,
      mul_one] <;> linarith [(abs_lt.mp hζ).1, (abs_lt.mp hζ).2, Real.pi_pos]
  have hi : ∫ r in Ioi (0 : ℝ), cexp (-(cexp (ζ + θ * I) * r)) *
      ((r : ℂ) * cexp (θ * I)) ^ (α - 1) =
        Gamma α * cexp (ζ + θ * I) ^ (-α) * cexp (θ * I * (α - 1)) := by
    rw [← integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα hw, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [ofReal_mul_cpow (le_of_lt hr), cpow_def_of_ne_zero (exp_ne_zero _),
      log_exp (by simpa using hθ.1) (by simpa using hθ.2)]
    ring
  have he : cexp (θ * I) * (cexp ((ζ + θ * I) * -α) * cexp (θ * I * (α - 1))) =
      cexp (-(α * ζ)) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  rw [rayLaplace_def, hi, cpow_def_of_ne_zero (exp_ne_zero _), hlog]
  linear_combination Gamma α * he

end Asymptotics
