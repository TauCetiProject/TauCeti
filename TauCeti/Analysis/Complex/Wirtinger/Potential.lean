/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Pompeiu.Holder.Basic
import TauCeti.Analysis.Complex.Pompeiu.Parameter
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Local solutions of the inhomogeneous Cauchy–Riemann equation

The Cauchy transform gives a right inverse for `bar∂` on compactly supported `Cⁿ`
functions into a complex Banach space, for `n ≥ 1`. Cutting off the source inside an
open set gives a solution on any compact subset, hence near any specified point of an open
domain, with the same regularity.
This supplies integrating factors for scalar Cauchy–Riemann equations.

The construction uses the right-inverse identity in `TauCeti.Analysis.Complex.Pompeiu.Basic`,
where the transform normalized by `(2π)⁻¹` inverts `2 bar∂`.

The same construction works for families. Cut off a family `f`, jointly `C^n` on `s ×ˢ U` for an
open set `U ⊆ ℂ`, by a fixed smooth function of the plane variable which equals `1` near a
compact set `K ⊆ U`. Its normalized transform (`TauCeti.Analysis.Complex.Pompeiu.Parameter`) is
a family `u`, jointly `C^n` on `s ×ˢ univ`, with `bar∂ (u p) = f p` near `K` for every parameter
`p ∈ s`. The cutoff does not depend on the parameter, so `s` need not be shrunk, and `u` is
holomorphic in those parameters in which `f` is. This is the one-variable step of the
`bar∂`-Poincaré lemma on polydiscs, which solves in one conjugate variable while keeping smooth
dependence on some of the other variables and holomorphic dependence on the rest.

## Main results

* `IsCompact.exists_contDiff_conjWirtingerDeriv_apply_one_eq`: a solution of `bar∂ g = f` on a
  compact subset of the domain of `f`.
* `TauCeti.exists_contDiff_conjWirtingerDeriv_apply_one_eventually_eq`: a local solution of
  `bar∂ g = f` near a point of the domain of `f`.
* `TauCeti.exists_contDiff_conjWirtingerDeriv_apply_one_eq_and_norm_le`: a solution of
  `bar∂ g = a` on a closed disc `|z - c| ≤ r` with `‖g‖ ≤ 4 R B` there, for a source bounded by
  `B` on a larger disc `|z - c| < R`.
* `TauCeti.exists_analyticOnNhd_norm_sub_le_of_norm_conjWirtingerDeriv_apply_one_le`: a function
  with `‖bar∂ F‖ ≤ ε` on the disc `|z - c| < R` is within `4 R ε` of a holomorphic function on
  every smaller closed disc.
* `TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_one_eventually_eq_with_param`: local
  solutions of `bar∂ u = f` depending smoothly on parameters.
* `TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_one_eventually_eq_with_holomorphic_param`:
  local solutions depending smoothly on some parameters and holomorphically on the others.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter I, Theorem 1.2.2.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0,
  §§1–2 (the `bar∂`-Poincaré lemma in one and in several variables, where the solution depends
  holomorphically on the remaining variables).
-/

public noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real Convolution ContDiff

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  {n : ℕ∞}

/-- A compactly supported `Cⁿ` source, for `n ≥ 1`, has a global `Cⁿ` `bar∂` primitive. -/
theorem exists_contDiff_conjWirtingerDeriv_apply_one_eq_of_hasCompactSupport {f : ℂ → W}
    (hn : 1 ≤ n) (hf : ContDiff ℝ n f) (hfc : HasCompactSupport f) :
    ∃ g : ℂ → W, ContDiff ℝ n g ∧ ∀ z, conjWirtingerDeriv g z 1 = f z :=
  ⟨cauchyTransform f, hfc.contDiff_cauchyTransform hf,
    hfc.conjWirtingerDeriv_cauchyTransform (hf.of_le (by exact_mod_cast hn))⟩

/-- A `Cⁿ` source on an open set `U ⊆ ℂ`, for `n ≥ 1`, admits a global `Cⁿ` function whose `bar∂`
agrees with the source on any compact subset `K ⊆ U`. -/
theorem _root_.IsCompact.exists_contDiff_conjWirtingerDeriv_apply_one_eq {f : ℂ → W}
    {K U : Set ℂ} (hK : IsCompact K) (hn : 1 ≤ n) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ n f U) :
    ∃ g : ℂ → W, ContDiff ℝ n g ∧ ∀ z ∈ K, conjWirtingerDeriv g z 1 = f z := by
  obtain ⟨χ, hχ, -, hχK, hχc, hχU⟩ := hK.exists_contDiff_cutoff hU hKU
  obtain ⟨g, hg, heq⟩ := exists_contDiff_conjWirtingerDeriv_apply_one_eq_of_hasCompactSupport hn
    (hf.contDiff_smul_of_tsupport_subset hU (hχ.of_le (by exact_mod_cast le_top)).contDiffOn hχU)
    hχc.smul_right
  refine ⟨g, hg, fun z hz ↦ ?_⟩
  have hχz : χ z = 1 := interior_subset (hχK hz)
  rw [heq, hχz, one_smul]

/-- A `Cⁿ` source on an open domain, for `n ≥ 1`, admits a global `Cⁿ` function whose
`bar∂` agrees with the source near any specified point of the domain. -/
theorem exists_contDiff_conjWirtingerDeriv_apply_one_eventually_eq {f : ℂ → W} {U : Set ℂ}
    (hn : 1 ≤ n) (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) {z : ℂ} (hz : z ∈ U) :
    ∃ g : ℂ → W, ContDiff ℝ n g ∧ ∀ᶠ w in 𝓝 z, conjWirtingerDeriv g w 1 = f w := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  obtain ⟨g, hg, heq⟩ :=
    (isCompact_closedBall z (r / 2)).exists_contDiff_conjWirtingerDeriv_apply_one_eq hn hU
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub) hf
  exact ⟨g, hg, eventually_of_mem (Metric.closedBall_mem_nhds z (half_pos hr)) heq⟩

/-! ### Bounded solutions on discs -/

section Disc

open Metric Function

omit [CompleteSpace W] in
/-- A cutoff `0 ≤ ψ ≤ 1` supported in `ball c R` times a function bounded by `M ≥ 0` on
`ball c R` is bounded by `M` everywhere. -/
private lemma norm_smul_le_of_mem_ball {ψ : ℂ → ℝ} {D : ℂ → W} {c : ℂ} {R M : ℝ} (hM : 0 ≤ M)
    (hψ₀ : ∀ z, 0 ≤ ψ z) (hψ₁ : ∀ z, ψ z ≤ 1) (hψR : tsupport ψ ⊆ ball c R)
    (hD : ∀ z ∈ ball c R, ‖D z‖ ≤ M) (z : ℂ) : ‖ψ z • D z‖ ≤ M := by
  by_cases hz : z ∈ ball c R
  · rw [norm_smul, Real.norm_of_nonneg (hψ₀ z)]
    simpa using mul_le_mul (hψ₁ z) (hD z hz) (norm_nonneg _) zero_le_one
  · simpa [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hψR h)] using hM

omit [CompleteSpace W] in
/-- A cutoff from the closed disc `|z - c| ≤ r` to the disc `|z - c| < R`: a bump `ψ`, equal to
one on a closed disc of radius `ψ.rIn > r` and supported in `ball c R`, such that the Cauchy
transform of `ψ D`, for any `D` bounded by `M` on `ball c R`, is at most `4 R M` on the smaller
disc. -/
private lemma exists_contDiffBump_norm_cauchyTransform_smul_le {c : ℂ} {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R) :
    ∃ ψ : ContDiffBump c, r < ψ.rIn ∧ tsupport ψ ⊆ ball c R ∧
      ∀ {D : ℂ → W} {M : ℝ}, 0 ≤ M → (∀ z ∈ ball c R, ‖D z‖ ≤ M) →
        ∀ z ∈ closedBall c r, ‖cauchyTransform (fun y ↦ ψ y • D y) z‖ ≤ 4 * R * M := by
  let ψ : ContDiffBump c := ⟨(2 * r + R) / 3, (r + 2 * R) / 3, by linarith, by linarith⟩
  have hψR : tsupport ψ ⊆ ball c R := by
    rw [ψ.tsupport_eq]
    exact closedBall_subset_ball (by simp only [ψ]; linarith)
  refine ⟨ψ, by simp only [ψ]; linarith, hψR, fun {D M} hM hD z hz ↦ ?_⟩
  rw [cauchyTransform_apply]
  calc _ ≤ 2 * (ψ.rOut + r) * M := norm_pi_inv_smul_integral_sub_inv_smul_le ψ.rOut_pos.le hr
        (fun y hy ↦ ball_subset_closedBall (ψ.support_eq ▸ support_smul_subset_left _ _ hy))
        (norm_smul_le_of_mem_ball hM ψ.nonneg' (fun _ ↦ ψ.le_one) hψR hD) hz
    _ ≤ 4 * R * M := by
        have : ψ.rOut + r ≤ 2 * R := by simp only [ψ]; linarith
        nlinarith

/-- **A bounded solution of `bar∂g = a`.** If `a` is `C¹` on the disc `|z - c| < R` and bounded
there by `B`, then on every smaller closed disc `|z - c| ≤ r` the equation `bar∂g = a` has a
solution `g`, `C¹` on the whole plane, with `‖g‖ ≤ 4 R B` there. It is the Cauchy transform of `a`
cut off to the disc. -/
theorem exists_contDiff_conjWirtingerDeriv_apply_one_eq_and_norm_le
    {a : ℂ → W} {c : ℂ} {r R B : ℝ} (hrR : r < R) (ha : ContDiffOn ℝ 1 a (ball c R))
    (hB : ∀ z ∈ ball c R, ‖a z‖ ≤ B) :
    ∃ g : ℂ → W, ContDiff ℝ 1 g ∧
      ∀ z ∈ closedBall c r, conjWirtingerDeriv g z 1 = a z ∧ ‖g z‖ ≤ 4 * R * B := by
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨0, contDiff_const, fun z hz ↦ absurd hz (by simp [closedBall_eq_empty.2 hr])⟩
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB c (mem_ball_self (hr.trans_lt hrR)))
  obtain ⟨ψ, hrψ, hψR, hψT⟩ := exists_contDiffBump_norm_cauchyTransform_smul_le (W := W) hr hrR
  have hu : ContDiff ℝ 1 fun z ↦ ψ z • a z :=
    ha.contDiff_smul_of_tsupport_subset isOpen_ball ψ.contDiff.contDiffOn hψR
  have huc : HasCompactSupport fun z ↦ ψ z • a z := ψ.hasCompactSupport.smul_right
  refine ⟨cauchyTransform _, huc.contDiff_cauchyTransform hu, fun z hz ↦ ⟨?_, hψT hB₀ hB z hz⟩⟩
  rw [huc.conjWirtingerDeriv_cauchyTransform hu,
    ψ.one_of_mem_closedBall (closedBall_subset_closedBall hrψ.le hz), one_smul]

omit [CompleteSpace W] in
/-- Both terms of `bar∂(ψ F)` in `conjWirtingerDeriv_smul_apply_of_tsupport_subset` are
continuous on the whole plane. -/
private lemma continuous_smul_conjWirtingerDeriv_and_continuous_conjWirtingerDeriv_smul
    {ψ : ℂ → ℝ} {F : ℂ → W} {U : Set ℂ} (hU : IsOpen U) (hψ : ContDiff ℝ 1 ψ)
    (hψU : tsupport ψ ⊆ U) (hF : ContDiffOn ℝ 1 F U) :
    Continuous (fun z ↦ ψ z • conjWirtingerDeriv F z 1) ∧
      Continuous (fun z ↦ conjWirtingerDeriv (fun y ↦ (ψ y : ℂ)) z 1 • F z) := by
  have hcont : ContinuousOn (fun z ↦ conjWirtingerDeriv F z 1) U := fun z hz ↦
    ((hF.contDiffAt (hU.mem_nhds hz)).conjWirtingerDeriv_apply (m := 0) le_rfl
      1).continuousAt.continuousWithinAt
  have hφ : tsupport (fun z ↦ conjWirtingerDeriv (fun y ↦ (ψ y : ℂ)) z 1) ⊆ U := by
    refine (closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport _)).trans hψU
    by_contra hz'
    exact hz (by simp [conjWirtingerDeriv_ofReal_comp_of_notMem_tsupport hz'])
  exact ⟨((contDiffOn_zero.2 hcont).contDiff_smul_of_tsupport_subset hU
      (hψ.of_le (by norm_num)).contDiffOn hψU).continuous,
    ((contDiffOn_zero.2 hF.continuousOn).contDiff_smul_of_tsupport_subset (𝕜 := ℂ) hU
      (contDiffOn_zero.2 ((ofRealCLM.contDiff.comp hψ).continuous_conjWirtingerDeriv_apply
        1).continuousOn) hφ).continuous⟩

/-- **Nearly holomorphic functions are close to holomorphic ones.** If `F` is `C¹` on the disc
`|z - c| < R` with `‖bar∂F‖ ≤ ε` there, then on every smaller closed disc `|z - c| ≤ ρ` it is
within `4 R ε` of a function `k` analytic on that closed disc. -/
theorem exists_analyticOnNhd_norm_sub_le_of_norm_conjWirtingerDeriv_apply_one_le
    {F : ℂ → W} {c : ℂ} {ρ R ε : ℝ} (hρR : ρ < R) (hF : ContDiffOn ℝ 1 F (ball c R))
    (hε : ∀ z ∈ ball c R, ‖conjWirtingerDeriv F z 1‖ ≤ ε) :
    ∃ k : ℂ → W, AnalyticOnNhd ℂ k (closedBall c ρ) ∧
      ∀ z ∈ closedBall c ρ, ‖F z - k z‖ ≤ 4 * R * ε := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · exact ⟨0, fun z hz ↦ absurd hz (by simp [closedBall_eq_empty.2 hρ]),
      fun z hz ↦ absurd hz (by simp [closedBall_eq_empty.2 hρ])⟩
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans (hε c (mem_ball_self (hρ.trans_lt hρR)))
  -- A cutoff `ψ` equal to one beyond `ρ` and supported inside `ball c R`, and the two terms
  -- `D₁ = ψ bar∂F`, small, and `D₂ = (bar∂ψ) F`, vanishing where `ψ = 1`, of `bar∂(ψ F)`.
  obtain ⟨ψ, hρψ, hψR, hψT⟩ := exists_contDiffBump_norm_cauchyTransform_smul_le (W := W) hρ hρR
  set D₁ : ℂ → W := fun z ↦ ψ z • conjWirtingerDeriv F z 1
  set D₂ : ℂ → W := fun z ↦ conjWirtingerDeriv (fun y ↦ (ψ y : ℂ)) z 1 • F z with hD₂_def
  obtain ⟨hD₁c, hD₂c⟩ := continuous_smul_conjWirtingerDeriv_and_continuous_conjWirtingerDeriv_smul
    isOpen_ball ψ.contDiff hψR hF
  have hcpt {D : ℂ → W} (hD : ∀ z ∉ tsupport ψ, D z = 0) : HasCompactSupport D :=
    HasCompactSupport.intro ψ.hasCompactSupport hD
  have hψ₀ {z : ℂ} (hz : z ∉ tsupport ψ) : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
  have hD₁s : HasCompactSupport D₁ := hcpt fun z hz ↦ by simp [D₁, hψ₀ hz]
  have hD₂s : HasCompactSupport D₂ := hcpt fun z hz ↦ by
    simp [hD₂_def, conjWirtingerDeriv_ofReal_comp_of_notMem_tsupport hz]
  have hu : ContDiff ℝ 1 fun z ↦ ψ z • F z :=
    hF.contDiff_smul_of_tsupport_subset isOpen_ball ψ.contDiff.contDiffOn hψR
  have huc : HasCompactSupport fun z ↦ ψ z • F z := hcpt fun z hz ↦ by simp [hψ₀ hz]
  -- `D₂` vanishes on the disc where `ψ = 1`, so its Cauchy transform is holomorphic there.
  have hsupp : ball c ψ.rIn ⊆ (tsupport D₂)ᶜ := fun z hz ↦
    notMem_tsupport_iff_eventuallyEq.2 (by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      have hone : (fun y ↦ (ψ y : ℂ)) =ᶠ[𝓝 y] fun _ ↦ 1 := by
        filter_upwards [isOpen_ball.mem_nhds hy] with x hx
        rw [ψ.one_of_mem_closedBall (ball_subset_closedBall hx), ofReal_one]
      simp [hD₂_def, hone.conjWirtingerDeriv_eq])
  refine ⟨cauchyTransform D₂, (DifferentiableOn.analyticOnNhd
    ((differentiableOn_cauchyTransform_compl_tsupport
      (hD₂c.integrable_of_hasCompactSupport hD₂s)).mono hsupp) isOpen_ball).mono
      (closedBall_subset_ball hρψ), fun z hz ↦ ?_⟩
  -- On the disc `ψ F = F` is the Cauchy transform of `D₁ + D₂`.
  have hT := huc.cauchyTransform_conjWirtingerDeriv hu z
  rw [show (fun z ↦ conjWirtingerDeriv (fun z ↦ ψ z • F z) z 1) = D₁ + D₂ from
      funext fun z ↦ conjWirtingerDeriv_smul_apply_of_tsupport_subset ψ.contDiff hψR
        (fun x hx ↦ (hF.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero) z 1,
    cauchyTransform_add hD₁c hD₁s hD₂c hD₂s, Pi.add_apply,
    ψ.one_of_mem_closedBall (closedBall_subset_closedBall hρψ.le hz), one_smul] at hT
  rw [← hT, add_sub_cancel_right]
  exact hψT hε₀ hε z hz

end Disc

/-! ### Local solutions of `bar∂ u = f` with parameters -/

section LocalSolution

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {P : Type*} {χ : ℂ → ℝ}
  {U K : Set ℂ}

/-- The family `f` cut off by `χ` in the plane variable and divided by `π`, so that its Cauchy
transform `cutoffTransform χ f` solves `bar∂ u = χ f`. -/
private noncomputable def cutoffFamily (χ : ℂ → ℝ) (f : P → ℂ → F) (p : P) (z : ℂ) : F :=
  ((π : ℂ)⁻¹ * χ z) • f p z

/-- The Cauchy transform `w ↦ ∫ (w - z)⁻¹ • π⁻¹ χ z f p z` of the cut-off family. -/
private noncomputable def cutoffTransform (χ : ℂ → ℝ) (f : P → ℂ → F) (p : P) (w : ℂ) : F :=
  ∫ z, (w - z)⁻¹ • cutoffFamily χ f p z

/-- The cut-off family vanishes off the support of `χ`. -/
private theorem cutoffFamily_eq_zero (f : P → ℂ → F) (p : P) {z : ℂ} (hz : z ∉ tsupport χ) :
    cutoffFamily χ f p z = 0 := by
  simp [cutoffFamily, image_eq_zero_of_notMem_tsupport hz]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The cut-off family is jointly `Cⁿ` in the parameter and the point, over the whole plane. -/
private theorem contDiffOn_cutoffFamily {f : P → ℂ → F} {s : Set P} (hs : IsOpen s)
    (hU : IsOpen U) (hχ : ContDiff ℝ n χ) (hχU : tsupport χ ⊆ U)
    (hf : ContDiffOn ℝ n ↿f (s ×ˢ U)) :
    ContDiffOn ℝ n ↿(cutoffFamily χ f) (s ×ˢ univ) := by
  rintro ⟨p, z⟩ ⟨hp, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hz : z ∈ tsupport χ
  · have hc : ContDiff ℝ n fun x : P × ℂ ↦ (π : ℂ)⁻¹ * (χ x.2 : ℂ) :=
      contDiff_const.mul (ofRealCLM.contDiff.comp (hχ.comp contDiff_snd))
    exact hc.contDiffAt.smul (hf.contDiffAt ((hs.prod hU).mem_nhds (mk_mem_prod hp (hχU hz))))
  · -- Off the support of `χ`, the family vanishes near `(p, z)`.
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod (isClosed_tsupport χ).isOpen_compl).mem_nhds
      (mk_mem_prod (mem_univ p) hz)] with x hx
    exact cutoffFamily_eq_zero f x.1 hx.2

/-- The cut-off transform is jointly `Cⁿ` in the parameter and the point. -/
private theorem contDiffOn_cutoffTransform {f : P → ℂ → F} {s : Set P} (hs : IsOpen s)
    (hU : IsOpen U) (hχ : ContDiff ℝ n χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hf : ContDiffOn ℝ n ↿f (s ×ˢ U)) :
    ContDiffOn ℝ n ↿(cutoffTransform χ f) (s ×ˢ univ) :=
  contDiffOn_integral_sub_inv_smul_with_param hs hχc.isCompact
    (fun p _ _ hz ↦ cutoffFamily_eq_zero f p hz) (contDiffOn_cutoffFamily hs hU hχ hχU hf)

variable [CompleteSpace F]

/-- The cut-off transform solves `bar∂ u = χ f`. -/
private theorem conjWirtingerDeriv_cutoffTransform {f : P → ℂ → F} {s : Set P} (hn : 1 ≤ n)
    (hs : IsOpen s) (hU : IsOpen U) (hχ : ContDiff ℝ n χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (hf : ContDiffOn ℝ n ↿f (s ×ˢ U)) {p : P} (hp : p ∈ s) (w : ℂ) :
    conjWirtingerDeriv (cutoffTransform χ f p) w 1 = (χ w : ℂ) • f p w := by
  have hg : ContDiff ℝ 1 (cutoffFamily χ f p) :=
    ((contDiffOn_cutoffFamily hs hU hχ hχU hf).comp_contDiff (contDiff_const.prodMk contDiff_id)
      fun z ↦ mk_mem_prod hp (mem_univ z)).of_le (by exact_mod_cast hn)
  have hc : HasCompactSupport (cutoffFamily χ f p) :=
    .intro hχc.isCompact fun z hz ↦ cutoffFamily_eq_zero f p hz
  unfold cutoffTransform
  rw [hc.conjWirtingerDeriv_integral_sub_inv_smul_apply_one hg, cutoffFamily, smul_smul,
    ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]

/-- The cut-off transform of a family holomorphic in a complex parameter is holomorphic in that
parameter. -/
private theorem differentiableAt_cutoffTransform {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℂ Q] {f : Q → ℂ → F} {s : Set Q} (hn : 1 ≤ n) (hs : IsOpen s) (hU : IsOpen U)
    (hχ : ContDiff ℝ n χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hf : ContDiffOn ℝ n ↿f (s ×ˢ U))
    (hfq : ∀ q ∈ s, ∀ z ∈ U, DifferentiableAt ℂ (fun q ↦ f q z) q) {q : Q} (hq : q ∈ s)
    (w : ℂ) :
    DifferentiableAt ℂ (fun q ↦ cutoffTransform χ f q w) q := by
  refine differentiableAt_integral_sub_inv_smul_with_param hs hχc.isCompact
    (fun q _ _ hz ↦ cutoffFamily_eq_zero f q hz)
    ((contDiffOn_cutoffFamily hs hU hχ hχU hf).of_le (by exact_mod_cast hn)) hq (fun z ↦ ?_) w
  by_cases hz : z ∈ tsupport χ
  · exact (hfq q hq z (hχU hz)).const_smul _
  · exact (differentiableAt_const (0 : F)).congr_of_eventuallyEq
      (.of_forall fun q ↦ cutoffFamily_eq_zero f q hz)

/-- **Local solutions of `bar∂ u = f` with smooth parameters.** Let `f` be a family of maps
`ℂ → F` which is jointly `Cⁿ`, `1 ≤ n`, on `s ×ˢ U` for an open set `s` of parameters and an
open set `U ⊆ ℂ`, and let `K ⊆ U` be compact. Then some family `u`, jointly `Cⁿ` on `s ×ˢ univ`,
satisfies `bar∂ (u p) = f p` near `K` for every `p ∈ s`, on a neighbourhood of `K` independent
of `p`. No shrinking of the parameter domain is needed. -/
theorem exists_contDiffOn_conjWirtingerDeriv_apply_one_eventually_eq_with_param {f : P → ℂ → F}
    {s : Set P} (hn : 1 ≤ n) (hs : IsOpen s) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ n ↿f (s ×ˢ U)) :
    ∃ u : P → ℂ → F, ContDiffOn ℝ n ↿u (s ×ˢ univ) ∧
      ∀ᶠ z in 𝓝ˢ K, ∀ p ∈ s, conjWirtingerDeriv (u p) z 1 = f p z := by
  obtain ⟨χ, hχ, -, hχK, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  have hχn : ContDiff ℝ n χ := hχ.of_le (by exact_mod_cast le_top)
  refine ⟨cutoffTransform χ f, contDiffOn_cutoffTransform hs hU hχn hχc hχU hf, ?_⟩
  filter_upwards [eventually_nhdsSet_iff_forall.2 hχK] with z hz p hp
  simp [conjWirtingerDeriv_cutoffTransform hn hs hU hχn hχc hχU hf hp, hz]

/-- **Local solutions of `bar∂ u = f` with smooth and holomorphic parameters.** Let `f` be a
family of maps `ℂ → F` indexed by `P × Q`, for a real normed space `P` and a complex normed space
`Q`, which is jointly `Cⁿ`, `1 ≤ n`, on `s ×ˢ U` for an open set `s ⊆ P × Q` and an open set
`U ⊆ ℂ`, and holomorphic in `q ∈ Q` at every point of `s ×ˢ U`. Let `K ⊆ U` be compact. Then some
family `u`, jointly `Cⁿ` on `s ×ˢ univ`, satisfies `bar∂ (u x) = f x` near `K` for every `x ∈ s`,
on a neighbourhood of `K` independent of `x`, and is holomorphic in `q` on `s` at every point of
the plane. -/
theorem exists_contDiffOn_conjWirtingerDeriv_apply_one_eventually_eq_with_holomorphic_param
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q] {f : P × Q → ℂ → F} {s : Set (P × Q)}
    (hn : 1 ≤ n) (hs : IsOpen s) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ n ↿f (s ×ˢ U))
    (hfq : ∀ x ∈ s, ∀ z ∈ U, DifferentiableAt ℂ (fun q ↦ f (x.1, q) z) x.2) :
    ∃ u : P × Q → ℂ → F, ContDiffOn ℝ n ↿u (s ×ˢ univ) ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ x ∈ s, conjWirtingerDeriv (u x) z 1 = f x z) ∧
      ∀ x ∈ s, ∀ w, DifferentiableAt ℂ (fun q ↦ u (x.1, q) w) x.2 := by
  obtain ⟨χ, hχ, -, hχK, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  have hχn : ContDiff ℝ n χ := hχ.of_le (by exact_mod_cast le_top)
  refine ⟨cutoffTransform χ f, contDiffOn_cutoffTransform hs hU hχn hχc hχU hf, ?_, ?_⟩
  · filter_upwards [eventually_nhdsSet_iff_forall.2 hχK] with z hz x hx
    simp [conjWirtingerDeriv_cutoffTransform hn hs hU hχn hχc hχU hf hx, hz]
  · -- Freeze the smooth parameter `p` and apply the holomorphic statement to the slice.
    rintro ⟨p, q⟩ hx w
    have hι : ContDiff ℝ n fun y : Q × ℂ ↦ ((p, y.1), y.2) :=
      (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    exact differentiableAt_cutoffTransform (f := fun q z ↦ f (p, q) z) hn
      (hs.preimage (Continuous.prodMk_right p)) hU hχn hχc hχU
      (hf.comp hι.contDiffOn fun y hy ↦ mk_mem_prod hy.1 hy.2)
      (fun q hq z hz ↦ hfq (p, q) hq z hz) hx w

end LocalSolution

end TauCeti
