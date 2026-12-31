/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.ZeroTrace
import TauCeti.Analysis.InnerProductSpace.Laplacian.ApplySelf
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Harmonic one-forms and their normal component on the unit ball

Let `E` be a finite-dimensional real inner product space and `u` a one-form on an open subset of
`E`, given with a weak derivative `U`, so that `U x v w = ∂ᵥ (u w)`. If `u` is closed and
divergence-free, that is `U x` is symmetric and `∑ₖ U x bₖ bₖ = 0` for almost every `x`, then `u` is
weakly harmonic, hence almost everywhere equal to a harmonic one-form.

On the unit ball such a one-form is determined by its normal component: if the function `x ↦ u x x`
lies in `W^{1,p}_0`, then `u = 0`. Indeed `x ↦ u x x` is then a harmonic function with zero trace,
so it vanishes, and a closed one-form whose contraction with the position vector field vanishes is
zero, since `t ↦ t u(tx)` is constant.

## Main statements

* `TauCeti.HasWeakFDerivOn.weaklyHarmonicOn_of_sum_eq_zero_of_flip_eq`: closed divergence-free
  one-forms are weakly harmonic.
* `TauCeti.eqOn_zero_of_apply_self_eq_zero_of_fderiv_flip_eq`: a closed one-form on a star-shaped
  open set whose contraction with the position vector field vanishes is zero.
* `TauCeti.HasWeakFDerivOn.ae_eq_zero_of_sum_eq_zero_of_flip_eq_of_w1p0`: a closed divergence-free
  one-form on the unit ball with zero normal component on the sphere is zero.
-/

public section

noncomputable section

namespace TauCeti

open ContinuousLinearMap Filter InnerProductSpace Laplacian LineDeriv MeasureTheory Metric Set
  TopologicalSpace
open scoped Distributions ENNReal Topology

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A closed one-form without radial component is zero.** Let `α` be a one-form, differentiable
with symmetric derivative on an open set `s` that is star-shaped about `0`. If `α x x = 0` for every
`x ∈ s`, then `α = 0` on `s`. -/
theorem eqOn_zero_of_apply_self_eq_zero_of_fderiv_flip_eq [NormedSpace ℝ E] {s : Set E}
    {α : E → E →L[ℝ] V} (hs : IsOpen s) (hstar : StarConvex ℝ 0 s) (hα : DifferentiableOn ℝ α s)
    (hsymm : ∀ x ∈ s, (fderiv ℝ α x).flip = fderiv ℝ α x) (h0 : ∀ x ∈ s, α x x = 0) :
    EqOn α 0 s := by
  intro x hx
  ext v
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ s := fun t ht ↦ by
    simpa using hstar hx (sub_nonneg.2 ht.2) ht.1 (by simp)
  have hat : ∀ y ∈ s, HasFDerivAt α (fderiv ℝ α y) y := fun y hy ↦
    ((hα y hy).differentiableAt (hs.mem_nhds hy)).hasFDerivAt
  -- Differentiating `α y y = 0` and using the symmetry of the derivative.
  have hrad : ∀ y ∈ s, α y v + fderiv ℝ α y y v = 0 := fun y hy ↦ by
    have h1 := (hat y hy).apply_self
    have h2 : HasFDerivAt (fun z ↦ α z z) (0 : E →L[ℝ] V) y :=
      (hasFDerivAt_const (0 : V) y).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hs.mem_nhds hy) h0)
    have h3 := congrArg (fun L : E →L[ℝ] V ↦ L v) (h1.unique h2)
    rw [hsymm y hy] at h3
    simpa using h3
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t • α (t • x) v) 0 t := fun t ht ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ α (t • x)) (fderiv ℝ α (t • x) x) t := by
      simpa [Function.comp_def] using
        (hat _ (hmem t ht)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
    have h2 : HasDerivAt (fun t : ℝ ↦ α (t • x) v) (fderiv ℝ α (t • x) x v) t := by
      simpa using h1.clm_apply (hasDerivAt_const t v)
    have h3 := (hasDerivAt_id' t).fun_smul h2
    have h4 := hrad _ (hmem t ht)
    rwa [one_smul, add_comm, ← smul_apply, ← map_smul_of_tower, h4] at h3
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (by simp)
  simpa using hconst

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] {μ : Measure E} {Ω : Opens E}

/-- **Closed divergence-free one-forms are weakly harmonic.** If the one-form `u` has a weak
derivative `U` on `Ω` which is symmetric and has `∑ₖ U x bₖ bₖ = 0` for almost every `x ∈ Ω`, then
`u` is weakly harmonic on `Ω`. -/
theorem HasWeakFDerivOn.weaklyHarmonicOn_of_sum_eq_zero_of_flip_eq [CompleteSpace V]
    {u : E → E →L[ℝ] V} {U : E → E →L[ℝ] E →L[ℝ] V} (h : HasWeakFDerivOn μ Ω u U)
    (b : OrthonormalBasis ι ℝ E) (hdiv : ∀ᵐ x ∂μ.restrict Ω, ∑ k, U x (b k) (b k) = 0)
    (hcurl : ∀ᵐ x ∂μ.restrict Ω, (U x).flip = U x) : WeaklyHarmonicOn μ Ω u := by
  refine weaklyHarmonicOn_iff.2 ⟨h.locallyIntegrableOn, fun φ ↦ ?_⟩
  ext v
  rw [ContinuousLinearMap.integral_apply (φ.integrable_laplacian_smul le_top
    h.locallyIntegrableOn) v]
  have hc : ∀ e, HasWeakFDerivOn μ Ω (fun x ↦ u x e) fun x ↦ (U x).flip e := fun e ↦
    h.clm_comp (ContinuousLinearMap.apply ℝ V e)
  -- Integration by parts for the component `u e` in the direction `w`.
  have hibp : ∀ (ψ : 𝓓(Ω, ℝ)) (w e : E),
      ∫ x, (∂_{w} ψ : 𝓓(Ω, ℝ)) x • u x e ∂μ = -∫ x, ψ x • U x w e ∂μ := fun ψ w e ↦ by
    have := ((hc e).hasWeakLineDerivOn w).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    simpa only [TestFunction.lineDerivOp_apply, flip_apply] using this
  have hflip : ∀ i, ∫ x, (∂_{b i} φ : 𝓓(Ω, ℝ)) x • U x (b i) v ∂μ =
      ∫ x, (∂_{v} φ : 𝓓(Ω, ℝ)) x • U x (b i) (b i) ∂μ := fun i ↦ by
    have h1 : ∫ x, (∂_{b i} φ : 𝓓(Ω, ℝ)) x • U x (b i) v ∂μ =
        ∫ x, (∂_{b i} φ : 𝓓(Ω, ℝ)) x • U x v (b i) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_imp_of_ae_restrict hcurl] with x hx
      by_cases hxΩ : x ∈ (Ω : Set E)
      · rw [← flip_apply (U x) (b i) v, hx hxΩ]
      · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hxΩ (TestFunction.tsupport_subset _ h'),
          zero_smul, zero_smul]
    rw [h1, ← neg_inj, ← hibp, ← hibp, TestFunction.lineDerivOp_comm]
  have hint : ∀ i, Integrable (fun x ↦ (∂_{v} φ : 𝓓(Ω, ℝ)) x • U x (b i) (b i)) μ := fun i ↦
    TestFunction.integrable_smul _ ((hc (b i)).hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv
  have hL := (hc v).integral_laplacian_smul_eq_neg_sum_integral b φ
  simp only [← TestFunction.lineDerivOp_apply_eq_fderiv, flip_apply] at hL
  simp only [smul_apply, zero_apply]
  rw [hL, neg_eq_zero, Finset.sum_congr rfl fun i _ ↦ hflip i,
    ← integral_finsetSum _ fun i _ ↦ hint i]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hdiv] with x hx
  rw [← Finset.smul_sum, Pi.zero_apply]
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ, smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hxΩ (TestFunction.tsupport_subset _ h'),
      zero_smul]

variable [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Uniqueness for the div–curl system on the unit ball with zero normal component.** Let `u` be a
real one-form with weak derivative `U` on the unit ball. If `u` is closed and divergence-free and
its normal component `x ↦ u x x` belongs to `W^{1,p}_0`, then `u = 0`. -/
theorem HasWeakFDerivOn.ae_eq_zero_of_sum_eq_zero_of_flip_eq_of_w1p0
    {u : E → E →L[ℝ] ℝ} {U : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : HasWeakFDerivOn μ (unitBallOpens E) u U) (b : OrthonormalBasis ι ℝ E)
    (hdiv : ∀ᵐ x ∂μ.restrict (unitBallOpens E), ∑ k, U x (b k) (b k) = 0)
    (hcurl : ∀ᵐ x ∂μ.restrict (unitBallOpens E), (U x).flip = U x)
    (w : W1p0 μ (unitBallOpens E) p)
    (hw : W1p.value (w : W1p μ (unitBallOpens E) p) =ᵐ[μ.restrict (unitBallOpens E)]
      fun x ↦ u x x) :
    u =ᵐ[μ.restrict (unitBallOpens E)] 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ae_of_all _ fun x ↦ by ext v; simp [Subsingleton.elim v 0]
  obtain ⟨g, hg, hug⟩ :=
    (h.weaklyHarmonicOn_of_sum_eq_zero_of_flip_eq b hdiv hcurl).exists_harmonicOnNhd_ae_eq
  have hgC : ContDiffOn ℝ 2 g (unitBallOpens E) := fun x hx ↦ (hg x hx).1.contDiffWithinAt
  have hopen : IsOpen (unitBallOpens E : Set E) := (unitBallOpens E).isOpen
  have hgD : ContinuousOn (fderiv ℝ g) (unitBallOpens E) :=
    hgC.continuousOn_fderiv_of_isOpen hopen (by norm_num)
  have hUg : U =ᵐ[μ.restrict (unitBallOpens E)] fderiv ℝ g :=
    (h.congr_ae hug).ae_eq (hgC.of_le (by norm_num)).hasWeakFDerivOn_fderiv
  -- By continuity `g` is closed and divergence-free everywhere.
  have hdivg : EqOn (fun x ↦ ∑ k, fderiv ℝ g x (b k) (b k)) (fun _ ↦ 0) (unitBallOpens E) :=
    Measure.eqOn_open_of_ae_eq (μ := μ) (by
      filter_upwards [hdiv, hUg] with x hx hx'
      rw [← hx', hx]) hopen (by fun_prop) continuousOn_const
  have hcurlg : EqOn (fun x ↦ (fderiv ℝ g x).flip) (fderiv ℝ g) (unitBallOpens E) :=
    Measure.eqOn_open_of_ae_eq (μ := μ) (by
      filter_upwards [hcurl, hUg] with x hx hx'
      rw [← hx', hx]) hopen ((flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn hgD) hgD
  have hrad : HarmonicOnNhd (fun x ↦ g x x) (unitBallOpens E) := hg.apply_self hopen b hdivg
  have hzero := (W1p0.eq_zero_and_eqOn_of_harmonicOnNhd_unitBall
    (by simpa using hrad) w (by
      rw [← coe_unitBallOpens]
      filter_upwards [hw, hug] with x hx hx'
      rw [hx, hx'])).2
  have hg0 : EqOn g 0 (unitBallOpens E) :=
    eqOn_zero_of_apply_self_eq_zero_of_fderiv_flip_eq hopen
      (by simpa using (convex_ball (0 : E) 1).starConvex (by simp))
      (hgC.differentiableOn two_ne_zero) hcurlg (by
        rwa [coe_unitBallOpens])
  exact hug.trans (eventuallyEq_of_mem (self_mem_ae_restrict hopen.measurableSet) hg0)

end TauCeti
