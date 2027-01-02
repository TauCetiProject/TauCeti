/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Homogeneous functions that are `Lᵖ` at infinity

Let `E` be a real normed space of finite dimension `n`, and let `0 < p < ∞`. The `Lᵖ` norm of a
function that is homogeneous of degree `-n/p` under dilations is the same on the exterior
`{‖x‖ > r}` of every ball about the origin. If it is finite, letting `r → ∞` shows that it is zero.
So such a function is in `Lᵖ` outside a ball only if it vanishes almost everywhere.

The derivative of a function homogeneous of degree zero has degree `-1 = -n/n`. Hence a `C¹`
function on `E ∖ {0}` that is homogeneous of degree zero and has its derivative in `Lⁿ` outside a
ball is constant, if `n ≠ 1`. For `n = 1` the sign function on `ℝ` is a counterexample.

## Main results

* `TauCeti.eLpNorm_restrict_compl_closedBall_mul_of_homogeneous`: in degree `-n/p`, the `Lᵖ` norm is
  the same outside every ball about the origin.
* `TauCeti.ae_eq_zero_of_homogeneous_of_memLp`: vanishing in degree `-n/p`.
* `TauCeti.exists_forall_eq_of_homogeneous_of_memLp_fderiv`: constancy in degree zero.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
  [μ.IsAddHaarMeasure] {a : ℝ}

/-- The `Lᵖ` norm of a function homogeneous of degree `-n/p` is the same on the exteriors of two
balls about the origin. -/
theorem eLpNorm_restrict_compl_closedBall_mul_of_homogeneous {p : ℝ≥0∞} {u : E → F}
    (hu : ∀ c : ℝ, 0 < c → ∀ x, x ≠ 0 →
      u (c • x) = c ^ (-((finrank ℝ E : ℝ) / p.toReal)) • u x)
    {c : ℝ} (hc : 0 < c) (r : ℝ) :
    eLpNorm u p (μ.restrict (closedBall 0 (c * r))ᶜ) =
      eLpNorm u p (μ.restrict (closedBall 0 r)ᶜ) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [closedBall_eq_empty.2 hr, closedBall_eq_empty.2 (mul_neg_of_pos_of_neg hc hr)]
  have hpre : (c • ·) ⁻¹' (closedBall (0 : E) (c * r))ᶜ = (closedBall 0 r)ᶜ := by
    ext x
    simp [norm_smul, abs_of_pos hc, hc]
  rw [← Measure.eLpNorm_smul_comp_smul_restrict_preimage μ u
    (a := c ^ ((finrank ℝ E : ℝ) / p.toReal)) hc.ne'
    (by rw [abs_of_pos hc, abs_of_pos (by positivity)]), hpre]
  refine eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_closedBall.compl fun x hx ↦ ?_)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [hr] at hx
  beta_reduce
  rw [hu c hc x hx0, smul_smul, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, one_smul]

/-- **A function homogeneous of degree `-n/p` that is `Lᵖ` outside a ball vanishes.** Here `n` is
the dimension of the space and `0 < p < ∞`. The value at the origin is not restricted, which matters
only for `n = 0`. -/
theorem ae_eq_zero_of_homogeneous_of_memLp {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) {u : E → F}
    (hu : ∀ c : ℝ, 0 < c → ∀ x, x ≠ 0 →
      u (c • x) = c ^ (-((finrank ℝ E : ℝ) / p.toReal)) • u x)
    (h : MemLp u p (μ.restrict (closedBall 0 a)ᶜ)) : ∀ᵐ x ∂μ, x ≠ 0 → u x = 0 := by
  have hr : 0 < max a 1 := lt_max_of_lt_right one_pos
  -- The norms outside the balls of radii `j` times `max a 1` are equal and tend to zero.
  have hzero : eLpNorm u p (μ.restrict (closedBall 0 (max a 1))ᶜ) = 0 := by
    refine le_antisymm (ge_of_tendsto ((tendsto_eLpNorm_restrict_compl_ball hp h 0).comp
      (tendsto_id.atTop_mul_const hr)) ?_) zero_le
    filter_upwards [eventually_ge_atTop 1] with c hc
    rw [← eLpNorm_restrict_compl_closedBall_mul_of_homogeneous hu (one_pos.trans_le hc),
      Function.comp_apply, id, Measure.restrict_restrict measurableSet_ball.compl]
    refine eLpNorm_mono_measure _ (Measure.restrict_mono_set μ (subset_inter ?_ ?_))
    · exact compl_subset_compl.2 ball_subset_closedBall
    · exact compl_subset_compl.2 (closedBall_subset_closedBall
        ((le_max_left a 1).trans (le_mul_of_one_le_left hr.le hc)))
  have hae := (ae_restrict_iff' measurableSet_closedBall.compl).1
    ((eLpNorm_eq_zero_iff hp₀).1 hzero)
  -- By homogeneity the function vanishes at `x` if it vanishes at some multiple `(k + 1) x`.
  have hk (k : ℕ) := (Measure.quasiMeasurePreserving_smul μ (Nat.cast_add_one_ne_zero k)).ae hae
  filter_upwards [ae_all_iff.2 hk] with x hx hx0
  obtain ⟨k, hk⟩ := exists_nat_gt (max a 1 / ‖x‖)
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  have h0 := hx k (by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_smul, Real.norm_of_nonneg hk0.le]
    rw [div_lt_iff₀ (norm_pos_iff.2 hx0)] at hk
    nlinarith [norm_nonneg x])
  rw [hu _ hk0 x hx0, Pi.zero_apply] at h0
  exact (smul_eq_zero.1 h0).resolve_left (by positivity)

/-- **A `C¹` function homogeneous of degree zero with derivative in `Lⁿ` outside a ball is
constant** away from the origin, in dimension `n ≠ 1`. In dimension one the statement fails for the
sign function. -/
theorem exists_forall_eq_of_homogeneous_of_memLp_fderiv (hn : finrank ℝ E ≠ 1) {f : E → F}
    (hf : ContDiffOn ℝ 1 f {0}ᶜ) (hhom : ∀ c : ℝ, 0 < c → ∀ x, x ≠ 0 → f (c • x) = f x)
    (h : MemLp (fderiv ℝ f) (finrank ℝ E) (μ.restrict (closedBall 0 a)ᶜ)) :
    ∃ y, ∀ x, x ≠ 0 → f x = y := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  have hn₀ : 0 < finrank ℝ E := finrank_pos
  have hrank : 1 < Module.rank ℝ E := by
    rw [← finrank_eq_rank]
    exact_mod_cast (show 1 < finrank ℝ E by omega)
  -- The derivative is homogeneous of degree `-1`.
  have hD (c : ℝ) (hc : 0 < c) (x : E) (hx : x ≠ 0) : fderiv ℝ f (c • x) =
      c ^ (-((finrank ℝ E : ℝ) / (finrank ℝ E : ℝ≥0∞).toReal)) • fderiv ℝ f x := by
    have h1 : (fun y ↦ f (c • y)) =ᶠ[𝓝 x] f :=
      (isOpen_ne.eventually_mem hx).mono fun y hy ↦ hhom c hc y hy
    have h2 := fderiv_comp_smul (𝕜 := ℝ) (f := f) (x := x) c
    rw [ENNReal.toReal_natCast, div_self (by positivity), Real.rpow_neg_one, ← h1.fderiv_eq, h2,
      inv_smul_smul₀ hc.ne']
  have hae := ae_eq_zero_of_homogeneous_of_memLp (by simpa using hn₀.ne')
    (ENNReal.natCast_ne_top _) hD h
  have hopen : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hzero : EqOn (fderiv ℝ f) 0 {0}ᶜ := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hopen.measurableSet).2 hae) hopen
      (hf.continuousOn_fderiv_of_isOpen hopen le_rfl) continuousOn_const
  exact hopen.exists_is_const_of_fderiv_eq_zero
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected
    (hf.differentiableOn one_ne_zero) hzero

end TauCeti
