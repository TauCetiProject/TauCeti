/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Normalized bumps and the weak boundedness property

Core definitions and basic API for normalized smooth bumps (`TauCeti.IsNormalizedBump`) and the
weak boundedness property (`TauCeti.HasWeakBoundedness`) of a complex bilinear form on Schwartz
space, used in the David–Journé `T(1)` theorem (Ann. of Math. 120 (1984), 371–397).
-/

public section

open MeasureTheory Metric Set SchwartzMap Filter
open scoped ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A Schwartz function `φ : 𝓢(V, ℂ)` is a **normalized bump** of order `N` at `x₀ ∈ V` of
scale `R > 0` if `tsupport φ ⊆ ball x₀ R` and `‖iteratedFDeriv ℝ k φ x‖ ≤ R ^ (-k)` for all
`k ≤ N` and `x ∈ V`. -/
structure IsNormalizedBump (φ : 𝓢(V, ℂ)) (N : ℕ) (x₀ : V) (R : ℝ) : Prop where
  /-- The scale is positive. -/
  radius_pos : 0 < R
  /-- The support lies in the open ball `B(x₀, R)`. -/
  tsupport_subset : tsupport φ ⊆ ball x₀ R
  /-- Derivative bounds of order up to `N`. -/
  norm_iteratedFDeriv_le : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ R ^ (-(k : ℤ))

namespace IsNormalizedBump

variable {φ : 𝓢(V, ℂ)} {N N' : ℕ} {x₀ : V} {R : ℝ}

/-- Every normalized bump is bounded in norm by `1`. -/
theorem norm_le_one (h : IsNormalizedBump φ N x₀ R) (x : V) : ‖φ x‖ ≤ 1 := by
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero] using
    h.norm_iteratedFDeriv_le 0 (Nat.zero_le N) x

/-- Every normalized bump has compact support. -/
theorem hasCompactSupport [ProperSpace V] (h : IsNormalizedBump φ N x₀ R) : HasCompactSupport φ :=
  (isCompact_closedBall x₀ R).of_isClosed_subset (isClosed_tsupport _)
    (h.tsupport_subset.trans ball_subset_closedBall)

/-- Decreasing the order preserves normalization. -/
theorem mono_order (h : IsNormalizedBump φ N' x₀ R) (hN : N ≤ N') : IsNormalizedBump φ N x₀ R :=
  ⟨h.radius_pos, h.tsupport_subset, fun k hk ↦ h.norm_iteratedFDeriv_le k (hk.trans hN)⟩


/-- The zero Schwartz function is a normalized bump of any order at any point and scale `R > 0`. -/
theorem zero (N : ℕ) (x₀ : V) {R : ℝ} (hR : 0 < R) : IsNormalizedBump (0 : 𝓢(V, ℂ)) N x₀ R :=
  ⟨hR, by simp, fun k _ x ↦ match k with
    | 0 => by simp
    | m + 1 => by rw [FunLike.coe_zero, Pi.zero_def, iteratedFDeriv_const_of_ne m.succ_ne_zero]
                  simp [zpow_nonneg hR.le]⟩

/-- Scaling a normalized bump by a scalar of norm at most `1` preserves normalization. -/
theorem smul_of_norm_le_one (h : IsNormalizedBump φ N x₀ R) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsNormalizedBump (c • φ) N x₀ R :=
  ⟨h.radius_pos, (tsupport_smul_subset_right (fun _ : V ↦ c) φ).trans h.tsupport_subset,
    fun k hk x ↦ by
    rw [show ⇑(c • φ) = c • (φ : V → ℂ) by ext; simp,
      iteratedFDeriv_const_smul_apply (φ.smooth k).contDiffAt, norm_smul]
    simpa using mul_le_mul hc (h.norm_iteratedFDeriv_le k hk x) (norm_nonneg _) zero_le_one⟩

/-- For any `p : ℝ≥0∞` and an additive Haar measure `μ`, the `L^p` seminorm of a normalized bump
at scale `R` is at most `(μ (ball 0 1) * R ^ (Module.finrank ℝ V)) ^ (1 / p.toReal)`. -/
theorem eLpNorm_le [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (h : IsNormalizedBump φ N x₀ R) (μ : Measure V) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} :
    eLpNorm φ p μ ≤
      (μ (ball (0 : V) 1) * ENNReal.ofReal (R ^ Module.finrank ℝ V)) ^ (1 / p.toReal) := by
  rw [← eLpNorm_restrict_eq_of_support_subset (s := ball x₀ R) φ.continuous.aestronglyMeasurable
    ((subset_tsupport _).trans h.tsupport_subset)]
  refine (eLpNorm_le_of_ae_bound φ.continuous.aestronglyMeasurable
    (Eventually.of_forall h.norm_le_one)).trans_eq ?_
  rw [Measure.restrict_apply_univ, Measure.addHaar_ball_of_pos μ x₀ h.radius_pos,
    ENNReal.ofReal_one, mul_one, one_div, mul_comm, ENNReal.ofReal_pow h.radius_pos.le]

end IsNormalizedBump

/-- A bilinear form `B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ` has the **weak boundedness property**
of order `N` with constant `C` if `‖B φ ψ‖ ≤ C * R ^ (Module.finrank ℝ V)` for every `x₀ ∈ V`,
`R`, and normalized bumps `φ, ψ` of order `N` at `x₀` of scale `R`. -/
structure HasWeakBoundedness (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (N : ℕ) (C : ℝ) : Prop where
  /-- The weak boundedness estimate on pairs of normalized bumps. -/
  norm_le : ∀ (x₀ : V) (R : ℝ) (φ ψ : 𝓢(V, ℂ)),
    IsNormalizedBump φ N x₀ R → IsNormalizedBump ψ N x₀ R → ‖B φ ψ‖ ≤ C * R ^ Module.finrank ℝ V

namespace HasWeakBoundedness

variable {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {N N' : ℕ} {C C' : ℝ}

/-- The weak boundedness constant is nonnegative (test against the zero bump). -/
theorem nonneg (h : HasWeakBoundedness B N C) : 0 ≤ C := by
  simpa using h.norm_le 0 1 0 0 (.zero N 0 one_pos) (.zero N 0 one_pos)

/-- Weak boundedness of order `N` implies weak boundedness of any order `N' ≥ N`. -/
theorem mono_order (h : HasWeakBoundedness B N C) (hN : N ≤ N') : HasWeakBoundedness B N' C :=
  ⟨fun x₀ R φ ψ hφ hψ ↦ h.norm_le x₀ R φ ψ (hφ.mono_order hN) (hψ.mono_order hN)⟩

/-- The weak boundedness property is preserved by increasing the constant. -/
theorem mono_const (h : HasWeakBoundedness B N C) (hC : C ≤ C') : HasWeakBoundedness B N C' :=
  ⟨fun x₀ R φ ψ hφ hψ ↦ (h.norm_le x₀ R φ ψ hφ hψ).trans
    (mul_le_mul_of_nonneg_right hC (pow_nonneg hφ.radius_pos.le _))⟩

/-- The zero bilinear form satisfies the weak boundedness property with constant `0`. -/
theorem zero (N : ℕ) : HasWeakBoundedness (0 : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) N 0 := ⟨by simp⟩

/-- Any `L²`-bounded bilinear form satisfies the weak boundedness property of every order `N`. -/
theorem of_norm_le_mul_eLpNorm_two [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure]
    (hB : ∀ φ ψ : 𝓢(V, ℂ), ‖B φ ψ‖ ≤ C * (eLpNorm φ 2 μ).toReal * (eLpNorm ψ 2 μ).toReal)
    (N : ℕ) : HasWeakBoundedness B N (C * μ.real (ball (0 : V) 1)) := by
  obtain ⟨u, -, hu, hus, -, hu0⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (x := (0 : V)) univ_mem
  set η := (hu.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hus)
  have hη : 0 < (eLpNorm η 2 μ).toReal := ENNReal.toReal_pos (fun h0 ↦ by
    have := (Continuous.ae_eq_iff_eq (μ := μ) η.continuous continuous_zero).1
      ((eLpNorm_eq_zero_iff two_ne_zero).1 h0)
    simpa [η, hu0] using congrFun this 0) (η.memLp 2 two_ne_zero μ).eLpNorm_ne_top
  have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_right (mul_pos hη hη)).1 <| by
    simpa only [mul_assoc] using (norm_nonneg _).trans (hB η η)
  refine ⟨fun x₀ R φ ψ hφ hψ ↦ ?_⟩
  set M := μ (ball (0 : V) 1) * ENNReal.ofReal (R ^ Module.finrank ℝ V)
  have hbd : ∀ {η : 𝓢(V, ℂ)}, IsNormalizedBump η N x₀ R →
      (eLpNorm η 2 μ).toReal ≤ (M ^ (2⁻¹ : ℝ)).toReal := fun hb ↦ ENNReal.toReal_mono
    (by finiteness) (by simpa only [ENNReal.toReal_ofNat, one_div] using hb.eLpNorm_le μ (p := 2))
  calc ‖B φ ψ‖ ≤ C * (eLpNorm φ 2 μ).toReal * (eLpNorm ψ 2 μ).toReal := hB φ ψ
    _ ≤ C * (M ^ (2⁻¹ : ℝ)).toReal * (M ^ (2⁻¹ : ℝ)).toReal := by
        gcongr C * ?_ * ?_; exacts [hbd hφ, hbd hψ]
    _ = C * μ.real (ball (0 : V) 1) * R ^ Module.finrank ℝ V := by
        rw [mul_assoc, ← ENNReal.toReal_mul, ← ENNReal.rpow_add_of_nonneg (x := M) _ _
          (by norm_num) (by norm_num), show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hφ.radius_pos.le _), Measure.real,
          mul_assoc]
end HasWeakBoundedness
end TauCeti
