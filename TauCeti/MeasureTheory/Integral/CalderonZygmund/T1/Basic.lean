/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Integral.Prod.CompactSupport
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Algebra.Support.Prod

/-!
# Normalized bumps, weak boundedness, and off-diagonal kernels

Core definitions and basic API for normalized smooth bumps (`TauCeti.IsNormalizedBump`) and the
weak boundedness property (`TauCeti.HasWeakBoundedness`) of a complex bilinear form on Schwartz
space, used in the David–Journé `T(1)` theorem (Ann. of Math. 120 (1984), 371–397).
`HasOffDiagKernel` is `B f g = ∫ x, ∫ y, K x y * f y * g x` for compactly supported Schwartz
`f`, `g` with disjoint supports. It depends only on the values of `K` off the diagonal
(`HasOffDiagKernel.congr`). Multiplication by a function has kernel `0`, and the rank-one form
`(∫ y, a y * f y) * ∫ x, c x * g x` has kernel `c x * a y`. If `μ` is finite on compact sets,
transposes, sums and differences of forms with kernels continuous off the diagonal have the
transposed kernel, the sum and the difference of the kernels.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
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

/-- In a proper space, every normalized bump has compact support. -/
theorem hasCompactSupport [ProperSpace V] (h : IsNormalizedBump φ N x₀ R) : HasCompactSupport φ :=
  HasCompactSupport.of_tsupport_subset_ball h.tsupport_subset

/-- Decreasing the order preserves normalization. -/
theorem mono_order (h : IsNormalizedBump φ N' x₀ R) (hN : N ≤ N') : IsNormalizedBump φ N x₀ R :=
  ⟨h.radius_pos, h.tsupport_subset, fun k hk ↦ h.norm_iteratedFDeriv_le k (hk.trans hN)⟩

/-- The zero Schwartz function is a normalized bump of any order at any point and scale `R > 0`. -/
theorem zero (N : ℕ) (x₀ : V) {R : ℝ} (hR : 0 < R) : IsNormalizedBump (0 : 𝓢(V, ℂ)) N x₀ R :=
  ⟨hR, by simp, fun k _ x ↦ by simp [pow_nonneg hR.le]⟩

/-- The zero Schwartz function is a normalized bump at scale `R` if and only if `0 < R`. -/
@[simp]
theorem zero_iff : IsNormalizedBump (0 : 𝓢(V, ℂ)) N x₀ R ↔ 0 < R :=
  ⟨fun h ↦ h.radius_pos, zero N x₀⟩

/-- Scaling a normalized bump by a scalar of norm at most `1` preserves normalization. -/
theorem smul_of_norm_le_one (h : IsNormalizedBump φ N x₀ R) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsNormalizedBump (c • φ) N x₀ R :=
  ⟨h.radius_pos, (tsupport_smul_subset_right (fun _ : V ↦ c) φ).trans h.tsupport_subset,
    fun k hk x ↦ by
      rw [FunLike.coe_smul, iteratedFDeriv_const_smul_apply (φ.smooth k).contDiffAt, norm_smul]
      simpa using mul_le_mul hc (h.norm_iteratedFDeriv_le k hk x) (norm_nonneg _) zero_le_one⟩

/-- For any `p : ℝ≥0∞` and any measure `μ` on a space with measurable open sets, the `L^p`
seminorm of a normalized bump at `x₀` of scale `R` is at most `μ (ball x₀ R) ^ (1 / p.toReal)`. -/
theorem eLpNorm_le_measure_ball [MeasurableSpace V] [OpensMeasurableSpace V]
    (h : IsNormalizedBump φ N x₀ R) (μ : Measure V) {p : ℝ≥0∞} :
    eLpNorm φ p μ ≤ μ (ball x₀ R) ^ (1 / p.toReal) := by
  simpa only [one_div, ENNReal.ofReal_one, mul_one] using
    eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero φ.continuous.aestronglyMeasurable
      (.of_forall (Function.support_subset_iff'.1 ((subset_tsupport _).trans h.tsupport_subset)))
      (.of_forall h.norm_le_one)

/-- For any `p : ℝ≥0∞` and an additive Haar measure `μ` on a finite-dimensional real normed space,
the `L^p` seminorm of a normalized bump at scale `R` is at most
`(μ (ball 0 1) * R ^ (Module.finrank ℝ V)) ^ (1 / p.toReal)`. -/
theorem eLpNorm_le [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (h : IsNormalizedBump φ N x₀ R) (μ : Measure V) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} :
    eLpNorm φ p μ ≤
      (μ (ball (0 : V) 1) * ENNReal.ofReal (R ^ Module.finrank ℝ V)) ^ (1 / p.toReal) := by
  refine (h.eLpNorm_le_measure_ball μ).trans_eq ?_
  congr 1
  rw [Measure.addHaar_ball_of_pos μ x₀ h.radius_pos, ENNReal.ofReal_pow h.radius_pos.le]
  ring

end IsNormalizedBump

/-- A bilinear form `B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ` on a finite-dimensional real normed space
has the **weak boundedness property** of order `N` with constant `C` if
`‖B φ ψ‖ ≤ C * R ^ (Module.finrank ℝ V)` for every `x₀ ∈ V`, `R`, and normalized bumps `φ, ψ`
of order `N` at `x₀` of scale `R`. -/
structure HasWeakBoundedness [FiniteDimensional ℝ V]
    (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (N : ℕ) (C : ℝ) : Prop where
  /-- The weak boundedness estimate on pairs of normalized bumps. -/
  norm_le : ∀ (x₀ : V) (R : ℝ) (φ ψ : 𝓢(V, ℂ)),
    IsNormalizedBump φ N x₀ R → IsNormalizedBump ψ N x₀ R → ‖B φ ψ‖ ≤ C * R ^ Module.finrank ℝ V

namespace HasWeakBoundedness

variable [FiniteDimensional ℝ V] {B B₁ B₂ : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
  {N N' : ℕ} {C C₁ C₂ C' : ℝ}

/-- The weak boundedness constant is nonnegative. -/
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

/-- The zero bilinear form satisfies the weak boundedness property with constant `C` if and only
if `0 ≤ C`. -/
@[simp]
theorem zero_iff : HasWeakBoundedness (0 : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) N C ↔ 0 ≤ C :=
  ⟨nonneg, fun hC ↦ (zero N).mono_const hC⟩

/-- The sum of two weakly bounded bilinear forms is weakly bounded with the sum of their
constants. -/
theorem add (h₁ : HasWeakBoundedness B₁ N C₁) (h₂ : HasWeakBoundedness B₂ N C₂) :
    HasWeakBoundedness (B₁ + B₂) N (C₁ + C₂) :=
  ⟨fun x₀ R φ ψ hφ hψ ↦ by
    calc ‖(B₁ + B₂) φ ψ‖ = ‖B₁ φ ψ + B₂ φ ψ‖ := by simp
      _ ≤ ‖B₁ φ ψ‖ + ‖B₂ φ ψ‖ := norm_add_le _ _
      _ ≤ C₁ * R ^ Module.finrank ℝ V + C₂ * R ^ Module.finrank ℝ V :=
          add_le_add (h₁.norm_le x₀ R φ ψ hφ hψ) (h₂.norm_le x₀ R φ ψ hφ hψ)
      _ = (C₁ + C₂) * R ^ Module.finrank ℝ V := (add_mul _ _ _).symm⟩

/-- Negating a weakly bounded bilinear form preserves weak boundedness with the same constant. -/
theorem neg (h : HasWeakBoundedness B N C) : HasWeakBoundedness (-B) N C :=
  ⟨fun x₀ R φ ψ hφ hψ ↦ by simpa using h.norm_le x₀ R φ ψ hφ hψ⟩

/-- Negating a bilinear form preserves weak boundedness with the same constant. -/
@[simp]
theorem neg_iff : HasWeakBoundedness (-B) N C ↔ HasWeakBoundedness B N C :=
  ⟨fun h ↦ by simpa using h.neg, neg⟩

/-- The difference of two weakly bounded bilinear forms is weakly bounded with the sum of their
constants. -/
theorem sub (h₁ : HasWeakBoundedness B₁ N C₁) (h₂ : HasWeakBoundedness B₂ N C₂) :
    HasWeakBoundedness (B₁ - B₂) N (C₁ + C₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scaling a weakly bounded bilinear form by `c : ℂ` multiplies the constant by `‖c‖`. -/
theorem smul (h : HasWeakBoundedness B N C) (c : ℂ) :
    HasWeakBoundedness (c • B) N (‖c‖ * C) :=
  ⟨fun x₀ R φ ψ hφ hψ ↦ by
    simpa only [LinearMap.smul_apply, norm_smul, mul_assoc] using
      mul_le_mul_of_nonneg_left (h.norm_le x₀ R φ ψ hφ hψ) (norm_nonneg c)⟩

/-- Swapping the arguments of a weakly bounded bilinear form preserves weak boundedness with the
same constant. -/
theorem flip (h : HasWeakBoundedness B N C) : HasWeakBoundedness B.flip N C :=
  ⟨fun x₀ R φ ψ hφ hψ ↦ h.norm_le x₀ R ψ φ hψ hφ⟩

/-- Swapping the arguments of a bilinear form preserves weak boundedness with the same constant. -/
@[simp]
theorem flip_iff : HasWeakBoundedness B.flip N C ↔ HasWeakBoundedness B N C :=
  ⟨flip, flip⟩

/-- Any bilinear form on Schwartz space that is `L²`-bounded with respect to an additive Haar
measure on a finite-dimensional real normed space satisfies the weak boundedness property of every
order `N`. -/
theorem of_norm_le_mul_eLpNorm_two [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure]
    (hB : ∀ φ ψ : 𝓢(V, ℂ), ‖B φ ψ‖ ≤ C * (eLpNorm φ 2 μ).toReal * (eLpNorm ψ 2 μ).toReal)
    (N : ℕ) : HasWeakBoundedness B N (C * μ.real (ball (0 : V) 1)) := by
  obtain ⟨η, hη0⟩ := SchwartzMap.exists_apply_eq (0 : V) (1 : ℂ)
  have hη : 0 < (eLpNorm η 2 μ).toReal := ENNReal.toReal_pos (fun h0 ↦ by
    have := (Continuous.ae_eq_iff_eq (μ := μ) η.continuous continuous_zero).1
      ((eLpNorm_eq_zero_iff two_ne_zero).1 h0)
    simpa [hη0] using congrFun this 0) (η.memLp 2 two_ne_zero μ).eLpNorm_ne_top
  have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_right (mul_pos hη hη)).1 <| by
    simpa only [mul_assoc] using (norm_nonneg _).trans (hB η η)
  refine ⟨fun x₀ R φ ψ hφ hψ ↦ ?_⟩
  set M := μ (ball (0 : V) 1) * ENNReal.ofReal (R ^ Module.finrank ℝ V)
  have hbd : ∀ {η : 𝓢(V, ℂ)}, IsNormalizedBump η N x₀ R →
      (eLpNorm η 2 μ).toReal ≤ (M ^ (2⁻¹ : ℝ)).toReal := fun hb ↦ ENNReal.toReal_mono
    (by finiteness) (by simpa only [ENNReal.toReal_ofNat, one_div] using hb.eLpNorm_le μ (p := 2))
  have hM : (M ^ (2⁻¹ : ℝ)).toReal * (M ^ (2⁻¹ : ℝ)).toReal = M.toReal := by
    rw [← sq, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc ‖B φ ψ‖ ≤ C * (eLpNorm φ 2 μ).toReal * (eLpNorm ψ 2 μ).toReal := hB φ ψ
    _ ≤ C * (M ^ (2⁻¹ : ℝ)).toReal * (M ^ (2⁻¹ : ℝ)).toReal := by
        gcongr C * ?_ * ?_; exacts [hbd hφ, hbd hψ]
    _ = C * μ.real (ball (0 : V) 1) * R ^ Module.finrank ℝ V := by
        simp [mul_assoc, hM, M, measureReal_def, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hφ.radius_pos.le _)]

end HasWeakBoundedness

/-- A bilinear form `B` **has off-diagonal kernel** `K` with respect to `μ` if
`B f g = ∫ x, ∫ y, K x y * f y * g x ∂μ ∂μ` for compactly supported Schwartz `f`, `g` with
disjoint supports. The Bochner integral is `0` if the integrand is not integrable. -/
structure HasOffDiagKernel [MeasurableSpace V]
    (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ) (μ : Measure V) : Prop where
  /-- The kernel representation on compactly supported test functions with disjoint supports. -/
  eq_integral : ∀ f g : 𝓢(V, ℂ), HasCompactSupport f → HasCompactSupport g →
    Disjoint (tsupport f) (tsupport g) →
    B f g = ∫ x, ∫ y, K x y * f y * g x ∂μ ∂μ

namespace HasOffDiagKernel

/-- The product of two Schwartz functions with disjoint topological supports is zero. -/
private theorem mul_eq_zero_of_disjoint_tsupport {f g : 𝓢(V, ℂ)}
    (hdisj : Disjoint (tsupport f) (tsupport g)) (x : V) : f x * g x = 0 := by
  by_cases hx : x ∈ tsupport f
  · rw [image_eq_zero_of_notMem_tsupport (disjoint_left.1 hdisj hx), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

variable [MeasurableSpace V] {B B₁ B₂ : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
  {K K₁ K₂ : V → V → ℂ} {μ : Measure V}

/-- The zero bilinear form has the zero off-diagonal kernel. -/
@[simp]
theorem zero : HasOffDiagKernel (0 : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) 0 μ :=
  ⟨fun f g _ _ _ ↦ by simp⟩

/-- Having off-diagonal kernel `K` depends only on the values of `K` off the diagonal: a kernel
that agrees with `K` there is an off-diagonal kernel of the same form. -/
theorem congr (h : HasOffDiagKernel B K₁ μ) (hK : ∀ x y, x ≠ y → K₁ x y = K₂ x y) :
    HasOffDiagKernel B K₂ μ := by
  refine ⟨fun f g hf hg hdisj ↦ ?_⟩
  rw [h.eq_integral f g hf hg hdisj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  obtain rfl | hxy := eq_or_ne x y
  · simp only [mul_assoc, mul_eq_zero_of_disjoint_tsupport hdisj, mul_zero]
  · simp only [hK x y hxy]

/-- Multiplication by `b`, i.e. `B f g = ∫ x, b x * f x * g x ∂μ`, has off-diagonal kernel `0`. -/
theorem of_forall_eq_integral_mul {b : V → ℂ} (hB : ∀ f g, B f g = ∫ x, b x * f x * g x ∂μ) :
    HasOffDiagKernel B 0 μ := by
  refine ⟨fun f g _ _ hdisj ↦ ?_⟩
  have h : ∀ x, b x * f x * g x = 0 := fun x ↦ by
    rw [mul_assoc, mul_eq_zero_of_disjoint_tsupport hdisj, mul_zero]
  simp [hB, h]

/-- Scaling a bilinear form scales its off-diagonal kernel. -/
theorem smul (h : HasOffDiagKernel B K μ) (c : ℂ) : HasOffDiagKernel (c • B) (c • K) μ := by
  refine ⟨fun f g hf hg hdisj ↦ ?_⟩
  simp_rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  rw [h.eq_integral f g hf hg hdisj]
  simp_rw [mul_assoc]

/-- Negating a bilinear form negates its off-diagonal kernel. -/
theorem neg (h : HasOffDiagKernel B K μ) : HasOffDiagKernel (-B) (-K) μ := by
  simpa only [neg_one_smul ℂ B, neg_one_smul ℂ K] using h.smul (-1 : ℂ)

/-- Negating a bilinear form and its kernel preserves `HasOffDiagKernel`. -/
@[simp]
theorem neg_iff : HasOffDiagKernel (-B) (-K) μ ↔ HasOffDiagKernel B K μ :=
  ⟨fun h ↦ by simpa using h.neg, neg⟩

/-- The rank-one form `B f g = (∫ y, a y * f y ∂μ) * ∫ x, c x * g x ∂μ` has off-diagonal kernel
`(x, y) ↦ c x * a y`: the first argument of `B` is paired with the second variable. -/
theorem _root_.Function.HasTemperateGrowth.hasOffDiagKernel_smulRight_integralCLM [BorelSpace V]
    [SecondCountableTopology V] [μ.HasTemperateGrowth] {a c : V → ℂ}
    (ha : a.HasTemperateGrowth) (hc : c.HasTemperateGrowth) :
    HasOffDiagKernel ((integralCLM ℂ μ ∘L smulLeftCLM ℂ a).toLinearMap.smulRight
      (integralCLM ℂ μ ∘L smulLeftCLM ℂ c).toLinearMap) (fun x y ↦ c x * a y) μ := by
  refine ⟨fun f g _ _ _ ↦ ?_⟩
  calc _ = (∫ y, a y * f y ∂μ) * ∫ x, c x * g x ∂μ := by simp [ha, hc]
    _ = ∫ x, ∫ y, c x * a y * f y * g x ∂μ ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      beta_reduce
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

omit [MeasurableSpace V] in
/-- The integrand of an off-diagonal kernel representation is jointly continuous and compactly
supported if the kernel is continuous off the diagonal. -/
private theorem continuous_and_hasCompactSupport_integrand {f g : 𝓢(V, ℂ)}
    (hK : ContinuousOn (Function.uncurry K) {p : V × V | p.1 ≠ p.2}) (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (hdisj : Disjoint (tsupport f) (tsupport g)) :
    Continuous (Function.uncurry fun x y ↦ K x y * f y * g x) ∧
      HasCompactSupport (Function.uncurry fun x y ↦ K x y * f y * g x) := by
  constructor
  · simpa only [smul_eq_mul, ← mul_assoc] using
      hK.continuous_uncurry_smul_smul f.continuous g.continuous hdisj
  · have h : (Function.uncurry fun x y ↦ K x y * f y * g x) =
        Function.uncurry K * fun p ↦ g p.1 * f p.2 := by
      funext p
      simp only [Function.uncurry_def, Pi.mul_apply]
      ring
    rw [h]
    exact (hasCompactSupport_fst_mul_snd hg hf).mul_left

variable [OpensMeasurableSpace V] [IsFiniteMeasureOnCompacts μ]

/-- If `B` has off-diagonal kernel `K` and `K` is continuous off the diagonal, the transpose
`B.flip` has off-diagonal kernel `(x, y) ↦ K y x`. -/
theorem flip (h : HasOffDiagKernel B K μ)
    (hK : ContinuousOn (Function.uncurry K) {p : V × V | p.1 ≠ p.2}) :
    HasOffDiagKernel B.flip (fun x y ↦ K y x) μ := by
  refine ⟨fun f g hf hg hdisj ↦ ?_⟩
  rw [LinearMap.flip_apply, h.eq_integral g f hg hf hdisj.symm]
  have hI := continuous_and_hasCompactSupport_integrand hK hg hf hdisj.symm
  rw [integral_integral_swap_of_hasCompactSupport hI.1 hI.2]
  exact integral_congr_ae₂ (ae_of_all _ fun x ↦ ae_of_all _ fun y ↦ mul_right_comm _ _ _)

/-- If `K` is continuous off the diagonal, the transpose `B.flip` has off-diagonal kernel
`(x, y) ↦ K y x` if and only if `B` has off-diagonal kernel `K`. -/
@[simp]
theorem _root_.ContinuousOn.hasOffDiagKernel_flip_iff
    (hK : ContinuousOn (Function.uncurry K) {p : V × V | p.1 ≠ p.2}) :
    HasOffDiagKernel B.flip (fun x y ↦ K y x) μ ↔ HasOffDiagKernel B K μ :=
  have hK' : ContinuousOn (Function.uncurry fun x y ↦ K y x) {p : V × V | p.1 ≠ p.2} :=
    hK.comp continuous_swap.continuousOn fun _ hp ↦ Ne.symm hp
  ⟨fun h ↦ by simpa only [LinearMap.flip_flip] using h.flip hK', fun h ↦ h.flip hK⟩

/-- If `B₁`, `B₂` have off-diagonal kernels `K₁`, `K₂` that are continuous off the diagonal, then
`B₁ + B₂` has off-diagonal kernel `K₁ + K₂`. -/
theorem add (h₁ : HasOffDiagKernel B₁ K₁ μ) (h₂ : HasOffDiagKernel B₂ K₂ μ)
    (hK₁ : ContinuousOn (Function.uncurry K₁) {p : V × V | p.1 ≠ p.2})
    (hK₂ : ContinuousOn (Function.uncurry K₂) {p : V × V | p.1 ≠ p.2}) :
    HasOffDiagKernel (B₁ + B₂) (K₁ + K₂) μ := by
  refine ⟨fun f g hf hg hdisj ↦ ?_⟩
  rw [LinearMap.add_apply, LinearMap.add_apply, h₁.eq_integral f g hf hg hdisj,
    h₂.eq_integral f g hf hg hdisj]
  have hI₁ := continuous_and_hasCompactSupport_integrand hK₁ hf hg hdisj
  have hI₂ := continuous_and_hasCompactSupport_integrand hK₂ hf hg hdisj
  rw [← integral_add (hI₁.1.integrable_integral_of_hasCompactSupport_uncurry hI₁.2)
    (hI₂.1.integrable_integral_of_hasCompactSupport_uncurry hI₂.2)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simpa only [Pi.add_apply, add_mul] using
    (integral_add (hI₁.1.integrable_section_of_hasCompactSupport_uncurry hI₁.2 x)
      (hI₂.1.integrable_section_of_hasCompactSupport_uncurry hI₂.2 x)).symm

/-- If `B₁`, `B₂` have off-diagonal kernels `K₁`, `K₂` that are continuous off the diagonal, then
`B₁ - B₂` has off-diagonal kernel `K₁ - K₂`. -/
theorem sub (h₁ : HasOffDiagKernel B₁ K₁ μ) (h₂ : HasOffDiagKernel B₂ K₂ μ)
    (hK₁ : ContinuousOn (Function.uncurry K₁) {p : V × V | p.1 ≠ p.2})
    (hK₂ : ContinuousOn (Function.uncurry K₂) {p : V × V | p.1 ≠ p.2}) :
    HasOffDiagKernel (B₁ - B₂) (K₁ - K₂) μ := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg hK₁ hK₂.neg

end HasOffDiagKernel

end TauCeti
