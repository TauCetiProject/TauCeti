/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel.PairingTail
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Prod.CompactSupport
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Algebra.Support.Prod

/-!
# Normalized bumps, weak boundedness, off-diagonal kernels, and the pairing `⟨T1, g⟩`

Core definitions and basic API for normalized smooth bumps (`TauCeti.IsNormalizedBump`) and the
weak boundedness property (`TauCeti.HasWeakBoundedness`) of a complex bilinear form on Schwartz
space, used in the David–Journé `T(1)` theorem (Ann. of Math. 120 (1984), 371–397).
`HasOffDiagKernel` is `B f g = ∫ x, ∫ y, K x y * f y * g x` for compactly supported Schwartz
`f`, `g` with disjoint supports. It depends only on the values of `K` off the diagonal
(`HasOffDiagKernel.congr`). Multiplication by a function has kernel `0`, and for `a`, `c` of
temperate growth the rank-one form `(∫ y, a y * f y) * ∫ x, c x * g x` has kernel `c x * a y`.
If open sets are measurable and `μ` is finite on compact sets, transposes, sums and differences of
forms with kernels continuous off the diagonal have the transposed kernel, the sum and the
difference of the kernels.
`pairingOne` is `⟨T1, g⟩` for `∫ g = 0`, defined with a centre and a cutoff.
`HasOffDiagKernel.pairingOne_eq_pairingOne` gives conditions under which it depends on neither.
`pairingOne` is homogeneous in the pair of form and kernel, and in `g`, and additive in each of them
if the tails are integrable on the product. They are if `K` is a standard kernel,
`μ (closedBall x₀ ρ) ≤ A ρⁿ`, `tsupport g ⊆ ball x₀ r` and `η = 1` on `ball x₀ (2 * r)`
(`IsStandardKernel.integrable_pairingOne_tail`).
For a standard kernel `K` and `μ (closedBall x₀ ρ) ≤ A ρⁿ`, `f` of compact support, `∫ g = 0`,
`tsupport g ⊆ ball x₀ r` and `η = 1` on `ball x₀ (2 * r)`, `B f g` is the sum of
`B ((f - c) * η) g`, `c * pairingOne B K μ x₀ η g` and an integral against `K`
(`HasOffDiagKernel.apply_eq_add_mul_pairingOne_add_integral`).
`HasPairingOneBMO` is the condition `T1 ∈ BMO`, tested on functions of integral zero in balls; with
the constant `0` it says that `T1 = 0` (`hasPairingOneBMO_zero_iff`). Scalar multiples and, for
standard kernels, sums and differences of forms with this condition satisfy it.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open MeasureTheory Metric Set SchwartzMap Filter
open scoped ENNReal NNReal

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

/-- The integral of the norm of a normalized bump at scale `R`, for an additive Haar measure `μ` on
a finite-dimensional real normed space, is at most
`μ.real (ball 0 1) * R ^ (Module.finrank ℝ V)`. -/
theorem integral_norm_le [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (h : IsNormalizedBump φ N x₀ R) (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∫ x, ‖φ x‖ ∂μ ≤ μ.real (ball (0 : V) 1) * R ^ Module.finrank ℝ V := by
  refine (integral_norm_le_of_forall_compl_eq_zero (s := closedBall x₀ R) measure_closedBall_lt_top
    (fun x _ ↦ h.norm_le_one x) fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hx' ↦
      hx (ball_subset_closedBall (h.tsupport_subset hx'))).trans_eq ?_
  rw [Measure.addHaar_real_closedBall μ x₀ h.radius_pos.le]
  ring

/-- **Hölder estimate for normalized bumps.** A normalized bump `φ` of order `N ≥ 1` of scale `R`
satisfies `‖φ u - φ v‖ ≤ 2 * (dist u v / R) ^ α` for every `α ∈ [0, 1]`. -/
theorem norm_sub_le_rpow (h : IsNormalizedBump φ N x₀ R) (hN : 1 ≤ N) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (u v : V) : ‖φ u - φ v‖ ≤ 2 * (dist u v / R) ^ α := by
  have hR := h.radius_pos
  obtain ht | ht := le_total (dist u v / R) 1
  · have hle : ‖φ u - φ v‖ ≤ R⁻¹ * ‖u - v‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ ↦ φ.differentiableAt) (fun z _ ↦ by simpa using h.norm_iteratedFDeriv_le 1 hN z)
        (mem_univ v) (mem_univ u)
    have ht0 : 0 ≤ dist u v / R := by positivity
    calc ‖φ u - φ v‖ ≤ dist u v / R := hle.trans_eq (by rw [dist_eq_norm]; ring)
      _ ≤ (dist u v / R) ^ α := Real.self_le_rpow_of_le_one ht0 ht hα₁
      _ ≤ 2 * (dist u v / R) ^ α := le_mul_of_one_le_left (by positivity) one_le_two
  · calc ‖φ u - φ v‖ ≤ 1 + 1 := norm_sub_le_of_le (h.norm_le_one u) (h.norm_le_one v)
      _ = 2 * 1 := by norm_num
      _ ≤ 2 * (dist u v / R) ^ α := by gcongr; exact Real.one_le_rpow ht hα₀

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

/-- **Weak boundedness for multiples of normalized bumps.** If `a⁻¹ • φ` and `b⁻¹ • ψ` are
normalized bumps of order `N` at the same point of the same scale `R`, with `a, b > 0`, then
`‖B φ ψ‖ ≤ a * b * (C * R ^ (Module.finrank ℝ V))`. -/
theorem norm_le_of_inv_smul (h : HasWeakBoundedness B N C) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x₀ : V} {R : ℝ} {φ ψ : 𝓢(V, ℂ)} (hφ : IsNormalizedBump (a⁻¹ • φ) N x₀ R)
    (hψ : IsNormalizedBump (b⁻¹ • ψ) N x₀ R) :
    ‖B φ ψ‖ ≤ a * b * (C * R ^ Module.finrank ℝ V) := by
  have hB : B φ ψ = a • b • B (a⁻¹ • φ) (b⁻¹ • ψ) := by
    simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply]
    rw [smul_comm b, smul_inv_smul₀ hb.ne', smul_inv_smul₀ ha.ne']
  rw [hB, norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, mul_assoc]
  gcongr
  exact h.norm_le x₀ R _ _ hφ hψ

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
  · by_cases hx : x ∈ tsupport f
    · simp only [image_eq_zero_of_notMem_tsupport (disjoint_left.1 hdisj hx), mul_zero]
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul]
  · simp only [hK x y hxy]

/-- Multiplication by `b`, i.e. `B f g = ∫ x, b x * f x * g x ∂μ`, has off-diagonal kernel `0`. -/
theorem of_forall_eq_integral_mul {b : V → ℂ} (hB : ∀ f g, B f g = ∫ x, b x * f x * g x ∂μ) :
    HasOffDiagKernel B 0 μ := by
  refine ⟨fun f g _ _ hdisj ↦ ?_⟩
  have h : ∀ x, b x * f x * g x = 0 := fun x ↦ by
    by_cases hx : x ∈ tsupport f
    · rw [image_eq_zero_of_notMem_tsupport (disjoint_left.1 hdisj hx), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul]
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

/-- Let `η` have compact support and be `1` on `ball x (2 * r)`, and let `tsupport g ⊆ ball x r`.
Then `g = 0` or `V` is finite-dimensional. -/
private theorem eq_zero_or_finiteDimensional_of_tsupport_subset_ball {x : V} {r : ℝ}
    {η g : 𝓢(V, ℂ)} (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x r) : g = 0 ∨ FiniteDimensional ℝ V := by
  -- In infinite dimension `η = 0`, so `ball x r` is empty.
  refine (hηc.eq_zero_or_finiteDimensional ℝ η.continuous).imp_left fun h0 ↦
    SchwartzMap.ext fun u ↦ by_contra fun hu ↦ ?_
  have h := hg (subset_tsupport g hu)
  simpa [h0] using hη u (ball_subset_ball (by linarith [pos_of_mem_ball h]) h)

variable [MeasurableSpace V]

/-- The pairing `⟨T1, g⟩` for a bilinear form `B f g = ⟨Tf, g⟩` with off-diagonal kernel `K`,
computed with the centre `x₀` and the cutoff `η`:
`B η g + ∫ x, ∫ y, (K x y - K x₀ y) * (1 - η y) * g x ∂μ ∂μ`.

It stands for `⟨T1, g⟩` only if `∫ g = 0`, `η` has compact support and, for some `r`,
`tsupport g ⊆ ball x₀ r` and `η = 1` on `ball x₀ (2 * r)`. If moreover `K` is a standard kernel and
`μ (closedBall x r) ≤ A rⁿ` for all `x` and `r > 0`, the value does not depend on `x₀` and `η`
(`TauCeti.HasOffDiagKernel.pairingOne_eq_pairingOne`). For other arguments it has no meaning: an
integral that does not converge counts as `0`. -/
noncomputable def pairingOne (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ) (μ : Measure V)
    (x₀ : V) (η g : 𝓢(V, ℂ)) : ℂ :=
  B η g + ∫ x, ∫ y, (K x y - K x₀ y) * (1 - η y) * g x ∂μ ∂μ

/-- The definition of `TauCeti.pairingOne`. -/
theorem pairingOne_def (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ) (μ : Measure V)
    (x₀ : V) (η g : 𝓢(V, ℂ)) :
    pairingOne B K μ x₀ η g = B η g + ∫ x, ∫ y, (K x y - K x₀ y) * (1 - η y) * g x ∂μ ∂μ :=
  (rfl)

/-- The tail in `TauCeti.pairingOne` is integrable on the product, if `K` is a standard kernel,
`μ (closedBall x₀ ρ) ≤ A ρⁿ` for all `ρ > 0`, `η = 1` on `ball x₀ (2 * r)` and
`tsupport g ⊆ ball x₀ r`. This is the hypothesis of `TauCeti.pairingOne_add`,
`TauCeti.pairingOne_sub`, `TauCeti.pairingOne_add_right` and `TauCeti.pairingOne_sub_right`. -/
theorem IsStandardKernel.integrable_pairingOne_tail [SecondCountableTopology V]
    [OpensMeasurableSpace V] {K : V → V → ℂ} {μ : Measure V} {n δ r : ℝ} {C A : ℝ≥0} {x₀ : V}
    {η g : 𝓢(V, ℂ)} (hK : IsStandardKernel K n C δ)
    (hμ : ∀ ρ, 0 < ρ → μ (closedBall x₀ ρ) ≤ A * ENNReal.ofReal (ρ ^ n))
    (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1) (hg : tsupport g ⊆ ball x₀ r) :
    Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * (1 - η p.2) * g p.1) (μ.prod μ) := by
  have hball : μ (closedBall x₀ (max r 1)) ≠ ∞ :=
    ((hμ (max r 1) (by positivity)).trans_lt (by finiteness)).ne
  have hgi : Integrable g μ :=
    (integrableOn_iff_integrable_of_support_subset <| (subset_tsupport g).trans <|
      hg.trans <| ball_subset_closedBall.trans <| closedBall_subset_closedBall (le_max_left r 1)).1
      (Measure.integrableOn_of_bounded hball g.continuous.aestronglyMeasurable
        (.of_forall (g.norm_le_seminorm ℝ)))
  exact hK.integrable_prod_sub_left_mul_mul (w := fun y ↦ 1 - η y) hμ (by fun_prop)
    (.of_forall fun y ↦ (norm_sub_le _ _).trans (add_le_add_right (η.norm_le_seminorm ℝ y) _))
    (.of_forall fun y hy ↦ by simp [hη y hy]) hgi
    (.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg h))

section Algebra

variable {B B₁ B₂ : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K K₁ K₂ : V → V → ℂ} {μ : Measure V} {x₀ : V}
  {η g g₁ g₂ : 𝓢(V, ℂ)}

/-- `TauCeti.pairingOne` of the zero form with the zero kernel is zero. -/
@[simp]
theorem pairingOne_zero : pairingOne 0 0 μ x₀ η g = 0 := by
  simp [pairingOne_def]

/-- `TauCeti.pairingOne` of `g = 0` is zero. -/
@[simp]
theorem pairingOne_zero_right : pairingOne B K μ x₀ η 0 = 0 := by
  simp [pairingOne_def]

/-- `TauCeti.pairingOne` is additive in the form with its kernel, if both tails are integrable on
the product. `TauCeti.IsStandardKernel.integrable_pairingOne_tail` gives sufficient conditions. -/
theorem pairingOne_add [SFinite μ]
    (h₁ : Integrable (fun p : V × V ↦ (K₁ p.1 p.2 - K₁ x₀ p.2) * (1 - η p.2) * g p.1) (μ.prod μ))
    (h₂ : Integrable (fun p : V × V ↦ (K₂ p.1 p.2 - K₂ x₀ p.2) * (1 - η p.2) * g p.1) (μ.prod μ)) :
    pairingOne (B₁ + B₂) (K₁ + K₂) μ x₀ η g =
      pairingOne B₁ K₁ μ x₀ η g + pairingOne B₂ K₂ μ x₀ η g := by
  rw [pairingOne_def, pairingOne_def, pairingOne_def, add_add_add_comm,
    ← integral_integral_add h₁ h₂, LinearMap.add_apply, LinearMap.add_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  simp only [Pi.add_apply]
  ring

/-- `TauCeti.pairingOne` is additive in `g`, for a fixed centre and cutoff, if both tails are
integrable on the product. `TauCeti.IsStandardKernel.integrable_pairingOne_tail` gives sufficient
conditions. -/
theorem pairingOne_add_right [SFinite μ]
    (h₁ : Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * (1 - η p.2) * g₁ p.1) (μ.prod μ))
    (h₂ : Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * (1 - η p.2) * g₂ p.1) (μ.prod μ)) :
    pairingOne B K μ x₀ η (g₁ + g₂) = pairingOne B K μ x₀ η g₁ + pairingOne B K μ x₀ η g₂ := by
  rw [pairingOne_def, pairingOne_def, pairingOne_def, add_add_add_comm,
    ← integral_integral_add h₁ h₂, map_add]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  simp only [add_apply]
  ring

/-- Scaling the form and its kernel scales `TauCeti.pairingOne`. -/
@[simp]
theorem pairingOne_smul (c : ℂ) :
    pairingOne (c • B) (c • K) μ x₀ η g = c * pairingOne B K μ x₀ η g := by
  rw [pairingOne_def, pairingOne_def, mul_add, ← integral_const_mul, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Negating the form and its kernel negates `TauCeti.pairingOne`. -/
@[simp]
theorem pairingOne_neg : pairingOne (-B) (-K) μ x₀ η g = -pairingOne B K μ x₀ η g := by
  simpa only [neg_one_smul ℂ B, neg_one_smul ℂ K, neg_one_mul] using
    pairingOne_smul (B := B) (K := K) (μ := μ) (x₀ := x₀) (η := η) (g := g) (-1)

/-- `TauCeti.pairingOne` is homogeneous in `g`, for a fixed centre and cutoff. -/
@[simp]
theorem pairingOne_smul_right (c : ℂ) :
    pairingOne B K μ x₀ η (c • g) = c * pairingOne B K μ x₀ η g := by
  rw [pairingOne_def, pairingOne_def, mul_add, ← integral_const_mul, map_smul, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [smul_apply, smul_eq_mul]
  ring

/-- `TauCeti.pairingOne` of `-g` is the negative, for a fixed centre and cutoff. -/
@[simp]
theorem pairingOne_neg_right : pairingOne B K μ x₀ η (-g) = -pairingOne B K μ x₀ η g := by
  simpa only [neg_one_smul ℂ g, neg_one_mul] using
    pairingOne_smul_right (B := B) (K := K) (μ := μ) (x₀ := x₀) (η := η) (g := g) (-1)

/-- `TauCeti.pairingOne` of a difference of two forms with their kernels is the difference, if both
tails are integrable on the product. `TauCeti.IsStandardKernel.integrable_pairingOne_tail` gives
sufficient conditions. -/
theorem pairingOne_sub [SFinite μ]
    (h₁ : Integrable (fun p : V × V ↦ (K₁ p.1 p.2 - K₁ x₀ p.2) * (1 - η p.2) * g p.1) (μ.prod μ))
    (h₂ : Integrable (fun p : V × V ↦ (K₂ p.1 p.2 - K₂ x₀ p.2) * (1 - η p.2) * g p.1) (μ.prod μ)) :
    pairingOne (B₁ - B₂) (K₁ - K₂) μ x₀ η g =
      pairingOne B₁ K₁ μ x₀ η g - pairingOne B₂ K₂ μ x₀ η g := by
  have h₂' : Integrable (fun p : V × V ↦
      ((-K₂) p.1 p.2 - (-K₂) x₀ p.2) * (1 - η p.2) * g p.1) (μ.prod μ) :=
    h₂.neg.congr (ae_of_all _ fun p ↦ by simp only [Pi.neg_apply]; ring)
  rw [sub_eq_add_neg B₁, sub_eq_add_neg K₁, pairingOne_add h₁ h₂', pairingOne_neg, ← sub_eq_add_neg]

/-- `TauCeti.pairingOne` of a difference `g₁ - g₂` is the difference, for a fixed centre and cutoff,
if both tails are integrable on the product.
`TauCeti.IsStandardKernel.integrable_pairingOne_tail` gives sufficient conditions. -/
theorem pairingOne_sub_right [SFinite μ]
    (h₁ : Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * (1 - η p.2) * g₁ p.1) (μ.prod μ))
    (h₂ : Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * (1 - η p.2) * g₂ p.1) (μ.prod μ)) :
    pairingOne B K μ x₀ η (g₁ - g₂) = pairingOne B K μ x₀ η g₁ - pairingOne B K μ x₀ η g₂ := by
  have h₂' : Integrable (fun p : V × V ↦
      (K p.1 p.2 - K x₀ p.2) * (1 - η p.2) * (-g₂) p.1) (μ.prod μ) :=
    h₂.neg.congr (ae_of_all _ fun p ↦ by simp only [Pi.neg_apply, neg_apply, mul_neg])
  rw [sub_eq_add_neg g₁, pairingOne_add_right h₁ h₂', pairingOne_neg_right, ← sub_eq_add_neg]

end Algebra

/-- If `φ` vanishes on an open set that contains the support of `g`, then `B φ g` is given by the
kernel, as an absolutely convergent integral on the product. -/
private theorem HasOffDiagKernel.integrable_and_apply_eq_integral_prod [FiniteDimensional ℝ V]
    [OpensMeasurableSpace V] {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {μ : Measure V}
    [IsLocallyFiniteMeasure μ] {n δ : ℝ} {C : ℝ≥0} {U : Set V} {φ g : 𝓢(V, ℂ)}
    (hB : HasOffDiagKernel B K μ) (hK : IsStandardKernel K n C δ) (hφ : HasCompactSupport φ)
    (hg : HasCompactSupport g) (hU : IsOpen U) (hφU : ∀ y ∈ U, φ y = 0) (hgU : tsupport g ⊆ U) :
    Integrable (fun p : V × V ↦ K p.1 p.2 * φ p.2 * g p.1) (μ.prod μ) ∧
      B φ g = ∫ p : V × V, K p.1 p.2 * φ p.2 * g p.1 ∂μ.prod μ := by
  have hdisj : Disjoint (tsupport φ) (tsupport g) := by
    refine disjoint_right.2 fun x hx ↦ notMem_tsupport_iff_eventuallyEq.2 ?_
    filter_upwards [hU.mem_nhds (hgU hx)] with y hy using hφU y hy
  have hG' := continuous_and_hasCompactSupport_integrand hK.continuousOn_uncurry hφ hg hdisj
  have hG : Integrable (fun p : V × V ↦ K p.1 p.2 * φ p.2 * g p.1) (μ.prod μ) :=
    hG'.1.integrable_of_hasCompactSupport hG'.2
  exact ⟨hG, by rw [hB.eq_integral φ g hφ hg hdisj, integral_prod _ hG]⟩

/-- **`⟨T1, g⟩` is well defined.** Let `B` have the off-diagonal kernel `K`, a standard kernel, let
`μ (closedBall x r) ≤ A rⁿ` for all `x` and `r > 0`, and let `∫ g = 0`. For `i = 1, 2` let
`tsupport g ⊆ ball xᵢ rᵢ` and let `ηᵢ` have compact support and be `1` on `ball xᵢ (2 * rᵢ)`. Then
the centre `x₁` and the cutoff `η₁` give the same value of `TauCeti.pairingOne` as `x₂` and
`η₂`. -/
theorem HasOffDiagKernel.pairingOne_eq_pairingOne [OpensMeasurableSpace V]
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ}
    {μ : Measure V} {n δ r₁ r₂ : ℝ} {C A : ℝ≥0} {x₁ x₂ : V} {η₁ η₂ g : 𝓢(V, ℂ)}
    (hB : HasOffDiagKernel B K μ) (hK : IsStandardKernel K n C δ)
    (hμ : ∀ x r, 0 < r → μ (closedBall x r) ≤ A * ENNReal.ofReal (r ^ n))
    (hc₁ : HasCompactSupport η₁) (hη₁ : ∀ y ∈ ball x₁ (2 * r₁), η₁ y = 1)
    (hg₁ : tsupport g ⊆ ball x₁ r₁) (hc₂ : HasCompactSupport η₂)
    (hη₂ : ∀ y ∈ ball x₂ (2 * r₂), η₂ y = 1) (hg₂ : tsupport g ⊆ ball x₂ r₂)
    (hg0 : ∫ x, g x ∂μ = 0) :
    pairingOne B K μ x₁ η₁ g = pairingOne B K μ x₂ η₂ g := by
  obtain rfl | hV := eq_zero_or_finiteDimensional_of_tsupport_subset_ball hc₁ hη₁ hg₁
  · rw [pairingOne_zero_right, pairingOne_zero_right]
  have := μ.isLocallyFiniteMeasure_of_measure_closedBall_lt_top fun ρ hρ ↦
    (hμ x₁ ρ hρ).trans_lt (by finiteness)
  have hgc : HasCompactSupport g := .of_tsupport_subset_ball hg₁
  have hF₁ := hK.integrable_pairingOne_tail (hμ x₁) hη₁ hg₁
  have hF₂ := hK.integrable_pairingOne_tail (hμ x₂) hη₂ hg₂
  -- Both cutoffs are `1` near the support of `g`, so `B (η₁ - η₂) g` is given by the kernel.
  have hc : HasCompactSupport (η₁ - η₂ : 𝓢(V, ℂ)) := hc₁.sub hc₂
  obtain ⟨hG, hBG⟩ := hB.integrable_and_apply_eq_integral_prod hK hc hgc
    (isOpen_ball.inter isOpen_ball : IsOpen (ball x₁ (2 * r₁) ∩ ball x₂ (2 * r₂)))
    (fun y hy ↦ by simp [hη₁ y hy.1, hη₂ y hy.2]) fun x hx ↦
      ⟨ball_subset_ball (by linarith [pos_of_mem_ball (hg₁ hx)]) (hg₁ hx),
        ball_subset_ball (by linarith [pos_of_mem_ball (hg₂ hx)]) (hg₂ hx)⟩
  rw [map_sub, LinearMap.sub_apply] at hBG
  rw [← sub_eq_zero, pairingOne_def, pairingOne_def, add_sub_add_comm, hBG]
  rw [← integral_prod _ hF₁, ← integral_prod _ hF₂, ← integral_sub' hF₁ hF₂,
    ← integral_add' hG (hF₁.sub hF₂)]
  -- The kernel at `x` cancels, and `∫ g = 0` removes the kernels at the two centres.
  calc _ = ∫ p : V × V, g p.1 * (K x₂ p.2 * (1 - η₂ p.2) - K x₁ p.2 * (1 - η₁ p.2)) ∂μ.prod μ :=
        integral_congr_ae (.of_forall fun p ↦ by
          simp only [Pi.add_apply, Pi.sub_apply, sub_apply]; ring)
    _ = 0 := by rw [integral_prod_mul g fun y ↦ K x₂ y * (1 - η₂ y) - K x₁ y * (1 - η₁ y), hg0,
        zero_mul]

/-- **Splitting off `T1`.** Let `B` have the off-diagonal kernel `K`, a standard kernel, and let
`μ (closedBall x₀ ρ) ≤ A ρⁿ` for all `ρ > 0`. Let `f` have compact support, let `η` be `1` on
`ball x₀ (2 * r)`, and let `tsupport g ⊆ ball x₀ r` and `∫ g = 0`. For a constant `c` and a Schwartz
function `θ` equal to `(f - c) * η`, the value `B f g` is `B θ g + c * pairingOne B K μ x₀ η g` plus
the integral of `(K x y - K x₀ y) * ((f y - c) * (1 - η y)) * g x`. If `η` has compact support and
the growth bound holds at every centre, `pairingOne B K μ x₀ η g` is `⟨T1, g⟩`: it does not depend
on the centre and the cutoff (`TauCeti.HasOffDiagKernel.pairingOne_eq_pairingOne`). -/
theorem HasOffDiagKernel.apply_eq_add_mul_pairingOne_add_integral [OpensMeasurableSpace V]
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {μ : Measure V} {n δ r : ℝ} {C A : ℝ≥0}
    {x₀ : V} {f g η θ : 𝓢(V, ℂ)} {c : ℂ} (hB : HasOffDiagKernel B K μ)
    (hK : IsStandardKernel K n C δ)
    (hμ : ∀ ρ, 0 < ρ → μ (closedBall x₀ ρ) ≤ A * ENNReal.ofReal (ρ ^ n))
    (hf : HasCompactSupport f) (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x ∂μ = 0) (hθ : ∀ y, θ y = (f y - c) * η y) :
    B f g = B θ g + c * pairingOne B K μ x₀ η g +
      ∫ x, ∫ y, (K x y - K x₀ y) * ((f y - c) * (1 - η y)) * g x ∂μ ∂μ := by
  -- The remainder `f * (1 - η)` vanishes near the support of `g`.
  set ρ : 𝓢(V, ℂ) := f - θ - c • η
  have hρ (y : V) : ρ y = f y * (1 - η y) := by
    simp only [ρ, sub_apply, smul_apply, hθ, smul_eq_mul]; ring
  have hsum : B f g = B θ g + c * B η g + B ρ g := by
    simp only [ρ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain h0 | hV := hf.eq_zero_or_finiteDimensional ℝ f.continuous
  · -- In infinite dimension `f = 0`, and the identity is linear in `c`.
    have hρ0 : ρ = 0 := SchwartzMap.ext fun y ↦ by simp [hρ, h0]
    have h (x : V) : ∫ y, (K x y - K x₀ y) * ((f y - c) * (1 - η y)) * g x ∂μ =
        -c * ∫ y, (K x y - K x₀ y) * (1 - η y) * g x ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y ↦ by simp only [h0, Pi.zero_apply]; ring)
    rw [hsum, hρ0, map_zero, LinearMap.zero_apply, pairingOne_def]
    simp only [h, integral_const_mul]
    ring
  have := μ.isLocallyFiniteMeasure_of_measure_closedBall_lt_top fun ρ hρ ↦
    (hμ ρ hρ).trans_lt (by finiteness)
  have hgc : HasCompactSupport g := .of_tsupport_subset_ball hg
  have hgi := g.continuous.integrable_of_hasCompactSupport (μ := μ) hgc
  have hρ0 : ∀ y ∈ ball x₀ (2 * r), ρ y = 0 := fun y hy ↦ by rw [hρ, hη y hy, sub_self, mul_zero]
  have hρc : HasCompactSupport ρ := by rw [funext hρ]; exact hf.mul_right
  obtain ⟨hG, hBρ⟩ := hB.integrable_and_apply_eq_integral_prod hK hρc hgc isOpen_ball hρ0
    fun x hx ↦ ball_subset_ball (by linarith [pos_of_mem_ball (hg hx)]) (hg hx)
  have hF : Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * ρ p.2 * g p.1) (μ.prod μ) :=
    hK.integrable_prod_sub_left_mul_mul hμ (by fun_prop) (.of_forall fun y ↦ ρ.norm_le_seminorm ℝ y)
      (.of_forall hρ0) hgi
      (.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg h))
  have hF₁ := hK.integrable_pairingOne_tail hμ hη hg
  -- As `∫ g = 0`, the kernel at `x₀` may be subtracted.
  have hρg : B ρ g = ∫ p : V × V, (K p.1 p.2 - K x₀ p.2) * ρ p.2 * g p.1 ∂μ.prod μ := by
    rw [hBρ, ← sub_eq_zero, ← integral_sub hG hF]
    calc _ = ∫ p : V × V, g p.1 * (K x₀ p.2 * ρ p.2) ∂μ.prod μ :=
          integral_congr_ae (.of_forall fun p ↦ by ring)
      _ = 0 := by rw [integral_prod_mul g fun y ↦ K x₀ y * ρ y, hg0, zero_mul]
  have hF₂ : Integrable
      (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * ((f p.2 - c) * (1 - η p.2)) * g p.1) (μ.prod μ) :=
    (hF.sub (hF₁.const_mul c)).congr (.of_forall fun p ↦ by
      simp only [Pi.sub_apply, hρ]; ring)
  rw [hsum, hρg, pairingOne_def, ← integral_prod _ hF₁, ← integral_prod _ hF₂, mul_add,
    ← integral_const_mul, add_assoc, add_assoc, add_assoc, ← integral_add (hF₁.const_mul c) hF₂]
  congr 2
  exact integral_congr_ae (.of_forall fun p ↦ by simp only [hρ]; ring)

/-- **The condition `T1 ∈ BMO`** with constant `A`, for a bilinear form `B f g = ⟨Tf, g⟩` with
off-diagonal kernel `K`: `‖⟨T1, g⟩‖ ≤ A * r ^ (n / 2) * ‖g‖₂` for every `g` with `∫ g = 0` and
topological support in a ball of radius `r`, where `n = dim V`. The pairing is
`TauCeti.pairingOne`, with any cutoff `η` of compact support that is `1` on the ball of twice the
radius. The condition on `T*1` is `HasPairingOneBMO B.flip (fun x y ↦ K y x) μ A`. -/
def HasPairingOneBMO (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ) (μ : Measure V) (A : ℝ) :
    Prop :=
  ∀ {x : V} {r : ℝ} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
    tsupport g ⊆ ball x r → ∫ u, g u ∂μ = 0 →
      ‖pairingOne B K μ x η g‖ ≤ A * √r ^ Module.finrank ℝ V * (eLpNorm g 2 μ).toReal

/-- The definition of `TauCeti.HasPairingOneBMO`. -/
theorem hasPairingOneBMO_iff {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {μ : Measure V}
    {A : ℝ} : HasPairingOneBMO B K μ A ↔
      ∀ {x : V} {r : ℝ} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u ∂μ = 0 →
          ‖pairingOne B K μ x η g‖ ≤ A * √r ^ Module.finrank ℝ V * (eLpNorm g 2 μ).toReal :=
  Iff.rfl

/-- `TauCeti.HasPairingOneBMO` with the constant `0` says that `⟨T1, g⟩ = 0` for all `g` of integral
zero with compact support, that is `T1 = 0`. -/
theorem hasPairingOneBMO_zero_iff {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ}
    {μ : Measure V} : HasPairingOneBMO B K μ 0 ↔
      ∀ {x : V} {r : ℝ} {η g : 𝓢(V, ℂ)}, HasCompactSupport η → (∀ u ∈ ball x (2 * r), η u = 1) →
        tsupport g ⊆ ball x r → ∫ u, g u ∂μ = 0 → pairingOne B K μ x η g = 0 := by
  simp only [hasPairingOneBMO_iff, zero_mul, norm_le_zero_iff]

namespace HasPairingOneBMO

variable {B B₁ B₂ : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K K₁ K₂ : V → V → ℂ} {μ : Measure V}
  {A A' A₁ A₂ : ℝ}

/-- The condition `T1 ∈ BMO` is preserved by increasing the constant. -/
theorem mono_const (h : HasPairingOneBMO B K μ A) (hA : A ≤ A') : HasPairingOneBMO B K μ A' :=
  hasPairingOneBMO_iff.2 fun hηc hη hg hg0 ↦
    (hasPairingOneBMO_iff.1 h hηc hη hg hg0).trans (by gcongr)

/-- The zero form with the zero kernel satisfies the condition `T1 ∈ BMO` with constant `0`. -/
@[simp]
theorem zero : HasPairingOneBMO (0 : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) 0 μ 0 :=
  hasPairingOneBMO_zero_iff.2 fun _ _ _ _ ↦ pairingOne_zero

/-- Negating a form and its kernel preserves the condition `T1 ∈ BMO` with the same constant. -/
theorem neg (h : HasPairingOneBMO B K μ A) : HasPairingOneBMO (-B) (-K) μ A :=
  hasPairingOneBMO_iff.2 fun hηc hη hg hg0 ↦ by
    simpa only [pairingOne_neg, norm_neg] using hasPairingOneBMO_iff.1 h hηc hη hg hg0

/-- Negating a form and its kernel preserves the condition `T1 ∈ BMO` with the same constant. -/
@[simp]
theorem neg_iff : HasPairingOneBMO (-B) (-K) μ A ↔ HasPairingOneBMO B K μ A := by
  simp only [hasPairingOneBMO_iff, pairingOne_neg, norm_neg]

/-- Scaling a form and its kernel by `c : ℂ` multiplies the constant in the condition `T1 ∈ BMO`
by `‖c‖`. -/
theorem smul (h : HasPairingOneBMO B K μ A) (c : ℂ) :
    HasPairingOneBMO (c • B) (c • K) μ (‖c‖ * A) :=
  hasPairingOneBMO_iff.2 fun hηc hη hg hg0 ↦ by
    simpa only [pairingOne_smul, norm_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (hasPairingOneBMO_iff.1 h hηc hη hg hg0) (norm_nonneg c)

variable [OpensMeasurableSpace V] {n δ₁ δ₂ : ℝ} {C₁ C₂ D : ℝ≥0}

/-- If two forms with standard kernels of the same growth exponent `n` satisfy the condition
`T1 ∈ BMO`, so does their sum, with the sum of the constants. The measure satisfies
`μ (closedBall x ρ) ≤ D ρⁿ` for all `x` and `ρ > 0`. -/
theorem add (h₁ : HasPairingOneBMO B₁ K₁ μ A₁) (h₂ : HasPairingOneBMO B₂ K₂ μ A₂)
    (hK₁ : IsStandardKernel K₁ n C₁ δ₁) (hK₂ : IsStandardKernel K₂ n C₂ δ₂)
    (hμ : ∀ x ρ, 0 < ρ → μ (closedBall x ρ) ≤ D * ENNReal.ofReal (ρ ^ n)) :
    HasPairingOneBMO (B₁ + B₂) (K₁ + K₂) μ (A₁ + A₂) := by
  refine hasPairingOneBMO_iff.2 fun {x r η g} hηc hη hg hg0 ↦ ?_
  obtain rfl | hV := eq_zero_or_finiteDimensional_of_tsupport_subset_ball hηc hη hg
  · simp
  have := μ.isLocallyFiniteMeasure_of_measure_closedBall_lt_top fun ρ hρ ↦
    (hμ x ρ hρ).trans_lt (by finiteness)
  rw [pairingOne_add (hK₁.integrable_pairingOne_tail (hμ x) hη hg)
    (hK₂.integrable_pairingOne_tail (hμ x) hη hg), add_mul, add_mul]
  exact norm_add_le_of_le (hasPairingOneBMO_iff.1 h₁ hηc hη hg hg0)
    (hasPairingOneBMO_iff.1 h₂ hηc hη hg hg0)

/-- If two forms with standard kernels of the same growth exponent `n` satisfy the condition
`T1 ∈ BMO`, so does their difference, with the sum of the constants. The measure satisfies
`μ (closedBall x ρ) ≤ D ρⁿ` for all `x` and `ρ > 0`. -/
theorem sub (h₁ : HasPairingOneBMO B₁ K₁ μ A₁) (h₂ : HasPairingOneBMO B₂ K₂ μ A₂)
    (hK₁ : IsStandardKernel K₁ n C₁ δ₁) (hK₂ : IsStandardKernel K₂ n C₂ δ₂)
    (hμ : ∀ x ρ, 0 < ρ → μ (closedBall x ρ) ≤ D * ENNReal.ofReal (ρ ^ n)) :
    HasPairingOneBMO (B₁ - B₂) (K₁ - K₂) μ (A₁ + A₂) := by
  refine hasPairingOneBMO_iff.2 fun hηc hη hg hg0 ↦ ?_
  simpa only [sub_eq_add_neg] using
    hasPairingOneBMO_iff.1 (h₁.add h₂.neg hK₁ hK₂.neg hμ) hηc hη hg hg0

end HasPairingOneBMO

end TauCeti
