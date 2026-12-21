/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Standard kernels, weak boundedness, and `T(1) ∈ BMO`

This file sets up the core definitions and basic API of the David–Journé `T(1)` theorem for a
complex bilinear form `B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ` on a finite-dimensional real normed
space `V` of dimension `n = Module.finrank ℝ V`:

* `TauCeti.HasOffDiagKernel`: the off-diagonal representation
  `B f g = ∫ x, ∫ y, K x y * f y * g x` for compactly supported Schwartz functions with
  disjoint supports.
* `TauCeti.IsNormalizedBump` and `TauCeti.HasWeakBoundedness`: normalized smooth bumps of
  order `N` at scale `R` and the weak boundedness property `‖B φ ψ‖ ≤ C Rⁿ`.
* `TauCeti.pairingOne`, `TauCeti.HasOneInBMO` and `TauCeti.HasOneEqZero`: the pairing
  `⟨T1, g⟩ = B η g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η y)) * g x` for mean-zero compactly
  supported Schwartz functions `g`, its independence of the cutoff `η`, and the condition
  `T1 ∈ BMO` (and `T1 = 0`).

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Chapter VII, §3.
-/

public section

open MeasureTheory Metric Set SchwartzMap
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Off-diagonal kernel representation for Schwartz bilinear forms -/

section Bilinear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A bilinear form `B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ` **has off-diagonal kernel** `K` if
for all compactly supported Schwartz functions `f, g` with disjoint supports,
`B f g = ∫ x, ∫ y, K x y * f y * g x`. -/
@[expose] def HasOffDiagKernel (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ) : Prop :=
  ∀ f g : 𝓢(V, ℂ), HasCompactSupport f → HasCompactSupport g →
    Disjoint (tsupport f) (tsupport g) →
    B f g = ∫ x, ∫ y, K x y * f y * g x

/-- Unfolding lemma for `HasOffDiagKernel`. -/
theorem hasOffDiagKernel_iff {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} :
    HasOffDiagKernel B K ↔ ∀ f g : 𝓢(V, ℂ), HasCompactSupport f → HasCompactSupport g →
      Disjoint (tsupport f) (tsupport g) → B f g = ∫ x, ∫ y, K x y * f y * g x :=
  Iff.rfl

namespace HasOffDiagKernel

variable {B B₁ B₂ : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K K₁ K₂ : V → V → ℂ}

/-- The zero bilinear form has the zero kernel. -/
theorem zero : HasOffDiagKernel (0 : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) 0 := by
  intro f g _ _ _; simp

/-- Scaling a bilinear form scales its kernel. -/
theorem smul (h : HasOffDiagKernel B K) (c : ℂ) : HasOffDiagKernel (c • B) (c • K) := by
  intro f g hf hg hdisj
  have h1 : ∀ x y, (c • K) x y = c * K x y := fun _ _ ↦ rfl
  simp_rw [LinearMap.smul_apply, smul_eq_mul, h1, mul_assoc, integral_const_mul]
  rw [h f g hf hg hdisj]
  simp_rw [mul_assoc]

/-- Negating a bilinear form negates its kernel. -/
theorem neg (h : HasOffDiagKernel B K) : HasOffDiagKernel (-B) (-K) := by
  have h1 := h.smul (-1 : ℂ)
  rwa [neg_one_smul ℂ B, neg_one_smul ℂ K] at h1

/-- For a standard kernel `K` and compactly supported Schwartz functions `f, g` with disjoint
supports, the product `(x, y) ↦ K x y * f y * g x` is integrable on `V × V`. -/
theorem integrable_uncurry_of_isStandardKernel {C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardKernel K C δ) {f g : 𝓢(V, ℂ)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hdisj : Disjoint (tsupport f) (tsupport g)) :
    Integrable (fun p : V × V ↦ K p.1 p.2 * f p.2 * g p.1) (volume.prod volume) := by
  have hcont : ContinuousOn (fun p : V × V ↦ K p.1 p.2 * f p.2 * g p.1)
      (tsupport g ×ˢ tsupport f) := by
    have hsub : tsupport g ×ˢ tsupport f ⊆ {p : V × V | p.1 ≠ p.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
      exact hdisj.le_bot ⟨hxy ▸ hy, hx⟩
    exact ((hK.continuousOn_uncurry.mono hsub).mul
      (f.continuous.comp continuous_snd).continuousOn).mul
      (g.continuous.comp continuous_fst).continuousOn
  have hsupp : Function.support (fun p : V × V ↦ K p.1 p.2 * f p.2 * g p.1) ⊆
      tsupport g ×ˢ tsupport f := by
    rintro ⟨x, y⟩ hne
    exact ⟨subset_tsupport g fun h ↦ hne (by simp [h]),
      subset_tsupport f fun h ↦ hne (by simp [h])⟩
  exact (integrableOn_iff_integrable_of_support_subset hsupp).1
    (hcont.integrableOn_compact (hg.prod hf))

/-- The transpose `B.flip` of a bilinear form with standard kernel `K` has kernel
`(x, y) ↦ K y x`. -/
theorem flip {C : ℝ≥0} {δ : ℝ} (h : HasOffDiagKernel B K) (hK : IsStandardKernel K C δ) :
    HasOffDiagKernel B.flip (fun x y ↦ K y x) := by
  intro f g hf hg hdisj
  rw [LinearMap.flip_apply, h g f hg hf hdisj.symm]
  have hint := integrable_uncurry_of_isStandardKernel hK hg hf hdisj.symm
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  ring

/-- The sum of two bilinear forms with standard kernels has the sum of their kernels. -/
theorem add {C₁ C₂ : ℝ≥0} {δ : ℝ} (h₁ : HasOffDiagKernel B₁ K₁) (h₂ : HasOffDiagKernel B₂ K₂)
    (hK₁ : IsStandardKernel K₁ C₁ δ) (hK₂ : IsStandardKernel K₂ C₂ δ) :
    HasOffDiagKernel (B₁ + B₂) (K₁ + K₂) := by
  intro f g hf hg hdisj
  rw [LinearMap.add_apply, LinearMap.add_apply, h₁ f g hf hg hdisj, h₂ f g hf hg hdisj]
  have hint₁ := integrable_uncurry_of_isStandardKernel hK₁ hf hg hdisj
  have hint₂ := integrable_uncurry_of_isStandardKernel hK₂ hf hg hdisj
  rw [← integral_add hint₁.integral_prod_left hint₂.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [hint₁.prod_right_ae, hint₂.prod_right_ae] with x hx₁ hx₂
  rw [← integral_add hx₁ hx₂]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [Pi.add_apply, add_mul]

/-- The difference of two bilinear forms with standard kernels has the difference of their
kernels. -/
theorem sub {C₁ C₂ : ℝ≥0} {δ : ℝ} (h₁ : HasOffDiagKernel B₁ K₁) (h₂ : HasOffDiagKernel B₂ K₂)
    (hK₁ : IsStandardKernel K₁ C₁ δ) (hK₂ : IsStandardKernel K₂ C₂ δ) :
    HasOffDiagKernel (B₁ - B₂) (K₁ - K₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg hK₁ hK₂.neg

end HasOffDiagKernel

end Bilinear

/-! ### Normalized bumps and the weak boundedness property -/

section NormalizedBump

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A Schwartz function `φ : 𝓢(V, ℂ)` is a **normalized bump** of order `N` at `x₀ ∈ V` of
scale `R > 0` if its support is contained in `ball x₀ R` and its Fréchet derivatives satisfy
`‖iteratedFDeriv ℝ k φ x‖ ≤ R ^ (-k)` for every `k ≤ N` and `x ∈ V`. -/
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
  have h0 := h.norm_iteratedFDeriv_le 0 (Nat.zero_le N) x
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero] using h0

/-- Every normalized bump has compact support. -/
theorem hasCompactSupport [ProperSpace V] (h : IsNormalizedBump φ N x₀ R) : HasCompactSupport φ :=
  (isCompact_closedBall x₀ R).of_isClosed_subset (isClosed_tsupport _)
    (h.tsupport_subset.trans ball_subset_closedBall)

/-- A normalized bump of order `N'` is also a normalized bump of any smaller order `N ≤ N'`. -/
theorem mono_order (h : IsNormalizedBump φ N' x₀ R) (hN : N ≤ N') :
    IsNormalizedBump φ N x₀ R where
  radius_pos := h.radius_pos
  tsupport_subset := h.tsupport_subset
  norm_iteratedFDeriv_le k hk := h.norm_iteratedFDeriv_le k (hk.trans hN)

/-- The zero Schwartz function is a normalized bump of any order at any point and positive
scale. -/
theorem zero (N : ℕ) (x₀ : V) {R : ℝ} (hR : 0 < R) :
    IsNormalizedBump (0 : 𝓢(V, ℂ)) N x₀ R where
  radius_pos := hR
  tsupport_subset := by simp
  norm_iteratedFDeriv_le k _ x := by
    have h0 : ‖iteratedFDeriv ℝ k (0 : 𝓢(V, ℂ)) x‖ = 0 := by
      cases k with
      | zero => simp
      | succ m =>
        have : (⇑(0 : 𝓢(V, ℂ)) : V → ℂ) = fun _ ↦ 0 := rfl
        rw [this, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
    rw [h0]
    positivity

/-- Scaling a normalized bump by a scalar of norm at most `1` preserves normalization. -/
theorem smul_of_norm_le_one (h : IsNormalizedBump φ N x₀ R) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsNormalizedBump (c • φ) N x₀ R where
  radius_pos := h.radius_pos
  tsupport_subset :=
    (tsupport_smul_subset_right (fun _ : V ↦ c) (φ : V → ℂ)).trans h.tsupport_subset
  norm_iteratedFDeriv_le k hk x := by
    have hcd : ContDiff ℝ k (φ : V → ℂ) := (φ.smooth ⊤).of_le (by exact_mod_cast le_top)
    have hsm : iteratedFDeriv ℝ k (c • (φ : V → ℂ)) x = c • iteratedFDeriv ℝ k φ x :=
      iteratedFDeriv_const_smul_apply hcd.contDiffAt
    calc ‖iteratedFDeriv ℝ k (c • φ) x‖
        = ‖c‖ * ‖iteratedFDeriv ℝ k φ x‖ := by
          rw [show (⇑(c • φ) : V → ℂ) = c • (φ : V → ℂ) from rfl, hsm, norm_smul]
      _ ≤ 1 * R ^ (-(k : ℤ)) :=
          mul_le_mul hc (h.norm_iteratedFDeriv_le k hk x) (norm_nonneg _) zero_le_one
      _ = R ^ (-(k : ℤ)) := one_mul _

/-- Negating a normalized bump preserves normalization. -/
theorem neg (h : IsNormalizedBump φ N x₀ R) : IsNormalizedBump (-φ) N x₀ R := by
  have := h.smul_of_norm_le_one (c := -1) (by simp)
  simpa only [neg_one_smul] using this

/-- The `L²` norm of a normalized bump at scale `R` is at most `(|B(0, 1)| Rⁿ)^{1/2}`. -/
theorem eLpNorm_two_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {ψ : 𝓢(W, ℂ)} {N : ℕ} {x₀ : W} {R : ℝ} (h : IsNormalizedBump ψ N x₀ R) :
    eLpNorm ψ 2 (volume : Measure W) ≤
      (volume (ball (0 : W) 1) * ENNReal.ofReal (R ^ Module.finrank ℝ W)) ^ (2⁻¹ : ℝ) := by
  have hle : ∀ x, ‖ψ x‖ₑ ≤ ‖(ball x₀ R).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ := fun x ↦ by
    by_cases hx : x ∈ ball x₀ R
    · rw [Set.indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa using h.norm_le_one x)
    · have h0 : ψ x = 0 := by
        by_contra hne
        exact hx (h.tsupport_subset (subset_tsupport _ hne))
      simp [h0]
  calc eLpNorm ψ 2 (volume : Measure W)
      ≤ eLpNorm ((ball x₀ R).indicator (fun _ ↦ (1 : ℝ))) 2 (volume : Measure W) :=
        eLpNorm_mono_eNorm ψ.continuous.aestronglyMeasurable hle
    _ = ‖(1 : ℝ)‖ₑ * volume (ball x₀ R) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_indicator_const (measurableSet_ball.nullMeasurableSet) (by norm_num) (by norm_num)
    _ = (volume (ball (0 : W) 1) * ENNReal.ofReal (R ^ Module.finrank ℝ W)) ^ (2⁻¹ : ℝ) := by
        rw [eNorm_one, one_mul, ENNReal.toReal_ofNat, one_div,
          Measure.addHaar_ball_of_pos volume x₀ h.radius_pos, mul_comm,
          ENNReal.ofReal_pow h.radius_pos.le]

end IsNormalizedBump

/-- A bilinear form `B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ` has the **weak boundedness property**
of order `N` and constant `C ≥ 0` if `‖B φ ψ‖ ≤ C * R ^ n` for every `x₀ ∈ V`, `R > 0`,
and normalized bumps `φ, ψ` of order `N` at `x₀` of scale `R`. -/
@[expose] def HasWeakBoundedness (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (N : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (x₀ : V) (R : ℝ) (φ ψ : 𝓢(V, ℂ)),
    IsNormalizedBump φ N x₀ R → IsNormalizedBump ψ N x₀ R →
    ‖B φ ψ‖ ≤ C * R ^ Module.finrank ℝ V

/-- Unfolding lemma for `HasWeakBoundedness`. -/
theorem hasWeakBoundedness_iff {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {N : ℕ} {C : ℝ} :
    HasWeakBoundedness B N C ↔ 0 ≤ C ∧ ∀ (x₀ : V) (R : ℝ) (φ ψ : 𝓢(V, ℂ)),
      IsNormalizedBump φ N x₀ R → IsNormalizedBump ψ N x₀ R →
      ‖B φ ψ‖ ≤ C * R ^ Module.finrank ℝ V :=
  Iff.rfl

namespace HasWeakBoundedness

variable {B B₁ B₂ : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {N N' : ℕ} {C C₁ C₂ : ℝ}

/-- The zero bilinear form satisfies the weak boundedness property with constant `0`. -/
theorem zero (N : ℕ) : HasWeakBoundedness (0 : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) N 0 :=
  ⟨le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Enlarging the constant preserves the weak boundedness property. -/
theorem mono (h : HasWeakBoundedness B N C) {C' : ℝ} (hC : C ≤ C') :
    HasWeakBoundedness B N C' :=
  ⟨h.1.trans hC, fun x₀ R φ ψ hφ hψ ↦
    (h.2 x₀ R φ ψ hφ hψ).trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hφ.radius_pos.le _))⟩

/-- Increasing the order preserves the weak boundedness property. -/
theorem mono_order (h : HasWeakBoundedness B N C) (hN : N ≤ N') :
    HasWeakBoundedness B N' C :=
  ⟨h.1, fun x₀ R φ ψ hφ hψ ↦ h.2 x₀ R φ ψ (hφ.mono_order hN) (hψ.mono_order hN)⟩

/-- Transposing a bilinear form preserves the weak boundedness property. -/
theorem flip (h : HasWeakBoundedness B N C) : HasWeakBoundedness B.flip N C :=
  ⟨h.1, fun x₀ R φ ψ hφ hψ ↦ h.2 x₀ R ψ φ hψ hφ⟩

/-- The sum of two bilinear forms with the weak boundedness property has the weak boundedness
property. -/
theorem add (h₁ : HasWeakBoundedness B₁ N C₁) (h₂ : HasWeakBoundedness B₂ N C₂) :
    HasWeakBoundedness (B₁ + B₂) N (C₁ + C₂) :=
  ⟨add_nonneg h₁.1 h₂.1, fun x₀ R φ ψ hφ hψ ↦ by
    calc ‖(B₁ + B₂) φ ψ‖
        = ‖B₁ φ ψ + B₂ φ ψ‖ := rfl
      _ ≤ ‖B₁ φ ψ‖ + ‖B₂ φ ψ‖ := norm_add_le _ _
      _ ≤ C₁ * R ^ Module.finrank ℝ V + C₂ * R ^ Module.finrank ℝ V :=
          add_le_add (h₁.2 x₀ R φ ψ hφ hψ) (h₂.2 x₀ R φ ψ hφ hψ)
      _ = (C₁ + C₂) * R ^ Module.finrank ℝ V := by ring⟩

/-- Scaling a bilinear form multiplies its weak boundedness constant by `‖c‖`. -/
theorem smul (h : HasWeakBoundedness B N C) (c : ℂ) :
    HasWeakBoundedness (c • B) N (‖c‖ * C) :=
  ⟨mul_nonneg (norm_nonneg c) h.1, fun x₀ R φ ψ hφ hψ ↦ by
    calc ‖(c • B) φ ψ‖
        = ‖c‖ * ‖B φ ψ‖ := by simp only [LinearMap.smul_apply, smul_eq_mul, norm_mul]
      _ ≤ ‖c‖ * (C * R ^ Module.finrank ℝ V) :=
          mul_le_mul_of_nonneg_left (h.2 x₀ R φ ψ hφ hψ) (norm_nonneg c)
      _ = ‖c‖ * C * R ^ Module.finrank ℝ V := by ring⟩

/-- Negating a bilinear form preserves the weak boundedness property. -/
theorem neg (h : HasWeakBoundedness B N C) : HasWeakBoundedness (-B) N C := by
  have h1 := h.smul (-1 : ℂ)
  rw [neg_one_smul ℂ B, norm_neg, norm_one, one_mul] at h1
  exact h1

/-- The difference of two bilinear forms with the weak boundedness property has the weak
boundedness property. -/
theorem sub (h₁ : HasWeakBoundedness B₁ N C₁) (h₂ : HasWeakBoundedness B₂ N C₂) :
    HasWeakBoundedness (B₁ - B₂) N (C₁ + C₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

end HasWeakBoundedness

end NormalizedBump

/-! ### The pairing `⟨T1, g⟩` and `T1 ∈ BMO` -/

section PairingOne

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The pairing `⟨T1, g⟩` of a bilinear form `B` with kernel `K` against a mean-zero
compactly supported Schwartz function `g` supported in `ball x₀ r`, computed using a
compactly supported smooth cutoff `η` equal to `1` on `ball x₀ (2 * r)`:

`pairingOne B K x₀ η g = B η g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η y)) * g x`. -/
@[expose] noncomputable def pairingOne (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ)
    (x₀ : V) (η g : 𝓢(V, ℂ)) : ℂ :=
  B η g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η y)) * g x

/-- Unfolding lemma for `pairingOne`. -/
theorem pairingOne_def (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ)
    (x₀ : V) (η g : 𝓢(V, ℂ)) :
    pairingOne B K x₀ η g = B η g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η y)) * g x :=
  (rfl)

namespace IsStandardKernel

variable {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ}

/-- For a standard kernel `K` and a bounded measurable function `w : V → ℂ` vanishing on
`ball x₀ (2 * r)`, the kernel difference `y ↦ (K x y - K x₀ y) * w y` is integrable for every
`x ∈ ball x₀ r`. -/
theorem integrable_sub_mul_of_eqOn_zero (hK : IsStandardKernel K C δ) {x₀ x : V} {r : ℝ}
    (hx : x ∈ ball x₀ r) {w : V → ℂ} (hwm : AEStronglyMeasurable w volume) {M : ℝ}
    (hwM : ∀ y, ‖w y‖ ≤ M) (hw0 : ∀ y ∈ ball x₀ (2 * r), w y = 0) :
    Integrable (fun y ↦ (K x y - K x₀ y) * w y) volume := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.1 hx)
  have hM : 0 ≤ M := (norm_nonneg (w x₀)).trans (hwM x₀)
  -- Both `K x ·` and `K x₀ ·` avoid the diagonal outside `ball x₀ (2 * r)`.
  have hcont : ContinuousOn (fun y ↦ K x y - K x₀ y) (ball x₀ (2 * r))ᶜ := by
    refine ContinuousOn.sub ?_ ?_
    · refine hK.continuousOn_uncurry.comp (continuousOn_const.prodMk continuousOn_id) ?_
      intro y hy hxy; dsimp only [id_eq] at hxy
      exact hy (mem_ball.2 (hxy ▸ (mem_ball.1 hx).trans (by linarith)))
    · refine hK.continuousOn_uncurry.comp (continuousOn_const.prodMk continuousOn_id) ?_
      intro y hy hxy; dsimp only [id_eq] at hxy
      exact hy (mem_ball.2 (by rw [← hxy, dist_self]; linarith))
  have hm : AEStronglyMeasurable (fun y ↦ (K x y - K x₀ y) * w y) volume := by
    have hme : AEStronglyMeasurable ((ball x₀ (2 * r))ᶜ.indicator (fun y ↦ K x y - K x₀ y))
        volume := (aestronglyMeasurable_indicator_iff measurableSet_ball.compl).2
      (hcont.aestronglyMeasurable measurableSet_ball.compl)
    refine (hme.mul hwm).congr (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ ball x₀ (2 * r) <;> simp [hy, hw0]
  -- Dominate by the integrable tail `dist y x₀ ^ (-(n + δ))` via kernel smoothness.
  have hmaj : Integrable (fun y ↦ (M * (C * r ^ δ)) *
      (ball x₀ (2 * r))ᶜ.indicator
        (fun y : V ↦ dist y x₀ ^ (-(Module.finrank ℝ V + δ))) y) volume :=
    ((integrable_indicator_iff measurableSet_ball.compl).2
      ((integrableOn_dist_rpow_compl_closedBall hr (by linarith [hK.exponent_pos])).mono_set
        (Set.compl_subset_compl.2 (closedBall_subset_ball (by linarith))))).const_mul _
  refine hmaj.mono' hm (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ ball x₀ (2 * r)
  · simp [hy, hw0 y hy]
  · rw [Set.indicator_of_mem hy]
    have hdist : 2 * dist x x₀ < dist y x₀ := by
      have h1 : dist x x₀ < r := mem_ball.1 hx
      have h2 : 2 * r ≤ dist y x₀ := not_lt.1 (by simpa [mem_ball] using hy)
      linarith
    have hdy : 0 < dist y x₀ := lt_of_le_of_lt (by positivity) hdist
    calc ‖(K x y - K x₀ y) * w y‖
        = ‖K x y - K x₀ y‖ * ‖w y‖ := norm_mul _ _
      _ ≤ (C * dist x x₀ ^ δ / dist y x₀ ^ (Module.finrank ℝ V + δ)) * M := by
          have hdist' : 2 * dist x₀ x < dist y x₀ := by rw [dist_comm x₀ x]; exact hdist
          have hle := hK.norm_sub_left_le hdist'
          rw [dist_comm x₀ x, norm_sub_rev] at hle
          exact mul_le_mul hle (hwM y) (norm_nonneg _) (by positivity)
      _ ≤ (C * r ^ δ / dist y x₀ ^ (Module.finrank ℝ V + δ)) * M := by
          have h1 : dist x x₀ ^ δ ≤ r ^ δ :=
            Real.rpow_le_rpow dist_nonneg (mem_ball.1 hx).le hK.exponent_pos.le
          gcongr
      _ = M * (C * r ^ δ) * dist y x₀ ^ (-(Module.finrank ℝ V + δ)) := by
          rw [Real.rpow_neg hdy.le, div_eq_mul_inv]; ring

/-- Measurability of the off-diagonal kernel difference product on `V × V`. -/
private theorem aestronglyMeasurable_uncurry_sub_mul (hK : IsStandardKernel K C δ)
    {x₀ : V} {r : ℝ} (hr : 0 < r) {w : V → ℂ} (hwm : AEStronglyMeasurable w volume)
    (hw0 : ∀ y ∈ ball x₀ (2 * r), w y = 0) {g : 𝓢(V, ℂ)} (hgs : tsupport g ⊆ ball x₀ r) :
    AEStronglyMeasurable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * w p.2 * g p.1)
      (volume.prod volume) := by
  have hcont : ContinuousOn (fun p : V × V ↦ K p.1 p.2 - K x₀ p.2)
      (ball x₀ r ×ˢ (ball x₀ (2 * r))ᶜ) := by
    refine ContinuousOn.sub ?_ ?_
    · refine hK.continuousOn_uncurry.mono ?_
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hxy
      exact hy (mem_ball.2 (hxy ▸ (mem_ball.1 hx).trans (by linarith)))
    · refine hK.continuousOn_uncurry.comp (continuousOn_const.prodMk continuousOn_snd) ?_
      rintro ⟨x, y⟩ ⟨_, hy⟩ hxy
      exact hy (mem_ball.2 (by rw [← hxy, dist_self]; linarith))
  have hm_ker : AEStronglyMeasurable
      ((ball x₀ r ×ˢ (ball x₀ (2 * r))ᶜ).indicator fun p : V × V ↦ K p.1 p.2 - K x₀ p.2)
      (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff (measurableSet_ball.prod measurableSet_ball.compl)).2
      (hcont.aestronglyMeasurable (measurableSet_ball.prod measurableSet_ball.compl))
  refine ((hm_ker.mul hwm.comp_snd).mul
      (g.continuous.comp continuous_fst).aestronglyMeasurable).congr
    (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  by_cases hx : x ∈ ball x₀ r
  · by_cases hy : y ∈ ball x₀ (2 * r)
    · simp [hx, hy, hw0 y hy]
    · simp [hx, hy]
  · have hgx : g x = 0 := by
      by_contra hne
      exact hx (hgs (subset_tsupport _ hne))
    simp [hx, hgx]

/-- For a standard kernel `K`, a bounded measurable function `w` vanishing on
`ball x₀ (2 * r)`, and a Schwartz function `g` supported in `ball x₀ r`, the product
`(x, y) ↦ (K x y - K x₀ y) * w y * g x` is integrable on `V × V`. -/
theorem integrable_uncurry_sub_mul (hK : IsStandardKernel K C δ) {x₀ : V} {r : ℝ} (hr : 0 < r)
    {w : V → ℂ} (hwm : AEStronglyMeasurable w volume) {M : ℝ} (hwM : ∀ y, ‖w y‖ ≤ M)
    (hw0 : ∀ y ∈ ball x₀ (2 * r), w y = 0) {g : 𝓢(V, ℂ)} (hgs : tsupport g ⊆ ball x₀ r) :
    Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * w p.2 * g p.1)
      (volume.prod volume) := by
  have hM : 0 ≤ M := (norm_nonneg (w x₀)).trans (hwM x₀)
  have hm := hK.aestronglyMeasurable_uncurry_sub_mul hr hwm hw0 hgs
  have hmaj : Integrable (fun p : V × V ↦
      ((M * (C * r ^ δ)) * ‖g p.1‖) *
        (ball x₀ (2 * r))ᶜ.indicator
          (fun y : V ↦ dist y x₀ ^ (-(Module.finrank ℝ V + δ))) p.2)
      (volume.prod volume) :=
    (g.integrable.norm.const_mul (M * (C * r ^ δ))).mul_prod
      ((integrable_indicator_iff measurableSet_ball.compl).2
        ((integrableOn_dist_rpow_compl_closedBall hr (by linarith [hK.exponent_pos])).mono_set
          (Set.compl_subset_compl.2 (closedBall_subset_ball (by linarith)))))
  refine hmaj.mono' hm (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
  by_cases hx : x ∈ ball x₀ r
  · by_cases hy : y ∈ ball x₀ (2 * r)
    · simp [hy, hw0 y hy]
    · rw [Set.indicator_of_mem hy]
      have hdist : 2 * dist x x₀ < dist y x₀ := by
        have h1 : dist x x₀ < r := mem_ball.1 hx
        have h2 : 2 * r ≤ dist y x₀ := not_lt.1 (by simpa [mem_ball] using hy)
        linarith
      have hdy : 0 < dist y x₀ := lt_of_le_of_lt (by positivity) hdist
      calc ‖(K x y - K x₀ y) * w y * g x‖
          = ‖K x y - K x₀ y‖ * ‖w y‖ * ‖g x‖ := by rw [norm_mul, norm_mul]
        _ ≤ (C * dist x x₀ ^ δ / dist y x₀ ^ (Module.finrank ℝ V + δ)) * M * ‖g x‖ := by
            have hdist' : 2 * dist x₀ x < dist y x₀ := by rw [dist_comm x₀ x]; exact hdist
            have hle := hK.norm_sub_left_le hdist'
            rw [dist_comm x₀ x, norm_sub_rev] at hle
            gcongr; exact hwM y
        _ ≤ (C * r ^ δ / dist y x₀ ^ (Module.finrank ℝ V + δ)) * M * ‖g x‖ := by
            have h1 : dist x x₀ ^ δ ≤ r ^ δ :=
              Real.rpow_le_rpow dist_nonneg (mem_ball.1 hx).le hK.exponent_pos.le
            gcongr
        _ = M * (C * r ^ δ) * ‖g x‖ * dist y x₀ ^ (-(Module.finrank ℝ V + δ)) := by
            rw [Real.rpow_neg hdy.le, div_eq_mul_inv]; ring
  · have hgx : g x = 0 := by
      by_contra hne
      exact hx (hgs (subset_tsupport _ hne))
    simp [hgx]

/-- Integrability of `y ↦ K x₀ y * h y` for a compactly supported Schwartz function `h`
vanishing on `ball x₀ (2 * r)`. -/
private theorem integrable_kernel_center_mul (hK : IsStandardKernel K C δ) {x₀ : V} {r : ℝ}
    (hr : 0 < r) {h : 𝓢(V, ℂ)} (hhc : HasCompactSupport h)
    (hh0 : ∀ y ∈ ball x₀ (2 * r), h y = 0) :
    Integrable (fun y ↦ K x₀ y * h y) volume := by
  have hsupp : Function.support (fun y ↦ K x₀ y * h y) ⊆ tsupport h := fun y hy ↦
    subset_tsupport _ fun h0 ↦ hy (by simp [h0])
  have hcont : ContinuousOn (fun y ↦ K x₀ y * h y) (tsupport h) := by
    refine ContinuousOn.mul ?_ h.continuous.continuousOn
    refine hK.continuousOn_uncurry.comp (continuousOn_const.prodMk continuousOn_id) ?_
    intro y hy hxy; dsimp only at hxy
    exact (notMem_tsupport_iff_eventuallyEq.2
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (by linarith))) hh0))
      (hxy ▸ hy)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).1 (hcont.integrableOn_compact hhc)

/-- Product integrability of the tail integrand `(x, y) ↦ (K x y - K x₀ y) * (1 - η y) * g x`. -/
theorem integrable_uncurry_sub_mul_one_sub (hK : IsStandardKernel K C δ) {x₀ : V} {r : ℝ}
    (hr : 0 < r) {η g : 𝓢(V, ℂ)} (hη : ∀ y ∈ ball x₀ (2 * r), η y = 1)
    (hgs : tsupport g ⊆ ball x₀ r) :
    Integrable (fun p : V × V ↦ (K p.1 p.2 - K x₀ p.2) * (1 - η p.2) * g p.1)
      (volume.prod volume) := by
  refine hK.integrable_uncurry_sub_mul hr
    (continuous_const.sub η.continuous).aestronglyMeasurable
    (M := 1 + SchwartzMap.seminorm ℝ 0 0 η) (fun y ↦ ?_)
    (fun y hy ↦ by simp [hη y hy]) hgs
  calc ‖1 - η y‖ ≤ ‖(1 : ℂ)‖ + ‖η y‖ := norm_sub_le _ _
    _ ≤ 1 + SchwartzMap.seminorm ℝ 0 0 η := by simpa using SchwartzMap.norm_le_seminorm ℝ η y

/-- Pointwise cancellation of the inner `y`-integrals in `pairingOne_eq_of_eqOn`. -/
private theorem pairingOne_inner_cancel {x₀ x : V} {η₁ η₂ g : 𝓢(V, ℂ)}
    (hxK : Integrable (fun y ↦ K x y * (η₁ y - η₂ y) * g x) volume)
    (hK0int : Integrable (fun y ↦ K x₀ y * (η₁ y - η₂ y)) volume)
    (hx₁ : Integrable (fun y ↦ (K x y - K x₀ y) * (1 - η₁ y) * g x) volume)
    (hx₂ : Integrable (fun y ↦ (K x y - K x₀ y) * (1 - η₂ y) * g x) volume) :
    ((∫ y, K x y * (η₁ y - η₂ y) * g x) - (∫ y, K x₀ y * (η₁ y - η₂ y)) * g x) +
      ((∫ y, (K x y - K x₀ y) * (1 - η₁ y)) * g x -
        (∫ y, (K x y - K x₀ y) * (1 - η₂ y)) * g x) = 0 := by
  simp_rw [← integral_mul_const]
  have hK0x := hK0int.mul_const (g x)
  rw [← integral_sub hxK hK0x, ← integral_sub hx₁ hx₂,
    ← integral_add (f := fun y ↦ K x y * (η₁ y - η₂ y) * g x - K x₀ y * (η₁ y - η₂ y) * g x)
      (g := fun y ↦ (K x y - K x₀ y) * (1 - η₁ y) * g x - (K x y - K x₀ y) * (1 - η₂ y) * g x)
      (hxK.sub hK0x) (hx₁.sub hx₂)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.zero_apply]; ring

end IsStandardKernel

/-- Cutoff independence of `pairingOne`: if `g` is compactly supported in `ball x₀ r` with
`∫ g = 0`, `B` has off-diagonal standard kernel `K`, and `η₁, η₂ : 𝓢(V, ℂ)`
are compactly supported Schwartz functions equal to `1` on `ball x₀ (2 * r)`, then
`pairingOne B K x₀ η₁ g = pairingOne B K x₀ η₂ g`. -/

theorem pairingOne_eq_of_eqOn {K : V → V → ℂ} {C : ℝ≥0} {δ : ℝ} (hK : IsStandardKernel K C δ)
    {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} (hB : HasOffDiagKernel B K)
    {x₀ : V} {r : ℝ} {η₁ η₂ g : 𝓢(V, ℂ)}
    (hη₁c : HasCompactSupport η₁) (hη₂c : HasCompactSupport η₂)
    (hη₁ : ∀ y ∈ ball x₀ (2 * r), η₁ y = 1) (hη₂ : ∀ y ∈ ball x₀ (2 * r), η₂ y = 1)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ ball x₀ r) (hg0 : ∫ x, g x = 0) :
    pairingOne B K x₀ η₁ g = pairingOne B K x₀ η₂ g := by
  rcases le_or_gt r 0 with hr | hr
  · have hgzero : g = 0 := by
      ext x; by_contra hne
      linarith [mem_ball.1 (hgs (subset_tsupport _ hne)), dist_nonneg (x := x) (y := x₀)]
    simp [pairingOne, hgzero]
  have hdiff_c : HasCompactSupport (η₁ - η₂ : 𝓢(V, ℂ)) := hη₁c.sub hη₂c
  have hdiff0 : ∀ y ∈ ball x₀ (2 * r), (η₁ - η₂ : 𝓢(V, ℂ)) y = 0 :=
    fun y hy ↦ by simp [hη₁ y hy, hη₂ y hy]
  have hdisj : Disjoint (tsupport (η₁ - η₂ : 𝓢(V, ℂ))) (tsupport g) :=
    disjoint_left.2 fun y hy1 hy2 ↦ (notMem_tsupport_iff_eventuallyEq.2
      (Filter.mem_of_superset (isOpen_ball.mem_nhds
        (mem_ball.2 ((mem_ball.1 (hgs hy2)).trans (by linarith)))) hdiff0)) hy1
  have hBdiff : B η₁ g - B η₂ g = ∫ x, ∫ y, K x y * (η₁ y - η₂ y) * g x := by
    simpa only [map_sub, LinearMap.sub_apply, sub_apply] using hB (η₁ - η₂) g hdiff_c hgc hdisj
  -- Combine `B η₁ g - B η₂ g` with the two tail integrals; `∫ g = 0` cancels `K x₀ y`.
  have hK0int := hK.integrable_kernel_center_mul hr hdiff_c hdiff0
  have hint₁ := hK.integrable_uncurry_sub_mul_one_sub hr hη₁ hgs
  have hint₂ := hK.integrable_uncurry_sub_mul_one_sub hr hη₂ hgs
  have hintK := HasOffDiagKernel.integrable_uncurry_of_isStandardKernel hK hdiff_c hgc hdisj
  have htail₁ : Integrable (fun x ↦ (∫ y, (K x y - K x₀ y) * (1 - η₁ y)) * g x) volume := by
    simpa only [← integral_mul_const] using hint₁.integral_prod_left
  have htail₂ : Integrable (fun x ↦ (∫ y, (K x y - K x₀ y) * (1 - η₂ y)) * g x) volume := by
    simpa only [← integral_mul_const] using hint₂.integral_prod_left
  suffices hsub : pairingOne B K x₀ η₁ g - pairingOne B K x₀ η₂ g = 0 from sub_eq_zero.1 hsub
  simp only [pairingOne]
  have hintK' : Integrable (fun x ↦ ∫ y, K x y * (η₁ y - η₂ y) * g x) volume :=
    hintK.integral_prod_left
  have hK0_eq : B η₁ g - B η₂ g = (∫ x, ∫ y, K x y * (η₁ y - η₂ y) * g x) -
      (∫ x, (∫ y, K x₀ y * (η₁ y - η₂ y)) * g x) := by
    rw [hBdiff, integral_const_mul, hg0, mul_zero, sub_zero]
  rw [show (B η₁ g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η₁ y)) * g x) -
      (B η₂ g + ∫ x, (∫ y, (K x y - K x₀ y) * (1 - η₂ y)) * g x) =
      (B η₁ g - B η₂ g) + ((∫ x, (∫ y, (K x y - K x₀ y) * (1 - η₁ y)) * g x) -
        (∫ x, (∫ y, (K x y - K x₀ y) * (1 - η₂ y)) * g x)) by ring,
    hK0_eq, ← integral_sub hintK' (g.integrable.const_mul _), ← integral_sub htail₁ htail₂,
    ← integral_add
      (f := fun x ↦ (∫ y, K x y * (η₁ y - η₂ y) * g x) - (∫ y, K x₀ y * (η₁ y - η₂ y)) * g x)
      (g := fun x ↦ (∫ y, (K x y - K x₀ y) * (1 - η₁ y)) * g x -
        (∫ y, (K x y - K x₀ y) * (1 - η₂ y)) * g x)
      (hintK'.sub (g.integrable.const_mul _)) (htail₁.sub htail₂)]
  exact integral_eq_zero_of_ae
    ((hintK.prod_right_ae.and (hint₁.prod_right_ae.and hint₂.prod_right_ae)).mono
      fun _ ⟨hxK, hx₁, hx₂⟩ ↦ IsStandardKernel.pairingOne_inner_cancel hxK hK0int hx₁ hx₂)

/-- A bilinear form `B` with kernel `K` satisfies **`T1 ∈ BMO`** represented by `b : V → ℂ`
if `b` has bounded mean oscillation (`TauCeti.MemBMO b volume`) and for every mean-zero
compactly supported Schwartz function `g` supported in `ball x₀ r` and every compactly
supported smooth cutoff `η` equal to `1` on `ball x₀ (2 * r)`,
`pairingOne B K x₀ η g = ∫ x, b x * g x`. -/
@[expose] def HasOneInBMO (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ) (b : V → ℂ) :
    Prop :=
  MemBMO b volume ∧ ∀ (x₀ : V) (r : ℝ) (η g : 𝓢(V, ℂ)),
    HasCompactSupport η → (∀ y ∈ ball x₀ (2 * r), η y = 1) →
    HasCompactSupport g → tsupport g ⊆ ball x₀ r → ∫ x, g x = 0 →
    pairingOne B K x₀ η g = ∫ x, b x * g x

/-- Unfolding lemma for `HasOneInBMO`. -/
theorem hasOneInBMO_iff {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {b : V → ℂ} :
    HasOneInBMO B K b ↔ MemBMO b volume ∧ ∀ (x₀ : V) (r : ℝ) (η g : 𝓢(V, ℂ)),
      HasCompactSupport η → (∀ y ∈ ball x₀ (2 * r), η y = 1) →
      HasCompactSupport g → tsupport g ⊆ ball x₀ r → ∫ x, g x = 0 →
      pairingOne B K x₀ η g = ∫ x, b x * g x :=
  Iff.rfl

/-- A bilinear form `B` with kernel `K` satisfies **`T1 = 0`** if `pairingOne B K x₀ η g = 0`
for every mean-zero compactly supported Schwartz function `g` and admissible cutoff `η`. -/
@[expose] def HasOneEqZero (B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (K : V → V → ℂ) : Prop :=
  HasOneInBMO B K 0

/-- Characterization of `HasOneEqZero` directly in terms of vanishing of `pairingOne`. -/
theorem hasOneEqZero_iff {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} :
    HasOneEqZero B K ↔ ∀ (x₀ : V) (r : ℝ) (η g : 𝓢(V, ℂ)),
      HasCompactSupport η → (∀ y ∈ ball x₀ (2 * r), η y = 1) →
      HasCompactSupport g → tsupport g ⊆ ball x₀ r → ∫ x, g x = 0 →
      pairingOne B K x₀ η g = 0 := by
  simp [HasOneEqZero, HasOneInBMO, memBMO_zero]

/-- A locally integrable function multiplied by a compactly supported Schwartz function is
integrable. -/
theorem integrable_mul_schwartz_of_locallyIntegrable {b : V → ℂ}
    (hb : LocallyIntegrable b volume) {g : 𝓢(V, ℂ)} (hgc : HasCompactSupport g) :
    Integrable (fun x ↦ b x * g x) volume := by
  have hloc : IntegrableOn b (tsupport g) volume := hb.integrableOn_isCompact hgc
  have hm : AEStronglyMeasurable (fun x ↦ b x * g x) volume :=
    hb.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable
  have hmaj : Integrable ((tsupport g).indicator fun x ↦
      SchwartzMap.seminorm ℝ 0 0 g * ‖b x‖) volume := by
    rw [integrable_indicator_iff (isClosed_tsupport _).measurableSet]
    exact hloc.norm.const_mul _
  refine hmaj.mono' hm (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport g
  · rw [Set.indicator_of_mem hx, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ g x) (norm_nonneg _)
  · have hgx : g x = 0 := (notMem_tsupport_iff_eventuallyEq.1 hx).self_of_nhds
    simp [hx, hgx]

namespace HasOneInBMO

variable {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {K : V → V → ℂ} {b b' : V → ℂ}

/-- Adding a constant to `b` does not change `HasOneInBMO`, since `g` has mean zero. -/
theorem add_const (h : HasOneInBMO B K b) (c : ℂ) :
    HasOneInBMO B K (fun x ↦ b x + c) := by
  refine ⟨h.1.add (memLp_top_const c).memBMO, fun x₀ r η g hηc hη hgc hgs hg0 ↦ ?_⟩
  rw [h.2 x₀ r η g hηc hη hgc hgs hg0]
  have hbg := integrable_mul_schwartz_of_locallyIntegrable h.1.locallyIntegrable hgc
  have hcg : Integrable (fun x ↦ c * g x) volume := g.integrable.const_mul c
  simp_rw [add_mul]
  rw [integral_add hbg hcg, integral_const_mul, hg0, mul_zero, add_zero]

/-- Replacing `b` by an a.e. equal function preserves `HasOneInBMO`. -/
theorem congr_ae (h : HasOneInBMO B K b) (hbb' : b =ᵐ[volume] b') :
    HasOneInBMO B K b' :=
  ⟨h.1.congr_ae hbb', fun x₀ r η g hηc hη hgc hgs hg0 ↦ by
    rw [h.2 x₀ r η g hηc hη hgc hgs hg0]
    exact integral_congr_ae (hbb'.mono fun x hx ↦ by dsimp only; rw [hx])⟩

/-- The zero bilinear form with the zero kernel satisfies `T1 = 0`. -/
theorem zero : HasOneEqZero (0 : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ) 0 :=
  hasOneEqZero_iff.2 fun _ _ _ _ _ _ _ _ _ ↦ by simp [pairingOne]

end HasOneInBMO

end PairingOne

end TauCeti
