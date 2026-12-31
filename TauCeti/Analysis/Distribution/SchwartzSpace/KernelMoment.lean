/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Dyadic.Symbol
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# First moments of kernels of dyadic pieces of symbols

The kernel of a symbol localized to frequencies of size about `R` is concentrated at distance
about `R⁻¹` from the origin, so its first moment should be `R⁻¹` times the bound for its `L¹` norm.
This file proves this in the two settings in which the `L¹` bounds are known:

* `SchwartzMap.exists_integral_norm_mul_norm_fourierInv_le_of_support_subset`: if a Schwartz
  function `σ` vanishes outside the ball of radius `t` and `‖D^k σ‖ ≤ A t^{-k}`, then
  `∫ ‖x‖ ‖𝓕⁻ σ x‖ dx ≤ C A t⁻¹`. It follows from the `L¹` bound
  `SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset`, since the coordinates of
  `x 𝓕⁻ σ x` are, up to the factor `-2πi`, the kernels of the derivatives of `σ`.
* `TauCeti.exists_integral_norm_mul_norm_fourierInv_cutoff_smul_le`: if `g` is a symbol of order
  `m` and `χ` is a cutoff to frequencies `1 + ‖ξ‖ ^ 2 ≍ R ^ 2`, then
  `∫ ‖x‖ ‖𝓕⁻ (χ g) x‖ dx ≤ C W R^{m-1}`, the first-moment companion of
  `TauCeti.exists_integral_norm_fourierInv_cutoff_smul_le`.

For the Bessel symbol `(1 + ‖ξ‖ ^ 2) ^ (t / 2)` and the dilates `χ = θ (R⁻¹ ·)`, `R ≥ 1`, of a
cutoff `θ` supported away from the origin, both kernel bounds are given together in
`TauCeti.exists_schwartzMap_eq_comp_inv_smul_mul_one_add_norm_sq_rpow_and_integral_le`.

The first moment of a kernel bounds the commutator of its convolution operator with a Lipschitz
function (`MeasureTheory.eLpNorm_integral_sub_smul_smul_le`).

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemmas 2.2 and
  2.97.
-/

public section

open scoped FourierTransform SchwartzMap LineDeriv ContDiff RealInnerProductSpace
open FourierTransform MeasureTheory Metric Module LineDeriv

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace SchwartzMap

/-- **The first moment of the kernel of a band-limited symbol.** Let `2N > n = dim E`. There is a
constant `C ≥ 0` such that, whenever a Schwartz function `σ` vanishes outside `closedBall 0 t` and
`‖D^k σ‖ ≤ A / t ^ k` for `k ≤ N + 1`,

`∫ ‖x‖ ‖𝓕⁻ σ x‖ dx ≤ C A / t`. -/
theorem exists_integral_norm_mul_norm_fourierInv_le_of_support_subset {N : ℕ}
    (hN : finrank ℝ E < 2 * N) :
    ∃ C, 0 ≤ C ∧ ∀ (σ : 𝓢(E, H)) {t A : ℝ}, 0 < t → Function.support σ ⊆ closedBall 0 t →
      (∀ k ≤ N + 1, ∀ ξ, ‖iteratedFDeriv ℝ k σ ξ‖ ≤ A / t ^ k) →
        ∫ x, ‖x‖ * ‖𝓕⁻ σ x‖ ≤ C * A / t := by
  set e := stdOrthonormalBasis ℝ E
  obtain ⟨C, hC, hCσ⟩ := exists_integral_norm_fourierInv_le_of_support_subset (H := H) e hN
  refine ⟨finrank ℝ E * C, by positivity, fun σ t A ht hσ hσA ↦ ?_⟩
  have hder (k : ℕ) (m : Fin k → E) (hm : ∀ i, ‖m i‖ = 1) (hk : k ≤ N + 1) (ξ : E) :
      ‖∂^{m} σ ξ‖ ≤ A / t ^ k := by
    rw [iteratedLineDerivOp_eq_iteratedFDeriv]
    refine ((iteratedFDeriv ℝ k σ ξ).le_opNorm _).trans ?_
    simpa only [hm, Finset.prod_const_one, mul_one] using hσA k hk ξ
  -- The kernel of `∂ⱼ σ` has `L¹` norm at most `C A / t`.
  have hj (j : Fin (finrank ℝ E)) : ∫ x, ‖𝓕⁻ (∂_{e j} σ) x‖ ≤ C * (A / t) := by
    refine hCσ (∂_{e j} σ) ht ?_ (fun ξ ↦ ?_) fun i ξ ↦ ?_
    · exact (subset_tsupport _).trans ((tsupport_lineDerivOp_subset _ σ).trans
        (closure_minimal hσ isClosed_closedBall))
    · simpa using hder 1 (fun _ ↦ e j) (fun _ ↦ e.norm_eq_one j) (by omega) ξ
    · have h := hder (N + 1) (Fin.snoc (fun _ ↦ e i) (e j))
        (Fin.lastCases (by simp) fun k ↦ by simp) le_rfl ξ
      rw [iteratedLineDerivOp_succ_right, Fin.init_snoc, Fin.snoc_last,
        iteratedLineDerivOp_const_eq_iter_lineDerivOp] at h
      exact h.trans_eq (by rw [pow_succ']; field_simp)
  -- The coordinates of `x 𝓕⁻ σ x` are, up to the factor `-2πi`, the kernels of the `∂ⱼ σ`.
  have hpt (x : E) : ‖x‖ * ‖𝓕⁻ σ x‖ ≤ ∑ j, ‖𝓕⁻ (∂_{e j} σ) x‖ := by
    have hx : ‖x‖ ≤ ∑ j, |⟪x, e j⟫| := by
      calc ‖x‖ = ‖∑ j, ⟪e j, x⟫ • e j‖ := by rw [e.sum_repr']
        _ ≤ ∑ j, ‖⟪e j, x⟫ • e j‖ := norm_sum_le _ _
        _ = ∑ j, |⟪x, e j⟫| := by simp [norm_smul, real_inner_comm]
    refine (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := fourierInv_iterate_lineDerivOp_apply σ (e j) 1 x
    rw [Function.iterate_one, pow_one] at h
    rw [h, norm_smul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le]
    linarith [Real.two_le_pi]
  calc ∫ x, ‖x‖ * ‖𝓕⁻ σ x‖ ≤ ∫ x, ∑ j, ‖𝓕⁻ (∂_{e j} σ) x‖ :=
        integral_mono_of_nonneg (.of_forall fun x ↦ by positivity)
          (integrable_finsetSum _ fun j _ ↦ (𝓕⁻ (∂_{e j} σ)).integrable.norm) (.of_forall hpt)
    _ = ∑ j, ∫ x, ‖𝓕⁻ (∂_{e j} σ) x‖ :=
        integral_finsetSum _ fun j _ ↦ (𝓕⁻ (∂_{e j} σ)).integrable.norm
    _ ≤ ∑ _ : Fin (finrank ℝ E), C * (A / t) := Finset.sum_le_sum fun j _ ↦ hj j
    _ = finrank ℝ E * C * A / t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end SchwartzMap

namespace TauCeti

/-- **First moments of kernels of dyadic pieces of symbols.** Let `2N > n = dim E`, `m` real,
`a > 0`, `b` and `B : ℕ → ℝ`. There is a constant `C` with the following property. Let `g` be a
smooth function, valued in a complex inner product space, with the symbol estimates
`‖D^i g ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` for `i ≤ N + 1`. Let `R > 0` and let `χ`
be a smooth real function such that `a R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ≤ b R ^ 2` on the support of `χ` and
`‖D^k χ‖ ≤ B k / R ^ k` for `k ≤ N + 1`. Then the kernel of the dyadic piece `χ g` satisfies

`∫ ‖x‖ ‖𝓕⁻ (χ g) x‖ dx ≤ C W R ^ (m - 1)`.

The constant `C` depends neither on `g` nor on `W`. -/
theorem exists_integral_norm_mul_norm_fourierInv_cutoff_smul_le (m : ℝ) {N : ℕ}
    (hN : finrank ℝ E < 2 * N) {a b : ℝ} (ha : 0 < a) (B : ℕ → ℝ) :
    ∃ C, ∀ (g : E → H) (W : ℝ), ContDiff ℝ ∞ g →
      (∀ i ≤ N + 1, ∀ ξ, ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ (R : ℝ) (χ : E → ℝ), 0 < R → ContDiff ℝ ∞ χ →
      (∀ ξ ∈ tsupport χ, a * R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧ 1 + ‖ξ‖ ^ 2 ≤ b * R ^ 2) →
      (∀ k ≤ N + 1, ∀ ξ, ‖iteratedFDeriv ℝ k χ ξ‖ ≤ B k / R ^ k) →
      ∫ x, ‖x‖ * ‖𝓕⁻ (fun ξ ↦ χ ξ • g ξ) x‖ ≤ C * W * R ^ (m - 1) := by
  obtain ⟨C, -, hC⟩ :=
    SchwartzMap.exists_integral_norm_mul_norm_fourierInv_le_of_support_subset (E := E) (H := H) hN
  obtain ⟨K, hK, hKχ⟩ :=
    exists_norm_iteratedFDeriv_cutoff_smul_le (E := E) (G := H) (N + 1) m (b := b) ha B
  -- The dyadic piece is a band-limited Schwartz function at the scale `t = c R`, `c = √b + 1`,
  -- with constant `A = K W c ^ (N + 1) R ^ m`.
  set c : ℝ := √b + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (Real.sqrt_nonneg b)
  refine ⟨C * (K * c ^ (N + 1)) / c, fun g W hg hgm R χ hR hχ hsupp hB ↦ ?_⟩
  have hKχ := hKχ g W (hg.of_le (mod_cast le_top)) hgm R χ hR (hχ.of_le (mod_cast le_top)) hsupp
    hB
  have hW : 0 ≤ W := nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hgm 0 (Nat.zero_le _))
  have hball : tsupport χ ⊆ closedBall 0 (c * R) :=
    (subset_closedBall_of_one_add_norm_sq_le hR.le fun ξ hξ ↦ (hsupp ξ hξ).2).trans
      (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by simp [c]) hR.le))
  have hcs : HasCompactSupport χ :=
    (isCompact_closedBall (0 : E) (c * R)).of_isClosed_subset (isClosed_tsupport χ) hball
  set σ : 𝓢(E, H) := (hcs.smul_right (f' := g)).toSchwartzMap (hχ.smul hg)
  have hσ : ⇑σ = fun ξ ↦ χ ξ • g ξ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hint := hC σ (t := c * R) (A := K * W * c ^ (N + 1) * R ^ m) (by positivity)
    (fun ξ hξ ↦ hball (subset_tsupport _ fun hχξ ↦ hξ (by simp [hσ, hχξ])))
    fun k hk ξ ↦ by
      rw [hσ]
      refine (hKχ k hk ξ).trans ?_
      rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc K * W * R ^ m * (c ^ k * R ^ k) ≤ K * W * R ^ m * (c ^ (N + 1) * R ^ k) := by
            gcongr
        _ = K * W * c ^ (N + 1) * R ^ m * R ^ k := by ring
  rw [SchwartzMap.fourierInv_coe, hσ] at hint
  refine hint.trans_eq ?_
  rw [Real.rpow_sub_one hR.ne']
  field_simp

/-- **Kernels of dyadic pieces of the Bessel symbol.** Let `t` be real, `a > 0`, `b` and
`B : ℕ → ℝ`. There is `C ≥ 0` with the following property. Let `R > 0` and let `χ` be a smooth real
function such that `a R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ≤ b R ^ 2` on the support of `χ` and
`‖D^k χ‖ ≤ B k / R ^ k` for every `k`. Then the product of `χ` and the symbol
`(1 + ‖ξ‖ ^ 2) ^ (t / 2)` of the Bessel potential `J^t` is a Schwartz function `σ` with
`∫ ‖𝓕⁻ σ x‖ dx ≤ C R ^ t` and `∫ ‖x‖ ‖𝓕⁻ σ x‖ dx ≤ C R ^ (t - 1)`. -/
private theorem exists_schwartzMap_eq_mul_one_add_norm_sq_rpow_and_integral_le (t : ℝ)
    {a b : ℝ} (ha : 0 < a) (B : ℕ → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (R : ℝ) (χ : E → ℝ), 0 < R → ContDiff ℝ ∞ χ →
      (∀ ξ ∈ tsupport χ, a * R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧ 1 + ‖ξ‖ ^ 2 ≤ b * R ^ 2) →
      (∀ k ξ, ‖iteratedFDeriv ℝ k χ ξ‖ ≤ B k / R ^ k) →
      ∃ σ : 𝓢(E, ℂ), (∀ ξ, σ ξ = χ ξ * (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) ∧
        ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * R ^ t ∧
        ∫ x, ‖x‖ * ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * R ^ (t - 1) := by
  have hN : finrank ℝ E < 2 * (finrank ℝ E + 1) := by omega
  obtain ⟨C₀, hC₀⟩ :=
    exists_integral_norm_fourierInv_cutoff_smul_le (E := E) (H := ℂ) t hN (b := b) ha B
  obtain ⟨C₁, hC₁⟩ :=
    exists_integral_norm_mul_norm_fourierInv_cutoff_smul_le (E := E) (H := ℂ) t hN (b := b) ha B
  obtain ⟨W, hW⟩ := exists_forall_norm_iteratedFDeriv_le_mul_one_add_norm_sq_rpow
    (N := finrank ℝ E + 1 + 1) fun i _ ↦
      exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le (E := E) t i
  set g : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)
  have hg : ContDiff ℝ ∞ g := contDiff_ofReal_one_add_norm_sq_rpow (t / 2)
  refine ⟨max 0 (max (C₀ * W) (C₁ * W)), le_max_left _ _, fun R χ hR hχ hsupp hB ↦ ?_⟩
  have hcs : HasCompactSupport χ :=
    (isCompact_closedBall (0 : E) _).of_isClosed_subset (isClosed_tsupport χ)
      (subset_closedBall_of_one_add_norm_sq_le hR.le fun ξ hξ ↦ (hsupp ξ hξ).2)
  set σ : 𝓢(E, ℂ) := (hcs.smul_right (f' := g)).toSchwartzMap (hχ.smul hg)
  have hσ : ⇑σ = fun ξ ↦ χ ξ • g ξ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  refine ⟨σ, fun ξ ↦ by simp only [hσ, Complex.real_smul, g], ?_, ?_⟩
  · rw [hσ]
    refine (hC₀ g W hg (fun i hi ↦ hW i (hi.trans (Nat.le_succ _))) R χ hR hχ hsupp
      fun k _ ↦ hB k).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [hσ]
    refine (hC₁ g W hg hW R χ hR hχ hsupp fun k _ ↦ hB k).trans ?_
    gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Kernels of dilated pieces of the Bessel symbol.** Let `t` be real, and let `θ` be a smooth
real function with support in an annulus `α ≤ ‖ξ‖ ≤ β`, where `α > 0`. There is `C ≥ 0` such that
for every `R ≥ 1` the product of the dilate `θ (R⁻¹ ·)` and the symbol `(1 + ‖ξ‖ ^ 2) ^ (t / 2)` of
the Bessel potential `J^t` is a Schwartz function `σ` with `∫ ‖𝓕⁻ σ x‖ dx ≤ C R ^ t` and
`∫ ‖x‖ ‖𝓕⁻ σ x‖ dx ≤ C R ^ (t - 1)`. -/
theorem exists_schwartzMap_eq_comp_inv_smul_mul_one_add_norm_sq_rpow_and_integral_le (t : ℝ)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) {α β : ℝ} (hα : 0 < α)
    (hθs : ∀ ξ ∈ tsupport θ, α ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ β) :
    ∃ C, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∃ σ : 𝓢(E, ℂ),
      (∀ ξ, σ ξ = θ (R⁻¹ • ξ) * (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) ∧
        ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * R ^ t ∧
        ∫ x, ‖x‖ * ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * R ^ (t - 1) := by
  have hθc : HasCompactSupport θ := (isCompact_closedBall (0 : E) β).of_isClosed_subset
    (isClosed_tsupport θ) fun ξ hξ ↦ mem_closedBall_zero_iff.2 (hθs ξ hξ).2
  choose B hB using fun i : ℕ ↦ (hθ.continuous_iteratedFDeriv (m := i) (mod_cast le_top)
    |>.norm).bounded_above_of_compact_support (hθc.iteratedFDeriv i).norm
  simp only [norm_norm] at hB
  obtain ⟨C, hC, hCσ⟩ := exists_schwartzMap_eq_mul_one_add_norm_sq_rpow_and_integral_le (E := E) t
    (a := α ^ 2) (b := 1 + β ^ 2) (by positivity) B
  refine ⟨C, hC, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  refine hCσ R (fun ξ ↦ θ (R⁻¹ • ξ)) hR0 (hθ.comp (contDiff_const_smul _)) (fun ξ hξ ↦ ?_)
    fun i ξ ↦ ?_
  · have h := hθs _ (tsupport_comp_subset_preimage θ (continuous_const_smul R⁻¹) hξ)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_eq_div, le_div_iff₀ hR0,
      div_le_iff₀ hR0] at h
    have h1 : 1 ≤ R ^ 2 := one_le_pow₀ hR
    constructor
    · rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) h.1 2).trans (by linarith)
    · nlinarith [pow_le_pow_left₀ (norm_nonneg ξ) h.2 2]
  · rw [iteratedFDeriv_comp_const_smul _ (hθ.of_le (mod_cast le_top)), norm_smul, norm_pow,
      norm_inv, Real.norm_of_nonneg hR0.le, inv_pow, inv_mul_eq_div]
    gcongr
    exact hB i _

end TauCeti
