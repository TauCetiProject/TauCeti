/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Tikhonov.Basic
import TauCeti.Analysis.InverseProblems.Tikhonov.Saturation

/-!
# Saturation of Tikhonov regularization for noisy data

Let `K : X →L[𝕜] Y` be a bounded operator between Hilbert spaces, let `x ∈ X`, let
`α(δ, yᵟ)` be any parameter choice, and let `E δ` bound the error of Tikhonov regularization
over all data within distance `δ` of the exact data: `α(δ, yᵟ) ≥ 0` and
`‖R_{α(δ, yᵟ)} yᵟ - x‖ ≤ E δ` whenever `δ > 0` and `‖yᵟ - K x‖ ≤ δ`. If `K` has singular pairs
`K e = σ g`, `K* g = σ e` with `‖e‖ = 1` and arbitrarily small `σ > 0`, in particular if `K` is
compact with infinite-dimensional range, then `E δ = o(δ^{2/3})` as `δ → 0⁺` forces `x = 0`:
for `x ≠ 0` and every parameter choice `α ≥ 0`, which may depend on `δ` and on the data, the
worst-case error over the data is not `o(δ^{2/3})`. No orthogonality of `x` to the kernel of
`K` is assumed.

The proof perturbs the exact data along a singular vector, `yᵟ = K x - δ u g` with `δ = σ³`
and a unimodular `u` aligned with the coefficient `⟪e, x⟫`. The coefficient of the error along
`e` then has modulus at least `δ σ / (α + σ²)`, which forces `σ² ≤ ε (α + σ²)` when
`E δ ≤ ε δ^{2/3} = ε σ²`, and the exact-data error is at most `2 E δ`; the bound
`α ‖x‖ ≤ (α + ‖K‖²) ‖R_α K x - x‖` then makes `‖x‖` small.

## Main statements

* `TauCeti.eq_zero_of_isLittleO_tikhonov_noisy_of_exists_singular`: saturation for noisy data,
  for an operator with arbitrarily small singular values.
* `TauCeti.eq_zero_of_isLittleO_tikhonov_noisy`: saturation for noisy data, for a compact
  operator with infinite-dimensional range.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Mathematics and Its
  Applications 375, Kluwer, 1996: Proposition 5.3 with (5.20), p. 120.
-/

public section

open ContinuousLinearMap Filter Topology Asymptotics
open scoped InnerProductSpace

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

namespace TauCeti

variable (K : X →L[𝕜] Y)

/-- One perturbed datum along a singular pair: for `yᵟ = K x - δ u g`, with `u` unimodular and
`⟪e, x⟫ = |⟪e, x⟫| u`, the error `w = R_α yᵟ - x` satisfies `δ σ / (α + σ²) ≤ ‖w‖` and
`‖R_α K x - x‖ ≤ 2 ‖w‖`. -/
private theorem div_le_norm_tikhonov_sub_and_norm_tikhonov_sub_le {α σ δ : ℝ} (hα : 0 ≤ α)
    (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hA : IsUnit ((α : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K))
    {e : X} {g : Y} (he1 : ‖e‖ = 1) (he : K e = (σ : 𝕜) • g) (hg : adjoint K g = (σ : 𝕜) • e)
    {x : X} {u : 𝕜} (hu : ‖u‖ = 1) (hxu : u * ‖⟪e, x⟫_𝕜‖ = ⟪e, x⟫_𝕜) :
    δ * σ / (α + σ ^ 2) ≤ ‖tikhonov K α (K x - ((δ : 𝕜) * u) • g) - x‖ ∧
      ‖tikhonov K α (K x) - x‖ ≤ 2 * ‖tikhonov K α (K x - ((δ : 𝕜) * u) • g) - x‖ := by
  -- `α + σ² ≠ 0`, since otherwise `e = 0`.
  have hpos : 0 < α + σ ^ 2 := (by positivity : 0 ≤ α + σ ^ 2).lt_of_ne' fun h ↦ by
    simp [eq_zero_of_isUnit_of_add_sq_eq_zero K hA h he hg] at he1
  have hne : ((α : 𝕜) + (σ : 𝕜) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
  set a := ‖⟪e, x⟫_𝕜‖
  set c : ℝ := σ / (α + σ ^ 2)
  set w := tikhonov K α (K x - ((δ : 𝕜) * u) • g) - x
  set b := tikhonov K α (K x) - x
  have hw : w = b - (((δ * c : ℝ) : 𝕜) * u) • e := by
    simp only [w, b, map_sub, map_smul, tikhonov_apply_eq_smul_of_adjoint_apply_eq K hA he hg,
      smul_smul, sub_right_comm _ _ x, c]
    push_cast
    rw [mul_right_comm]
  -- The coefficient of `w` along `e` is `-(α / (α + σ²) |⟪e, x⟫| + δ c) u`.
  have hwe : ⟪e, w⟫_𝕜 = -(((α / (α + σ ^ 2) * a + δ * c : ℝ) : 𝕜) * u) := by
    rw [hw, inner_sub_right, inner_sub_right, inner_tikhonov_apply_of_adjoint_apply_eq K hA he hg,
      inner_smul_right, inner_self_eq_norm_sq_to_K, he1, ← adjoint_inner_left, hg,
      inner_smul_left, RCLike.conj_ofReal, ← hxu]
    simp only [c]
    push_cast
    field_simp
    ring
  have hlow : δ * c ≤ ‖w‖ := by
    have h1 := norm_inner_le_norm (𝕜 := 𝕜) e w
    rw [hwe, he1, one_mul, norm_neg, norm_mul, hu, mul_one, RCLike.norm_ofReal,
      abs_of_nonneg (by positivity)] at h1
    linarith [mul_nonneg (div_nonneg hα hpos.le) (norm_nonneg ⟪e, x⟫_𝕜)]
  refine ⟨by rwa [mul_div_assoc], ?_⟩
  rw [show b = w + (((δ * c : ℝ) : 𝕜) * u) • e by rw [hw, sub_add_cancel]]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mul, hu, he1, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  linarith

/-- The estimate behind noisy saturation: let `σ > 0` belong to a singular pair `K e = σ g`,
`K* g = σ e` with `‖e‖ = 1`, let `ε ≤ 1/2`, and let `E (σ³) ≤ ε σ²` bound the error at the
noise level `σ³` of a parameter choice `α ≥ 0`. Then `‖x‖ ≤ 2 ε (σ² + ‖K‖²)`. -/
private theorem norm_le_of_singular_pair {σ ε : ℝ} (hσ : 0 < σ) {e : X} {g : Y} (he1 : ‖e‖ = 1)
    (he : K e = (σ : 𝕜) • g) (hg : adjoint K g = (σ : 𝕜) • e) (hε2 : ε ≤ 1 / 2) (x : X)
    (α : ℝ → Y → ℝ) (hα : ∀ δ > 0, ∀ yδ : Y, ‖yδ - K x‖ ≤ δ → 0 ≤ α δ yδ) (E : ℝ → ℝ)
    (hE : ∀ δ > 0, ∀ yδ : Y, ‖yδ - K x‖ ≤ δ → ‖tikhonov K (α δ yδ) yδ - x‖ ≤ E δ)
    (hEδ : E (σ ^ 3) ≤ ε * σ ^ 2) : ‖x‖ ≤ 2 * ε * (σ ^ 2 + ‖K‖ ^ 2) := by
  have hδ : 0 < σ ^ 3 := by positivity
  obtain ⟨u, hu, hxu⟩ := RCLike.exists_norm_mul_eq_self ⟪e, x⟫_𝕜
  set yδ := K x - (((σ ^ 3 : ℝ) : 𝕜) * u) • g
  have hy : ‖yδ - K x‖ ≤ σ ^ 3 := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_mul, hu,
      norm_eq_of_apply_eq_smul_of_adjoint_apply_eq (RCLike.ofReal_ne_zero.2 hσ.ne') he hg, he1,
      RCLike.norm_ofReal, abs_of_pos hδ, mul_one, mul_one]
  set a := α (σ ^ 3) yδ
  have ha := hα _ hδ _ hy
  have herr := (hE _ hδ _ hy).trans hEδ
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans herr) (pow_pos hσ 2)
  by_cases hA : IsUnit ((a : 𝕜) • (1 : X →L[𝕜] X) + adjoint K ∘L K)
  swap
  · -- `R_a = 0` when `a I + K* K` is not invertible.
    have h0 : tikhonov K a yδ = 0 := by simp [tikhonov_def, Ring.inverse_non_unit _ hA]
    rw [h0, zero_sub, norm_neg] at herr
    nlinarith [mul_nonneg hε (sq_nonneg σ), mul_nonneg hε (sq_nonneg ‖K‖)]
  obtain ⟨hnoise, hbias⟩ :=
    div_le_norm_tikhonov_sub_and_norm_tikhonov_sub_le K ha hσ.le hδ.le hA he1 he hg hu hxu
  have hpos : 0 < a + σ ^ 2 := by positivity
  -- The noise bound gives `σ² ≤ ε (a + σ²)`, so `σ² ≤ 2 ε a`.
  have hσa : σ ^ 2 ≤ 2 * ε * a := by
    have h1 : σ ^ 3 * σ / (a + σ ^ 2) ≤ ε * σ ^ 2 := hnoise.trans herr
    rw [div_le_iff₀ hpos] at h1
    have h2 : σ ^ 2 ≤ ε * (a + σ ^ 2) :=
      le_of_mul_le_mul_left (by linear_combination h1) (pow_pos hσ 2)
    nlinarith [mul_le_mul_of_nonneg_right hε2 (sq_nonneg σ)]
  have ha0 : 0 < a := by nlinarith [pow_pos hσ 2]
  have hb : ‖tikhonov K a (K x) - x‖ ≤ 2 * ε * σ ^ 2 :=
    hbias.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left herr zero_le_two)
  have h4 : σ ^ 2 ≤ a := by nlinarith
  have h5 : a * ‖x‖ ≤ a * (2 * ε * (σ ^ 2 + ‖K‖ ^ 2)) :=
    calc a * ‖x‖ ≤ (a + ‖K‖ ^ 2) * ‖tikhonov K a (K x) - x‖ :=
          mul_norm_le_mul_norm_tikhonov_sub K a x
      _ ≤ a * (2 * ε * σ ^ 2) + ‖K‖ ^ 2 * (2 * ε * σ ^ 2) := by rw [← add_mul]; gcongr
      _ ≤ a * (2 * ε * σ ^ 2) + ‖K‖ ^ 2 * (2 * ε * a) := by gcongr
      _ = a * (2 * ε * (σ ^ 2 + ‖K‖ ^ 2)) := by ring
  exact le_of_mul_le_mul_left h5 ha0

/-- **Saturation of Tikhonov regularization for noisy data**, for an operator with arbitrarily
small singular values: suppose that for every `s > 0` there are `0 < σ < s`, `‖e‖ = 1` and `g`
with `K e = σ g` and `K* g = σ e`. Let `α(δ, yᵟ)` be a parameter choice and `E` a bound on
the error: `α(δ, yᵟ) ≥ 0` and `‖R_{α(δ, yᵟ)} yᵟ - x‖ ≤ E δ` for every `δ > 0` and all data
with `‖yᵟ - K x‖ ≤ δ`. If `E δ = o(δ^{2/3})` as `δ → 0⁺`, then `x = 0`. -/
theorem eq_zero_of_isLittleO_tikhonov_noisy_of_exists_singular
    (hK : ∀ s > 0, ∃ (σ : ℝ) (e : X) (g : Y), 0 < σ ∧ σ < s ∧ ‖e‖ = 1 ∧
      K e = (σ : 𝕜) • g ∧ adjoint K g = (σ : 𝕜) • e)
    (x : X) (α : ℝ → Y → ℝ) (hα : ∀ δ > 0, ∀ yδ : Y, ‖yδ - K x‖ ≤ δ → 0 ≤ α δ yδ)
    (E : ℝ → ℝ) (hE : ∀ δ > 0, ∀ yδ : Y, ‖yδ - K x‖ ≤ δ → ‖tikhonov K (α δ yδ) yδ - x‖ ≤ E δ)
    (ho : E =o[𝓝[>] 0] fun δ ↦ δ ^ (2 / 3 : ℝ)) : x = 0 := by
  -- For `0 < ε ≤ 1/2`, a singular pair with `σ³` below the threshold of `ho` for `ε` gives
  -- `‖x‖ ≤ 2 ε (1 + ‖K‖²)`.
  have key (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : ‖x‖ ≤ 2 * ε * (1 + ‖K‖ ^ 2) := by
    obtain ⟨b, hb, hbE⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (ho.def hε)
    obtain ⟨σ, e, g, hσ, hσs, he1, he, hg⟩ := hK (min 1 b) (lt_min one_pos hb)
    have hσ1 : σ ≤ 1 := (hσs.trans_le (min_le_left _ _)).le
    have hδb : σ ^ 3 < b :=
      (pow_le_of_le_one hσ.le hσ1 three_ne_zero).trans_lt (hσs.trans_le (min_le_right _ _))
    have h := hbE ⟨by positivity, hδb⟩
    -- `(σ³)^{2/3} = σ²`.
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast_mul hσ.le,
      show ((3 : ℕ) : ℝ) * (2 / 3) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
    refine (norm_le_of_singular_pair K hσ he1 he hg hε2 x α hα E hE
      ((le_abs_self _).trans h)).trans ?_
    gcongr
    exact pow_le_one₀ hσ.le hσ1
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hε' : 0 < min (1 / 2) (ε / (2 * (1 + ‖K‖ ^ 2))) := lt_min one_half_pos (by positivity)
  refine (key _ hε' (min_le_left _ _)).trans ?_
  have hm := min_le_right (1 / 2) (ε / (2 * (1 + ‖K‖ ^ 2)))
  rw [le_div_iff₀ (by positivity)] at hm
  linarith

/-- **Saturation of Tikhonov regularization for noisy data.** Let `K` be compact with
infinite-dimensional range, and let `α(δ, yᵟ)` be a parameter choice and `E` a bound on the
error: `α(δ, yᵟ) ≥ 0` and `‖R_{α(δ, yᵟ)} yᵟ - x‖ ≤ E δ` for every `δ > 0` and all data with
`‖yᵟ - K x‖ ≤ δ`. If
`E δ = o(δ^{2/3})` as `δ → 0⁺`, then `x = 0`. -/
theorem eq_zero_of_isLittleO_tikhonov_noisy (hK : IsCompactOperator K)
    (hinf : ¬ FiniteDimensional 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y))) (x : X)
    (α : ℝ → Y → ℝ) (hα : ∀ δ > 0, ∀ yδ : Y, ‖yδ - K x‖ ≤ δ → 0 ≤ α δ yδ) (E : ℝ → ℝ)
    (hE : ∀ δ > 0, ∀ yδ : Y, ‖yδ - K x‖ ≤ δ → ‖tikhonov K (α δ yδ) yδ - x‖ ≤ E δ)
    (ho : E =o[𝓝[>] 0] fun δ ↦ δ ^ (2 / 3 : ℝ)) : x = 0 := by
  obtain ⟨t, σ, g, -, hsys, hlim⟩ := hK.exists_isSingularSystem
  have : Infinite t := not_finite_iff_infinite.1 (mt hsys.finiteDimensional_range_iff.2 hinf)
  refine eq_zero_of_isLittleO_tikhonov_noisy_of_exists_singular K (fun s hs ↦ ?_) x α hα E hE ho
  -- The singular values tend to `0` along the cofinite filter of the infinite index set.
  obtain ⟨i, hi⟩ := (hlim.eventually (gt_mem_nhds hs)).exists
  exact ⟨σ i, i, g i, hsys.pos i, hi, hsys.orthonormal_e.1 i, hsys.apply_e i,
    hsys.adjoint_apply_g i⟩

end TauCeti
