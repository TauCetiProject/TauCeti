/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Landweber.Basic
public import TauCeti.Analysis.InverseProblems.RegularizationScheme

/-!
# The Landweber iteration is a regularization scheme

For a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces and a step size `a > 0` with
`a ‖K‖² < 2`, the Landweber operators `R_m = a ∑_{k=0}^{m} (I - a K* K)^k K*` form a
regularization scheme as `m → ∞`: `R_m y → K† y` for every `y` in the domain of the generalized
inverse `K†`. Neither injectivity nor compactness of `K` is assumed.

On exact data the error is `R_m K x - x = -(I - a K* K)^(m+1) x`, which tends to `0` for
`x ∈ (ker K)ᗮ`, and `R_m` vanishes on `(range K)ᗮ = ker K*`. With the bound
`‖R_m‖ ≤ √(2 a (m + 1))`, an a priori stopping index `m(δ) → ∞` with `δ² m(δ) → 0` is regular.

The bound `a ‖K‖² < 2` cannot be relaxed to `a ‖K‖² ≤ 2`: for `K = id` on `ℝ` and `a = 2` the
error on exact data is `(-1)^m x`.

## Main statements

* `TauCeti.tendsto_landweberFilter_apply`: `R_m K x → x` as `m → ∞`, for `x ∈ (ker K)ᗮ`.
* `TauCeti.isRegularizationScheme_landweberFilter`: `m ↦ R_m` is a regularization scheme as
  `m → ∞`.
* `TauCeti.isRegularParameterChoice_landweberFilter`: an a priori stopping index with `m(δ) → ∞`
  and `δ² m(δ) → 0` is regular.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996:
  Theorem 6.1, p. 155, normalized there to `a = 1` and `‖K‖ ≤ 1`, and Theorem 4.1, p. 72.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014: Theorem 15.27, p. 319, for
  compact injective `K` and `a ‖K‖² < 1`.

The sources use the spectral theorem or a singular system of `K`. Here the convergence of the
powers of `I - a K* K` comes from an energy estimate and the density of the range of `K*` in
`(ker K)ᗮ`, and the bound on `‖R_m‖` from `‖R_m‖² = ‖R_m R_m*‖`. The sources treat step sizes
with `a ‖K‖² ≤ 1`, where `‖R_m‖ ≤ √(a (m + 1))`. With the additional factor `√2` the bound holds
for `a ‖K‖² ≤ 2`, which gives the a priori rule for `a ‖K‖² < 2` as well.
-/

public section

open ContinuousLinearMap Filter Topology

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

namespace TauCeti

variable (K : X →L[𝕜] Y)

/-- **Convergence for exact data.** For `0 < a`, `a ‖K‖² < 2` and every `x` orthogonal to the
kernel of `K`, `R_m K x → x` as `m → ∞`. -/
theorem tendsto_landweberFilter_apply {a : ℝ} (ha : 0 < a) (haK : a * ‖K‖ ^ 2 < 2) {x : X}
    (hx : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    Tendsto (fun m ↦ landweberFilter K a m (K x)) atTop (𝓝 x) := by
  have h := ((tendsto_landweberStep_pow_apply K ha haK hx).comp
    (tendsto_add_atTop_nat 1)).const_sub x
  simpa only [Function.comp_def, ← landweberFilter_apply_map, sub_zero] using h

/-- **The Landweber iteration is a regularization scheme**: for every bounded operator `K` and
every step size `a > 0` with `a ‖K‖² < 2`, `R_m y → K† y` as `m → ∞` for every `y` in the domain
of the generalized inverse `K†`. -/
theorem isRegularizationScheme_landweberFilter {a : ℝ} (ha : 0 < a) (haK : a * ‖K‖ ^ 2 < 2) :
    IsRegularizationScheme K (landweberFilter K a) atTop := by
  refine isRegularizationScheme_iff_forall_mem_orthogonal.2
    ⟨fun x hx ↦ tendsto_landweberFilter_apply K ha haK hx, fun z hz ↦ ?_⟩
  -- `R_m` vanishes on `(range K)ᗮ = ker K*`.
  have hz' : adjoint K z = 0 := LinearMap.mem_ker.1 (by rwa [← K.orthogonal_range])
  simp [landweberFilter_def, hz']

/-- **A priori stopping of the Landweber iteration.** Let `0 < a` and `a ‖K‖² < 2`. If
`m(δ) → ∞` and `δ² m(δ) → 0` as `δ → 0⁺`, then the choice `(δ, yᵟ) ↦ m(δ)` is regular. -/
theorem isRegularParameterChoice_landweberFilter {a : ℝ} (ha : 0 < a) (haK : a * ‖K‖ ^ 2 < 2)
    (m : ℝ → ℕ) (hm : Tendsto m (𝓝[>] 0) atTop)
    (hδ : Tendsto (fun δ ↦ δ ^ 2 * (m δ : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    IsRegularParameterChoice K (landweberFilter K a) (fun δ _ ↦ m δ) := by
  refine (isRegularizationScheme_landweberFilter K ha haK).isRegularParameterChoice m hm ?_
  -- The propagated noise is at most `δ √(2 a (m(δ) + 1)) = √(2 a (δ² m(δ) + δ²))`.
  have hsq : Tendsto (fun δ : ℝ ↦ δ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_pow 2).tendsto' 0 0 (zero_pow two_ne_zero)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun δ ↦ √(2 * a * (δ ^ 2 * m δ + δ ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero, mul_zero, Real.sqrt_zero] using ((hδ.add hsq).const_mul (2 * a)).sqrt
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with δ hδ₀
    exact mul_nonneg (Set.mem_Ioi.mp hδ₀).le (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ₀
    have hδ' : 0 ≤ δ := (Set.mem_Ioi.mp hδ₀).le
    calc δ * ‖landweberFilter K a (m δ)‖ ≤ δ * √(2 * a * (m δ + 1)) := by
          gcongr
          exact norm_landweberFilter_le_of_le_two K ha.le haK.le (m δ)
      _ = √(δ ^ 2 * (2 * a * (m δ + 1))) := by rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ']
      _ = √(2 * a * (δ ^ 2 * m δ + δ ^ 2)) := by ring_nf

/-! ### Examples -/

-- The Landweber iterates for data `y` in the domain of `K†` converge to `K† y`.
example {a : ℝ} (ha : 0 < a) (haK : a * ‖K‖ ^ 2 < 2) (y : (generalizedInverse K).domain) :
    Tendsto (landweberIterate K a y) atTop (𝓝 (generalizedInverse K y)) := by
  simpa only [← landweberIterate_eq] using
    isRegularizationScheme_iff.1 (isRegularizationScheme_landweberFilter K ha haK) y

-- Stopping at `m(δ) = ⌈1 / δ⌉` is regular.
example {a : ℝ} (ha : 0 < a) (haK : a * ‖K‖ ^ 2 < 2) :
    IsRegularParameterChoice K (landweberFilter K a) (fun δ _ ↦ ⌈δ⁻¹⌉₊) := by
  refine isRegularParameterChoice_landweberFilter K ha haK _
    (tendsto_nat_ceil_atTop.comp tendsto_inv_nhdsGT_zero) ?_
  have hlim : Tendsto (fun δ : ℝ ↦ δ + δ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun δ : ℝ ↦ δ + δ ^ 2).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun δ ↦ by positivity) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ₀ : 0 < δ := Set.mem_Ioi.mp hδ
  calc δ ^ 2 * (⌈δ⁻¹⌉₊ : ℝ) ≤ δ ^ 2 * (δ⁻¹ + 1) := by
        gcongr
        exact (Nat.ceil_lt_add_one (by positivity)).le
    _ = δ + δ ^ 2 := by field_simp

-- For `K = diag(1, 1/2, 1/10)` and `a = 1.9` the third component, where `K* K x = x / 100`, has
-- the slowest decay. At `m = 200` its error is at most `0.022 ‖x‖`.
example {x : X} (hx : adjoint K (K x) = ((1 / 100 : ℝ) : 𝕜) • x) :
    ‖landweberFilter K 1.9 200 (K x) - x‖ ≤ 0.022 * ‖x‖ := by
  rw [norm_landweberFilter_apply_map_sub_of_adjoint_apply_eq_smul K _ _ hx]
  gcongr
  norm_num

-- For the same operator and `a = 2.1` the first component, where `K* K x = x`, diverges. At
-- `m = 200` its error is at least `2 · 10⁸ ‖x‖`.
example {x : X} (hx : adjoint K (K x) = ((1 : ℝ) : 𝕜) • x) :
    2 * 10 ^ 8 * ‖x‖ ≤ ‖landweberFilter K 2.1 200 (K x) - x‖ := by
  rw [norm_landweberFilter_apply_map_sub_of_adjoint_apply_eq_smul K _ _ hx]
  gcongr
  norm_num

-- At the end point `a ‖K‖² = 2` the scheme property fails for `K = id` on `ℝ`.
example : ¬ IsRegularizationScheme (ContinuousLinearMap.id ℝ ℝ)
    (landweberFilter (ContinuousLinearMap.id ℝ ℝ) 2) atTop := by
  intro h
  have herr := (((isRegularizationScheme_iff_of_injective Function.injective_id).1 h).1 1
    |>.sub_const 1).norm
  have hx : adjoint (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ 1) =
      ((1 : ℝ) : ℝ) • (1 : ℝ) := by simp
  -- the error on the exact data `1` has absolute value `1` for every `m`
  have hone (m : ℕ) : ‖landweberFilter (ContinuousLinearMap.id ℝ ℝ) 2 m
      (ContinuousLinearMap.id ℝ ℝ 1) - 1‖ = 1 := by
    rw [norm_landweberFilter_apply_map_sub_of_adjoint_apply_eq_smul _ _ _ hx]
    norm_num
  simp only [hone, sub_self, norm_zero, tendsto_const_nhds_iff, one_ne_zero] at herr

end TauCeti
