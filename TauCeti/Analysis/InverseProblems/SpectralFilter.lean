/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.Picard
public import TauCeti.Analysis.InverseProblems.RegularizationScheme
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Spectral filters and the spectral cut-off

Let `(σ, e, g)` be a singular system of a bounded operator `K : X →L[𝕜] Y` between Hilbert spaces.
The generalized inverse is the Picard series `K† y = ∑ σᵢ⁻¹ ⟪gᵢ, y⟫ eᵢ`, whose coefficients are
unbounded when the singular values accumulate at `0`. A *spectral filter* damps them by factors
`q(a, σᵢ)`: the operators `R a y = ∑ σᵢ⁻¹ q(a, σᵢ) ⟪gᵢ, y⟫ eᵢ` are bounded by `c a` if
`|q(a, σᵢ)| ≤ c a · σᵢ`, and they form a regularization scheme for `K` if the factors are
uniformly bounded and tend to `1`. The *spectral cut-off*, or truncated singular value
decomposition, is the filter that keeps the singular values `σᵢ ≥ τ` and drops the others.

The operators are sums of diagonal type over two orthonormal families. Such a sum with bounded
coefficients `mᵢ` converges and defines an operator whose norm is the least upper bound of the
`‖mᵢ‖`; this part uses no singular system.

## Main statements

* `Orthonormal.exists_hasSum_mul_inner_smul`: for bounded coefficients `m`, the series
  `∑ mᵢ ⟪gᵢ, y⟫ eᵢ` defines a bounded operator.
* `Orthonormal.norm_le_opNorm_of_hasSum`: each `‖mᵢ‖` is at most the norm of this operator.
* `TauCeti.IsSingularSystem.isRegularizationScheme_of_hasSum`: bounded filter factors that tend
  to `1` give a regularization scheme.
* `TauCeti.IsSingularSystem.exists_spectralFilter`: a spectral filter `q` with
  `|q(a, σᵢ)| ≤ c a · σᵢ` defines a regularization scheme with `‖R a‖ ≤ c a`.
* `TauCeti.IsSingularSystem.exists_spectralCutoff`: the spectral cut-off is a regularization
  scheme as `τ → 0⁺`, with `‖R τ‖ = 1 / σ_{i₀}` for the least singular value `σ_{i₀} ≥ τ`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014: Theorem 15.21, p. 313, and
  Theorem 15.24, p. 316.
* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996:
  Theorem 4.1, p. 72.
* P. C. Hansen, *Discrete Inverse Problems: Insight and Algorithms*, SIAM, 2010: §3.2, p. 48
  (truncated singular value decomposition), and §4.2, p. 72 (filter factors).
-/

public section

open Filter Topology
open scoped InnerProductSpace

section Diagonal

variable {𝕜 X Y ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] {e : ι → X} {g : ι → Y}

/-- **Operators of diagonal type.** Let `e` and `g` be orthonormal families and let `m` be
coefficients with `‖mᵢ‖ ≤ c`, where `c ≥ 0`. Then the series `∑ mᵢ ⟪gᵢ, y⟫ eᵢ` converges for every
`y`, and its sum is a bounded operator of `y` of norm at most `c`. -/
theorem Orthonormal.exists_hasSum_mul_inner_smul [CompleteSpace X] (he : Orthonormal 𝕜 e)
    (hg : Orthonormal 𝕜 g) {m : ι → 𝕜} {c : ℝ} (hc : 0 ≤ c) (hm : ∀ i, ‖m i‖ ≤ c) :
    ∃ R : Y →L[𝕜] X, (∀ y, HasSum (fun i ↦ (m i * ⟪g i, y⟫_𝕜) • e i) (R y)) ∧ ‖R‖ ≤ c := by
  have hle (y : Y) (i : ι) : ‖m i * ⟪g i, y⟫_𝕜‖ ^ 2 ≤ c ^ 2 * ‖⟪g i, y⟫_𝕜‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    gcongr
    exact hm i
  have hbessel (y : Y) := (hg.inner_products_summable y).mul_left (c ^ 2)
  have hsum (y : Y) : Summable fun i ↦ (m i * ⟪g i, y⟫_𝕜) • e i :=
    (he.orthogonalFamily.summable_iff_norm_sq_summable fun i ↦ m i * ⟪g i, y⟫_𝕜).2 <|
      (hbessel y).of_nonneg_of_le (fun _ ↦ sq_nonneg _) (hle y)
  let L : Y →ₗ[𝕜] X :=
    { toFun y := ∑' i, (m i * ⟪g i, y⟫_𝕜) • e i
      map_add' y z := by
        rw [← (hsum y).tsum_add (hsum z)]
        exact tsum_congr fun i ↦ by rw [inner_add_right, mul_add, add_smul]
      map_smul' a y := by
        rw [RingHom.id_apply, ← tsum_const_smul'' a]
        exact tsum_congr fun i ↦ by rw [inner_smul_right, smul_smul, mul_left_comm] }
  have hL (y : Y) : ‖L y‖ ≤ c * ‖y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hnorm := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
      (TauCeti.pairwise_inner_smul_eq_zero he.2 fun i ↦ m i * ⟪g i, y⟫_𝕜) (hsum y).hasSum
    simp only [norm_smul, he.1, mul_one] at hnorm
    calc ‖L y‖ ^ 2 ≤ ∑' i, c ^ 2 * ‖⟪g i, y⟫_𝕜‖ ^ 2 := hasSum_le (hle y) hnorm (hbessel y).hasSum
      _ = c ^ 2 * ∑' i, ‖⟪g i, y⟫_𝕜‖ ^ 2 := tsum_mul_left
      _ ≤ c ^ 2 * ‖y‖ ^ 2 := by gcongr; exact hg.tsum_inner_products_le y
      _ = (c * ‖y‖) ^ 2 := (mul_pow _ _ _).symm
  exact ⟨L.mkContinuous c hL, fun y ↦ (hsum y).hasSum, L.mkContinuous_norm_le hc hL⟩

/-- Let `g` be an orthonormal family. The norm of an operator `R y = ∑ mⱼ ⟪gⱼ, y⟫ eⱼ` is at least
`‖mᵢ‖` for every `i` with `‖eᵢ‖ = 1`, since `R gᵢ = mᵢ eᵢ`. -/
theorem Orthonormal.norm_le_opNorm_of_hasSum (hg : Orthonormal 𝕜 g) {m : ι → 𝕜} {R : Y →L[𝕜] X}
    (hR : ∀ y, HasSum (fun i ↦ (m i * ⟪g i, y⟫_𝕜) • e i) (R y)) {i : ι} (he : ‖e i‖ = 1) :
    ‖m i‖ ≤ ‖R‖ := by
  have hi : R (g i) = m i • e i := by
    refine (hR (g i)).unique ?_
    convert hasSum_single i fun j hj ↦ ?_ using 1
    · rw [inner_self_eq_norm_sq_to_K, hg.1]
      simp
    · rw [hg.2 hj, mul_zero, zero_smul]
  simpa [hi, norm_smul, he, hg.1] using R.le_opNorm (g i)

end Diagonal

namespace TauCeti.IsSingularSystem

variable {𝕜 X Y ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]
  {K : X →L[𝕜] Y} {σ : ι → ℝ} {e : ι → X} {g : ι → Y} {l : Filter κ}

/-- **Filtered Picard series are regularization schemes.** Let `f a i` be filter factors that are
bounded uniformly in `a` near `l` and in `i`, with `f a i → 1` along `l` for every `i`. If the
operators `R a` are given near `l` by the filtered Picard series
`R a y = ∑ f a i σᵢ⁻¹ ⟪gᵢ, y⟫ eᵢ`, then `R` is a regularization scheme for `K` along `l`. -/
theorem isRegularizationScheme_of_hasSum (h : IsSingularSystem K σ e g) {f : κ → ι → 𝕜} {C : ℝ}
    {R : κ → Y →L[𝕜] X} (hf : ∀ᶠ a in l, ∀ i, ‖f a i‖ ≤ C)
    (hlim : ∀ i, Tendsto (f · i) l (𝓝 1))
    (hR : ∀ᶠ a in l, ∀ y, HasSum (fun i ↦ (f a i * ((σ i : 𝕜)⁻¹ * ⟪g i, y⟫_𝕜)) • e i) (R a y)) :
    IsRegularizationScheme K R l := by
  refine isRegularizationScheme_iff.2 fun y ↦ ?_
  have hy := h.hasSum_generalizedInverse y
  -- The coefficients of `K† y` are square summable, and they dominate the filtered ones.
  have hsq := (h.orthonormal_e.orthogonalFamily.summable_iff_norm_sq_summable
    fun i ↦ (σ i : 𝕜)⁻¹ * ⟪g i, (y : Y)⟫_𝕜).1 hy.summable
  have hB : Summable fun i ↦
      (C * ‖(σ i : 𝕜)⁻¹ * ⟪g i, (y : Y)⟫_𝕜‖) ^ 2 * ‖e i‖ ^ 2 := by
    simpa only [h.orthonormal_e.1, one_pow, mul_one, mul_pow C] using hsq.mul_left (C ^ 2)
  have hT := tendsto_tsum_smul_of_pairwise_inner_eq_zero h.orthonormal_e.2 hB
    (l := l) (a := fun a i ↦ f a i * ((σ i : 𝕜)⁻¹ * ⟪g i, (y : Y)⟫_𝕜))
    (hf.mono fun a ha i ↦ by rw [norm_mul]; gcongr; exact ha i)
    fun i ↦ by simpa using (hlim i).mul_const ((σ i : 𝕜)⁻¹ * ⟪g i, (y : Y)⟫_𝕜)
  rw [hy.tsum_eq] at hT
  exact hT.congr' (hR.mono fun a ha ↦ (ha y).tsum_eq)

/-- **Spectral filters.** Let `q` be bounded by `C` at the singular values, with
`|q a σᵢ| ≤ c a * σᵢ` for some `c a ≥ 0` and `q a σᵢ → 1` along `l` for every `i`. Then
`R a y = ∑ σᵢ⁻¹ q(a, σᵢ) ⟪gᵢ, y⟫ eᵢ` defines a regularization scheme for `K` along `l` with
`‖R a‖ ≤ c a`. -/
theorem exists_spectralFilter (h : IsSingularSystem K σ e g) (q : κ → ℝ → ℝ) (C : ℝ) (c : κ → ℝ)
    (hc0 : ∀ a, 0 ≤ c a) (hq : ∀ a i, |q a (σ i)| ≤ C) (hqc : ∀ a i, |q a (σ i)| ≤ c a * σ i)
    (hlim : ∀ i, Tendsto (fun a ↦ q a (σ i)) l (𝓝 1)) :
    ∃ R : κ → Y →L[𝕜] X,
      (∀ a y, HasSum (fun i ↦ (((q a (σ i) / σ i : ℝ) : 𝕜) * ⟪g i, y⟫_𝕜) • e i) (R a y)) ∧
      (∀ a, ‖R a‖ ≤ c a) ∧ IsRegularizationScheme K R l := by
  choose R hR hRc using fun a ↦ h.orthonormal_e.exists_hasSum_mul_inner_smul h.orthonormal_g
    (m := fun i ↦ ((q a (σ i) / σ i : ℝ) : 𝕜)) (hc0 a) fun i ↦ by
      rw [RCLike.norm_ofReal, abs_div, abs_of_pos (h.pos i), div_le_iff₀ (h.pos i)]
      exact hqc a i
  refine ⟨R, hR, hRc, h.isRegularizationScheme_of_hasSum (C := C)
    (f := fun a i ↦ (q a (σ i) : 𝕜)) (.of_forall fun a i ↦ by simpa using hq a i)
    (fun i ↦ ?_) (.of_forall fun a y ↦ ?_)⟩
  · simpa [Function.comp_def] using
      (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp (hlim i)
  · simpa [div_eq_mul_inv, mul_assoc] using hR a y

/-- **Spectral cut-off.** The truncated Picard series `R τ y = ∑_{σᵢ ≥ τ} σᵢ⁻¹ ⟪gᵢ, y⟫ eᵢ`, for
`τ > 0`, is a regularization scheme for `K` as `τ → 0⁺`, and `‖R τ‖ = 1 / σ_{i₀}` if `σ_{i₀}` is
the least singular value `≥ τ`. -/
theorem exists_spectralCutoff (h : IsSingularSystem K σ e g) :
    ∃ R : ℝ → Y →L[𝕜] X,
      (∀ τ > 0, ∀ y, HasSum (fun i ↦
        (if τ ≤ σ i then (σ i : 𝕜)⁻¹ * ⟪g i, y⟫_𝕜 else 0) • e i) (R τ y)) ∧
      IsRegularizationScheme K R (𝓝[>] 0) ∧
      ∀ τ > 0, ∀ i₀, τ ≤ σ i₀ → (∀ i, τ ≤ σ i → σ i₀ ≤ σ i) → ‖R τ‖ = (σ i₀)⁻¹ := by
  have hm {τ s : ℝ} (hs : 0 < s) (hτ : ∀ i, τ ≤ σ i → s ≤ σ i) (i : ι) :
      ‖if τ ≤ σ i then (σ i : 𝕜)⁻¹ else 0‖ ≤ s⁻¹ := by
    split_ifs with hi
    · rw [norm_inv, RCLike.norm_ofReal, abs_of_pos (h.pos i)]
      exact inv_anti₀ hs (hτ i hi)
    · simpa using hs.le
  have hex {τ s : ℝ} (hs : 0 < s) (hτ : ∀ i, τ ≤ σ i → s ≤ σ i) :=
    h.orthonormal_e.exists_hasSum_mul_inner_smul h.orthonormal_g (inv_nonneg.2 hs.le) (hm hs hτ)
  have (τ : ℝ) : ∃ R : Y →L[𝕜] X, 0 < τ → ∀ y, HasSum (fun i ↦
      ((if τ ≤ σ i then (σ i : 𝕜)⁻¹ else 0) * ⟪g i, y⟫_𝕜) • e i) (R y) := by
    by_cases hτ : 0 < τ
    · obtain ⟨R, hR, -⟩ := hex hτ fun _ ↦ id
      exact ⟨R, fun _ ↦ hR⟩
    · exact ⟨0, fun h ↦ absurd h hτ⟩
  choose R hR using this
  refine ⟨R, fun τ hτ y ↦ by simpa only [ite_mul, zero_mul] using hR τ hτ y,
    h.isRegularizationScheme_of_hasSum (C := 1) (f := fun τ i ↦ if τ ≤ σ i then 1 else 0)
      (.of_forall fun τ i ↦ ?_) (fun i ↦ ?_) ?_, fun τ hτ i₀ hi₀ hmin ↦ le_antisymm ?_ ?_⟩
  · split_ifs <;> simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (h.pos i)] with τ hτ
    rw [ite_eq_left hτ.2.le]
  · filter_upwards [self_mem_nhdsWithin] with τ hτ y
    simpa only [ite_mul, zero_mul, one_mul] using hR τ hτ y
  · obtain ⟨R', hR', hle⟩ := hex (h.pos i₀) hmin
    rwa [show R τ = R' from ContinuousLinearMap.ext fun y ↦ (hR τ hτ y).unique (hR' y)]
  · simpa [hi₀, abs_of_pos (h.pos i₀)] using
      h.orthonormal_g.norm_le_opNorm_of_hasSum (hR τ hτ) (h.orthonormal_e.1 i₀)

end TauCeti.IsSingularSystem
