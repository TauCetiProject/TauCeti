/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Translation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Distribution.TemperedDistribution.Seminorm

/-!
# Regularization of tempered distributions by Schwartz functions

For a tempered distribution `u` with values in a complex normed space `X` and a scalar Schwartz
function `g`, the **convolution** `g ∗ u` is the function

`(g ∗ u) (x) = u (y ↦ g (x - y))`

(`TemperedDistribution.schwartzConvolution`). For the distribution of an `Lᵖ` function `f` it is
the convolution integral `∫ g (x - y) • f y dy`
(`MeasureTheory.Lp.schwartzConvolution_toTemperedDistribution`).

This file shows that `g ∗ u` is a smooth function of temperate growth when the underlying space
is finite-dimensional. Its derivatives fall on the kernel:

`D^n (g ∗ u) (x) (v₁, …, vₙ) = (∂_{v₁} ⋯ ∂_{vₙ} g ∗ u) (x)`,

and equivalently on the distribution, `∂_v g ∗ u = g ∗ ∂_v u`. The growth is uniform in the
kernel: `‖(g ∗ u) (x)‖` is at most a constant times `(1 + ‖x‖) ^ k` times finitely many Schwartz
seminorms of `g`, with the constant, the exponent and the seminorms depending only on `u`
(`TemperedDistribution.exists_norm_schwartzConvolution_le`).

The proof rests on the finite order of `u` (`TemperedDistribution.exists_norm_le_sum_seminorm`):
`u` is bounded by finitely many Schwartz seminorms, and the seminorms of the first-order Taylor
remainder of `x ↦ g (x - ·)` are quadratic in the increment
(`SchwartzMap.seminorm_compSubConstCLM_sub_add_lineDerivOp_le`).

The smoothness proof, an induction on the order in which each derivative is again a
regularization, adapts the one for compactly supported kernels and distributions on open sets,
`Distribution.contDiffOn_translatePairing` in `TauCeti.Analysis.Distribution.Regularization`.

## Main declarations

* `TemperedDistribution.schwartzConvolution`: the convolution `x ↦ u (g (x - ·))`.
* `TemperedDistribution.exists_norm_schwartzConvolution_le`: the polynomial bound, uniform in the
  kernel.
* `TemperedDistribution.fderiv_schwartzConvolution_apply`: the derivative along `v` is the
  convolution with `∂_v g`.
* `TemperedDistribution.iteratedFDeriv_schwartzConvolution_apply`: the same for iterated
  derivatives.
* `TemperedDistribution.hasTemperateGrowth_schwartzConvolution`: `g ∗ u` is smooth of temperate
  growth.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §7.1.
-/

public section

open Filter Asymptotics LineDeriv SchwartzMap
open scoped Topology ContDiff

namespace TemperedDistribution

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℂ X]

/-- The convolution `g ∗ u` of a tempered distribution `u` with a Schwartz function `g`: the
function `x ↦ u (y ↦ g (x - y))`, which pairs `u` with the reflected translate of `g`. -/
noncomputable def schwartzConvolution (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) (x : E) : X :=
  u (reflectTranslateCLM ℂ x g)

theorem schwartzConvolution_apply (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) (x : E) :
    schwartzConvolution u g x = u (reflectTranslateCLM ℂ x g) :=
  (rfl)

@[simp]
theorem schwartzConvolution_zero_left (g : 𝓢(E, ℂ)) :
    schwartzConvolution (0 : 𝓢'(E, X)) g = 0 := by
  funext x
  simp [schwartzConvolution_apply]

@[simp]
theorem schwartzConvolution_zero_right (u : 𝓢'(E, X)) :
    schwartzConvolution u 0 = 0 := by
  funext x
  simp [schwartzConvolution_apply]

@[simp]
theorem schwartzConvolution_add_left (u v : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) :
    schwartzConvolution (u + v) g = schwartzConvolution u g + schwartzConvolution v g := by
  funext x
  simp [schwartzConvolution_apply]

@[simp]
theorem schwartzConvolution_smul_left (c : ℂ) (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) :
    schwartzConvolution (c • u) g = c • schwartzConvolution u g := by
  funext x
  simp [schwartzConvolution_apply]

@[simp]
theorem schwartzConvolution_add_right (u : 𝓢'(E, X)) (g h : 𝓢(E, ℂ)) :
    schwartzConvolution u (g + h) = schwartzConvolution u g + schwartzConvolution u h := by
  funext x
  simp [schwartzConvolution_apply]

@[simp]
theorem schwartzConvolution_smul_right (u : 𝓢'(E, X)) (c : ℂ) (g : 𝓢(E, ℂ)) :
    schwartzConvolution u (c • g) = c • schwartzConvolution u g := by
  funext x
  simp [schwartzConvolution_apply]

/-- A derivative of the distribution can be moved to the kernel: `g ∗ ∂_v u = ∂_v g ∗ u`. -/
theorem schwartzConvolution_lineDerivOp_left (v : E) (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) :
    schwartzConvolution (∂_{v} u) g = schwartzConvolution u (∂_{v} g) := by
  funext x
  simp [schwartzConvolution_apply, lineDerivOp_reflectTranslateCLM]

/-- **Polynomial growth, uniformly in the kernel.** There are a finite set `S` of pairs `(k, n)`
and a constant `c ≥ 0`, depending only on `u`, such that for every Schwartz function `g`,
`‖(g ∗ u) (x)‖ ≤ c (1 + ‖x‖) ^ K ∑_{(k, n) ∈ S} (p_{k,n}(g) + p_{0,n}(g))`, where `K` is the
largest `k` occurring in `S`. -/
theorem exists_norm_schwartzConvolution_le (u : 𝓢'(E, X)) :
    ∃ (S : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c ∧ ∀ (g : 𝓢(E, ℂ)) (x : E),
      ‖schwartzConvolution u g x‖ ≤ c * (1 + ‖x‖) ^ S.sup Prod.fst *
        ∑ i ∈ S, (SchwartzMap.seminorm ℂ i.1 i.2 g + SchwartzMap.seminorm ℂ 0 i.2 g) := by
  obtain ⟨S, c, hc, hu⟩ := u.exists_norm_le_sum_seminorm
  set K := S.sup Prod.fst
  refine ⟨S, c * 2 ^ K, by positivity, fun g x ↦ ?_⟩
  have hx : 1 ≤ (1 + ‖x‖) ^ K := one_le_pow₀ (by simp)
  have key : ∀ i ∈ S, SchwartzMap.seminorm ℂ i.1 i.2 (reflectTranslateCLM ℂ x g) ≤
      2 ^ K * ((1 + ‖x‖) ^ K * (SchwartzMap.seminorm ℂ i.1 i.2 g +
        SchwartzMap.seminorm ℂ 0 i.2 g)) := by
    intro i hi
    have hiK : i.1 ≤ K := Finset.le_sup (f := Prod.fst) hi
    have h2 : (2 : ℝ) ^ i.1 ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hiK
    have hxi : ‖x‖ ^ i.1 ≤ (1 + ‖x‖) ^ K :=
      (pow_le_pow_left₀ (norm_nonneg x) (by simp) _).trans (pow_le_pow_right₀ (by simp) hiK)
    have h₀ := apply_nonneg (SchwartzMap.seminorm ℂ i.1 i.2) g
    calc SchwartzMap.seminorm ℂ i.1 i.2 (reflectTranslateCLM ℂ x g)
        ≤ 2 ^ i.1 * (SchwartzMap.seminorm ℂ i.1 i.2 g +
            ‖x‖ ^ i.1 * SchwartzMap.seminorm ℂ 0 i.2 g) :=
          seminorm_reflectTranslateCLM_le x g i.1 i.2
      _ ≤ 2 ^ K * ((1 + ‖x‖) ^ K * SchwartzMap.seminorm ℂ i.1 i.2 g +
            (1 + ‖x‖) ^ K * SchwartzMap.seminorm ℂ 0 i.2 g) := by
          gcongr
          exact le_mul_of_one_le_left h₀ hx
      _ = 2 ^ K * ((1 + ‖x‖) ^ K * (SchwartzMap.seminorm ℂ i.1 i.2 g +
            SchwartzMap.seminorm ℂ 0 i.2 g)) := by ring
  calc ‖schwartzConvolution u g x‖
      ≤ c * ∑ i ∈ S, SchwartzMap.seminorm ℂ i.1 i.2 (reflectTranslateCLM ℂ x g) := hu _
    _ ≤ c * ∑ i ∈ S, 2 ^ K * ((1 + ‖x‖) ^ K * (SchwartzMap.seminorm ℂ i.1 i.2 g +
          SchwartzMap.seminorm ℂ 0 i.2 g)) := by
        gcongr with i hi
        exact key i hi
    _ = c * 2 ^ K * (1 + ‖x‖) ^ K * ∑ i ∈ S, (SchwartzMap.seminorm ℂ i.1 i.2 g +
          SchwartzMap.seminorm ℂ 0 i.2 g) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring

/-- The first-order Taylor remainder of `g ∗ u` at `x` in the direction `h` is `u` applied to the
first-order Taylor remainder of the translates of `y ↦ g (x - y)`. -/
private theorem schwartzConvolution_add_sub_sub_eq (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) (x h : E) :
    schwartzConvolution u g (x + h) - schwartzConvolution u g x -
        schwartzConvolution u (∂_{h} g) x =
      u ((reflectTranslateCLM ℂ x g).compSubConstCLM ℂ h - reflectTranslateCLM ℂ x g +
        ∂_{h} (reflectTranslateCLM ℂ x g)) := by
  simp [schwartzConvolution_apply, lineDerivOp_reflectTranslateCLM, sub_eq_add_neg]

/-- `g ∗ u` is differentiable, and its derivative along `v` is the convolution with `∂_v g`. -/
private theorem exists_hasFDerivAt_schwartzConvolution (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) (x : E) :
    ∃ L : E →L[ℝ] X, HasFDerivAt (schwartzConvolution u g) L x ∧
      ∀ v, L v = schwartzConvolution u (∂_{v} g) x := by
  obtain ⟨S, c, hc, hbound⟩ := exists_norm_schwartzConvolution_le u
  -- The derivative, bounded through the polynomial bound and `p_{k,n}(∂_v g) ≤ ‖v‖ p_{k,n+1}(g)`.
  let L₀ : E →ₗ[ℝ] X :=
    { toFun := fun v ↦ schwartzConvolution u (∂_{v} g) x
      map_add' := fun v w ↦ by simp [lineDerivOp_left_add]
      map_smul' := fun r v ↦ by
        rw [lineDerivOp_left_smul, RingHom.id_apply, ← Complex.coe_smul,
          schwartzConvolution_smul_right, Pi.smul_apply, Complex.coe_smul] }
  let L : E →L[ℝ] X := L₀.mkContinuousOfExistsBound ⟨c * (1 + ‖x‖) ^ S.sup Prod.fst *
    ∑ i ∈ S, (SchwartzMap.seminorm ℂ i.1 (i.2 + 1) g + SchwartzMap.seminorm ℂ 0 (i.2 + 1) g),
    fun v ↦ by
      refine (hbound _ x).trans ?_
      rw [mul_assoc _ _ ‖v‖, Finset.sum_mul]
      gcongr with i
      rw [add_mul]
      gcongr <;> exact (seminorm_lineDerivOp_le v g _ _).trans_eq (mul_comm _ _)⟩
  have hL (v : E) : L v = schwartzConvolution u (∂_{v} g) x := by
    simp only [L, LinearMap.mkContinuousOfExistsBound_apply]
    rfl
  refine ⟨L, ?_, hL⟩
  -- The Taylor remainder is `O(‖h‖²)` for `‖h‖ ≤ 1`.
  obtain ⟨T, d, hd, hu⟩ := u.exists_norm_le_sum_seminorm
  set ψ := reflectTranslateCLM ℂ x g
  set C := d * ∑ i ∈ T, 2 ^ i.1 * (SchwartzMap.seminorm ℂ i.1 (i.2 + 2) ψ +
    SchwartzMap.seminorm ℂ 0 (i.2 + 2) ψ)
  have hO : (fun h ↦ schwartzConvolution u g (x + h) - schwartzConvolution u g x - L h) =O[𝓝 0]
      fun h : E ↦ ‖h‖ ^ 2 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) zero_lt_one] with h hh
    rw [mem_closedBall_zero_iff] at hh
    have hC : C * ‖h‖ ^ 2 = d * ∑ i ∈ T, ‖h‖ ^ 2 * (2 ^ i.1 *
        (SchwartzMap.seminorm ℂ i.1 (i.2 + 2) ψ + SchwartzMap.seminorm ℂ 0 (i.2 + 2) ψ)) := by
      simp only [C, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm (‖h‖ ^ 2)]
    rw [hL, schwartzConvolution_add_sub_sub_eq, norm_pow, norm_norm, hC]
    refine (hu _).trans ?_
    gcongr with i
    refine (seminorm_compSubConstCLM_sub_add_lineDerivOp_le ψ h i.1 i.2).trans ?_
    have hpow : ‖h‖ ^ i.1 ≤ 1 := pow_le_one₀ (norm_nonneg h) hh
    gcongr
    exact mul_le_of_le_one_left (apply_nonneg (SchwartzMap.seminorm ℂ 0 (i.2 + 2)) ψ) hpow
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  exact hO.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

/-- `g ∗ u` is differentiable. -/
theorem differentiable_schwartzConvolution (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) :
    Differentiable ℝ (schwartzConvolution u g) := fun x ↦
  let ⟨_, hL, _⟩ := exists_hasFDerivAt_schwartzConvolution u g x
  hL.differentiableAt

/-- **The derivative of a convolution falls on the kernel.** The derivative of `g ∗ u` along `v`
is `∂_v g ∗ u`. -/
theorem fderiv_schwartzConvolution_apply (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) (x v : E) :
    fderiv ℝ (schwartzConvolution u g) x v = schwartzConvolution u (∂_{v} g) x := by
  obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_schwartzConvolution u g x
  rw [hL.fderiv, hLv]

variable [FiniteDimensional ℝ E]

/-- **Convolutions with Schwartz functions are smooth.** -/
theorem contDiff_schwartzConvolution (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) :
    ContDiff ℝ ∞ (schwartzConvolution u g) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing g with
  | zero => exact contDiff_zero.2 (differentiable_schwartzConvolution u g).continuous
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨differentiable_schwartzConvolution u g, by simp, contDiff_clm_apply_iff.2 fun v ↦ ?_⟩
    have hfd : (fun x ↦ fderiv ℝ (schwartzConvolution u g) x v) =
        schwartzConvolution u (∂_{v} g) :=
      funext fun x ↦ fderiv_schwartzConvolution_apply u g x v
    rw [hfd]
    exact ih _

/-- **The iterated derivatives of a convolution fall on the kernel.**
`D^n (g ∗ u) (x) (v₁, …, vₙ) = (∂_{v₁} ⋯ ∂_{vₙ} g ∗ u) (x)`. -/
theorem iteratedFDeriv_schwartzConvolution_apply (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) {n : ℕ}
    (v : Fin n → E) (x : E) :
    iteratedFDeriv ℝ n (schwartzConvolution u g) x v = schwartzConvolution u (∂^{v} g) x := by
  induction n generalizing g x with
  | zero => simp [schwartzConvolution_apply]
  | succ n ih =>
    have hfd : ContDiff ℝ ∞ (fderiv ℝ (schwartzConvolution u g)) :=
      (contDiff_schwartzConvolution u g).fderiv_right (by simp)
    have hlast : (fun y ↦ fderiv ℝ (schwartzConvolution u g) y (v (Fin.last n))) =
        schwartzConvolution u (∂_{v (Fin.last n)} g) :=
      funext fun y ↦ fderiv_schwartzConvolution_apply u g y _
    rw [iteratedFDeriv_succ_apply_right,
      ← iteratedFDeriv_clm_apply_const_apply hfd (by exact_mod_cast le_top), hlast, ih,
      iteratedLineDerivOp_succ_right]

/-- **Convolutions with Schwartz functions have temperate growth.** For a tempered distribution
`u` and a Schwartz function `g`, the convolution `x ↦ u (g (x - ·))` is smooth and each of its
derivatives grows at most polynomially. -/
theorem hasTemperateGrowth_schwartzConvolution (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) :
    (schwartzConvolution u g).HasTemperateGrowth := by
  obtain ⟨S, c, hc, hbound⟩ := exists_norm_schwartzConvolution_le u
  refine ⟨contDiff_schwartzConvolution u g, fun n ↦ ⟨S.sup Prod.fst, c * ∑ i ∈ S,
    (SchwartzMap.seminorm ℂ i.1 (i.2 + n) g + SchwartzMap.seminorm ℂ 0 (i.2 + n) g),
    fun x ↦ ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_⟩⟩
  rw [iteratedFDeriv_schwartzConvolution_apply]
  calc ‖schwartzConvolution u (∂^{v} g) x‖
      ≤ c * (1 + ‖x‖) ^ S.sup Prod.fst * ∑ i ∈ S, (SchwartzMap.seminorm ℂ i.1 i.2 (∂^{v} g) +
          SchwartzMap.seminorm ℂ 0 i.2 (∂^{v} g)) := hbound _ x
    _ ≤ c * (1 + ‖x‖) ^ S.sup Prod.fst * ∑ i ∈ S, (∏ j, ‖v j‖) *
          (SchwartzMap.seminorm ℂ i.1 (i.2 + n) g + SchwartzMap.seminorm ℂ 0 (i.2 + n) g) := by
        gcongr with i
        rw [mul_add]
        gcongr <;> exact seminorm_iteratedLineDerivOp_le v g _ _
    _ = c * (∑ i ∈ S, (SchwartzMap.seminorm ℂ i.1 (i.2 + n) g +
          SchwartzMap.seminorm ℂ 0 (i.2 + n) g)) * (1 + ‖x‖) ^ S.sup Prod.fst *
          ∏ j, ‖v j‖ := by
        rw [← Finset.mul_sum]
        ring

end TemperedDistribution

namespace MeasureTheory.Lp

open scoped ENNReal

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {μ : Measure E}
  [μ.HasTemperateGrowth] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For the tempered distribution of an `Lᵖ` function `f`, the convolution with a Schwartz
function `g` is the convolution integral `x ↦ ∫ g (x - y) • f y dμ`. -/
theorem schwartzConvolution_toTemperedDistribution (f : Lp X p μ) (g : 𝓢(E, ℂ)) (x : E) :
    TemperedDistribution.schwartzConvolution (f : 𝓢'(E, X)) g x = ∫ y, g (x - y) • f y ∂μ := by
  simp [TemperedDistribution.schwartzConvolution_apply]

end MeasureTheory.Lp
