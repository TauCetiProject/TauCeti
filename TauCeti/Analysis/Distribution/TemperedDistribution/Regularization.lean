/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Translation
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.WeightedJet
import TauCeti.Analysis.Distribution.TemperedDistribution.Seminorm
import TauCeti.Analysis.Normed.Operator.Extend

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

On a finite-dimensional real inner product space, the tempered distribution of the smooth
function `g ∗ u` acts on a test function `φ` by first convolving `φ` with the reflected kernel
`gᵣ = g (- ·)`:

`∫ φ x • (g ∗ u) (x) dx = u (gᵣ ⋆ φ)`

(`TemperedDistribution.integral_smul_schwartzConvolution`), with Mathlib's
`SchwartzMap.convolution` on the right. This passes `u` under the integral
`gᵣ ⋆ φ = ∫ φ x • gᵣ (· - x) dx` of Schwartz functions. As for distributions on open sets
(`Distribution.apply_eq_integral_smul_translatePairing`), the seminorms bounding `u` are realized
as the norm of a jet of weighted derivatives with values in a Banach space
(`SchwartzMap.weightedJetCLM`), where the jets of the translates of `gᵣ` have a Bochner integral,
and Hahn–Banach factors each scalar functional of `u` through the jet. The jet of the integral is
computed from `SchwartzMap.iteratedLineDerivOp_convolution`; the path of jets is continuous since
translation is continuous on Schwartz space (`SchwartzMap.continuous_compSubConstCLM`).

When `X` is complete, the Fourier transform interchanges convolution with `g` and multiplication
by `𝓕 g`. In the pairing formula, the reflected kernel is `𝓕 (𝓕 g)`, while the reflection of
`𝓕 g` is `𝓕⁻ g`.

Cutting off `g ∗ u` by large dilates of a bump function, with kernels `g` forming an approximate
identity, gives a single sequence of smooth compactly supported functions converging to `u`
against every Schwartz test function
(`TemperedDistribution.exists_seq_contDiff_hasCompactSupport_tendsto_integral_smul`). Pairing
with a test function applies `u` to smoothed truncations of that test, which converge to it in the
Schwartz topology (`SchwartzMap.tendsto_fourierMultiplierCLM_comp_inv_smul_smulLeftCLM`).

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
* `TemperedDistribution.integral_smul_schwartzConvolution`: pairing `g ∗ u` with a test function
  `φ` is applying `u` to `gᵣ ⋆ φ`.
* `TemperedDistribution.fourier_schwartzConvolution`: `𝓕 (g ∗ u) = (𝓕 g) • (𝓕 u)`.
* `TemperedDistribution.fourier_smulLeftCLM_schwartzMap`: `𝓕 (g • u) = (𝓕 g) ∗ (𝓕 u)`.
* `TemperedDistribution.exists_seq_contDiff_hasCompactSupport_tendsto_integral_smul`: a single
  sequence of smooth compactly supported functions converging to `u` against every Schwartz test.
* `TemperedDistribution.apply_convolution_eq_integral_smul`: `u (g ⋆ φ)` is the integral of
  `φ x • u (g (· - x))`.
* `LinearMap.apply_convolution_eq_integral_smul`: the same for a continuous linear map on the
  Schwartz space with values in a Banach space.
* `TauCeti.eNorm_apply_convolution_convolution_le`: for a separately continuous bilinear map `B`,
  the norm of `B (g ⋆ φ) (g' ⋆ φ')` is at most the double integral of
  `‖φ x‖ * ‖B (g (· - x)) (g' (· - y))‖ * ‖φ' y‖`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Proposition 2.3.22 (11)–(12), p. 131.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §7.1.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open Filter Asymptotics LineDeriv SchwartzMap FourierTransform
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

open scoped Convolution

/-- For a measure invariant under translations and negation, Schwartz regularization of an
`Lᵖ` function agrees pointwise with ordinary convolution by the Schwartz kernel. -/
theorem schwartzConvolution_toTemperedDistribution_eq_convolution
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (f : Lp X p μ) (g : 𝓢(E, ℂ)) :
    TemperedDistribution.schwartzConvolution (f : 𝓢'(E, X)) g =
      (g : E → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, μ] (f : E → X) := by
  funext x
  rw [schwartzConvolution_toTemperedDistribution, convolution_lsmul_swap]

end MeasureTheory.Lp

namespace TemperedDistribution

open MeasureTheory ContinuousLinearMap LineDeriv SchwartzMap

/-! ### Pairing a regularization with a test function

To pass `u` under the integral `∫ φ x • u (g (x - ·)) dx`, the finitely many seminorms bounding
`u` are realized as the norm of a weighted jet (`SchwartzMap.weightedJetCLM`): the derivatives of
the orders in a finite set `S`, weighted by `‖y‖ ^ k` and evaluated on tuples of orthonormal basis
vectors, as bounded continuous functions. The jets of the reflected translates of `g` are a
continuous path of polynomial growth, integrable against `φ`, which integrates to the jet of the
convolution of `φ` with the reflection of `g`. By Hahn–Banach each scalar functional of `u`
factors through the jets, where it commutes with the Bochner integral. -/

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

variable [MeasurableSpace E] [BorelSpace E]

/-- The jets of the reflected translates of `g` are integrable against a Schwartz function. -/
private theorem integrable_smul_weightedJetCLM_reflectTranslateCLM (S : Finset (ℕ × ℕ))
    (g φ : 𝓢(E, ℂ)) :
    Integrable fun x ↦ φ x • weightedJetCLM ℂ E ℂ S (reflectTranslateCLM ℂ x g) := by
  have hcont : Continuous fun x ↦ weightedJetCLM ℂ E ℂ S (reflectTranslateCLM ℂ x g) := by
    simp only [reflectTranslateCLM_apply_eq_compSubConstCLM]
    exact (weightedJetCLM ℂ E ℂ S).continuous.comp (continuous_compSubConstCLM _)
  refine Integrable.of_eval fun ι ↦ Integrable.mono' (g := fun x ↦ 2 ^ ι.1.val.1 *
      (SchwartzMap.seminorm ℂ ι.1.val.1 ι.1.val.2 g * ‖φ x‖ +
        SchwartzMap.seminorm ℂ 0 ι.1.val.2 g * (‖x‖ ^ ι.1.val.1 * ‖φ x‖))) ?_
    (φ.continuous.smul ((continuous_apply ι).comp hcont)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  · exact ((φ.integrable.norm.const_mul _).add
      ((φ.integrable_pow_mul volume _).const_mul _)).const_mul _
  · rw [Pi.smul_apply, norm_smul, mul_comm]
    refine (mul_le_mul_of_nonneg_right ((norm_weightedJetCLM_apply_le _ _ _).trans
      (seminorm_reflectTranslateCLM_le x g _ _)) (norm_nonneg _)).trans_eq ?_
    ring

/-- The path of jets of the reflected translates of `g` integrates, against `φ`, to the jet of the
convolution of the reflection of `g` with `φ`. -/
private theorem integral_smul_weightedJetCLM_reflectTranslateCLM (S : Finset (ℕ × ℕ))
    (g φ : 𝓢(E, ℂ)) :
    ∫ x, φ x • weightedJetCLM ℂ E ℂ S (reflectTranslateCLM ℂ x g) =
      weightedJetCLM ℂ E ℂ S (convolution (lsmul ℂ ℂ)
      (compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv g)
      φ) := by
  funext ι
  ext y : 1
  have hint := (integrable_smul_weightedJetCLM_reflectTranslateCLM S g φ).eval
  have hL := (BoundedContinuousFunction.evalCLM ℂ y).integral_comp_comm (hint ι)
  simp only [BoundedContinuousFunction.evalCLM_apply] at hL
  rw [eval_integral hint, ← hL, weightedJetCLM_apply_apply,
    ← integral_iteratedFDeriv_compSubConstCLM_apply, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, FunLike.coe_smul, weightedJetCLM_apply_apply,
    reflectTranslateCLM_apply_eq_compSubConstCLM, lsmul_apply, smul_eq_mul]
  rw [mul_comm, smul_mul_assoc]

/-- **Pairing a regularization with a test function.** For a tempered distribution `u`, a
Schwartz kernel `g` and a Schwartz test function `φ`, integrating the convolution `g ∗ u` against
`φ` is applying `u` to the convolution of the reflected kernel `gᵣ = g (- ·)` with `φ`:

`∫ φ x • (g ∗ u) (x) dx = u (gᵣ ⋆ φ)`.

In other words the tempered distribution of the smooth function `g ∗ u` of temperate growth
(`Function.HasTemperateGrowth.toTemperedDistribution`) is `φ ↦ u (gᵣ ⋆ φ)`. -/
theorem integral_smul_schwartzConvolution [CompleteSpace X] (u : 𝓢'(E, X)) (g φ : 𝓢(E, ℂ)) :
    ∫ x, φ x • schwartzConvolution u g x =
      u (convolution (lsmul ℂ ℂ)
        (compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv g)
        φ) := by
  obtain ⟨S, c, hc, hu⟩ := u.exists_norm_le_sum_seminorm
  set C := c * ∑ i ∈ S, (Fintype.card (Fin i.2 → Fin (Module.finrank ℝ E)) : ℝ)
  -- `u` is bounded by the norm of the jet of the orders in `S`.
  have hJ (f : 𝓢(E, ℂ)) : ‖u f‖ ≤ C * ‖weightedJetCLM ℂ E ℂ S f‖ := by
    refine (hu f).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    gcongr with i hi
    exact seminorm_le_mul_norm_weightedJetCLM hi f
  have hint : Integrable fun x ↦ φ x • schwartzConvolution u g x :=
    (bilinLeftCLM (lsmul ℂ ℂ) (hasTemperateGrowth_schwartzConvolution u g) φ).integrable.congr
      (ae_of_all _ fun x ↦ by simp [bilinLeftCLM_apply])
  -- Scalarize, and factor each functional of `u` through the jet by Hahn–Banach.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_
  obtain ⟨L, hL, -⟩ := LinearMap.exists_comp_eq_of_norm_le
    ((ℓ : X →L[ℂ] ℂ).toLinearMap ∘ₗ (u : 𝓢(E, ℂ) →L[ℂ] X).toLinearMap)
    (weightedJetCLM ℂ E ℂ S).toLinearMap
    (C := ‖ℓ‖ * C) (by positivity) fun f ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      exact (ℓ.le_opNorm _).trans (by rw [mul_assoc]; gcongr; exact hJ f)
  have hLu (f : 𝓢(E, ℂ)) : L (weightedJetCLM ℂ E ℂ S f) = ℓ (u f) := LinearMap.congr_fun hL f
  rw [← ℓ.integral_comp_comm hint, ← hLu, ← integral_smul_weightedJetCLM_reflectTranslateCLM,
    ← L.integral_comp_comm (integrable_smul_weightedJetCLM_reflectTranslateCLM S g φ)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [schwartzConvolution_apply, hLu]

/-- The Fourier transform of the regularization `g ∗ u` is the product of `𝓕 g` and `𝓕 u`. -/
theorem fourier_schwartzConvolution [CompleteSpace X] (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) :
    𝓕 (hasTemperateGrowth_schwartzConvolution u g).toTemperedDistribution =
      smulLeftCLM X ⇑(𝓕 g : 𝓢(E, ℂ)) (𝓕 u) := by
  ext φ
  simp only [fourier_apply, smulLeftCLM_apply_apply,
    Function.HasTemperateGrowth.toTemperedDistribution_apply, integral_smul_schwartzConvolution]
  rw [← fourier_fourier, ← fourier_pairing]
  congr 2
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply (𝓕 g).hasTemperateGrowth]

/-- The Fourier transform of the product `g • u` is the regularization of `𝓕 u` by `𝓕 g`. -/
theorem fourier_smulLeftCLM_schwartzMap [CompleteSpace X] (u : 𝓢'(E, X)) (g : 𝓢(E, ℂ)) :
    𝓕 (smulLeftCLM X ⇑g u) =
      (hasTemperateGrowth_schwartzConvolution (𝓕 u) (𝓕 g)).toTemperedDistribution := by
  ext φ
  simp only [fourier_apply, smulLeftCLM_apply_apply,
    Function.HasTemperateGrowth.toTemperedDistribution_apply, integral_smul_schwartzConvolution]
  rw [fourier_convolution, fourier_compCLMOfContinuousLinearEquiv, fourier_fourier]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth]

/-- **A single regularizing sequence.** Every tempered distribution `u` with values in a complex
Banach space is the limit, against every Schwartz test function, of one sequence of smooth
compactly supported functions: there are `fₙ ∈ C_c^∞(E, X)` with `∫ φ x • fₙ x dx → u φ` for every
`φ ∈ 𝓢(E, ℂ)`.

The sequence is `fₙ = η (Rₙ⁻¹ • ·) • (gₙ ∗ u)` for a bump function `η` equal to `1` near the
origin, scales `Rₙ = n + 1` and the reflections `gₙ` of the kernels `𝓕⁻ (η (Rₙ⁻¹ • ·))`, which
form an approximate identity. By `TemperedDistribution.integral_smul_schwartzConvolution`,
`∫ φ x • fₙ x dx` is `u` applied to the low-pass Fourier multiplier with symbol `η (Rₙ⁻¹ • ·)` of
the truncation `η (Rₙ⁻¹ • ·) • φ`, and these smoothed truncations converge to `φ` in `𝓢(E, ℂ)`
(`SchwartzMap.tendsto_fourierMultiplierCLM_comp_inv_smul_smulLeftCLM`). -/
theorem exists_seq_contDiff_hasCompactSupport_tendsto_integral_smul [CompleteSpace X]
    (u : 𝓢'(E, X)) :
    ∃ f : ℕ → E → X, (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
      ∀ φ : 𝓢(E, ℂ), Tendsto (fun n ↦ ∫ x, φ x • f n x) atTop (𝓝 (u φ)) := by
  let η : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hR0 (n : ℕ) : (n : ℝ) + 1 ≠ 0 := by positivity
  -- The reflection of the kernel `𝓕⁻ (η ((n + 1)⁻¹ • ·))` of the low-pass multiplier.
  let g (n : ℕ) : 𝓢(E, ℂ) := compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv (𝓕⁻ (η.lowPassSchwartz (hR0 n)))
  refine ⟨fun n x ↦ η (((n : ℝ) + 1)⁻¹ • x) • schwartzConvolution u (g n) x, fun n ↦ ⟨?_, ?_⟩,
    fun φ ↦ ?_⟩
  · exact (η.contDiff.comp (contDiff_const_smul _)).smul (contDiff_schwartzConvolution u (g n))
  · exact (η.hasCompactSupport.comp_smul (inv_ne_zero (hR0 n))).smul_right
  have hbdd (i : ℕ) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ i η x‖ ≤ B :=
    let ⟨B, _, hB⟩ := η.hasCompactSupport.exists_bound_iteratedFDeriv η.contDiff i
    ⟨B, hB i le_rfl⟩
  have hR : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine ((u.continuous.tendsto φ).comp
    (tendsto_fourierMultiplierCLM_comp_inv_smul_smulLeftCLM η.contDiff hbdd η.eventuallyEq_one
      η.contDiff hbdd η.eventuallyEq_one hR φ)).congr fun n ↦ ?_
  -- Pairing `fₙ` with `φ` applies `u` to the smoothed truncation of `φ`.
  have hηt : (⇑η).HasTemperateGrowth := η.hasCompactSupport.hasTemperateGrowth η.contDiff
  have hc : (fun x ↦ η (((n : ℝ) + 1)⁻¹ • x)).HasTemperateGrowth := by fun_prop
  have hrefl : compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv (g n) =
        𝓕⁻ (η.lowPassSchwartz (hR0 n)) := by
    ext x
    simp [g]
  rw [Function.comp_apply, ← ContDiffBump.coe_lowPassSchwartz η (hR0 n),
    fourierMultiplierCLM_eq_convolution, ← hrefl]
  refine (integral_smul_schwartzConvolution u (g n) _).symm.trans
    (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hc, smul_assoc]
  exact smul_comm _ _ _

/-! ### Tempered distributions on convolutions -/

/-- **A tempered distribution passes under a convolution.** For a tempered distribution `u` with
values in a complex Banach space and Schwartz functions `g` and `φ`, the value `u (g ⋆ φ)` is
`∫ φ x • u (g (· - x)) dx`. -/
theorem apply_convolution_eq_integral_smul [CompleteSpace X] (u : 𝓢'(E, X)) (g φ : 𝓢(E, ℂ)) :
    u (convolution (lsmul ℂ ℂ) g φ) = ∫ x, φ x • u (g.compSubConstCLM ℂ x) := by
  set gr := compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv g
  have hg : compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv gr
      = g := by ext x; simp [gr]
  have h (x : E) : g.compSubConstCLM ℂ x = reflectTranslateCLM ℂ x gr := by ext z; simp [gr]
  simp only [h, ← schwartzConvolution_apply]
  rw [integral_smul_schwartzConvolution, hg]

/-- **A continuous linear map passes under a convolution.** For a continuous linear map `T` from the
Schwartz space to a complex Banach space and Schwartz functions `g` and `φ`, the value `T (g ⋆ φ)`
is `∫ φ x • T (g (· - x)) dx`. -/
theorem _root_.LinearMap.apply_convolution_eq_integral_smul [CompleteSpace X]
    (T : 𝓢(E, ℂ) →ₗ[ℂ] X) (hT : Continuous T) (g φ : 𝓢(E, ℂ)) :
    T (convolution (lsmul ℂ ℂ) g φ) = ∫ x, φ x • T (g.compSubConstCLM ℂ x) := by
  obtain ⟨u, hu⟩ : ∃ u : 𝓢'(E, X), ∀ f, u f = T f :=
    ⟨toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) X ⟨T, hT⟩, fun f ↦ by
      rewrite [toPointwiseConvergenceCLM_apply]
      exact congrFun (ContinuousLinearMap.coe_mk' T hT) f⟩
  simpa only [hu] using TemperedDistribution.apply_convolution_eq_integral_smul u g φ

end TemperedDistribution

namespace TauCeti

open MeasureTheory ContinuousLinearMap

/-! ### Separately continuous bilinear maps on convolutions -/

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **A separately continuous bilinear map on convolutions.** Let the bilinear map `B` on Schwartz
functions, with values in a complex normed space, be continuous in each variable. For Schwartz
functions `g`, `g'`, `φ` and `φ'`, the norm of `B (g ⋆ φ) (g' ⋆ φ')` is at most the double integral
of `‖φ x‖ * ‖B (g (· - x)) (g' (· - y))‖ * ‖φ' y‖`. -/
theorem eNorm_apply_convolution_convolution_le
    {B : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ) →ₗ[ℂ] X} (hB₁ : ∀ f, Continuous fun h ↦ B h f)
    (hB₂ : ∀ f, Continuous (B f)) (g φ g' φ' : 𝓢(E, ℂ)) :
    ‖B (SchwartzMap.convolution (lsmul ℂ ℂ) g φ)
        (SchwartzMap.convolution (lsmul ℂ ℂ) g' φ')‖ₑ ≤
      ∫⁻ x, ∫⁻ y, ‖φ x‖ₑ *
        (‖B (g.compSubConstCLM ℂ x) (g'.compSubConstCLM ℂ y)‖ₑ * ‖φ' y‖ₑ) := by
  -- `X` need not be complete, so the integrals are taken in its completion.
  let ι : X →ₗᵢ[ℂ] UniformSpace.Completion X := UniformSpace.Completion.toComplₗᵢ
  have key (T : 𝓢(E, ℂ) →ₗ[ℂ] X) (hT : Continuous T) (a ψ : 𝓢(E, ℂ)) :
      ι (T (SchwartzMap.convolution (lsmul ℂ ℂ) a ψ)) =
        ∫ x, ψ x • ι (T (a.compSubConstCLM ℂ x)) :=
    (ι.toLinearMap ∘ₗ T).apply_convolution_eq_integral_smul (ι.continuous.comp hT) a ψ
  have hflip (f : 𝓢(E, ℂ)) : Continuous (B.flip f) :=
    (hB₁ f).congr fun h ↦ (LinearMap.flip_apply B h f).symm
  rw [← ι.eNorm_map, ← LinearMap.flip_apply B, key _ (hflip _)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  rw [LinearMap.flip_apply, key _ (hB₂ _), eNorm_smul, lintegral_const_mul' _ _ eNorm_ne_top]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [eNorm_smul, ι.eNorm_map, mul_comm]

end TauCeti
