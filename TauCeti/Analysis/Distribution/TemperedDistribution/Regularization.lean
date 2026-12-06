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
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Seminorm
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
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
as the norm of a jet of weighted derivatives with values in a Banach space, where the jets of the
translates of `gᵣ` have a Bochner integral, and Hahn–Banach factors each scalar functional of `u`
through the jet. The jet of the integral is computed from
`SchwartzMap.iteratedLineDerivOp_convolution`; the path of jets is continuous since translation
is continuous on Schwartz space (`SchwartzMap.continuous_compSubConstCLM`).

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

namespace TemperedDistribution

open MeasureTheory ContinuousLinearMap LineDeriv SchwartzMap
open scoped BoundedContinuousFunction

/-! ### Pairing a regularization with a test function

To pass `u` under the integral `∫ φ x • u (g (x - ·)) dx`, the finitely many seminorms bounding
`u` are realized as the norm of a jet: the derivatives of the orders in a finite set `S`, weighted
by `‖y‖ ^ k` and evaluated on tuples of orthonormal basis vectors, form a bounded continuous
function. The jets of the reflected translates of `g` are a continuous path of polynomial growth,
integrable against `φ`, which integrates to the jet of the convolution of `φ` with the reflection
of `g`. By Hahn–Banach each scalar functional of `u` factors through the jets, where it commutes
with the Bochner integral. -/

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

omit [FiniteDimensional ℝ E] in
/-- The weighted derivative `‖y‖ ^ k D^n f (y) v` is bounded by the seminorm `p_{k,n}(f)` times
`∏ l, ‖v l‖`. -/
private theorem norm_smul_iteratedFDeriv_apply_le (k n : ℕ) (v : Fin n → E) (f : 𝓢(E, ℂ))
    (y : E) :
    ‖‖y‖ ^ k • iteratedFDeriv ℝ n f y v‖ ≤ SchwartzMap.seminorm ℂ k n f * ∏ l, ‖v l‖ := by
  rw [norm_smul, norm_pow, norm_norm]
  calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n f y v‖
      ≤ ‖y‖ ^ k * (‖iteratedFDeriv ℝ n f y‖ * ∏ l, ‖v l‖) := by
        gcongr
        exact (iteratedFDeriv ℝ n f y).le_opNorm v
    _ = ‖y‖ ^ k * ‖iteratedFDeriv ℝ n f y‖ * ∏ l, ‖v l‖ := by ring
    _ ≤ SchwartzMap.seminorm ℂ k n f * ∏ l, ‖v l‖ := by
        gcongr
        exact le_seminorm ℂ k n f y

/-- The `n`-th derivative of a Schwartz function, evaluated on the vectors `v` and weighted by
`‖y‖ ^ k`, as a bounded continuous function. -/
private noncomputable def weightedDerivCLM (k n : ℕ) (v : Fin n → E) : 𝓢(E, ℂ) →L[ℂ] E →ᵇ ℂ :=
  mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ) (D := E) (E := ℂ) (G := E →ᵇ ℂ)
    (fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y ↦ ‖y‖ ^ k • iteratedFDeriv ℝ n f y v)
      ((continuous_norm.pow k).smul ((continuous_eval_const v).comp
        ((f.smooth ⊤).continuous_iteratedFDeriv (by simp))))
      (SchwartzMap.seminorm ℂ k n f * ∏ l, ‖v l‖) (norm_smul_iteratedFDeriv_apply_le k n v f))
    (fun f g ↦ by
      ext y : 1
      simp [iteratedFDeriv_add_apply (f.smooth n).contDiffAt (g.smooth n).contDiffAt, smul_add])
    (fun c f ↦ by
      ext y : 1
      simp only [iteratedFDeriv_const_smul_apply (f.smooth n).contDiffAt, FunLike.coe_smul,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup, RingHom.id_apply, smul_apply]
      exact smul_comm _ _ _)
    ⟨{(k, n)}, ∏ l, ‖v l‖, by positivity, fun f ↦ by
      rw [Finset.sup_singleton, schwartzSeminormFamily_apply]
      exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans_eq
        (mul_comm _ _)⟩

omit [FiniteDimensional ℝ E] in
private theorem weightedDerivCLM_apply (k n : ℕ) (v : Fin n → E) (f : 𝓢(E, ℂ)) (y : E) :
    weightedDerivCLM k n v f y = ‖y‖ ^ k • iteratedFDeriv ℝ n f y v :=
  -- Mathlib has no evaluation lemma for `SchwartzMap.mkCLMtoNormedSpace`; it evaluates by
  -- definition, as in Mathlib's own evaluation lemmas for maps built with it.
  (rfl)

/-- Indices of the jet of the orders in `S`: an order `(k, n) ∈ S` and a tuple of `n` indices of
orthonormal basis vectors. -/
private abbrev JetIndex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset (ℕ × ℕ)) :=
  Σ i : S, Fin (i : ℕ × ℕ).2 → Fin (Module.finrank ℝ E)

/-- The jet of the orders in `S`: the weighted derivatives `‖y‖ ^ k D^n f (y)` on tuples of
orthonormal basis vectors, for `(k, n) ∈ S`. -/
private noncomputable def jetCLM (S : Finset (ℕ × ℕ)) :
    𝓢(E, ℂ) →L[ℂ] (JetIndex E S → E →ᵇ ℂ) :=
  ContinuousLinearMap.pi fun ι ↦
    weightedDerivCLM ι.1.val.1 ι.1.val.2 fun l ↦ stdOrthonormalBasis ℝ E (ι.2 l)

private theorem jetCLM_apply (S : Finset (ℕ × ℕ)) (f : 𝓢(E, ℂ)) (ι : JetIndex E S) (y : E) :
    jetCLM S f ι y =
      ‖y‖ ^ ι.1.val.1 • iteratedFDeriv ℝ ι.1.val.2 f y fun l ↦ stdOrthonormalBasis ℝ E (ι.2 l) :=
  weightedDerivCLM_apply _ _ _ _ _

/-- Each component of the jet is bounded by the corresponding Schwartz seminorm. -/
private theorem norm_jetCLM_apply_le (S : Finset (ℕ × ℕ)) (f : 𝓢(E, ℂ)) (ι : JetIndex E S) :
    ‖jetCLM S f ι‖ ≤ SchwartzMap.seminorm ℂ ι.1.val.1 ι.1.val.2 f := by
  refine (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).2 fun y ↦ ?_
  rw [jetCLM_apply]
  simpa using norm_smul_iteratedFDeriv_apply_le ι.1.val.1 ι.1.val.2
    (fun l ↦ stdOrthonormalBasis ℝ E (ι.2 l)) f y

/-- Conversely, the seminorms of the orders in `S` are bounded by the norm of the jet. -/
private theorem seminorm_le_mul_norm_jetCLM {S : Finset (ℕ × ℕ)} {i : ℕ × ℕ} (hi : i ∈ S)
    (f : 𝓢(E, ℂ)) :
    SchwartzMap.seminorm ℂ i.1 i.2 f ≤
      Fintype.card (Fin i.2 → Fin (Module.finrank ℝ E)) * ‖jetCLM S f‖ := by
  refine seminorm_le_bound ℂ i.1 i.2 f (by positivity) fun y ↦ ?_
  calc ‖y‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 f y‖ = ‖‖y‖ ^ i.1 • iteratedFDeriv ℝ i.2 f y‖ := by
        rw [norm_smul, norm_pow, norm_norm]
    _ ≤ ∑ r : Fin i.2 → Fin (Module.finrank ℝ E),
          ‖(‖y‖ ^ i.1 • iteratedFDeriv ℝ i.2 f y) fun l ↦ stdOrthonormalBasis ℝ E (r l)‖ := by
        -- The lemma sums over the tuples with a classical `Fintype` instance.
        convert ContinuousMultilinearMap.opNorm_le_sum_norm_apply_orthonormalBasis
          (‖y‖ ^ i.1 • iteratedFDeriv ℝ i.2 f y) fun _ : Fin i.2 ↦ stdOrthonormalBasis ℝ E
    _ ≤ ∑ _r : Fin i.2 → Fin (Module.finrank ℝ E), ‖jetCLM S f‖ := by
        gcongr with r
        have h := (jetCLM S f ⟨⟨i, hi⟩, r⟩).norm_coe_le_norm y
        rw [jetCLM_apply] at h
        exact h.trans (norm_le_pi_norm (jetCLM S f) _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- A reflected translate of `g` is a translate of the reflection of `g`. -/
private theorem reflectTranslateCLM_eq_compSubConstCLM (x : E) (g : 𝓢(E, ℂ)) :
    reflectTranslateCLM ℂ x g =
      (compCLMOfContinuousLinearEquiv ℂ (.neg ℝ) g).compSubConstCLM ℂ x := by
  ext y
  simp [sub_eq_neg_add]

/-- The jets of the reflected translates of `g` grow polynomially in the translation. -/
private theorem norm_jetCLM_reflectTranslateCLM_le (S : Finset (ℕ × ℕ)) (g : 𝓢(E, ℂ)) (x : E) :
    ‖jetCLM S (reflectTranslateCLM ℂ x g)‖ ≤ ∑ i ∈ S, 2 ^ i.1 *
      (SchwartzMap.seminorm ℂ i.1 i.2 g + ‖x‖ ^ i.1 * SchwartzMap.seminorm ℂ 0 i.2 g) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ι ↦ ?_
  refine (norm_jetCLM_apply_le _ _ _).trans ((seminorm_reflectTranslateCLM_le x g _ _).trans ?_)
  exact Finset.single_le_sum (f := fun i : ℕ × ℕ ↦ 2 ^ i.1 *
    (SchwartzMap.seminorm ℂ i.1 i.2 g + ‖x‖ ^ i.1 * SchwartzMap.seminorm ℂ 0 i.2 g))
    (fun _ _ ↦ by positivity) ι.1.property

variable [MeasurableSpace E] [BorelSpace E]

/-- The jets of the reflected translates of `g` are integrable against a Schwartz function. -/
private theorem integrable_smul_jetCLM_reflectTranslateCLM (S : Finset (ℕ × ℕ)) (g φ : 𝓢(E, ℂ)) :
    Integrable fun x ↦ φ x • jetCLM S (reflectTranslateCLM ℂ x g) := by
  have hcont : Continuous fun x ↦ jetCLM S (reflectTranslateCLM ℂ x g) := by
    simp only [reflectTranslateCLM_eq_compSubConstCLM]
    exact (jetCLM S).continuous.comp (continuous_compSubConstCLM _)
  refine Integrable.mono' (g := fun x ↦ ∑ i ∈ S, 2 ^ i.1 *
      (SchwartzMap.seminorm ℂ i.1 i.2 g * ‖φ x‖ +
        SchwartzMap.seminorm ℂ 0 i.2 g * (‖x‖ ^ i.1 * ‖φ x‖))) ?_
    (φ.continuous.smul hcont).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  · refine integrable_finsetSum _ fun i _ ↦ (Integrable.add ?_ ?_).const_mul _
    · exact φ.integrable.norm.const_mul _
    · exact (φ.integrable_pow_mul volume i.1).const_mul _
  · rw [norm_smul, mul_comm]
    refine (mul_le_mul_of_nonneg_right (norm_jetCLM_reflectTranslateCLM_le S g x)
      (norm_nonneg _)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Integrating the derivatives of the translates `h (· - x)` against `φ` gives the derivative of
the convolution `h ⋆ φ`. -/
private theorem integral_smul_iteratedFDeriv_compSubConstCLM_apply (h φ : 𝓢(E, ℂ)) {n : ℕ}
    (v : Fin n → E) (y : E) :
    ∫ x, φ x • iteratedFDeriv ℝ n (h.compSubConstCLM ℂ x) y v =
      iteratedFDeriv ℝ n (convolution (lsmul ℂ ℂ) h φ) y v := by
  have hD (x : E) : iteratedFDeriv ℝ n (h.compSubConstCLM ℂ x) y =
      iteratedFDeriv ℝ n h (y - x) := by
    rw [show ⇑(h.compSubConstCLM ℂ x) = fun z ↦ h (z - x) from
      funext (compSubConstCLM_apply h x), iteratedFDeriv_comp_sub]
  rw [← iteratedLineDerivOp_eq_iteratedFDeriv, iteratedLineDerivOp_convolution, convolution_apply,
    convolution_def, ← integral_sub_left_eq_self _ volume y]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [hD, iteratedLineDerivOp_eq_iteratedFDeriv, mul_comm]

/-- The path of jets of the reflected translates of `g` integrates, against `φ`, to the jet of the
convolution of the reflection of `g` with `φ`. -/
private theorem integral_smul_jetCLM_reflectTranslateCLM (S : Finset (ℕ × ℕ)) (g φ : 𝓢(E, ℂ)) :
    ∫ x, φ x • jetCLM S (reflectTranslateCLM ℂ x g) = jetCLM S
      (convolution (lsmul ℂ ℂ) (compCLMOfContinuousLinearEquiv ℂ (.neg ℝ) g) φ) := by
  funext ι
  ext y : 1
  have hL := ((BoundedContinuousFunction.evalCLM ℂ y).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : JetIndex E S ↦ E →ᵇ ℂ) ι)).integral_comp_comm
    (integrable_smul_jetCLM_reflectTranslateCLM S g φ)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    BoundedContinuousFunction.evalCLM_apply] at hL
  rw [← hL, jetCLM_apply, ← integral_smul_iteratedFDeriv_compSubConstCLM_apply, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, FunLike.coe_smul, jetCLM_apply, reflectTranslateCLM_eq_compSubConstCLM]
  exact smul_comm _ _ _

/-- **Pairing a regularization with a test function.** For a tempered distribution `u`, a
Schwartz kernel `g` and a Schwartz test function `φ`, integrating the convolution `g ∗ u` against
`φ` is applying `u` to the convolution of the reflected kernel `gᵣ = g (- ·)` with `φ`:

`∫ φ x • (g ∗ u) (x) dx = u (gᵣ ⋆ φ)`.

In other words the tempered distribution of the smooth function `g ∗ u` of temperate growth
(`Function.HasTemperateGrowth.toTemperedDistribution`) is `φ ↦ u (gᵣ ⋆ φ)`. -/
theorem integral_smul_schwartzConvolution [CompleteSpace X] (u : 𝓢'(E, X)) (g φ : 𝓢(E, ℂ)) :
    ∫ x, φ x • schwartzConvolution u g x =
      u (convolution (lsmul ℂ ℂ) (compCLMOfContinuousLinearEquiv ℂ (.neg ℝ) g) φ) := by
  obtain ⟨S, c, hc, hu⟩ := u.exists_norm_le_sum_seminorm
  set C := c * ∑ i ∈ S, (Fintype.card (Fin i.2 → Fin (Module.finrank ℝ E)) : ℝ)
  -- `u` is bounded by the norm of the jet of the orders in `S`.
  have hJ (f : 𝓢(E, ℂ)) : ‖u f‖ ≤ C * ‖jetCLM S f‖ := by
    refine (hu f).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    gcongr with i hi
    exact seminorm_le_mul_norm_jetCLM hi f
  have hint : Integrable fun x ↦ φ x • schwartzConvolution u g x :=
    (bilinLeftCLM (lsmul ℂ ℂ) (hasTemperateGrowth_schwartzConvolution u g) φ).integrable.congr
      (ae_of_all _ fun x ↦ by simp [bilinLeftCLM_apply])
  -- Scalarize, and factor each functional of `u` through the jet by Hahn–Banach.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_
  obtain ⟨L, hL, -⟩ := LinearMap.exists_comp_eq_of_norm_le
    ((ℓ : X →L[ℂ] ℂ).toLinearMap ∘ₗ (u : 𝓢(E, ℂ) →L[ℂ] X).toLinearMap) (jetCLM S).toLinearMap
    (C := ‖ℓ‖ * C) (by positivity) fun f ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      exact (ℓ.le_opNorm _).trans (by rw [mul_assoc]; gcongr; exact hJ f)
  have hLu (f : 𝓢(E, ℂ)) : L (jetCLM S f) = ℓ (u f) := LinearMap.congr_fun hL f
  rw [← ℓ.integral_comp_comm hint, ← hLu, ← integral_smul_jetCLM_reflectTranslateCLM,
    ← L.integral_comp_comm (integrable_smul_jetCLM_reflectTranslateCLM S g φ)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [schwartzConvolution_apply, hLu]

end TemperedDistribution
