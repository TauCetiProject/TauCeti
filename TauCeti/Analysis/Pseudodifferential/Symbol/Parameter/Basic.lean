/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Strongly parameter-dependent symbols

The resolvent `(A - z)⁻¹` of an elliptic differential operator `A` of order `2` is approximated by
a pseudodifferential operator whose symbol depends on the spectral parameter `z`. Integrating such
a family along a contour around the spectrum gives the complex powers of `A`, so the symbol
estimates have to be uniform in `z`, with `z` counting as two frequency orders: for the Euclidean
Laplacian, the resolvent symbol `(‖ξ‖² - z)⁻¹` is homogeneous of degree `-2` under
`(ξ, z) ↦ (t ξ, t² z)`.

For an open set `Λ ⊆ ℂ` of spectral parameters, `TauCeti.ParameterSymbol n Λ V W m` is the class
of smooth maps `a((x, ξ), z)` on `ℝⁿ × ℝⁿ × Λ` with values in `V →L[ℂ] W` satisfying

`‖∂ₓ^α ∂_ξ^β ∂_z^γ a((x, ξ), z)‖ ≤ C (1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)) ^ (m - |β| - 2 |γ|)`

for `x` in a compact set, all `ξ` and all `z ∈ Λ`, the `z`-derivatives being real derivatives.
The estimates are stated as one bound for each `k` on the full `k`-th derivative, taken in the
directions dilated by `TauCeti.parameterDilation` (`TauCeti.parameterIteratedFDeriv`). A closed
sector of spectral parameters, as used for contour integrals, lies in a slightly larger open one.

## Main results

* `TauCeti.parameterWeight_rpow_le_one_add_norm_sq_rpow`,
  `TauCeti.parameterWeight_rpow_le_one_add_sqrt_rpow`,
  `TauCeti.parameterWeight_rpow_le_mul_one_add_norm_sq_rpow`: the weight dominates
  `⟨ξ⟩ = (1 + ‖ξ‖²) ^ (1 / 2)` and `1 + ‖z‖ ^ (1 / 2)`, and at a fixed spectral parameter it is at
  most a multiple of `⟨ξ⟩`;
* `TauCeti.parameterWeight_add_le`, `TauCeti.parameterWeight_rpow_le_mul_parameterWeight_add_rpow`:
  shifting the spectral parameter by `u` changes the weight by at most the factor
  `1 + ‖u‖ ^ (1 / 2)`;
* `TauCeti.ParameterSymbol.inclusion`: the order inclusions, and the complex vector space
  structure of each class;
* `TauCeti.ParameterSymbol.comp`: the pointwise composition of symbols of orders `m'` and `m` has
  order `m' + m`;
* `TauCeti.ParameterSymbol.map`: the image under a continuous linear map of the coefficient spaces
  keeps the order;
* `TauCeti.ParameterSymbol.ofSpatial`: a smooth function of the position alone has order `0`;
* `TauCeti.ParameterSymbol.ofQuasiHomogeneous`: a smooth function on `ℝⁿ × ℝⁿ × ℂ` that is
  quasi-homogeneous of degree `m`, `f((x, t ξ), t² z) = t ^ m f((x, ξ), z)` for `t > 0`, is a
  symbol of order `m`; for instance the spectral parameter `z • id` has order `2`
  (`TauCeti.ParameterSymbol.spectralParameter`).

Spatial and frequency derivatives are in
`TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Deriv`, smoothing symbols in
`TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Smoothing`, parameter-ellipticity and
uniform inverse estimates in `TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Elliptic`, and
the shifted Laplacian `s - Δ - z` in
`TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.ShiftedLaplacian`.

## Implementation notes

The estimates are proved at one point `p = ((x, ξ), z)` at a time. Pulling a function back along
`v ↦ p + parameterDilation n t v`, with `t` the weight at `p`, turns the dilated derivatives at
`p` into ordinary iterated derivatives at `0`
(`TauCeti.parameterIteratedFDeriv_eq_iteratedFDeriv_comp`), where the uniform Leibniz bound
`TauCeti.exists_norm_iteratedFDeriv_bilinear_le` applies
(`TauCeti.exists_norm_parameterIteratedFDeriv_bilinear_le`).

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §9.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace TauCeti

variable {n : ℕ}

/-! ### The weight and the dilations -/

/-- The weight `1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)` of a frequency `ξ` and a spectral parameter `z`. A
spectral parameter counts as two frequency orders: `parameterWeight ξ z - 1` is positively
homogeneous of degree one under `(ξ, z) ↦ (t ξ, t² z)`. -/
def parameterWeight (ξ : CoordinateSpace n) (z : ℂ) : ℝ :=
  1 + ‖ξ‖ + Real.sqrt ‖z‖

theorem parameterWeight_def (ξ : CoordinateSpace n) (z : ℂ) :
    parameterWeight ξ z = 1 + ‖ξ‖ + Real.sqrt ‖z‖ :=
  (rfl)

theorem one_le_parameterWeight (ξ : CoordinateSpace n) (z : ℂ) : 1 ≤ parameterWeight ξ z := by
  have := Real.sqrt_nonneg ‖z‖
  have := norm_nonneg ξ
  unfold parameterWeight
  linarith

theorem parameterWeight_pos (ξ : CoordinateSpace n) (z : ℂ) : 0 < parameterWeight ξ z :=
  one_pos.trans_le (one_le_parameterWeight ξ z)

theorem norm_le_parameterWeight (ξ : CoordinateSpace n) (z : ℂ) : ‖ξ‖ ≤ parameterWeight ξ z := by
  have := Real.sqrt_nonneg ‖z‖
  unfold parameterWeight
  linarith

theorem norm_le_parameterWeight_sq (ξ : CoordinateSpace n) (z : ℂ) :
    ‖z‖ ≤ parameterWeight ξ z ^ 2 := by
  have h : Real.sqrt ‖z‖ ≤ parameterWeight ξ z := by
    have := norm_nonneg ξ
    unfold parameterWeight
    linarith
  calc ‖z‖ = Real.sqrt ‖z‖ ^ 2 := (Real.sq_sqrt (norm_nonneg z)).symm
    _ ≤ parameterWeight ξ z ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- `⟨ξ⟩² = 1 + ‖ξ‖²` is at most the square of the parameter weight. -/
theorem one_add_norm_sq_le_parameterWeight_sq (ξ : CoordinateSpace n) (z : ℂ) :
    1 + ‖ξ‖ ^ 2 ≤ parameterWeight ξ z ^ 2 := by
  have := Real.sqrt_nonneg ‖z‖
  have := norm_nonneg ξ
  rw [parameterWeight_def]
  nlinarith

/-- For a nonpositive exponent the parameter weight is dominated by the frequency weight:
`w ^ r ≤ ⟨ξ⟩ ^ r`. -/
theorem parameterWeight_rpow_le_one_add_norm_sq_rpow (ξ : CoordinateSpace n) (z : ℂ) {r : ℝ}
    (hr : r ≤ 0) : parameterWeight ξ z ^ r ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2) := by
  calc parameterWeight ξ z ^ r = (parameterWeight ξ z ^ 2) ^ (r / 2) :=
        (Real.sq_rpow_div_two (parameterWeight_pos ξ z).le r).symm
    _ ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (one_add_norm_sq_le_parameterWeight_sq ξ z)
          (by linarith)

/-- For a nonpositive exponent the parameter weight is dominated by the weight of the spectral
parameter: `w ^ r ≤ (1 + ‖z‖ ^ (1 / 2)) ^ r`. -/
theorem parameterWeight_rpow_le_one_add_sqrt_rpow (ξ : CoordinateSpace n) (z : ℂ) {r : ℝ}
    (hr : r ≤ 0) : parameterWeight ξ z ^ r ≤ (1 + Real.sqrt ‖z‖) ^ r := by
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hr
  rw [parameterWeight_def]
  linarith [norm_nonneg ξ]

/-- At a fixed spectral parameter `z` the parameter weight is comparable to the frequency weight:
`w ^ r ≤ (3 (1 + ‖z‖)) ^ (|r| / 2) ⟨ξ⟩ ^ r` for every real `r`. -/
theorem parameterWeight_rpow_le_mul_one_add_norm_sq_rpow (ξ : CoordinateSpace n) (z : ℂ)
    (r : ℝ) :
    parameterWeight ξ z ^ r ≤ (3 * (1 + ‖z‖)) ^ (|r| / 2) * (1 + ‖ξ‖ ^ 2) ^ (r / 2) := by
  have hz : 1 ≤ 3 * (1 + ‖z‖) := by linarith [norm_nonneg z]
  rcases le_total r 0 with hr | hr
  · exact (parameterWeight_rpow_le_one_add_norm_sq_rpow ξ z hr).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hz (by positivity)))
  · have hsq : parameterWeight ξ z ^ 2 ≤ 3 * (1 + ‖z‖) * (1 + ‖ξ‖ ^ 2) := by
      have := Real.sq_sqrt (norm_nonneg z)
      have := Real.sqrt_nonneg ‖z‖
      rw [parameterWeight_def]
      nlinarith [sq_nonneg (1 - ‖ξ‖), sq_nonneg (1 - Real.sqrt ‖z‖),
        sq_nonneg (‖ξ‖ - Real.sqrt ‖z‖), norm_nonneg ξ, mul_nonneg (norm_nonneg z)
          (sq_nonneg ‖ξ‖)]
    calc parameterWeight ξ z ^ r = (parameterWeight ξ z ^ 2) ^ (r / 2) :=
          (Real.sq_rpow_div_two (parameterWeight_pos ξ z).le r).symm
      _ ≤ (3 * (1 + ‖z‖) * (1 + ‖ξ‖ ^ 2)) ^ (r / 2) :=
          Real.rpow_le_rpow (by positivity) hsq (by linarith)
      _ = _ := by rw [abs_of_nonneg hr, Real.mul_rpow (by positivity) (by positivity)]

/-- Shifting the spectral parameter by `u` enlarges the parameter weight by at most the factor
`1 + ‖u‖ ^ (1 / 2)`. -/
theorem parameterWeight_add_le (ξ : CoordinateSpace n) (z u : ℂ) :
    parameterWeight ξ (z + u) ≤ (1 + Real.sqrt ‖u‖) * parameterWeight ξ z := by
  have hsq : Real.sqrt ‖z + u‖ ≤ Real.sqrt ‖z‖ + Real.sqrt ‖u‖ := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_add_le z u, Real.sq_sqrt (norm_nonneg z), Real.sq_sqrt (norm_nonneg u),
      mul_nonneg (Real.sqrt_nonneg ‖z‖) (Real.sqrt_nonneg ‖u‖)]
  have := Real.sqrt_nonneg ‖u‖
  have := Real.sqrt_nonneg ‖z‖
  rw [parameterWeight_def, parameterWeight_def]
  nlinarith [norm_nonneg ξ]

/-- For a nonpositive exponent `r`, shifting the spectral parameter by `u` changes the power
`w ^ r` of the parameter weight by at most the factor `(1 + ‖u‖ ^ (1 / 2)) ^ (-r)`. -/
theorem parameterWeight_rpow_le_mul_parameterWeight_add_rpow (ξ : CoordinateSpace n) (z u : ℂ)
    {r : ℝ} (hr : r ≤ 0) :
    parameterWeight ξ z ^ r ≤ (1 + Real.sqrt ‖u‖) ^ (-r) * parameterWeight ξ (z + u) ^ r := by
  have hk : 0 < 1 + Real.sqrt ‖u‖ := by positivity
  calc parameterWeight ξ z ^ r
      = (1 + Real.sqrt ‖u‖) ^ (-r) * ((1 + Real.sqrt ‖u‖) * parameterWeight ξ z) ^ r := by
        rw [Real.mul_rpow hk.le (parameterWeight_pos ξ z).le, ← mul_assoc, ← Real.rpow_add hk,
          neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (1 + Real.sqrt ‖u‖) ^ (-r) * parameterWeight ξ (z + u) ^ r :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (parameterWeight_pos ξ _)
          (parameterWeight_add_le ξ z u) hr) (by positivity)

variable (n) in
/-- The anisotropic dilation `((y, η), μ) ↦ ((y, t η), t² μ)` of the position, frequency and
spectral parameter directions. -/
def parameterDilation (t : ℝ) :
    (CoordinateSpace n × CoordinateSpace n) × ℂ →L[ℝ] (CoordinateSpace n × CoordinateSpace n) × ℂ :=
  ((ContinuousLinearMap.id ℝ (CoordinateSpace n)).prodMap
    (t • ContinuousLinearMap.id ℝ (CoordinateSpace n))).prodMap
    ((t ^ 2) • ContinuousLinearMap.id ℝ ℂ)

@[simp]
theorem parameterDilation_apply (t : ℝ) (v : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    parameterDilation n t v = ((v.1.1, t • v.1.2), (t ^ 2) • v.2) := (rfl)

/-- The `k`-th derivative of `f` at `p = ((x, ξ), z)`, taken in the directions dilated by
`parameterDilation n (parameterWeight ξ z)`: a frequency direction is scaled by the weight and the
spectral parameter direction by its square. A bound `C * parameterWeight ξ z ^ m` on its norm
amounts to the estimates `‖∂ₓ^α ∂_ξ^β ∂_z^γ f‖ ≤ C' * parameterWeight ξ z ^ (m - |β| - 2 |γ|)` for
`|α| + |β| + |γ| = k`, with real derivatives `∂_z` in the spectral parameter. -/
def parameterIteratedFDeriv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ)
    (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => (CoordinateSpace n × CoordinateSpace n) × ℂ) A :=
  (iteratedFDeriv ℝ k f p).compContinuousLinearMap fun _ =>
    parameterDilation n (parameterWeight p.1.2 p.2)

/-- The dilated derivative evaluated on directions `v`: the ordinary derivative evaluated on the
dilated directions. -/
theorem parameterIteratedFDeriv_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (k : ℕ) (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ)
    (v : Fin k → (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    parameterIteratedFDeriv k f p v =
      iteratedFDeriv ℝ k f p fun i => parameterDilation n (parameterWeight p.1.2 p.2) (v i) := by
  simp only [parameterIteratedFDeriv, ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- The dilated derivative of order `0` is the value of the function. -/
@[simp]
theorem parameterIteratedFDeriv_zero_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ)
    (v : Fin 0 → (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    parameterIteratedFDeriv 0 f p v = f p := by
  simp [parameterIteratedFDeriv_apply]

/-! ### Estimates

The estimates below are proved at one point `p` at a time, by pulling the function back along the
affine map `v ↦ p + parameterDilation n t v` with `t` the weight at `p`. This turns the dilated
derivatives at `p` into ordinary iterated derivatives at `0`, to which the Leibniz rule applies. -/

section Estimates

variable {A X Y Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- For `t ≠ 0`, the dilation is a linear equivalence, with inverse the dilation by `t⁻¹`. -/
private def dilationEquiv (t : ℝ) (ht : t ≠ 0) :
    ((CoordinateSpace n × CoordinateSpace n) × ℂ) ≃L[ℝ]
      ((CoordinateSpace n × CoordinateSpace n) × ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (parameterDilation n t) (parameterDilation n t⁻¹)
    (ContinuousLinearMap.ext fun v => by simp [smul_smul, ht])
    (ContinuousLinearMap.ext fun v => by simp [smul_smul, ht])

private theorem iteratedFDeriv_comp_dilation (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) {t : ℝ} (ht : t ≠ 0) (k : ℕ) :
    iteratedFDeriv ℝ k (fun v => f (p + parameterDilation n t v)) 0 =
      (iteratedFDeriv ℝ k f p).compContinuousLinearMap fun _ => parameterDilation n t := by
  have h := (dilationEquiv t ht).iteratedFDeriv_comp_right (fun u => f (p + u)) 0 k
  rw [map_zero, iteratedFDeriv_comp_add_left, add_zero] at h
  exact h

/-- The dilated derivative at `p` is the ordinary derivative at `0` of the pullback along
`v ↦ p + parameterDilation n t v`, `t` the weight at `p`. -/
theorem parameterIteratedFDeriv_eq_iteratedFDeriv_comp
    (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) (k : ℕ) :
    parameterIteratedFDeriv k f p = iteratedFDeriv ℝ k
      (fun v => f (p + parameterDilation n (parameterWeight p.1.2 p.2) v)) 0 :=
  (iteratedFDeriv_comp_dilation f p (parameterWeight_pos _ _).ne' k).symm

/-- The dilated derivative of order `0` has the norm of the value of the function. -/
@[simp]
theorem norm_parameterIteratedFDeriv_zero (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    ‖parameterIteratedFDeriv 0 f p‖ = ‖f p‖ := by
  simp [parameterIteratedFDeriv_eq_iteratedFDeriv_comp, Prod.mk_zero_zero]

/-- The dilated derivatives at `p` only depend on the function near `p`. -/
theorem parameterIteratedFDeriv_congr {f g : (CoordinateSpace n × CoordinateSpace n) × ℂ → A}
    {p : (CoordinateSpace n × CoordinateSpace n) × ℂ} (h : f =ᶠ[𝓝 p] g) (k : ℕ) :
    parameterIteratedFDeriv k f p = parameterIteratedFDeriv k g p := by
  unfold parameterIteratedFDeriv
  rw [(h.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]

/-- The dilated derivatives of a function vanishing near `p` vanish at `p`. -/
theorem parameterIteratedFDeriv_eq_zero_of_eventuallyEq_zero
    {f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A}
    {p : (CoordinateSpace n × CoordinateSpace n) × ℂ} (h : f =ᶠ[𝓝 p] 0) (k : ℕ) :
    parameterIteratedFDeriv k f p = 0 := by
  rw [parameterIteratedFDeriv_congr h, parameterIteratedFDeriv_eq_iteratedFDeriv_comp]
  simp

/-- The dilated derivatives of a finite sum of functions smooth at `p` are the sums of their
dilated derivatives. -/
theorem parameterIteratedFDeriv_sum {ι : Type*} {s : Finset ι}
    {f : ι → (CoordinateSpace n × CoordinateSpace n) × ℂ → A}
    {p : (CoordinateSpace n × CoordinateSpace n) × ℂ} {k : ℕ}
    (hf : ∀ j ∈ s, ContDiffAt ℝ k (f j) p) :
    parameterIteratedFDeriv k (fun q => ∑ j ∈ s, f j q) p =
      ∑ j ∈ s, parameterIteratedFDeriv k (f j) p := by
  ext v
  simp [parameterIteratedFDeriv_apply, iteratedFDeriv_fun_sum_apply hf]

/-- The dilated derivatives of a difference of functions smooth at `p` are the differences of their
dilated derivatives. -/
theorem parameterIteratedFDeriv_sub {f g : (CoordinateSpace n × CoordinateSpace n) × ℂ → A}
    {p : (CoordinateSpace n × CoordinateSpace n) × ℂ} {k : ℕ} (hf : ContDiffAt ℝ k f p)
    (hg : ContDiffAt ℝ k g p) :
    parameterIteratedFDeriv k (fun q => f q - g q) p =
      parameterIteratedFDeriv k f p - parameterIteratedFDeriv k g p := by
  ext v
  simp [parameterIteratedFDeriv_apply, fun_iteratedFDeriv_sub_apply hf hg]

/-- `TauCeti.parameterIteratedFDeriv_eq_iteratedFDeriv_comp` at a point given by its position,
frequency and spectral parameter. -/
theorem parameterIteratedFDeriv_mk_eq
    (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A) (x ξ : CoordinateSpace n) (z : ℂ)
    (k : ℕ) : parameterIteratedFDeriv k f ((x, ξ), z) = iteratedFDeriv ℝ k
      (fun v => f (((x, ξ), z) + parameterDilation n (parameterWeight ξ z) v)) 0 :=
  parameterIteratedFDeriv_eq_iteratedFDeriv_comp f _ k

/-- The pullback of a function smooth on `univ ×ˢ Λ` is smooth on an open neighbourhood of `0`. -/
theorem contDiffOn_comp_parameterDilation {Λ : Set ℂ} (hΛ : IsOpen Λ)
    {f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Λ))
    {p : (CoordinateSpace n × CoordinateSpace n) × ℂ} (hp : p.2 ∈ Λ) (t : ℝ) :
    IsOpen ((fun v => p + parameterDilation n t v) ⁻¹' (univ ×ˢ Λ)) ∧
      (0 : (CoordinateSpace n × CoordinateSpace n) × ℂ) ∈
        (fun v => p + parameterDilation n t v) ⁻¹' (univ ×ˢ Λ) ∧
      ContDiffOn ℝ ∞ (fun v => f (p + parameterDilation n t v))
        ((fun v => p + parameterDilation n t v) ⁻¹' (univ ×ˢ Λ)) := by
  refine ⟨(isOpen_univ.prod hΛ).preimage (by fun_prop), by simpa using hp, ?_⟩
  exact hf.comp (contDiff_const.add (parameterDilation n t).contDiff).contDiffOn
    (mapsTo_preimage _ _)

/-- **Leibniz rule** for dilated derivatives: at a point `p` with `p.2 ∈ Λ`, if the dilated
derivatives of order at most `k` of `f` and `g`, smooth on `univ ×ˢ Λ`, are bounded by `C` and `D`,
those of `B (f ·) (g ·)` are bounded by `E * (C * D)`, with `E` depending only on `B` and `k`. -/
theorem exists_norm_parameterIteratedFDeriv_bilinear_le (B : X →L[ℝ] Y →L[ℝ] Z) (k : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {Λ : Set ℂ}, IsOpen Λ →
      ∀ (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → X)
        (g : (CoordinateSpace n × CoordinateSpace n) × ℂ → Y),
      ContDiffOn ℝ ∞ f (univ ×ˢ Λ) → ContDiffOn ℝ ∞ g (univ ×ˢ Λ) →
      ∀ p : (CoordinateSpace n × CoordinateSpace n) × ℂ, p.2 ∈ Λ → ∀ C D : ℝ,
      (∀ i ≤ k, ‖parameterIteratedFDeriv i f p‖ ≤ C) →
      (∀ i ≤ k, ‖parameterIteratedFDeriv i g p‖ ≤ D) →
      ∀ j ≤ k, ‖parameterIteratedFDeriv j (fun q => B (f q) (g q)) p‖ ≤ E * (C * D) := by
  obtain ⟨E, hE, hB⟩ := exists_norm_iteratedFDeriv_bilinear_le
    ((CoordinateSpace n × CoordinateSpace n) × ℂ) B k
  refine ⟨E, hE, fun hΛ f g hf hg p hp C D hC hD j hj => ?_⟩
  obtain ⟨hU, h0, hfT⟩ := contDiffOn_comp_parameterDilation hΛ hf hp (parameterWeight p.1.2 p.2)
  obtain ⟨-, -, hgT⟩ := contDiffOn_comp_parameterDilation hΛ hg hp (parameterWeight p.1.2 p.2)
  have hk : ((k : ℕ∞ω)) ≤ ∞ := by exact_mod_cast le_top
  rw [parameterIteratedFDeriv_eq_iteratedFDeriv_comp]
  refine hB _ _ _ 0 hU h0 (hfT.of_le hk) (hgT.of_le hk) C D (fun i hi => ?_) (fun i hi => ?_) j hj
  · rw [← parameterIteratedFDeriv_eq_iteratedFDeriv_comp]
    exact hC i hi
  · rw [← parameterIteratedFDeriv_eq_iteratedFDeriv_comp]
    exact hD i hi

/-- The estimates of order `m` for a function of positions, frequencies and spectral parameters in
`Λ`: on every compact set of positions, `‖parameterIteratedFDeriv k f ((x, ξ), z)‖` is at most a
constant times `parameterWeight ξ z ^ m`. -/
private def Bounds (Λ : Set ℂ) (m : ℝ) (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A) :
    Prop :=
  ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ∀ z ∈ Λ,
    ‖parameterIteratedFDeriv k f ((x, ξ), z)‖ ≤ C * parameterWeight ξ z ^ m

variable {Λ : Set ℂ} {m m' : ℝ} {f : (CoordinateSpace n × CoordinateSpace n) × ℂ → A}

private theorem Bounds.mono (h : Bounds Λ m f) (hm : m ≤ m') : Bounds Λ m' f := fun K hK k => by
  obtain ⟨C, hC, hf⟩ := h K hK k
  exact ⟨C, hC, fun x hx ξ z hz => (hf x hx ξ z hz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_parameterWeight ξ z) hm) hC)⟩

private theorem Bounds.congr {g : (CoordinateSpace n × CoordinateSpace n) × ℂ → A}
    (h : Bounds Λ m g) (hfg : ∀ p : (CoordinateSpace n × CoordinateSpace n) × ℂ, p.2 ∈ Λ →
      f =ᶠ[𝓝 p] g) : Bounds Λ m f := fun K hK k => by
  obtain ⟨C, hC, hg⟩ := h K hK k
  refine ⟨C, hC, fun x hx ξ z hz => ?_⟩
  rw [parameterIteratedFDeriv_congr (hfg _ hz)]
  exact hg x hx ξ z hz

private theorem Bounds.add (hΛ : IsOpen Λ) {g : (CoordinateSpace n × CoordinateSpace n) × ℂ → A}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Λ)) (hg : ContDiffOn ℝ ∞ g (univ ×ˢ Λ)) (hbf : Bounds Λ m f)
    (hbg : Bounds Λ m g) : Bounds Λ m (fun p => f p + g p) := fun K hK k => by
  obtain ⟨C, hC, hf'⟩ := hbf K hK k
  obtain ⟨D, hD, hg'⟩ := hbg K hK k
  refine ⟨C + D, add_nonneg hC hD, fun x hx ξ z hz => ?_⟩
  obtain ⟨hU, h0, hfT⟩ := contDiffOn_comp_parameterDilation hΛ hf (p := ((x, ξ), z)) hz
    (parameterWeight ξ z)
  obtain ⟨-, -, hgT⟩ := contDiffOn_comp_parameterDilation hΛ hg (p := ((x, ξ), z)) hz
    (parameterWeight ξ z)
  have h₁ := hf' x hx ξ z hz
  have h₂ := hg' x hx ξ z hz
  rw [parameterIteratedFDeriv_mk_eq] at h₁ h₂ ⊢
  have key : iteratedFDeriv ℝ k
      (fun v => f (((x, ξ), z) + parameterDilation n (parameterWeight ξ z) v) +
        g (((x, ξ), z) + parameterDilation n (parameterWeight ξ z) v)) 0 = _ + _ :=
    iteratedFDeriv_add_apply (((hfT 0 h0).contDiffAt (hU.mem_nhds h0)).of_le
      (by exact_mod_cast le_top)) (((hgT 0 h0).contDiffAt (hU.mem_nhds h0)).of_le
      (by exact_mod_cast le_top))
  rw [key]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- Composition with a fixed continuous linear map keeps the order. -/
private theorem Bounds.comp_left (hΛ : IsOpen Λ) {A' : Type*} [NormedAddCommGroup A']
    [NormedSpace ℝ A'] (L : A →L[ℝ] A') (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Λ)) (hb : Bounds Λ m f) :
    Bounds Λ m (fun p => L (f p)) := fun K hK k => by
  obtain ⟨C, hC, hf'⟩ := hb K hK k
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg L) hC, fun x hx ξ z hz => ?_⟩
  obtain ⟨hU, h0, hfT⟩ := contDiffOn_comp_parameterDilation hΛ hf (p := ((x, ξ), z)) hz
    (parameterWeight ξ z)
  have := hf' x hx ξ z hz
  rw [parameterIteratedFDeriv_eq_iteratedFDeriv_comp] at *
  refine (L.norm_iteratedFDeriv_comp_left ((hfT 0 h0).contDiffAt (hU.mem_nhds h0))
    (by exact_mod_cast le_top)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left this (norm_nonneg L)

/-- A smooth function of the position alone has order `0`: the dilations do not scale the position
directions, so its dilated derivatives are its ordinary derivatives in the position. -/
private theorem bounds_comp_fst_fst {g : CoordinateSpace n → A} (hg : ContDiff ℝ ∞ g) :
    Bounds Λ 0 (fun p : (CoordinateSpace n × CoordinateSpace n) × ℂ => g p.1.1) :=
  fun K hK k => by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx ξ z _ => ?_⟩
  set L : (CoordinateSpace n × CoordinateSpace n) × ℂ →L[ℝ] CoordinateSpace n :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v => by
    simpa [L] using (norm_fst_le v.1).trans (norm_fst_le v)
  have hfun : (fun v => g (((x, ξ), z) + parameterDilation n (parameterWeight ξ z) v).1.1) =
      (fun y => g (x + y)) ∘ L := by
    funext v
    simp [L]
  rw [parameterIteratedFDeriv_eq_iteratedFDeriv_comp, Real.rpow_zero, mul_one, hfun,
    L.iteratedFDeriv_comp_right (f := fun y => g (x + y))
      (hg.comp (contDiff_const.add contDiff_id)) 0 (by exact_mod_cast le_top), map_zero,
    iteratedFDeriv_comp_add_left, add_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ k g x‖ * ∏ _ : Fin k, ‖L‖ ≤ ‖iteratedFDeriv ℝ k g x‖ * 1 :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL) (norm_nonneg _)
    _ ≤ max C 0 := by
        rw [mul_one]
        exact (hC x hx).trans (le_max_left _ _)

/-- A smooth function that is quasi-homogeneous of degree `m` has the estimates of order `m`: the
dilated derivative at `p = ((x, ξ), z)` is `w ^ m` times the ordinary derivative at the point
`parameterDilation n w⁻¹ p`, whose frequency and spectral parameter have norm at most `1`. -/
private theorem bounds_of_quasiHomogeneous (Λ : Set ℂ)
    (hf : ContDiff ℝ ∞ f)
    (hhom : ∀ t : ℝ, 0 < t → ∀ p, f (parameterDilation n t p) = t ^ m • f p) :
    Bounds Λ m f := fun K hK k => by
  obtain ⟨C, hC⟩ := ((hK.prod (isCompact_closedBall (0 : CoordinateSpace n) 1)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx ξ z _ => ?_⟩
  set t := parameterWeight ξ z with ht_def
  have ht : 0 < t := parameterWeight_pos ξ z
  set q := parameterDilation n t⁻¹ ((x, ξ), z) with hqdef
  have hDq : parameterDilation n t q = ((x, ξ), z) := by
    simp [hqdef, smul_smul, ht.ne']
  -- The dilation by `t` takes `v + q` to `((x, ξ), z) + parameterDilation n t v`.
  have hq : (fun v => f (((x, ξ), z) + parameterDilation n t v)) = fun v => t ^ m • f (v + q) := by
    funext v
    rw [← hhom t ht, map_add, hDq, add_comm]
  have hmem : q ∈ (K ×ˢ Metric.closedBall (0 : CoordinateSpace n) 1) ×ˢ
      Metric.closedBall (0 : ℂ) 1 := by
    simp only [hqdef, parameterDilation_apply, mem_prod, mem_closedBall_zero_iff, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_pow, abs_of_pos ht, inv_pow]
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [inv_mul_le_one₀ ht]
      exact norm_le_parameterWeight ξ z
    · rw [inv_mul_le_one₀ (by positivity)]
      exact norm_le_parameterWeight_sq ξ z
  have hfq : ContDiff ℝ ∞ fun v => f (v + q) := hf.comp (contDiff_id.add contDiff_const)
  have heq : parameterIteratedFDeriv k f ((x, ξ), z) = t ^ m • iteratedFDeriv ℝ k f q := by
    rw [parameterIteratedFDeriv_eq_iteratedFDeriv_comp]
    dsimp only
    rw [← ht_def, hq,
      iteratedFDeriv_const_smul_apply' (hfq.contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedFDeriv_comp_add_right, zero_add]
  have htm := Real.rpow_pos_of_pos ht m
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos htm, mul_comm]
  gcongr
  exact (hC q hmem).trans (le_max_left _ _)

end Estimates

/-! ### Strongly parameter-dependent symbols -/

variable (n) in
/-- The class of strongly parameter-dependent symbols of order `m` on `ℝⁿ × ℝⁿ × Λ`, for an open
set `Λ ⊆ ℂ` of spectral parameters, with values in `V →L[ℂ] W`: maps `a((x, ξ), z)`, smooth in all
variables on `ℝⁿ × ℝⁿ × Λ`, such that on every compact set `K` of positions, for every `k`,

`‖parameterIteratedFDeriv k a ((x, ξ), z)‖ ≤ C * parameterWeight ξ z ^ m`

for some `C`, all `x ∈ K`, all frequencies `ξ` and all `z ∈ Λ`. Equivalently,
`‖∂ₓ^α ∂_ξ^β ∂_z^γ a((x, ξ), z)‖ ≤ C' (1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)) ^ (m - |β| - 2 |γ|)`: a frequency
derivative gains one order and a derivative in the spectral parameter gains two. By convention the
coefficient vanishes for spectral parameters outside `Λ`. -/
@[ext]
structure ParameterSymbol (Λ : TopologicalSpace.Opens ℂ) (V W : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (m : ℝ) where
  /-- The coefficient `a((x, ξ), z)` at the position `x`, the frequency `ξ` and the spectral
  parameter `z`, set to `0` for `z ∉ Λ`. -/
  coefficient : (CoordinateSpace n × CoordinateSpace n) × ℂ → V →L[ℂ] W
  contDiffOn_coefficient : ContDiffOn ℝ ∞ coefficient (univ ×ˢ (Λ : Set ℂ))
  coefficient_of_notMem : ∀ p : (CoordinateSpace n × CoordinateSpace n) × ℂ, p.2 ∉ Λ →
    coefficient p = 0
  exists_bound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ K, ∀ ξ, ∀ z ∈ Λ,
      ‖parameterIteratedFDeriv k coefficient ((x, ξ), z)‖ ≤ C * parameterWeight ξ z ^ m

namespace ParameterSymbol

variable {Λ : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U] {m m' : ℝ}

theorem coefficient_injective : Function.Injective
    (coefficient : ParameterSymbol n Λ V W m → (CoordinateSpace n × CoordinateSpace n) × ℂ → _) :=
  fun _ _ h => ParameterSymbol.ext h

/-- A parameter-dependent symbol is determined by its values at spectral parameters in `Λ`. -/
theorem ext_of_mem {a b : ParameterSymbol n Λ V W m}
    (h : ∀ x ξ, ∀ z ∈ Λ, a.coefficient ((x, ξ), z) = b.coefficient ((x, ξ), z)) : a = b := by
  ext1
  funext ⟨⟨x, ξ⟩, z⟩
  by_cases hz : z ∈ Λ
  · exact h x ξ z hz
  · rw [a.coefficient_of_notMem _ hz, b.coefficient_of_notMem _ hz]

/-- One constant serves for all dilated derivatives of order at most `k`. -/
theorem exists_bound_le (a : ParameterSymbol n Λ V W m) {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ k, ∀ x ∈ K, ∀ ξ, ∀ z ∈ Λ,
      ‖parameterIteratedFDeriv i a.coefficient ((x, ξ), z)‖ ≤ C * parameterWeight ξ z ^ m := by
  induction k with
  | zero =>
    obtain ⟨C, hC, h0⟩ := a.exists_bound K hK 0
    exact ⟨C, hC, fun i hi => by obtain rfl := Nat.le_zero.1 hi; exact h0⟩
  | succ k ih =>
    obtain ⟨C, hC, hk⟩ := ih
    obtain ⟨D, -, hk1⟩ := a.exists_bound K hK (k + 1)
    refine ⟨max C D, le_max_of_le_left hC, fun i hi x hx ξ z hz => ?_⟩
    have hw := (Real.rpow_pos_of_pos (parameterWeight_pos ξ z) m).le
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact (hk i (Nat.lt_succ_iff.1 hi) x hx ξ z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
    · exact (hk1 x hx ξ z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw)

section Module

instance : Zero (ParameterSymbol n Λ V W m) where
  zero :=
    { coefficient := 0
      contDiffOn_coefficient := contDiffOn_const
      coefficient_of_notMem := fun _ _ => rfl
      exists_bound := fun _ _ k => ⟨0, le_rfl, fun x _ ξ z _ => by
        rw [parameterIteratedFDeriv, zero_mul, norm_le_zero_iff]
        ext
        simp⟩ }

instance : Add (ParameterSymbol n Λ V W m) where
  add a b :=
    { coefficient := fun p => a.coefficient p + b.coefficient p
      contDiffOn_coefficient := a.contDiffOn_coefficient.add b.contDiffOn_coefficient
      coefficient_of_notMem := fun p hp => by
        rw [a.coefficient_of_notMem p hp, b.coefficient_of_notMem p hp, add_zero]
      exists_bound := by
        exact Bounds.add Λ.isOpen a.contDiffOn_coefficient b.contDiffOn_coefficient
          a.exists_bound b.exists_bound }

instance : SMul ℂ (ParameterSymbol n Λ V W m) where
  smul c a :=
    { coefficient := fun p => c • a.coefficient p
      contDiffOn_coefficient := a.contDiffOn_coefficient.const_smul c
      coefficient_of_notMem := fun p hp => by rw [a.coefficient_of_notMem p hp, smul_zero]
      exists_bound := by
        exact Bounds.comp_left Λ.isOpen
          ((c • ContinuousLinearMap.id ℂ (V →L[ℂ] W)).restrictScalars ℝ) a.contDiffOn_coefficient
          a.exists_bound }

instance : Neg (ParameterSymbol n Λ V W m) where
  neg a := (-1 : ℂ) • a

instance : Sub (ParameterSymbol n Λ V W m) where
  sub a b := a + -b

instance : SMul ℕ (ParameterSymbol n Λ V W m) where
  smul k a := (k : ℂ) • a

instance : SMul ℤ (ParameterSymbol n Λ V W m) where
  smul k a := (k : ℂ) • a

@[simp]
theorem coefficient_zero : (0 : ParameterSymbol n Λ V W m).coefficient = 0 := (rfl)

@[simp]
theorem coefficient_add (a b : ParameterSymbol n Λ V W m) :
    (a + b).coefficient = a.coefficient + b.coefficient := (rfl)

@[simp]
theorem coefficient_smul (c : ℂ) (a : ParameterSymbol n Λ V W m) :
    (c • a).coefficient = c • a.coefficient := (rfl)

@[simp]
theorem coefficient_neg (a : ParameterSymbol n Λ V W m) : (-a).coefficient = -a.coefficient :=
  neg_one_smul ℂ a.coefficient

@[simp]
theorem coefficient_sub (a b : ParameterSymbol n Λ V W m) :
    (a - b).coefficient = a.coefficient - b.coefficient := by
  rw [sub_eq_add_neg a.coefficient]
  exact congrArg (a.coefficient + ·) (coefficient_neg b)

@[simp]
theorem coefficient_nsmul (k : ℕ) (a : ParameterSymbol n Λ V W m) :
    (k • a).coefficient = k • a.coefficient :=
  Nat.cast_smul_eq_nsmul ℂ k a.coefficient

@[simp]
theorem coefficient_zsmul (k : ℤ) (a : ParameterSymbol n Λ V W m) :
    (k • a).coefficient = k • a.coefficient :=
  Int.cast_smul_eq_zsmul ℂ k a.coefficient

instance : AddCommGroup (ParameterSymbol n Λ V W m) :=
  coefficient_injective.addCommGroup _ coefficient_zero coefficient_add coefficient_neg
    coefficient_sub (fun a k => coefficient_nsmul k a) (fun a k => coefficient_zsmul k a)

instance : Module ℂ (ParameterSymbol n Λ V W m) :=
  coefficient_injective.module ℂ ⟨⟨coefficient, coefficient_zero⟩, coefficient_add⟩
    coefficient_smul

@[simp]
theorem coefficient_sum {ι : Type*} (s : Finset ι) (a : ι → ParameterSymbol n Λ V W m) :
    (∑ i ∈ s, a i).coefficient = ∑ i ∈ s, (a i).coefficient :=
  map_sum (AddMonoidHom.mk' coefficient coefficient_add) a s

end Module

/-- A parameter-dependent symbol of order `m` has every order `m' ≥ m`, since the weight is at
least `1`. -/
def inclusion (h : m ≤ m') : ParameterSymbol n Λ V W m →ₗ[ℂ] ParameterSymbol n Λ V W m' where
  toFun a :=
    { coefficient := a.coefficient
      contDiffOn_coefficient := a.contDiffOn_coefficient
      coefficient_of_notMem := a.coefficient_of_notMem
      exists_bound := by exact Bounds.mono a.exists_bound h }
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

@[simp]
theorem coefficient_inclusion (h : m ≤ m') (a : ParameterSymbol n Λ V W m) :
    (inclusion h a).coefficient = a.coefficient := (rfl)

theorem inclusion_injective (h : m ≤ m') :
    Function.Injective (inclusion (n := n) (Λ := Λ) (V := V) (W := W) h) :=
  fun _ _ hab => ParameterSymbol.ext (by simpa using congrArg ParameterSymbol.coefficient hab)

/-- The pointwise composition `b((x, ξ), z) ∘ a((x, ξ), z)` of parameter-dependent symbols of
orders `m'` and `m` has order `m' + m`. For matrix-valued symbols this is the matrix product. -/
def comp (b : ParameterSymbol n Λ W U m') (a : ParameterSymbol n Λ V W m) :
    ParameterSymbol n Λ V U (m' + m) where
  coefficient p := (b.coefficient p).comp (a.coefficient p)
  contDiffOn_coefficient := by
    exact (((ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ).isBoundedBilinearMap
      |>.contDiff (n := ∞)).comp_contDiffOn
      (b.contDiffOn_coefficient.prodMk a.contDiffOn_coefficient)
  coefficient_of_notMem p hp := by
    rw [b.coefficient_of_notMem p hp, ContinuousLinearMap.zero_comp]
  exists_bound K hK k := by
    obtain ⟨C, hC, hb'⟩ := b.exists_bound_le hK k
    obtain ⟨D, hD, ha'⟩ := a.exists_bound_le hK k
    obtain ⟨E, hE, hB⟩ := exists_norm_parameterIteratedFDeriv_bilinear_le (n := n)
      ((ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ) k
    refine ⟨E * (C * D), by positivity, fun x hx ξ z hz => ?_⟩
    refine (hB Λ.isOpen b.coefficient a.coefficient b.contDiffOn_coefficient
      a.contDiffOn_coefficient _ hz (C * parameterWeight ξ z ^ m') (D * parameterWeight ξ z ^ m)
      (fun i hi => hb' i hi x hx ξ z hz) (fun i hi => ha' i hi x hx ξ z hz) k le_rfl).trans_eq ?_
    rw [Real.rpow_add (parameterWeight_pos ξ z)]
    ring

@[simp]
theorem coefficient_comp (b : ParameterSymbol n Λ W U m') (a : ParameterSymbol n Λ V W m)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (b.comp a).coefficient p = (b.coefficient p).comp (a.coefficient p) := (rfl)

section Map

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W']

/-- The image `((x, ξ), z) ↦ Φ (a((x, ξ), z))` of a parameter-dependent symbol under a continuous
linear map `Φ` of the coefficient spaces is a parameter-dependent symbol of the same order: its
dilated derivatives are the images under `Φ` of those of `a`. For instance
`a.map (Symbol.entryMap ℓ e)` is the scalar entry `ℓ ∘ a((x, ξ), z) ∘ e`. -/
def map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : ParameterSymbol n Λ V W m) :
    ParameterSymbol n Λ V' W' m where
  coefficient := Φ ∘ a.coefficient
  contDiffOn_coefficient := Φ.contDiff.comp_contDiffOn a.contDiffOn_coefficient
  coefficient_of_notMem p hp := by simp [a.coefficient_of_notMem p hp]
  exists_bound := by exact Bounds.comp_left Λ.isOpen Φ a.contDiffOn_coefficient a.exists_bound

@[simp]
theorem coefficient_map (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) (a : ParameterSymbol n Λ V W m)
    (p : (CoordinateSpace n × CoordinateSpace n) × ℂ) :
    (a.map Φ).coefficient p = Φ (a.coefficient p) :=
  (rfl)

end Map

open scoped Classical in
/-- A smooth function `f` of the position alone, as a parameter-dependent symbol of order `0`: its
coefficient is `f(x)` at every frequency and every spectral parameter in `Λ`. Composing a symbol
with it multiplies the symbol by `f`; it is the counterpart of `TauCeti.Symbol.ofSpatial`. -/
def ofSpatial (f : CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f) :
    ParameterSymbol n Λ V W 0 where
  coefficient p := if p.2 ∈ Λ then f p.1.1 else 0
  contDiffOn_coefficient :=
    (hf.comp (contDiff_fst.comp contDiff_fst)).contDiffOn.congr fun p hp => by
      simp [SetLike.mem_coe.1 hp.2]
  coefficient_of_notMem p hp := by simp [hp]
  exists_bound := (bounds_comp_fst_fst hf).congr fun p hp => by
    filter_upwards [(Λ.isOpen.preimage continuous_snd).mem_nhds hp] with q hq
    have hq' : q.2 ∈ Λ := hq
    simp [hq']

@[simp]
theorem coefficient_ofSpatial (f : CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f)
    (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    (ofSpatial f hf : ParameterSymbol n Λ V W 0).coefficient ((x, ξ), z) = f x := by
  simp [ofSpatial, hz]

/-- The coefficient of a parameter-dependent symbol is smooth at every point whose spectral
parameter lies in `Λ`. -/
theorem contDiffAt_coefficient (a : ParameterSymbol n Λ V W m)
    {p : (CoordinateSpace n × CoordinateSpace n) × ℂ} (hp : p.2 ∈ Λ) :
    ContDiffAt ℝ ∞ a.coefficient p :=
  (a.contDiffOn_coefficient p ⟨mem_univ _, hp⟩).contDiffAt
    ((isOpen_univ.prod Λ.isOpen).mem_nhds ⟨mem_univ _, hp⟩)

/-- The coefficient is differentiable at every point with spectral parameter in `Λ`. -/
theorem differentiableAt_coefficient (a : ParameterSymbol n Λ V W m)
    {p : (CoordinateSpace n × CoordinateSpace n) × ℂ} (hp : p.2 ∈ Λ) :
    DifferentiableAt ℝ a.coefficient p :=
  (a.contDiffAt_coefficient hp).differentiableAt (by simp)

/-! ### Quasi-homogeneous symbols -/

open scoped Classical in
/-- A smooth function `f((x, ξ), z)` that is quasi-homogeneous of degree `m`,
`f((x, t ξ), t² z) = t ^ m f((x, ξ), z)` for `t > 0`, as a parameter-dependent symbol of order `m`
on `Λ`. Examples are the spectral parameter `z` itself, of order `2`
(`TauCeti.ParameterSymbol.spectralParameter`), and homogeneous polynomials of degree `m` in `ξ`
with coefficients depending on the position, the single summands of the symbol of a differential
operator; the symbol of a general differential operator is assembled from these in
`TauCeti.ParameterSymbol.ofDifferentialSymbol`. -/
def ofQuasiHomogeneous (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → V →L[ℂ] W)
    (hf : ContDiff ℝ ∞ f)
    (hhom : ∀ t : ℝ, 0 < t → ∀ p, f (parameterDilation n t p) = t ^ m • f p) :
    ParameterSymbol n Λ V W m where
  coefficient p := if p.2 ∈ Λ then f p else 0
  contDiffOn_coefficient := hf.contDiffOn.congr fun p hp => by simp [SetLike.mem_coe.1 hp.2]
  coefficient_of_notMem p hp := by simp [hp]
  exists_bound := by
    refine (bounds_of_quasiHomogeneous Λ hf hhom).congr fun p hp => ?_
    filter_upwards [(Λ.isOpen.preimage continuous_snd).mem_nhds hp] with q hq
    have hq' : q.2 ∈ Λ := hq
    simp [hq']

@[simp]
theorem coefficient_ofQuasiHomogeneous
    (f : (CoordinateSpace n × CoordinateSpace n) × ℂ → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f)
    (hhom : ∀ t : ℝ, 0 < t → ∀ p, f (parameterDilation n t p) = t ^ m • f p)
    (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    (ofQuasiHomogeneous f hf hhom : ParameterSymbol n Λ V W m).coefficient ((x, ξ), z) =
      f ((x, ξ), z) := by
  simp [ofQuasiHomogeneous, hz]

/-! ### The spectral parameter -/

variable (V) in
/-- The spectral parameter `z • id` as a parameter-dependent symbol of order `2`: a spectral
parameter counts as two frequency orders. -/
def spectralParameter : ParameterSymbol n Λ V V 2 :=
  ofQuasiHomogeneous (fun p => p.2 • ContinuousLinearMap.id ℂ V)
    (contDiff_snd.smul contDiff_const) fun t _ p => by
      rw [parameterDilation_apply, Real.rpow_two, smul_assoc]

@[simp]
theorem coefficient_spectralParameter (x ξ : CoordinateSpace n) {z : ℂ} (hz : z ∈ Λ) :
    (spectralParameter V : ParameterSymbol n Λ V V 2).coefficient ((x, ξ), z) =
      z • ContinuousLinearMap.id ℂ V :=
  coefficient_ofQuasiHomogeneous _ _ _ x ξ hz

end ParameterSymbol

end TauCeti
