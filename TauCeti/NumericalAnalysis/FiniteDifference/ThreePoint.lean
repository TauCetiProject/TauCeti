/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteDifference.Amplification
public import TauCeti.NumericalAnalysis.FiniteDifference.Stencil
import TauCeti.NumericalAnalysis.FiniteDifference.VonNeumann.Basic

/-!
# Stability of three-point schemes for the heat and transport equations

A *three-point stencil* with real coefficients `l`, `c`, `r` at `-1`, `0`, `1` sends a grid
function `u` to `j ↦ l u (j - 1) + c u j + r u (j + 1)`. Its symbol is
`c + (l + r) cos θ + i (r - l) sin θ`, so its squared modulus is a quadratic expression in
`cos θ` and `sin θ`. Through the von Neumann criterion
(`TauCeti.exists_forall_norm_pow_le_iff`) this decides the stability on periodic grids, that is
the uniform boundedness of the `ℓ²` operator norms of the powers of the step matrix over all grids
`ZMod N` and all exponents, of the classical model schemes.

* The weighted scheme `(δ₀ - wμΔ) uⁿ⁺¹ = (δ₀ + (1 - w)μΔ) uⁿ` for the heat equation `u_t = u_xx`,
  with weight `w` and mesh ratio `μ ≥ 0`, where `Δ` is the second difference with coefficients
  `1, -2, 1`, is stable exactly when `2 (1 - 2w) μ ≤ 1`. For `w = 0` (the explicit scheme) this is
  `μ ≤ 1/2`, and Crank–Nicolson (`w = 1/2`) and implicit Euler (`w = 1`) are stable for every
  `μ ≥ 0`. If `2 (1 - 2w) μ ≤ 1`, the implicit matrix is invertible on every grid. Otherwise it
  may be singular on some grids, where the step matrix is `0` by Mathlib's convention for the
  inverse; the scheme is then unstable on other grids.
* For the transport equation `u_t + a u_x = 0` with Courant number `ν`, the upwind scheme is
  stable exactly when `0 ≤ ν ≤ 1`, the Lax–Wendroff scheme exactly when `|ν| ≤ 1`, and the centred
  explicit scheme only when `ν = 0`.

## Main definitions

* `TauCeti.threePointStencil l c r`: the stencil with coefficients `l`, `c`, `r` at `-1`, `0`, `1`.
* `TauCeti.heatStepStencil r`: the stencil `δ₀ + rΔ` of one explicit heat step.
* `TauCeti.upwindStencil ν`, `TauCeti.laxWendroffStencil ν`, `TauCeti.centeredStencil ν`: the
  three explicit schemes for the transport equation.

## Main results

* `TauCeti.stencilMatrix_threePointStencil_mulVec_apply`, `TauCeti.stencilSymbol_threePointStencil`:
  the action and the symbol of a three-point stencil.
* `TauCeti.isUnit_stencilMatrix_heatStepStencil`: the matrix of `δ₀ + rΔ` is invertible on every
  periodic grid when `r < 1/4`.
* `TauCeti.weightedHeat_isUnit_stencilMatrix`: so is the implicit matrix of the weighted heat
  scheme under its stability condition.
* `TauCeti.weightedHeat_exists_forall_norm_pow_le_iff`: the weighted heat scheme is stable on
  periodic grids exactly when `2 (1 - 2w) μ ≤ 1`.
* `TauCeti.upwind_exists_forall_norm_pow_le_iff`: the upwind scheme is stable exactly when
  `0 ≤ ν ≤ 1`.
* `TauCeti.laxWendroff_exists_forall_norm_pow_le_iff`: the Lax–Wendroff scheme is stable exactly
  when `|ν| ≤ 1`.
* `TauCeti.centered_exists_forall_norm_pow_le_iff`: the centred explicit scheme is stable exactly
  when `ν = 0`.
* `TauCeti.transport_exists_forall_norm_pow_le_iff`: the three transport results together.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, unpublished text, 1996, Examples 4.4.1–4.4.4, pp. 166–168, and Tables 4.4.1 and
  4.4.2, p. 169. Trefethen writes the transport equation as `u_t = u_x`, the mirror image under
  `x ↦ -x`, so his upwind scheme uses `u (j + 1)` where the one here uses `u (j - 1)`.
* I-L. Chern, *Finite Difference Methods for Solving Differential Equations*, lecture notes,
  2018, the explicit heat scheme, p. 30.
-/

public section

open Matrix Real

namespace TauCeti

/-! ### Three-point stencils -/

/-- The stencil with real coefficients `l`, `c`, `r` at `-1`, `0`, `1`, which sends a grid
function `u` to `j ↦ l u (j - 1) + c u j + r u (j + 1)`. -/
noncomputable def threePointStencil (l c r : ℝ) : ℤ →₀ ℂ :=
  Finsupp.single (-1) (l : ℂ) + Finsupp.single 0 (c : ℂ) + Finsupp.single 1 (r : ℂ)

/-- The coefficients of a three-point stencil. -/
theorem threePointStencil_def (l c r : ℝ) :
    threePointStencil l c r =
      Finsupp.single (-1) (l : ℂ) + Finsupp.single 0 (c : ℂ) + Finsupp.single 1 (r : ℂ) :=
  (rfl)

/-- The matrix of a three-point stencil on `ZMod N` sends `u` to
`j ↦ l u (j - 1) + c u j + r u (j + 1)`. -/
theorem stencilMatrix_threePointStencil_mulVec_apply {N : ℕ} [NeZero N] (l c r : ℝ)
    (u : ZMod N → ℂ) (j : ZMod N) :
    (stencilMatrix (threePointStencil l c r) N *ᵥ u) j =
      l * u (j - 1) + c * u j + r * u (j + 1) := by
  simp [threePointStencil_def, add_mulVec, stencilMatrix_mulVec_apply, sub_eq_add_neg]

/-- The symbol of a three-point stencil is `c + (l + r) cos θ + i (r - l) sin θ`. -/
@[simp]
theorem stencilSymbol_threePointStencil (l c r θ : ℝ) :
    stencilSymbol (threePointStencil l c r) θ =
      ((c + (l + r) * cos θ : ℝ) : ℂ) + ((r - l) * sin θ : ℝ) * Complex.I := by
  have hneg : ((-1 : ℤ) : ℂ) * θ * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hpos : ((1 : ℤ) : ℂ) * θ * Complex.I = (θ : ℂ) * Complex.I := by push_cast; ring
  simp only [threePointStencil_def, stencilSymbol_add, stencilSymbol_single, hneg, hpos,
    Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, cos_neg, sin_neg]
  push_cast
  ring

/-- The squared modulus of the symbol of a three-point stencil. -/
theorem norm_stencilSymbol_threePointStencil_sq (l c r θ : ℝ) :
    ‖stencilSymbol (threePointStencil l c r) θ‖ ^ 2 =
      (c + (l + r) * cos θ) ^ 2 + ((r - l) * sin θ) ^ 2 := by
  rw [stencilSymbol_threePointStencil, Complex.sq_norm, Complex.normSq_add_mul_I]

/-! ### The weighted scheme for the heat equation -/

/-- The stencil `δ₀ + rΔ` of one explicit heat step with signed mesh ratio `r`, where `Δ` is the
second difference with coefficients `1, -2, 1` at `-1, 0, 1`. The weighted scheme with weight
`w` and mesh ratio `μ` has the explicit part `heatStepStencil ((1 - w) * μ)` and the implicit part
`heatStepStencil (-w * μ)`. -/
noncomputable def heatStepStencil (r : ℝ) : ℤ →₀ ℂ :=
  threePointStencil r (1 - 2 * r) r

/-- The stencil `δ₀ + rΔ` as a three-point stencil. -/
theorem heatStepStencil_def (r : ℝ) : heatStepStencil r = threePointStencil r (1 - 2 * r) r :=
  (rfl)

/-- The stencil of one explicit heat step is `δ₀ + rΔ`, written with `Finsupp.single`. -/
theorem heatStepStencil_eq (r : ℝ) :
    heatStepStencil r = Finsupp.single 0 1 +
      (r : ℂ) • (Finsupp.single (-1) 1 + Finsupp.single 0 (-2) + Finsupp.single 1 1) := by
  ext m
  simp only [heatStepStencil_def, threePointStencil_def, add_apply, smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> first | omega | push_cast; ring

/-- The symbol of the stencil `δ₀ + rΔ` is `1 + r (2 cos θ - 2)`. -/
@[simp]
theorem stencilSymbol_heatStepStencil (r θ : ℝ) :
    stencilSymbol (heatStepStencil r) θ = heatStepSymbol r θ := by
  simp only [heatStepStencil_def, stencilSymbol_threePointStencil, heatStepSymbol_def]
  push_cast
  ring

/-- If `r < 1/4`, the matrix of the stencil `δ₀ + rΔ` is invertible on every periodic grid: its
symbol `1 + r (2 cos θ - 2)` is positive. -/
theorem isUnit_stencilMatrix_heatStepStencil {N : ℕ} [NeZero N] {r : ℝ} (hr : r < 1 / 4) :
    IsUnit (stencilMatrix (heatStepStencil r) N) := by
  refine isUnit_stencilMatrix_of_forall_ne_zero fun θ => ?_
  rw [stencilSymbol_heatStepStencil, heatStepSymbol_def, Complex.ofReal_ne_zero]
  refine ne_of_gt ?_
  rcases le_or_gt r 0 with h0 | h0
  · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 (cos_le_one θ))]
  · nlinarith [mul_nonneg h0.le (neg_le_iff_add_nonneg'.1 (neg_one_le_cos θ))]

/-- If `μ ≥ 0` and `2 (1 - 2w) μ ≤ 1`, the matrix of the implicit part `δ₀ - wμΔ` of the weighted
heat scheme is invertible on every periodic grid. -/
theorem weightedHeat_isUnit_stencilMatrix {N : ℕ} [NeZero N] {w μ : ℝ} (hμ : 0 ≤ μ)
    (h : 2 * (1 - 2 * w) * μ ≤ 1) : IsUnit (stencilMatrix (heatStepStencil (-w * μ)) N) := by
  refine isUnit_stencilMatrix_heatStepStencil ?_
  rcases hμ.eq_or_lt with rfl | hpos
  · norm_num
  · linarith

/-- **Stability of the weighted heat scheme.** For a real weight `w` and a mesh ratio `μ ≥ 0`, the
scheme `(δ₀ - wμΔ) uⁿ⁺¹ = (δ₀ + (1 - w)μΔ) uⁿ` is stable on periodic grids exactly when
`2 (1 - 2w) μ ≤ 1`. Under this condition the implicit matrix is invertible on every grid
(`TauCeti.weightedHeat_isUnit_stencilMatrix`), so the bound concerns the scheme itself. -/
theorem weightedHeat_exists_forall_norm_pow_le_iff (w : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (n : ℕ),
      ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (((stencilMatrix (heatStepStencil (-w * μ)) N)⁻¹ *
        stencilMatrix (heatStepStencil ((1 - w) * μ)) N) ^ n)‖ ≤ K) ↔
      2 * (1 - 2 * w) * μ ≤ 1 := by
  rw [exists_forall_norm_pow_le_iff _ _ (by simp)]
  simpa only [stencilSymbol_heatStepStencil] using forall_norm_heatStepSymbol_le_iff w hμ

/-! ### Three explicit schemes for the transport equation -/

/-- The upwind stencil for `u_t + a u_x = 0` with Courant number `ν`, which sends `u` to
`j ↦ (1 - ν) u j + ν u (j - 1)`. -/
noncomputable def upwindStencil (ν : ℝ) : ℤ →₀ ℂ :=
  threePointStencil ν (1 - ν) 0

/-- The Lax–Wendroff stencil for `u_t + a u_x = 0` with Courant number `ν`, with coefficients
`(ν + ν²) / 2`, `1 - ν²`, `(ν² - ν) / 2` at `-1`, `0`, `1`. -/
noncomputable def laxWendroffStencil (ν : ℝ) : ℤ →₀ ℂ :=
  threePointStencil ((ν + ν ^ 2) / 2) (1 - ν ^ 2) ((ν ^ 2 - ν) / 2)

/-- The centred explicit stencil for `u_t + a u_x = 0` with Courant number `ν`, which sends `u` to
`j ↦ u j - (ν / 2) (u (j + 1) - u (j - 1))`. -/
noncomputable def centeredStencil (ν : ℝ) : ℤ →₀ ℂ :=
  threePointStencil (ν / 2) 1 (-(ν / 2))

/-- The upwind stencil as a three-point stencil. -/
theorem upwindStencil_def (ν : ℝ) : upwindStencil ν = threePointStencil ν (1 - ν) 0 := (rfl)

/-- The Lax–Wendroff stencil as a three-point stencil. -/
theorem laxWendroffStencil_def (ν : ℝ) :
    laxWendroffStencil ν = threePointStencil ((ν + ν ^ 2) / 2) (1 - ν ^ 2) ((ν ^ 2 - ν) / 2) :=
  (rfl)

/-- The centered explicit stencil as a three-point stencil. -/
theorem centeredStencil_def (ν : ℝ) : centeredStencil ν = threePointStencil (ν / 2) 1 (-(ν / 2)) :=
  (rfl)

/-- The upwind symbol is `1 - ν + ν e^(-iθ)`. -/
@[simp]
theorem stencilSymbol_upwindStencil (ν θ : ℝ) :
    stencilSymbol (upwindStencil ν) θ =
      ((1 - ν : ℝ) : ℂ) + (ν : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [upwindStencil_def, stencilSymbol_threePointStencil, ← Complex.ofReal_neg, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
  push_cast
  ring

/-- The Lax–Wendroff symbol is `1 - ν²(1 - cos θ) - iν sin θ`. -/
@[simp]
theorem stencilSymbol_laxWendroffStencil (ν θ : ℝ) :
    stencilSymbol (laxWendroffStencil ν) θ =
      ((1 - ν ^ 2 * (1 - cos θ) : ℝ) : ℂ) - ((ν * sin θ : ℝ) : ℂ) * Complex.I := by
  rw [laxWendroffStencil_def, stencilSymbol_threePointStencil]
  push_cast
  ring

/-- The centered symbol is `1 - iν sin θ`. -/
@[simp]
theorem stencilSymbol_centeredStencil (ν θ : ℝ) :
    stencilSymbol (centeredStencil ν) θ = 1 - ((ν * sin θ : ℝ) : ℂ) * Complex.I := by
  rw [centeredStencil_def, stencilSymbol_threePointStencil]
  push_cast
  ring

/-- The squared modulus of the upwind symbol is `1 - 2ν(1 - ν)(1 - cos θ)`. -/
theorem norm_stencilSymbol_upwindStencil_sq (ν θ : ℝ) :
    ‖stencilSymbol (upwindStencil ν) θ‖ ^ 2 = 1 - 2 * ν * (1 - ν) * (1 - cos θ) := by
  rw [upwindStencil_def, norm_stencilSymbol_threePointStencil_sq]
  linear_combination ν ^ 2 * sin_sq_add_cos_sq θ

/-- The squared modulus of the Lax–Wendroff symbol is `1 - ν²(1 - ν²)(1 - cos θ)²`. -/
theorem norm_stencilSymbol_laxWendroffStencil_sq (ν θ : ℝ) :
    ‖stencilSymbol (laxWendroffStencil ν) θ‖ ^ 2 = 1 - ν ^ 2 * (1 - ν ^ 2) * (1 - cos θ) ^ 2 := by
  rw [laxWendroffStencil_def, norm_stencilSymbol_threePointStencil_sq]
  linear_combination ν ^ 2 * sin_sq_add_cos_sq θ

/-- The squared modulus of the centered symbol is `1 + ν² sin² θ`. -/
theorem norm_stencilSymbol_centeredStencil_sq (ν θ : ℝ) :
    ‖stencilSymbol (centeredStencil ν) θ‖ ^ 2 = 1 + ν ^ 2 * sin θ ^ 2 := by
  rw [centeredStencil_def, norm_stencilSymbol_threePointStencil_sq]
  ring

/-- **Stability of the upwind scheme.** The upwind scheme for `u_t + a u_x = 0` with Courant
number `ν` is stable on periodic grids exactly when `0 ≤ ν ≤ 1`, the Courant–Friedrichs–Lewy
condition for its stencil. -/
theorem upwind_exists_forall_norm_pow_le_iff (ν : ℝ) :
    (∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (n : ℕ),
      ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (stencilMatrix (upwindStencil ν) N ^ n)‖ ≤ K) ↔
      0 ≤ ν ∧ ν ≤ 1 := by
  simp only [exists_forall_norm_stencilMatrix_pow_le_iff, ← sq_le_one_iff₀ (norm_nonneg _),
    norm_stencilSymbol_upwindStencil_sq]
  constructor
  · intro h
    have hπ := h π
    rw [cos_pi] at hπ
    constructor <;> nlinarith
  · rintro ⟨h₀, h₁⟩ θ
    nlinarith [cos_le_one θ, mul_nonneg h₀ (sub_nonneg.2 h₁)]

/-- **Stability of the Lax–Wendroff scheme.** The Lax–Wendroff scheme for `u_t + a u_x = 0`
with Courant number `ν` is stable on periodic grids exactly when `|ν| ≤ 1`. -/
theorem laxWendroff_exists_forall_norm_pow_le_iff (ν : ℝ) :
    (∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (n : ℕ),
      ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (stencilMatrix (laxWendroffStencil ν) N ^ n)‖ ≤ K) ↔
      |ν| ≤ 1 := by
  simp only [exists_forall_norm_stencilMatrix_pow_le_iff, ← sq_le_one_iff₀ (norm_nonneg _),
    norm_stencilSymbol_laxWendroffStencil_sq, ← sq_le_one_iff_abs_le_one]
  constructor
  · intro h
    have hπ := h π
    rw [cos_pi] at hπ
    rcases eq_or_ne ν 0 with rfl | hν
    · norm_num
    · nlinarith [pow_pos (sq_pos_of_ne_zero hν) 1]
  · intro h θ
    nlinarith [mul_nonneg (sq_nonneg ν) (sub_nonneg.2 h), sq_nonneg (1 - cos θ)]

/-- **Instability of the centred scheme.** The centred explicit scheme for `u_t + a u_x = 0`
with Courant number `ν` is stable on periodic grids only in the trivial case `ν = 0`. -/
theorem centered_exists_forall_norm_pow_le_iff (ν : ℝ) :
    (∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (n : ℕ),
      ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (stencilMatrix (centeredStencil ν) N ^ n)‖ ≤ K) ↔
      ν = 0 := by
  simp only [exists_forall_norm_stencilMatrix_pow_le_iff, ← sq_le_one_iff₀ (norm_nonneg _),
    norm_stencilSymbol_centeredStencil_sq]
  constructor
  · intro h
    have hπ := h (π / 2)
    rw [sin_pi_div_two] at hπ
    nlinarith [sq_nonneg ν]
  · rintro rfl θ
    simp

/-- **Stability of the three transport schemes.** For the transport equation `u_t + a u_x = 0`
with Courant number `ν`, the upwind scheme is stable on periodic grids exactly when `0 ≤ ν ≤ 1`,
the Lax–Wendroff scheme exactly when `|ν| ≤ 1`, and the centred explicit scheme exactly when
`ν = 0`. -/
theorem transport_exists_forall_norm_pow_le_iff (ν : ℝ) :
    ((∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (n : ℕ),
      ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (stencilMatrix (upwindStencil ν) N ^ n)‖ ≤ K) ↔
      0 ≤ ν ∧ ν ≤ 1) ∧
    ((∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (n : ℕ),
      ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (stencilMatrix (laxWendroffStencil ν) N ^ n)‖ ≤ K) ↔
      |ν| ≤ 1) ∧
    ((∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (n : ℕ),
      ‖toEuclideanCLM (n := ZMod N) (𝕜 := ℂ) (stencilMatrix (centeredStencil ν) N ^ n)‖ ≤ K) ↔
      ν = 0) :=
  ⟨upwind_exists_forall_norm_pow_le_iff ν, laxWendroff_exists_forall_norm_pow_le_iff ν,
    centered_exists_forall_norm_pow_le_iff ν⟩

end TauCeti
