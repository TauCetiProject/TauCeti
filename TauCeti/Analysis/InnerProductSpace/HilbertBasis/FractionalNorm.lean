/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal

/-!
# Fractional norms in a Hilbert basis

Let `b` be a Hilbert basis of `E` and `κ i ≥ 0` a family of weights, thought of as the eigenvalues
of a nonnegative operator `A` with `A (b i) = κ i • b i`. The **fractional norm of order `s ∈ ℝ`**
is

`|x|_s = (∑ i, κ i ^ s * ‖⟪b i, x⟫‖ ^ 2) ^ (1 / 2)`,

informally `‖A ^ (s / 2) x‖`. It is defined for every `x : E`, with values in `ℝ≥0∞`
(`HilbertBasis.fractionalENorm`), so that estimates between fractional norms can be stated without
assuming that the norms are finite. For the Dirichlet eigenfunctions of `-Δ` on a bounded open set,
`|·|_0` is the `L²` norm and `|·|_1` is the norm `‖∇ ·‖` of `H¹₀`.

The powers are those of `ℝ≥0∞`. So a vanishing weight has `0 ^ s = 0` for `s > 0`, `0 ^ 0 = 1`, and
`0 ^ s = ∞` for `s < 0`: the norm of negative order of a vector with a nonzero coordinate at a
vanishing weight is infinite. With this convention the comparison results hold for all real orders.

## Main definitions

* `HilbertBasis.fractionalENorm b κ s x`: the fractional norm `|x|_s`.

## Main results

* `HilbertBasis.fractionalENorm_order_zero`: `|x|_0 = ‖x‖`, Parseval's identity.
* `HilbertBasis.fractionalENorm_self`: `|b i|_s = κ i ^ (s / 2)`.
* `HilbertBasis.fractionalENorm_smul`, `HilbertBasis.fractionalENorm_add_le`: homogeneity and the
  triangle inequality.
* `HilbertBasis.fractionalENorm_le_mul_of_forall_repr_le`: a coordinatewise comparison of `|y|_q`
  with `|x|_s`.
* `HilbertBasis.fractionalENorm_le_rpow_mul_fractionalENorm`: if `m ≤ κ i` for every `i` and
  `s ≤ q`, then `|x|_s ≤ m ^ (-(q - s) / 2) |x|_q`.
* `HilbertBasis.fractionalENorm_eq_eNorm_diagonalPMap`,
  `HilbertBasis.fractionalENorm_ne_top_iff_mem_domain`: for `s ≥ 0`, `|x|_s` is finite exactly on
  the domain of the diagonal operator with entries `κ i ^ (s / 2)`, where it is the norm of the
  image of `x`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Chapter 3 (the norms `|·|_s` built from the Dirichlet eigenfunctions).
-/

public section

open scoped ENNReal NNReal InnerProductSpace

namespace HilbertBasis

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (b : HilbertBasis ι 𝕜 E) (κ : ι → ℝ≥0) (s : ℝ)

/-- The **fractional norm** `|x|_s = (∑ i, κ i ^ s * ‖⟪b i, x⟫‖ ^ 2) ^ (1 / 2)` of order `s` in the
Hilbert basis `b` with weights `κ`, with values in `ℝ≥0∞`. -/
noncomputable def fractionalENorm (x : E) : ℝ≥0∞ :=
  (∑' i, (κ i : ℝ≥0∞) ^ s * ‖b.repr x i‖ₑ ^ 2) ^ (2⁻¹ : ℝ)

/-- The defining formula of the fractional norm. -/
theorem fractionalENorm_def (x : E) :
    b.fractionalENorm κ s x = (∑' i, (κ i : ℝ≥0∞) ^ s * ‖b.repr x i‖ₑ ^ 2) ^ (2⁻¹ : ℝ) :=
  (rfl)

/-- The square of the fractional norm is the weighted sum of the squared coordinates. -/
theorem fractionalENorm_sq (x : E) :
    b.fractionalENorm κ s x ^ 2 = ∑' i, (κ i : ℝ≥0∞) ^ s * ‖b.repr x i‖ₑ ^ 2 := by
  rw [fractionalENorm_def, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The weighted square is the square of the coordinate weighted by `κ i ^ (s / 2)`. -/
private theorem rpow_mul_sq (k : ℝ≥0) (z : ℝ≥0∞) :
    (k : ℝ≥0∞) ^ s * z ^ 2 = ((k : ℝ≥0∞) ^ (s / 2) * z) ^ 2 := by
  rw [mul_pow, ← ENNReal.rpow_natCast ((k : ℝ≥0∞) ^ (s / 2)), ← ENNReal.rpow_mul]
  norm_num

/-- **Parseval's identity**: the fractional norm of order `0` is the norm. -/
@[simp]
theorem fractionalENorm_order_zero (x : E) : b.fractionalENorm κ 0 x = ‖x‖ₑ := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  simp only [fractionalENorm_sq, ENNReal.rpow_zero, one_mul]
  have h := b.hasSum_norm_inner_sq x
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), b.repr_apply_apply]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h.summable, h.tsum_eq]

/-- The fractional norm of the zero vector is zero. -/
@[simp]
theorem fractionalENorm_zero : b.fractionalENorm κ s 0 = 0 := by
  simp [fractionalENorm_def]

/-- The fractional norm of a basis vector is a power of its weight. -/
@[simp]
theorem fractionalENorm_self (i : ι) : b.fractionalENorm κ s (b i) = (κ i : ℝ≥0∞) ^ (s / 2) := by
  classical
  rw [fractionalENorm_def, tsum_eq_single i fun j hj ↦ by simp [b.repr_self, hj]]
  simp [b.repr_self, ← ENNReal.rpow_mul, div_eq_mul_inv]

/-- The fractional norm is homogeneous. -/
theorem fractionalENorm_smul (c : 𝕜) (x : E) :
    b.fractionalENorm κ s (c • x) = ‖c‖ₑ * b.fractionalENorm κ s x := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  simp only [mul_pow, fractionalENorm_sq, map_smul, FunLike.coe_smul, Pi.smul_apply, eNorm_smul,
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i ↦ by ring

/-- The fractional norm is even. -/
@[simp]
theorem fractionalENorm_neg (x : E) : b.fractionalENorm κ s (-x) = b.fractionalENorm κ s x := by
  simpa using b.fractionalENorm_smul κ s (-1) x

/-- The triangle inequality for the fractional norm. -/
theorem fractionalENorm_add_le (x y : E) :
    b.fractionalENorm κ s (x + y) ≤ b.fractionalENorm κ s x + b.fractionalENorm κ s y := by
  have hsum (z : E) (F : Finset ι) :
      (∑ i ∈ F, ((κ i : ℝ≥0∞) ^ (s / 2) * ‖b.repr z i‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        b.fractionalENorm κ s z := by
    rw [fractionalENorm_def, one_div]
    gcongr
    simp only [ENNReal.rpow_two, ← rpow_mul_sq]
    exact sum_le_tsum F
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, fractionalENorm_sq, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_inv_le_iff two_pos, ← one_div]
  refine le_trans ?_ ((ENNReal.Lp_add_le F _ _ one_le_two).trans (add_le_add (hsum x F) (hsum y F)))
  gcongr with i
  rw [ENNReal.rpow_two, rpow_mul_sq, ← mul_add]
  gcongr
  simpa using eNorm_add_le (b.repr x i) (b.repr y i)

variable {b κ s}

/-- **Coordinatewise comparison.** If `κ i ^ (q / 2) |⟪b i, y⟫| ≤ C κ i ^ (s / 2) |⟪b i, x⟫|` for
every `i`, then `|y|_q ≤ C |x|_s`. -/
theorem fractionalENorm_le_mul_of_forall_repr_le {q : ℝ} {x y : E} {C : ℝ≥0∞}
    (h : ∀ i, (κ i : ℝ≥0∞) ^ (q / 2) * ‖b.repr y i‖ₑ ≤
      C * ((κ i : ℝ≥0∞) ^ (s / 2) * ‖b.repr x i‖ₑ)) :
    b.fractionalENorm κ q y ≤ C * b.fractionalENorm κ s x := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, fractionalENorm_sq, fractionalENorm_sq,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  rw [rpow_mul_sq, rpow_mul_sq, ← mul_pow]
  exact pow_le_pow_left (h i) 2

/-- **Fractional norms increase with the order**, up to a power of a positive lower bound `m` of the
weights: `|x|_s ≤ m ^ (-(q - s) / 2) |x|_q` for `s ≤ q`. -/
theorem fractionalENorm_le_rpow_mul_fractionalENorm {m : ℝ≥0} (hm : 0 < m) (hκ : ∀ i, m ≤ κ i)
    {q : ℝ} (hsq : s ≤ q) (x : E) :
    b.fractionalENorm κ s x ≤ (m : ℝ≥0∞) ^ (-((q - s) / 2)) * b.fractionalENorm κ q x := by
  refine fractionalENorm_le_mul_of_forall_repr_le fun i ↦ ?_
  have hκi : (κ i : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hm.trans_le (hκ i)).ne'
  rw [← mul_assoc]
  gcongr
  calc (κ i : ℝ≥0∞) ^ (s / 2)
      = (κ i : ℝ≥0∞) ^ (-((q - s) / 2)) * (κ i : ℝ≥0∞) ^ (q / 2) := by
        rw [← ENNReal.rpow_add _ _ hκi ENNReal.coe_ne_top]
        ring_nf
    _ ≤ (m : ℝ≥0∞) ^ (-((q - s) / 2)) * (κ i : ℝ≥0∞) ^ (q / 2) := by
        gcongr ?_ * _
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (by exact_mod_cast hκ i) (by linarith))

/-- For `s ≥ 0`, a real weighted sum of squares computes the square of the fractional norm. -/
theorem fractionalENorm_sq_eq_ofReal_of_hasSum (hs : 0 ≤ s) {x : E} {r : ℝ}
    (h : HasSum (fun i ↦ (κ i : ℝ) ^ s * ‖⟪b i, x⟫_𝕜‖ ^ 2) r) :
    b.fractionalENorm κ s x ^ 2 = ENNReal.ofReal r := by
  rw [fractionalENorm_sq, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h.summable]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ← ENNReal.ofReal_rpow_of_nonneg (κ i).coe_nonneg hs, ENNReal.ofReal_coe_nnreal,
    b.repr_apply_apply]

/-- For `s ≥ 0`, the fractional norm of order `s` is finite exactly when the weighted squares of the
coordinates are summable. -/
theorem fractionalENorm_ne_top_iff_summable (hs : 0 ≤ s) {x : E} :
    b.fractionalENorm κ s x ≠ ∞ ↔ Summable fun i ↦ (κ i : ℝ) ^ s * ‖⟪b i, x⟫_𝕜‖ ^ 2 := by
  refine ⟨fun h ↦ ?_, fun h hx ↦ ?_⟩
  · have h2 := ENNReal.summable_toReal (b.fractionalENorm_sq κ s x ▸ ENNReal.pow_ne_top h)
    refine h2.congr fun i ↦ ?_
    simp [← ENNReal.toReal_rpow, b.repr_apply_apply]
  · have h2 := fractionalENorm_sq_eq_ofReal_of_hasSum hs h.hasSum
    simp [hx] at h2

/-- For `s ≥ 0`, the fractional norm of order `s` is finite exactly on the domain of the diagonal
operator with entries `κ i ^ (s / 2)`. -/
theorem fractionalENorm_ne_top_iff_mem_domain (hs : 0 ≤ s) {x : E} :
    b.fractionalENorm κ s x ≠ ∞ ↔
      x ∈ (b.diagonalPMap fun i ↦ (((κ i : ℝ) ^ (s / 2) : ℝ) : 𝕜)).domain := by
  rw [fractionalENorm_ne_top_iff_summable hs, mem_diagonalPMap_domain_iff]
  refine summable_congr fun i ↦ ?_
  rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, ← Real.rpow_mul_natCast (κ i).coe_nonneg]
  norm_num

/-- For `s ≥ 0`, the fractional norm of order `s` of a vector `x` in the domain of the diagonal
operator with entries `κ i ^ (s / 2)` is the norm of the image of `x`. -/
theorem fractionalENorm_eq_eNorm_diagonalPMap (hs : 0 ≤ s)
    (x : (b.diagonalPMap fun i ↦ (((κ i : ℝ) ^ (s / 2) : ℝ) : 𝕜)).domain) :
    b.fractionalENorm κ s x =
      ‖b.diagonalPMap (fun i ↦ (((κ i : ℝ) ^ (s / 2) : ℝ) : 𝕜)) x‖ₑ := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  rw [← ofReal_norm (b.diagonalPMap _ x), ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine fractionalENorm_sq_eq_ofReal_of_hasSum hs ?_
  refine (b.hasSum_norm_diagonalPMap_apply_sq _ x).congr_fun fun i ↦ ?_
  rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, ← Real.rpow_mul_natCast (κ i).coe_nonneg]
  norm_num

end HilbertBasis
