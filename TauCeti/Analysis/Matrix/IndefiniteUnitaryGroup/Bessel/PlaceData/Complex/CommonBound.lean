/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Gauge
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.StableDepth.RealPlace
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Complex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthonormalColumns

/-!
# Common bounds at the complex place

Let `F` be a place datum over `ℂ` for the split form `J` with middle block `diag(1, …, 1, -1)`,
whose close pairs are the pairs of vectors with `|ω₁|² + |ω₂|² < 1`. Let `W` be the set of the
vectors `w` of the space `X'` of the free orthonormal vectors that are killed by at most `n = ϱ + 1`
linear forms and are short from two points `g` and `g z` of the group.

The space where `J` is the identity has codimension `n`. So at most `3 n` linear equations on
`w ∈ X'` give that `w` is killed by the forms and that `J` fixes both `g⁻¹ w` and `(g z)⁻¹ w`. For
such a `w` these two vectors have the same Euclidean length as `w`. If the columns of `O` are
orthonormal solutions, the products `⟨u, W⟩` therefore contain the disc of radius `|Oᴴ u| / 2`, and
`φ(u) = 36 / |Oᴴ u|²` is a common bound for `W` (`TauCeti.PlaceData.IsCommonBound`).

## Main results

* `TauCeti.PlaceData.exists_isCommonBound_complex`: the common bound, for the numbers of size `j`
  given by `|c| ≤ L ^ j` and the loss `L ^ 2`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/RealPlaceGauge.lean`, declarations
`New.Floors.RealPlaceSizes.exists_isCommonBound`,
`New.Floors.RealPlaceSizes.closedBall_subset_image_commonVectors`,
`New.Floors.RealPlaceSizes.norm_sq_mulVec_of_fixed`,
`New.Floors.RealPlaceSizes.norm_le_of_mem_productDifferences` and
`New.Floors.RealPlaceSizes.exists_rank_le_and_fixed_of_mulVec_eq_zero`. There the place datum is a
fixed one; here it is any place datum with these close pairs.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal NNReal Real

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The split form with middle block `diag(1, …, 1, -1)` over `ℂ`. -/
local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))

/-! ### The split form at the complex place -/

/-- The products for the split form satisfy the Cauchy-Schwarz inequality for the Euclidean
lengths. -/
private theorem norm_star_dotProduct_splitGram_mulVec_le (u v : BesselIndex ϱ κ → ℂ) :
    ‖star u ⬝ᵥ J *ᵥ v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hJ : (J)ᴴ * J = 1 := by
    rw [conjTranspose_splitGram_middleGram_one, splitGram_middleGram_one_mul_self]
  rw [← norm_toLp_mulVec_of_conjTranspose_mul_self hJ v, dotProduct_comm]
  exact norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 (J *ᵥ v))

/-! ### Discs and their areas -/

/-- A set of complex numbers that contains the disc of radius `√r / 2` has inverse area at most
`36 / r`. -/
private theorem inv_volume_le_of_closedBall_subset {W : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hW : Metric.closedBall 0 (√r / 2) ⊆ W) : (volume W)⁻¹ ≤ (ENNReal.ofReal (r / 36))⁻¹ := by
  refine ENNReal.inv_le_inv.2 (le_trans ?_ (measure_mono hW))
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity), div_pow,
    Real.sq_sqrt hr.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_gt_three])

/-- A subset of the disc of radius `2 / √r` has area at most `36 / r`. -/
private theorem volume_le_of_subset_closedBall {W : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hW : W ⊆ Metric.closedBall 0 (2 / √r)) : volume W ≤ (ENNReal.ofReal (r / 36))⁻¹ := by
  refine (measure_mono hW).trans ?_
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity), div_pow,
    Real.sq_sqrt hr.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div]
  gcongr
  linarith [Real.pi_le_four]

/-- The constant of the common bound: for `4 ≤ L`, `s + d ≤ L` and `d ≤ 13 n`, the explicit bound
`36 ^ s * (π ^ (s + d) / s! * ((s + d) L ^ (2 j)) ^ d)` for the integral is at most
`L ^ (2 (99 n (j + 1)))`. -/
private theorem pow_mul_pi_pow_div_factorial_mul_pow_le {L : ℝ} (hL4 : 4 ≤ L) {s d n : ℕ}
    (hL : ((s + d : ℕ) : ℝ) ≤ L) (hn : 1 ≤ n) (hd : d ≤ 13 * n) (j : ℕ) :
    36 ^ s * (π ^ (s + d) / s.factorial * (((s + d : ℕ) : ℝ) * (L ^ j) ^ 2) ^ d) ≤
      (L ^ 2) ^ (99 * n * (j + 1)) := by
  have h_exp : (4 * 36 : ℝ) ^ s / s.factorial ≤ L ^ 144 := by
    calc (4 * 36 : ℝ) ^ s / s.factorial
        ≤ Real.exp (4 * 36) := Real.pow_div_factorial_le_exp _ (by norm_num) s
      _ = Real.exp 1 ^ 144 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ L ^ 144 := by
          gcongr
          linarith [Real.exp_one_lt_three]
  have h_le : 144 + (2 * j + 2) * d ≤ 2 * (99 * n * (j + 1)) := by
    have h1 : (2 * j + 2) * d ≤ (2 * j + 2) * (13 * n) := Nat.mul_le_mul_left _ hd
    have h2 : j * 1 ≤ j * n := Nat.mul_le_mul_left _ hn
    nlinarith
  calc 36 ^ s * (π ^ (s + d) / s.factorial * (((s + d : ℕ) : ℝ) * (L ^ j) ^ 2) ^ d)
      = (π * 36) ^ s / s.factorial * (π ^ d * (((s + d : ℕ) : ℝ) * (L ^ j) ^ 2) ^ d) := by
        rw [pow_add, mul_pow π]
        ring
    _ ≤ L ^ 144 * (L ^ d * (L * (L ^ j) ^ 2) ^ d) := by
        gcongr
        · exact le_trans (by gcongr; exact Real.pi_le_four) h_exp
        · exact Real.pi_le_four.trans hL4
    _ = L ^ (144 + (2 * j + 2) * d) := by ring
    _ ≤ L ^ (2 * (99 * n * (j + 1))) := pow_le_pow_right₀ (by linarith) h_le
    _ = (L ^ 2) ^ (99 * n * (j + 1)) := pow_mul ..

/-- Let the columns of `O` be `s + 1` orthonormal vectors in `ℂ ^ N`, with `N = s + d ≤ L`. Then the
integral of `(36 / |Oᴴ u|²) ^ s` over the `u` with coordinates of modulus at most `L ^ j` is at most
`(L²) ^ (99 n (j + 1))`, if `1 ≤ d ≤ 13 n` and `4 ≤ N`. -/
private theorem lintegral_inv_sum_norm_sq_div_pow_le {ν : Type*} [Fintype ν]
    {s d n : ℕ} {O : Matrix ν (Fin (s + 1)) ℂ} (hO : Oᴴ * O = 1) (h_card : Fintype.card ν = s + d)
    (h_four : 4 ≤ s + d) {L : ℝ≥0} (hL : (Fintype.card ν : ℝ) ≤ L) (hd1 : 1 ≤ d)
    (hd : d ≤ 13 * n) (j : ℕ) :
    ∫⁻ u in {u : ν → ℂ | ∀ i, ‖u i‖ ≤ (L : ℝ) ^ j},
        (ENNReal.ofReal ((∑ i, ‖(Oᴴ *ᵥ u) i‖ ^ 2) / 36))⁻¹ ^ s ≤
      ((L ^ 2 : ℝ≥0) : ℝ≥0∞) ^ (99 * n * (j + 1)) := by
  classical
  have h_int := O.setLIntegral_pi_inv_sum_norm_sq_conjTranspose_mulVec_pow_le hO ((L : ℝ) ^ j)
  rw [h_card] at hL
  have hL4 : (4 : ℝ) ≤ L := le_trans (by exact_mod_cast h_four) hL
  simp only [Fintype.card_fin, Nat.add_sub_cancel, h_card] at h_int
  rw [show s + d - (s + 1) + 1 = d by omega] at h_int
  calc ∫⁻ u in {u : ν → ℂ | ∀ i, ‖u i‖ ≤ (L : ℝ) ^ j},
        (ENNReal.ofReal ((∑ i, ‖(Oᴴ *ᵥ u) i‖ ^ 2) / 36))⁻¹ ^ s
      = ENNReal.ofReal (36 ^ s) * ∫⁻ u in {u : ν → ℂ | ∀ i, ‖u i‖ ≤ (L : ℝ) ^ j},
          (ENNReal.ofReal (∑ i, ‖(Oᴴ *ᵥ u) i‖ ^ 2))⁻¹ ^ s := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        congr 1 with u
        rw [ENNReal.ofReal_pow (by norm_num), ← mul_pow, ENNReal.ofReal_div_of_pos (by norm_num),
          ENNReal.inv_div (by simp) (by simp), div_eq_mul_inv]
    _ ≤ ENNReal.ofReal (((L : ℝ) ^ 2) ^ (99 * n * (j + 1))) := by
        refine (mul_le_mul_of_nonneg_left h_int zero_le).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (pow_mul_pi_pow_div_factorial_mul_pow_le hL4 hL (by omega) hd j)
    _ = ((L ^ 2 : ℝ≥0) : ℝ≥0∞) ^ (99 * n * (j + 1)) := by
        rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
        simp

namespace PlaceData

variable {hT : (middleGram (κ := κ) (1 : ℂ)).IsHermitian} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {m : ℕ} (F : PlaceData HermitianPlace.complex ϱ hT ι m)

/-- The matrix of an element of the split unitary group. -/
local notation "⟪" x "⟫" =>
  (((x : unitaryGroupOf J) : GL (BesselIndex ϱ κ) ℂ) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

/-- If the split form fixes `x w`, for `x` in the group and `w` in `X'`, then `x w` has the same
Euclidean length as `w`. -/
private theorem sum_norm_sq_mulVec_freeVectors (x : unitaryGroupOf J) {w : FreeIndex ι m → ℂ}
    (h : J *ᵥ ⟪x⟫ *ᵥ F.freeVectors ϱ *ᵥ w = ⟪x⟫ *ᵥ F.freeVectors ϱ *ᵥ w) :
    ∑ i, ‖(⟪x⟫ *ᵥ F.freeVectors ϱ *ᵥ w) i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := ℂ)
  rw [ofReal_sum_norm_sq_eq_dotProduct_star_self, ofReal_sum_norm_sq_eq_dotProduct_star_self]
  nth_rw 2 [← h]
  rw [mem_unitaryGroupOf_iff_forall_dotProduct.1 x.property,
    F.star_freeVectors_mulVec_dotProduct_splitGram_mulVec_freeVectors_mulVec]

/-- For the close pairs of the complex place, the product differences have modulus at most `1`. -/
private theorem norm_le_one_of_mem_productDifferences
    (hF : F.closePairs = euclideanClosePairs (BesselIndex ϱ κ) ℂ)
    (hlevel : 1 ≤ ‖(F.level : ℂ)‖) {c : ℂ} (hc : c ∈ F.productDifferences) : ‖c‖ ≤ 1 := by
  obtain ⟨p, hp, q, hq, rfl⟩ := F.mem_productDifferences.1 hc
  rw [hF, mem_euclideanClosePairs_iff] at hp hq
  have h_inv : ‖((F.level⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact inv_le_one_of_one_le₀ hlevel
  have h1 := norm_star_dotProduct_splitGram_mulVec_le p.1 q.1
  have h2 := norm_star_dotProduct_splitGram_mulVec_le p.2 q.2
  have h3 := norm_sub_le (star p.1 ⬝ᵥ J *ᵥ q.1) (star p.2 ⬝ᵥ J *ᵥ q.2)
  rw [norm_mul]
  refine (mul_le_mul h_inv ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  nlinarith [two_mul_le_add_sq ‖WithLp.toLp 2 p.1‖ ‖WithLp.toLp 2 q.1‖,
    two_mul_le_add_sq ‖WithLp.toLp 2 p.2‖ ‖WithLp.toLp 2 q.2‖]

/-- At most `3 (ϱ + 1)` linear equations on `w ∈ X'` give that `w` is killed by the rows of `v`, and
that the split form fixes `x w` and `y w`. -/
private theorem exists_rank_le_and_fixed {n : Type*} [Fintype n] (hn : Fintype.card n ≤ ϱ + 1)
    (v : Matrix n (FreeIndex ι m) ℂ) (x y : unitaryGroupOf J) :
    ∃ C : Matrix (n ⊕ Fin (ϱ + 1) ⊕ Fin (ϱ + 1)) (FreeIndex ι m) ℂ,
      C.rank ≤ 3 * (ϱ + 1) ∧ ∀ w, C *ᵥ w = 0 → v *ᵥ w = 0 ∧
        J *ᵥ ⟪x⟫ *ᵥ F.freeVectors ϱ *ᵥ w = ⟪x⟫ *ᵥ F.freeVectors ϱ *ᵥ w ∧
        J *ᵥ ⟪y⟫ *ᵥ F.freeVectors ϱ *ᵥ w = ⟪y⟫ *ᵥ F.freeVectors ϱ *ᵥ w := by
  -- the rows of `N` cut out the space on which the split form is the identity
  let N : Matrix (Fin (ϱ + 1)) (BesselIndex ϱ κ) ℂ := (1 - J).submatrix besselFrame id
  have hN (u : BesselIndex ϱ κ → ℂ) (hu : N *ᵥ u = 0) : J *ᵥ u = u :=
    splitGram_middleGram_one_mulVec_eq_self_iff.2 fun i ↦ by
      simpa [N, mulVec, dotProduct] using congrFun hu i
  refine ⟨fromRows v (fromRows (N * ⟪x⟫ * F.freeVectors ϱ) (N * ⟪y⟫ * F.freeVectors ϱ)), ?_,
    fun w hw ↦ ?_⟩
  · refine (rank_le_card_height _).trans ?_
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · obtain ⟨hv, hx, hy⟩ : v *ᵥ w = 0 ∧ N *ᵥ ⟪x⟫ *ᵥ F.freeVectors ϱ *ᵥ w = 0 ∧
        N *ᵥ ⟪y⟫ *ᵥ F.freeVectors ϱ *ᵥ w = 0 := by
      simpa only [fromRows_mulVec, ← mulVec_mulVec, funext_iff, Sum.forall, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply] using hw
    exact ⟨hv, hN _ hx, hN _ hy⟩

/-- Let the columns of `O` be orthonormal vectors `w` of `X'` that are killed by the rows of `v` and
for which the split form fixes `g⁻¹ w` and `(g z)⁻¹ w`. Then the products of `u` with the common
vectors contain the disc of radius `|Oᴴ u| / 2`. -/
private theorem closedBall_subset_image_commonVectors
    (hF : F.closePairs = euclideanClosePairs (BesselIndex ϱ κ) ℂ) {n k : Type*} [Fintype k]
    [DecidableEq k] {g z : unitaryGroupOf J} {v : Matrix n (FreeIndex ι m) ℂ}
    {O : Matrix (FreeIndex ι m) k ℂ} (hO : Oᴴ * O = 1)
    (h_sol : ∀ t, v *ᵥ O *ᵥ t = 0 ∧
      J *ᵥ ⟪g⁻¹⟫ *ᵥ F.freeVectors ϱ *ᵥ O *ᵥ t = ⟪g⁻¹⟫ *ᵥ F.freeVectors ϱ *ᵥ O *ᵥ t ∧
      J *ᵥ ⟪(g * z)⁻¹⟫ *ᵥ F.freeVectors ϱ *ᵥ O *ᵥ t =
        ⟪(g * z)⁻¹⟫ *ᵥ F.freeVectors ϱ *ᵥ O *ᵥ t)
    {u : FreeIndex ι m → ℂ} (hu : 0 < ∑ i, ‖(Oᴴ *ᵥ u) i‖ ^ 2) :
    Metric.closedBall 0 (√(∑ i, ‖(Oᴴ *ᵥ u) i‖ ^ 2) / 2) ⊆
      (fun w ↦ star u ⬝ᵥ w) '' F.commonVectors g z v := by
  intro t ht
  rw [mem_closedBall_zero_iff] at ht
  set r := ∑ i, ‖(Oᴴ *ᵥ u) i‖ ^ 2 with hr
  have hr' : star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u = (r : ℂ) :=
    (ofReal_sum_norm_sq_eq_dotProduct_star_self (𝕜 := ℂ) _).symm
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  -- the multiple `O a` of `O Oᴴ u` with product `t` with `u` has length at most `1 / 2`
  let a : k → ℂ := (t / r) • Oᴴ *ᵥ u
  have h_len : ∑ i, ‖(O *ᵥ a) i‖ ^ 2 ≤ 4⁻¹ := by
    have h1 : ∑ i, ‖(O *ᵥ a) i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
      apply RCLike.ofReal_injective (K := ℂ)
      rw [ofReal_sum_norm_sq_eq_dotProduct_star_self, ofReal_sum_norm_sq_eq_dotProduct_star_self,
        star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hO, one_mulVec]
    have h2 : ∑ i, ‖a i‖ ^ 2 = ‖t‖ ^ 2 / r := by
      simp only [a, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, ← hr,
        norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le]
      field_simp
    rw [h1, h2, div_le_iff₀ hu]
    calc ‖t‖ ^ 2 ≤ (√r / 2) ^ 2 := by gcongr
      _ = 4⁻¹ * r := by
        rw [div_pow, Real.sq_sqrt hu.le]
        ring
  obtain ⟨hv, hg, hgz⟩ := h_sol a
  refine ⟨O *ᵥ a, F.mem_commonVectors.2 ⟨hv, ?_⟩, ?_⟩
  · rw [isShortFrom_iff, hF, mem_euclideanClosePairs_iff, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have h1 := F.sum_norm_sq_mulVec_freeVectors g⁻¹ hg
    have h2 := F.sum_norm_sq_mulVec_freeVectors (g * z)⁻¹ hgz
    rw [Subgroup.coe_inv] at h1 h2
    simp only [h1, h2]
    linarith
  · calc star u ⬝ᵥ O *ᵥ a = star (Oᴴ *ᵥ u) ⬝ᵥ a := by
          rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
      _ = t := by rw [dotProduct_smul, hr', smul_eq_mul, div_mul_cancel₀ t hr0]

/-- **Common bounds at the complex place.** Let the close pairs of `F` be the pairs with
`|ω₁|² + |ω₂|² < 1`, let the level have modulus at least `1`, and let size `j` mean modulus at most
`L ^ j`, where `L` is at least the dimension of `X'`. If this dimension is at least
`3 (ϱ + 1) + 1 + m`, then for points `g`, `g z` and at most `ϱ + 1` linear forms on `X'` there is a
common bound, with loss `L ^ 2`, for the vectors of `X'` killed by the forms and short from `g` and
`g z`. -/
theorem exists_isCommonBound_complex
    (hF : F.closePairs = euclideanClosePairs (BesselIndex ϱ κ) ℂ) (hlevel : 1 ≤ ‖(F.level : ℂ)‖)
    {S : GramSize J} {L : ℝ≥0} (hS : ∀ j, S.ofSize j = {c : ℂ | ‖c‖ ≤ L ^ j})
    (hL : (Fintype.card (FreeIndex ι m) : ℝ≥0) ≤ L) (hm : m ≤ 9 * (ϱ + 1))
    (h_dim : 3 * (ϱ + 1) + 1 + m ≤ Fintype.card (FreeIndex ι m)) {n : Type*} [Fintype n]
    (hn : Fintype.card n ≤ ϱ + 1) (g z : unitaryGroupOf J) (v : Matrix n (FreeIndex ι m) ℂ) :
    ∃ φ, F.IsCommonBound S (L ^ 2) (F.commonVectors g z v) φ := by
  obtain ⟨C, hC, h_ker⟩ := F.exists_rank_le_and_fixed hn v g⁻¹ (g * z)⁻¹
  set s := volumeExponent ϱ ι m with hs
  have h_card : Fintype.card (FreeIndex ι m) = s + (3 * (ϱ + 1) + 1 + m) := by
    rw [Fintype.card_fin] at h_dim ⊢
    rw [hs, volumeExponent_eq]
    omega
  -- the columns of `O` are `s + 1` orthonormal solutions
  obtain ⟨O, hO, hCO⟩ := exists_conjTranspose_mul_self_eq_one_and_mul_eq_zero (κ := Fin (s + 1)) C
    (by rw [Fintype.card_fin]; omega)
  have h_sol (t : Fin (s + 1) → ℂ) := h_ker (O *ᵥ t) (by rw [mulVec_mulVec, hCO, zero_mulVec])
  let q (u : FreeIndex ι m → ℂ) : ℝ := ∑ i, ‖(Oᴴ *ᵥ u) i‖ ^ 2
  have h_disc (u) (hu : 0 < q u) :
      Metric.closedBall 0 (√(q u) / 2) ⊆ (fun w ↦ star u ⬝ᵥ w) '' F.commonVectors g z v :=
    F.closedBall_subset_image_commonVectors hF hO h_sol hu
  have hq (u) : 0 = q u ∨ 0 < q u := (Finset.sum_nonneg fun _ _ ↦ by positivity).eq_or_lt
  refine ⟨fun u ↦ (ENNReal.ofReal (q u / 36))⁻¹, by fun_prop, fun u ↦ ?_, fun u ↦ ?_, fun j ↦ ?_⟩
  · obtain h | h := hq u
    · simp [← h]
    · exact inv_volume_le_of_closedBall_subset h (h_disc u h)
  · obtain h | h := hq u
    · simp [← h]
    refine volume_le_of_subset_closedBall h fun c hc ↦ ?_
    -- test `c` on a common vector whose product with `u` is `√(q u) / 2`
    obtain ⟨w, hw, hw_eq⟩ : ∃ w ∈ F.commonVectors g z v, star u ⬝ᵥ w = ((√(q u) / 2 : ℝ) : ℂ) :=
      h_disc u h (by simp [abs_of_nonneg])
    have h_test := F.norm_le_one_of_mem_productDifferences hF hlevel (hc w hw)
    rw [star_smul, smul_dotProduct, hw_eq, smul_eq_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h_test
    rw [mem_closedBall_zero_iff, le_div_iff₀ (Real.sqrt_pos.2 h)]
    linarith
  · have h_vecs : S.vecsOfSize j = {u : FreeIndex ι m → ℂ | ∀ i, ‖u i‖ ≤ (L : ℝ) ^ j} := by
      ext u
      simp [GramSize.mem_vecsOfSize, hS]
    rw [h_vecs]
    exact lintegral_inv_sum_norm_sq_div_pow_le hO h_card (by omega) (by exact_mod_cast hL)
      (by omega) (by omega) j

end PlaceData

end TauCeti
