/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner

/-!
# The norm of a two-form with values in an inner product space

For a finite-dimensional real inner product space `E` and a two-form `F : E →L[ℝ] E →L[ℝ] V` with
values in a real inner product space `V`, this file defines the squared norm

`|F|² = ½ ∑_{j,k} |F(eⱼ, eₖ)|²`, equal to `∑_{j<k} |F(eⱼ, eₖ)|²` when `F` is alternating,

for any orthonormal basis `(eⱼ)` of `E`. It is the density of the Yang–Mills energy.

## Main results

* `TauCeti.twoFormNormSq`: the squared norm `|F|²`, with `TauCeti.twoFormNormSq_eq_sum` in any
  orthonormal basis.
* `TauCeti.sq_norm_le_two_mul_twoFormNormSq`, `TauCeti.twoFormNormSq_le`: the comparison with the
  operator norm.
* `TauCeti.twoFormNormSq_eq_vectorFormInner`: in dimension four `|F|²` is the pairing
  `LinearMap.BilinForm.vectorFormInner` of `F` with itself.
-/

public section

noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TauCeti

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The squared norm `|F|² = ½ ∑_{j,k} |F(eⱼ, eₖ)|²` of a two-form `F` with values in an inner
product space, where `(eⱼ)` is any orthonormal basis of `E` (`TauCeti.twoFormNormSq_eq_sum`). -/
def twoFormNormSq (F : E →L[ℝ] E →L[ℝ] V) : ℝ :=
  2⁻¹ * ∑ i, ∑ j, ‖F (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)‖ ^ 2

private theorem sum_norm_sq_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (T : E →L[ℝ] V)
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) :
    ∑ i, ‖T (b i)‖ ^ 2 = ∑ i, ‖T (c i)‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, ← T.hilbertSchmidtInner_eq_sum T]

/-- **The norm of a two-form in an orthonormal basis**: `|F|² = ½ ∑_{j,k} |F(eⱼ, eₖ)|²`. -/
theorem twoFormNormSq_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (F : E →L[ℝ] E →L[ℝ] V) : twoFormNormSq F = 2⁻¹ * ∑ i, ∑ j, ‖F (b i) (b j)‖ ^ 2 := by
  set c := stdOrthonormalBasis ℝ E
  rw [twoFormNormSq]
  congr 1
  calc ∑ i, ∑ j, ‖F (c i) (c j)‖ ^ 2 = ∑ i, ∑ j, ‖F (c i) (b j)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => sum_norm_sq_eq (F (c i)) c b
    _ = ∑ j, ∑ i, ‖F.flip (b j) (c i)‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [ContinuousLinearMap.flip_apply]
    _ = ∑ j, ∑ i, ‖F.flip (b j) (b i)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => sum_norm_sq_eq (F.flip (b j)) c b
    _ = ∑ i, ∑ j, ‖F (b i) (b j)‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [ContinuousLinearMap.flip_apply]

/-- The squared norm is nonnegative. -/
theorem twoFormNormSq_nonneg (F : E →L[ℝ] E →L[ℝ] V) : 0 ≤ twoFormNormSq F := by
  rw [twoFormNormSq]
  positivity

/-- The zero form has norm zero. -/
@[simp]
theorem twoFormNormSq_zero : twoFormNormSq (0 : E →L[ℝ] E →L[ℝ] V) = 0 := by
  simp [twoFormNormSq]

/-- The squared norm is quadratic in the form. -/
theorem twoFormNormSq_smul (c : ℝ) (F : E →L[ℝ] E →L[ℝ] V) :
    twoFormNormSq (c • F) = c ^ 2 * twoFormNormSq F := by
  have h (v w : E) : ‖(c • F) v w‖ ^ 2 = c ^ 2 * ‖F v w‖ ^ 2 := by simp [norm_smul, mul_pow]
  simp only [twoFormNormSq, h, ← Finset.mul_sum]
  ring

/-- Forms that differ by an isometry of the values have the same norm. -/
theorem twoFormNormSq_congr {F : E →L[ℝ] E →L[ℝ] V} {F' : E →L[ℝ] E →L[ℝ] W}
    (h : ∀ v w, ‖F v w‖ = ‖F' v w‖) : twoFormNormSq F = twoFormNormSq F' := by
  simp only [twoFormNormSq, h]

/-- The squared norm of a two-form is at most `½ d²` times the square of its operator norm. -/
theorem twoFormNormSq_le (F : E →L[ℝ] E →L[ℝ] V) :
    twoFormNormSq F ≤ 2⁻¹ * (finrank ℝ E : ℝ) ^ 2 * ‖F‖ ^ 2 := by
  rw [twoFormNormSq, mul_assoc]
  gcongr
  calc ∑ i, ∑ j, ‖F (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)‖ ^ 2
      ≤ ∑ _i : Fin (finrank ℝ E), ∑ _j : Fin (finrank ℝ E), ‖F‖ ^ 2 := by
        gcongr with i _ j _
        simpa using F.le_opNorm₂ (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)
    _ = (finrank ℝ E : ℝ) ^ 2 * ‖F‖ ^ 2 := by simp; ring

/-- The square of the operator norm of a two-form is at most twice its squared norm. -/
theorem sq_norm_le_two_mul_twoFormNormSq (F : E →L[ℝ] E →L[ℝ] V) :
    ‖F‖ ^ 2 ≤ 2 * twoFormNormSq F := by
  set b := stdOrthonormalBasis ℝ E
  set Q := ∑ i, ∑ j, ‖F (b i) (b j)‖ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hF : 2 * twoFormNormSq F = Q := by
    rw [twoFormNormSq, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  rw [hF]
  refine (Real.le_sqrt (norm_nonneg F) hQ0).1 ?_
  -- Cauchy–Schwarz for `T v = ∑ i, ⟪eᵢ, v⟫ T eᵢ`.
  have key (T : E →L[ℝ] V) (v : E) : ‖T v‖ ≤ ‖v‖ * √(∑ i, ‖T (b i)‖ ^ 2) := by
    calc ‖T v‖ = ‖∑ i, ⟪b i, v⟫ • T (b i)‖ := by
          conv_lhs => rw [← b.sum_repr' v]
          simp only [map_sum, map_smul]
      _ ≤ ∑ i, ‖⟪b i, v⟫‖ * ‖T (b i)‖ := (norm_sum_le _ _).trans_eq (by simp only [norm_smul])
      _ ≤ √(∑ i, ‖⟪b i, v⟫‖ ^ 2) * √(∑ i, ‖T (b i)‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖v‖ * √(∑ i, ‖T (b i)‖ ^ 2) := by
          rw [b.sum_sq_norm_inner_right, Real.sqrt_sq (norm_nonneg _)]
  have key' (T : E →L[ℝ] V) (v : E) : ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 * ∑ i, ‖T (b i)‖ ^ 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ ∑ i, ‖T (b i)‖ ^ 2 by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (key T v) 2
  refine F.opNorm_le_bound₂ (Real.sqrt_nonneg _) fun v w => (key (F v) w).trans ?_
  have h : √(∑ j, ‖F v (b j)‖ ^ 2) ≤ ‖v‖ * √Q := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hQ0, hQ, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => key' (F.flip (b j)) v
  calc ‖w‖ * √(∑ j, ‖F v (b j)‖ ^ 2) ≤ ‖w‖ * (‖v‖ * √Q) := by gcongr
    _ = √Q * ‖v‖ * ‖w‖ := by ring

/-- The squared norm vanishes only for the zero form. -/
@[simp]
theorem twoFormNormSq_eq_zero_iff {F : E →L[ℝ] E →L[ℝ] V} : twoFormNormSq F = 0 ↔ F = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, twoFormNormSq_zero]⟩
  have h2 := sq_norm_le_two_mul_twoFormNormSq F
  rw [h, mul_zero] at h2
  exact (ContinuousLinearMap.opNorm_zero_iff F).1
    (pow_eq_zero_iff two_ne_zero |>.1 (h2.antisymm (sq_nonneg _)))

/-- **In dimension four** `|F|²` is the pairing of `F` with itself of
`LinearMap.BilinForm.vectorFormInner`, when `F̂` is `F` read as a linear map on `⋀² E`. -/
theorem twoFormNormSq_eq_vectorFormInner (hE : finrank ℝ E = 4) {F : E →L[ℝ] E →L[ℝ] V}
    {F' : ⋀[ℝ]^2 E →ₗ[ℝ] V} (hF : ∀ v w, F' (exteriorPower.ιMulti ℝ 2 ![v, w]) = F v w) :
    twoFormNormSq F = LinearMap.BilinForm.vectorFormInner (innerₗ V) 2 F' F' := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  have hs (v : E) : F v v = 0 := by
    rw [← hF, AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide), map_zero]
  have hw (v w : E) : ‖F w v‖ = ‖F v w‖ := by
    have h : F v w + F w v = 0 := by simpa [hs, add_comm] using hs (v + w)
    rw [eq_neg_of_add_eq_zero_right h, norm_neg]
  rw [twoFormNormSq_eq_sum b, LinearMap.BilinForm.vectorFormInner_two_eq_sum_fin_four _ b]
  simp only [hF, innerₗ_apply_apply, real_inner_self_eq_norm_sq, Fin.sum_univ_four, hs,
    hw (b 0) (b 1), hw (b 0) (b 2), hw (b 0) (b 3), hw (b 1) (b 2), hw (b 1) (b 3),
    hw (b 2) (b 3), norm_zero]
  ring

end TauCeti
