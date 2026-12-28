/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Data.ENNReal.Inv
import TauCeti.Topology.Algebra.Order.Field

/-!
# Box-counting dimension of Hölder graphs

Let `f : X → E` be Hölder continuous of exponent `γ` on a subset `A` of a pseudo-emetric space, with
values in a real seminormed space `E` of finite dimension `n`. Over a ball of radius `ε` centred in
`A`, the values of `f` lie in a ball of radius `C ε ^ γ`, which is covered by
`O(ε ^ (-(1 - γ) n))` balls of radius `ε`. Hence the graph of `f` over `A`, in the product metric of
`X × E`, has upper box-counting dimension at most `upperBoxDim A + n (1 - γ)`. For a real function
on a bounded interval this is the classical bound `2 - γ`.

## Main results

* `HolderOnWith.coveringNumber_graphOn_le`: the bound for the covering number of the graph at a
  fixed radius, by the covering numbers of `A` and of a ball that contains the oscillation of `f`.
* `HolderOnWith.upperBoxDim_graphOn_le`: the bound for graphs of Hölder functions. The difference
  `1 - γ` is truncated at `0`, and the bound also holds for `γ > 1`.

## References

* C. J. Bishop, Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Lemma 5.1.2.
-/

public section

open Filter Metric Module Set Topology
open scoped ENNReal NNReal

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace TauCeti

/-- A ball of radius `C ε ^ γ` in a space of dimension `n` is covered by a constant multiple of
`ε ^ (-(1 - γ) n)` balls of radius `ε ≤ 1`. -/
private theorem coveringNumber_closedBall_mul_rpow_le (x : E) (C γ : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (coveringNumber ε (closedBall x (C * ε ^ (γ : ℝ) : ℝ≥0)) : ℝ≥0∞) ≤
      (1 + 2 * C) ^ finrank ℝ E *
        (ε : ℝ≥0∞)⁻¹ ^ ((finrank ℝ E * (1 - γ) : ℝ≥0) : ℝ) := by
  have h0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε.ne'
  have h1 : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ := ENNReal.one_le_inv.2 (by exact_mod_cast hε1)
  have hγ : 1 - (γ : ℝ) ≤ ((1 - γ : ℝ≥0) : ℝ) := by
    rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add
  have hpow : (ε : ℝ≥0∞) ^ (γ : ℝ) / ε ≤ (ε : ℝ≥0∞)⁻¹ ^ ((1 - γ : ℝ≥0) : ℝ) := by
    calc (ε : ℝ≥0∞) ^ (γ : ℝ) / ε = (ε : ℝ≥0∞)⁻¹ ^ (1 - (γ : ℝ)) := by
          rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub,
            ENNReal.rpow_sub _ _ h0 ENNReal.coe_ne_top, ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le h1 hγ
  have h2 : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ ((1 - γ : ℝ≥0) : ℝ) := by
    simpa using ENNReal.rpow_le_rpow h1 (1 - γ : ℝ≥0).coe_nonneg
  calc (coveringNumber ε (closedBall x (C * ε ^ (γ : ℝ) : ℝ≥0)) : ℝ≥0∞)
      ≤ (1 + 2 * ((C * ε ^ (γ : ℝ) : ℝ≥0) : ℝ≥0∞) / ε) ^ finrank ℝ E :=
        coveringNumber_le_of_subset_closedBall subset_rfl
    _ ≤ ((1 + 2 * C) * (ε : ℝ≥0∞)⁻¹ ^ ((1 - γ : ℝ≥0) : ℝ)) ^ finrank ℝ E := by
        gcongr
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg, add_mul, one_mul,
          ← mul_assoc, mul_div_assoc]
        gcongr
    _ = _ := by
        rw [mul_pow, NNReal.coe_mul, mul_comm (_ : ℝ), NNReal.coe_natCast, ENNReal.rpow_mul,
          ENNReal.rpow_natCast]

end TauCeti

open TauCeti

/-- If `f` is Hölder continuous on `A`, then the covering number of its graph over `A` at radius
`2 ε` is at most the product of the covering numbers at radius `ε` of `A` and of the ball of radius
`C ε ^ γ`, which contains the oscillation of `f` at scale `ε`. -/
theorem HolderOnWith.coveringNumber_graphOn_le {X F : Type*} [PseudoEMetricSpace X]
    [SeminormedAddCommGroup F] {f : X → F} {A : Set X} {C γ ε : ℝ≥0}
    (hf : HolderOnWith C γ f A) :
    coveringNumber (2 * ε) (A.graphOn f) ≤
      coveringNumber ε A * coveringNumber ε (closedBall (0 : F) (C * ε ^ (γ : ℝ) : ℝ≥0)) := by
  set r : ℝ≥0 := C * ε ^ (γ : ℝ) with hr
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  -- if one of the factors is infinite, then so is the product, since neither factor is zero
  by_cases hA : coveringNumber ε A = ⊤
  · rw [hA, ENat.top_mul (coveringNumber_pos_iff.2 (nonempty_closedBall.2 r.coe_nonneg)).ne']
    exact le_top
  by_cases hball : coveringNumber ε (closedBall (0 : F) r) = ⊤
  · rw [hball, ENat.mul_top (coveringNumber_pos_iff.2 hAne).ne']
    exact le_top
  have hN := isCover_minimalCover hA
  have hT := isCover_minimalCover hball
  -- the points `(c, f c + y)`, with `c` in the net of `A` and `y` in the net of the ball
  have hcover : IsCover ε (A.graphOn f)
      ((fun p : X × F ↦ (p.1, f p.1 + p.2)) ''
        (minimalCover ε A ×ˢ minimalCover ε (closedBall (0 : F) r))) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := hN hx
    have hfr : f x - f c ∈ closedBall (0 : F) r := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm, ← coe_nnDist, NNReal.coe_le_coe,
        ← edist_le_coe, hr, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg]
      exact (hf x hx c (minimalCover_subset hc)).trans (by gcongr; exact hxc)
    obtain ⟨y, hy, hxy⟩ := hT hfr
    refine ⟨_, ⟨(c, y), ⟨hc, hy⟩, rfl⟩, ?_⟩
    have hfy : edist (f x) (f c + y) ≤ ε := by
      rwa [← edist_sub_right _ _ (f c), add_sub_cancel_left]
    exact (Prod.edist_eq _ _).trans_le (max_le hxc hfy)
  refine (coveringNumber_two_mul_le_externalCoveringNumber ε _).trans
    (hcover.externalCoveringNumber_le_encard.trans ((encard_image_le _ _).trans ?_))
  rw [encard_prod, encard_minimalCover hA, encard_minimalCover hball]

/-- **Box-counting dimension of a Hölder graph.** If `f : X → E` is Hölder continuous of exponent
`γ` on `A`, then its graph over `A`, in the product metric of `X × E`, has upper box-counting
dimension at most `upperBoxDim A + finrank ℝ E * (1 - γ)`. The subtraction is truncated at `0`. -/
theorem HolderOnWith.upperBoxDim_graphOn_le {X : Type*} [PseudoEMetricSpace X] {f : X → E}
    {A : Set X} {C γ : ℝ≥0} (hf : HolderOnWith C γ f A) :
    upperBoxDim (A.graphOn f) ≤ upperBoxDim A + finrank ℝ E * (1 - γ) := by
  set e : ℝ≥0 := finrank ℝ E * (1 - γ) with he
  have hec : (finrank ℝ E * (1 - γ) : ℝ≥0∞) = e := by simp [he]
  rw [hec, ← tsub_le_iff_right]
  refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
  rw [tsub_le_iff_right, ← ENNReal.coe_add]
  -- it is enough to bound the covering numbers at the radii `2 ε`
  have hhalf : Tendsto (fun δ : ℝ≥0 ↦ δ / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    (tendsto_const_mul_nhdsGT_zero (inv_pos.2 two_pos)).congr fun δ ↦ inv_mul_eq_div 2 δ
  refine upperBoxDim_le_of_eventually_le_mul
    (C := (1 + 2 * C) ^ finrank ℝ E * 2 ^ ((d + e : ℝ≥0) : ℝ)) (by finiteness) ?_
  filter_upwards [hhalf.eventually (eventually_coveringNumber_le_of_upperBoxDim_lt hd),
    hhalf.eventually (Ioc_mem_nhdsGT zero_lt_one)] with δ hN hδ
  obtain ⟨ε, rfl⟩ : ∃ ε, δ = 2 * ε := ⟨δ / 2, by rw [mul_div_cancel₀ _ two_ne_zero]⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hN hδ
  have hT := coveringNumber_closedBall_mul_rpow_le (0 : E) C γ hδ.1 hδ.2
  calc (coveringNumber (2 * ε) (A.graphOn f) : ℝ≥0∞)
      ≤ ((coveringNumber ε A *
          coveringNumber ε (closedBall (0 : E) (C * ε ^ (γ : ℝ) : ℝ≥0)) : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 hf.coveringNumber_graphOn_le
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) *
          ((1 + 2 * C) ^ finrank ℝ E * (ε : ℝ≥0∞)⁻¹ ^ (e : ℝ)) := by
        rw [ENat.toENNReal_mul]
        gcongr
    _ = (1 + 2 * C) ^ finrank ℝ E * (ε : ℝ≥0∞)⁻¹ ^ ((d + e : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_add, ENNReal.rpow_add_of_nonneg _ _ d.coe_nonneg e.coe_nonneg]
        ring
    _ = _ := by
        have h2 : (ε : ℝ≥0∞)⁻¹ = 2 * ((2 * ε : ℝ≥0) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.mul_inv (by simp) (by simp),
            ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
        rw [h2, ENNReal.mul_rpow_of_nonneg _ _ (d + e : ℝ≥0).coe_nonneg, mul_assoc]
