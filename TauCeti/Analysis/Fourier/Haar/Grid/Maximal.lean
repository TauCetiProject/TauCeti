/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Pointwise
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Constructions.UnitInterval.Affine
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Measure.Lebesgue.AffineLine
import TauCeti.Probability.Martingale.MaximalInequality.Weighted

/-!
# Maximal Haar shifts on the line

A bound on each finite shift separately does not give a pointwise majorant for averaging
limits over grids and dilations. Here the supremum over *both* integer cutoffs has `Lᵖ` norm
at most `2 p' A B ‖f‖ₚ`, uniformly in the grid, dilation and block depth. With a fixed top
scale, the partial sums sample the unit-interval block martingale on each top cell, so Doob's
inequality costs only `p'`. A window is a difference of two such partial sums.

Together with almost-everywhere convergence this gives `Lᵖ` convergence as the two cutoffs
move independently. The limiting shift retains the finite-shift bound `A B ‖f‖ₚ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.2 and 5.1 (Doob's maximal inequality and dyadic shifts).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti

open _root_.TauCeti.unitInterval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} {A B : ℝ≥0} {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ} {f : ℝ → X}
  (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
  (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
  (hB : UMD.RandomBound X true p B) (hp : 1 < p) (hp_top : p ≠ ∞) (hf : MemLp f p volume)

include hk hc hA hB hp hp_top hf

/-- On a translated grid with a fixed top scale, the maximal partial Haar shift costs at
most Doob's constant times the product of the two real-sign randomized martingale bounds. -/
theorem eLpNorm_iSup_eNorm_sum_haarShiftGeneration_le {L : ℝ} (hL : 0 < L) (a : ℝ) :
    eLpNorm (fun x ↦ ⨆ N, ‖∑ ℓ ∈ Finset.range N,
      haarShiftGeneration k (fun y ↦ f (L / 2 ^ ℓ * y))
        (a / (L / 2 ^ ℓ)) (x / (L / 2 ^ ℓ))‖ₑ) p volume ≤
      p / (p - 1) * (A * B : ℝ≥0) * eLpNorm f p volume := by
  rw [volume_eq_sum_restrict_Ico_add_zsmul a hL]
  refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun q ↦ ?_
  let b := a + q • L
  let φ := fun t : I ↦ b + L * (t : ℝ)
  have hφ := measurableEmbedding_unitInterval_add_mul b hL
  have hmap := map_volume_unitInterval_add_mul (b := b) hL
  have hg : MemLp (f ∘ φ) p volume := by
    rw [← hφ.memLp_map_measure_iff, hmap]
    exact (hf.restrict _).smul_measure ENNReal.ofReal_ne_top
  -- Normalize both norms by the same cell length.
  have hC : ENNReal.ofReal L⁻¹ ≠ 0 := by positivity
  apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal L⁻¹ ^ (1 / p).toReal)
    (by positivity) (by finiteness)).mp
  rw [mul_left_comm _ (_ * _)]
  simp only [← smul_eq_mul (ENNReal.ofReal L⁻¹ ^ (1 / p).toReal),
    ← eLpNorm_smul_measure_of_ne_zero hC, mul_assoc]
  rw [← hmap, hφ.eLpNorm_map_measure, hφ.eLpNorm_map_measure]
  let u := fun j ↦ c (j % 2 ^ d)
  have hm := martingale_sum_range_haarBlockGenerator_smul d u
    (fun n ↦ haarCoeff (f ∘ φ) (n + 1))
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hτ : Monotone (fun N : ℕ ↦ 2 ^ N - 1) :=
    fun _ _ h ↦ Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h) _
  have hmax := (hm.martingaleOnCover.comp hτ).eLpNorm_iSup_eNorm_le hpr
  rw [ENNReal.ofReal_div_sub_one hpr, ENNReal.ofReal_toReal hp_top] at hmax
  refine le_trans ?_ (hmax.trans (mul_le_mul_right (iSup_le fun n ↦ ?_) _))
  · refine le_of_eq (eLpNorm_congr_ae ?_)
    filter_upwards [unitInterval.ae_coe_lt_one] with t ht
    exact iSup_congr fun N ↦ congrArg (‖·‖ₑ)
      (sum_haarShiftGeneration_eq_sum_range_haarBlockGenerator_smul_haarCoeff
        hk hL a q N ht (hg.integrable hp.le))
  · simp_rw [← Fin.sum_univ_eq_sum_range]
    exact eLpNorm_sum_haarBlockGenerator_smul_haarCoeff_le (r := d) (a := u)
      (fun j _ ↦ hc _ (Nat.mod_lt _ (by positivity))) hA hB hp.le hp_top hg _

variable {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2)

include hr

/-- **Two-cutoff maximal inequality for Haar shifts.** The supremum over all finite windows
of generations is bounded in `Lᵖ` on every grid, uniformly in the positive dilation and the
depth of the Haar block. -/
theorem eLpNorm_iSup_eNorm_sum_randomHaarShiftGeneration_le :
    eLpNorm (fun x ↦ ⨆ m : ℤ, ⨆ n : ℤ, ‖∑ j ∈ Finset.Ico m n,
      randomHaarShiftGeneration k f r j ω x‖ₑ) p volume ≤
      2 * (p / (p - 1)) * (A * B : ℝ≥0) * eLpNorm f p volume := by
  let S := fun (m n : ℤ) (x : ℝ) ↦ ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f r j ω x
  let M := fun (n : ℤ) (x : ℝ) ↦ ⨆ m, ‖S m n x‖ₑ
  have hS (m n) : AEMeasurable (fun x ↦ ‖S m n x‖ₑ) volume :=
    (aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top (by finiteness)
      (eLpNorm_sum_randomHaarShiftGeneration_le hk hc hA hB hp.le hp_top hf hr ω m n))).eNorm
  have hM (n : ℤ) : eLpNorm (M n) p volume ≤
      p / (p - 1) * (A * B : ℝ≥0) * eLpNorm f p volume := by
    have hs : Function.Surjective (fun m : ℤ ↦ (n - m).toNat) :=
      fun N ↦ ⟨n - N, by simp⟩
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_)
      (eLpNorm_iSup_eNorm_sum_haarShiftGeneration_le hk hc hA hB hp hp_top hf
        (L := (2 : ℝ) ^ (n - 1) * r) (by positivity) (r * randomDyadicOffset ω (n - 1)))
    refine .of_forall fun x ↦ ?_
    simp only [M, S, sum_randomHaarShiftGeneration_eq_sum_haarShiftGeneration k f hr ω]
    rw [← hs.iSup_comp]
  -- Send the common upper cutoff to infinity after taking the lower supremum.
  refine (eLpNorm_le_liminf_of_ae_le_liminf (h := fun N x ↦ 2 * M N x)
    (fun N ↦ (AEMeasurable.iSup fun m ↦ hS m N).const_mul 2)
    (.iSup fun m ↦ .iSup (hS m)) ?_).trans ?_
  · refine .of_forall fun x ↦ iSup_le fun m ↦ iSup_le fun n ↦ le_liminf_of_le (h := ?_)
    rcases le_total n m with h | h
    · exact .of_forall fun _ ↦ by simp [S, Finset.Ico_eq_empty_of_le h]
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop n)] with N hN
    have heq : S m n x = S m N x - S n N x := by
      rw [eq_sub_iff_add_eq]
      simp only [S, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive m n (N : ℤ)),
        Finset.Ico_union_Ico_eq_Ico h hN]
    rw [heq, two_mul]
    have hle (j : ℤ) : ‖S j N x‖ₑ ≤ M N x := le_iSup (fun i ↦ ‖S i N x‖ₑ) j
    exact eNorm_sub_le.trans (add_le_add (hle m) (hle n))
  · refine liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun N ↦ ?_))
    rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp), mul_assoc 2, mul_assoc 2]
    exact mul_le_mul_right (hM N) _

/-- The window sums of a real Haar block shift converge in `Lᵖ` and almost everywhere to
the same limit as the fine and coarse cutoffs vary independently. The limiting bound does
not include the maximal-inequality factor. -/
theorem exists_tendsto_eLpNorm_ae_tendsto_sum_randomHaarShiftGeneration :
    ∃ g : ℝ → X, MemLp g p volume ∧
      eLpNorm g p volume ≤ (A * B : ℝ≥0) * eLpNorm f p volume ∧
      Tendsto (fun q : ℤ × ℤ ↦ eLpNorm ((fun x ↦ ∑ j ∈ Finset.Ico q.1 q.2,
        randomHaarShiftGeneration k f r j ω x) - g) p volume) (atBot ×ˢ atTop) (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun q : ℤ × ℤ ↦ ∑ j ∈ Finset.Ico q.1 q.2,
        randomHaarShiftGeneration k f r j ω x) (atBot ×ˢ atTop) (𝓝 (g x)) := by
  obtain ⟨g, hg, hb, hlim⟩ :=
    exists_memLp_ae_tendsto_sum_randomHaarShiftGeneration hk hc hA hB hp.le hp_top hf hr ω
  refine ⟨g, hg, hb, ?_, hlim⟩
  let S := fun (q : ℤ × ℤ) (x : ℝ) ↦ ∑ j ∈ Finset.Ico q.1 q.2,
    randomHaarShiftGeneration k f r j ω x
  let M := fun x ↦ ⨆ m, ⨆ n, ‖S (m, n) x‖ₑ
  have hM : MemLp M p volume := by
    apply (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2
    refine (eLpNorm_iSup_eNorm_sum_randomHaarShiftGeneration_le
      hk hc hA hB hp hp_top hf hr ω).trans_lt ?_
    have hp1 : p - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
    finiteness
  have hle (q x) : ‖S q x‖ₑ ≤ M x := le_iSup_of_le q.1 (le_iSup_of_le q.2 le_rfl)
  refine tendsto_eLpNorm_sub_of_ae_tendsto (f := S) hp_top (.of_forall fun q ↦ ?_)
    hM (C := 2) (.of_forall fun q ↦ ?_) hlim
  · exact aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top (by finiteness)
      (eLpNorm_sum_randomHaarShiftGeneration_le hk hc hA hB hp.le hp_top hf hr ω q.1 q.2))
  · filter_upwards [hlim] with x hx
    rw [eNorm_eq_self, ENNReal.coe_ofNat, two_mul]
    exact eNorm_sub_le.trans (add_le_add (hle q x)
      (le_of_tendsto hx.eNorm (.of_forall fun j ↦ hle j x)))

end TauCeti
