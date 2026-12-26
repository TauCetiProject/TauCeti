/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Shift
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.UMD
import TauCeti.MeasureTheory.Constructions.UnitInterval.Affine
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Lebesgue.AffineLine

/-!
# Contractive multipliers of even Haar convolutions

On a translated dyadic grid, a multiplier constant on each of finitely many generations
is a Haar multiplier on each top cell. The UMD cube bound therefore controls every sum of
the corresponding even Haar convolutions with coefficients in the closed unit disk.
The coefficients are deterministic and the scales need not be consecutive. In particular
one can integrate the estimate over complex phases before removing the smooth Fourier
factors in a sharp Littlewood–Paley estimate.

The cell argument uses the top-cell expansion of
`sum_haarShiftGeneration_eq_sum_sum_haarBlockGenerator_smul_haarCoeff` and the finite
Haar multiplier bound `UMD.CubeBound.eLpNorm_sum_haarFun_smul_smul_haarCoeff_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.1 and 5.3, especially Lemma 5.3.21.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Convolution unitInterval

namespace TauCeti

open TauCeti.unitInterval

variable {ι 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] [CompleteSpace X] {p : ℝ≥0∞} {B : ℝ≥0}

private theorem UMD.CubeBound.eLpNorm_sum_smul_haar_level_le
    (hB : UMD.CubeBound 𝕜 X p B) (hp : 1 ≤ p) (ht : p ≠ ∞)
    {g : I → X} (hg : MemLp g p volume) (s : Finset ι) (l : ι → ℕ)
    (hl : InjOn l s) (c : ι → 𝕜) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    eLpNorm (fun t ↦ ∑ i ∈ s, c i • ∑ n ∈ Finset.Ico (2 ^ l i) (2 ^ (l i + 1)),
      haarFun n t • haarCoeff g n) p volume ≤ B * eLpNorm g p volume := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have := hs.to_type
  let J (i : ι) := Finset.Ico (2 ^ l i) (2 ^ (l i + 1))
  have hlog (i : ι) (n : ℕ) (hn : n ∈ J i) : Nat.log 2 n = l i :=
    Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2
  have hd : PairwiseDisjoint (↑s) J := by
    intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun n hni hnj ↦
      hij (hl hi hj ((hlog i n hni).symm.trans (hlog j n hnj)))
  let a (n : ℕ) := c (Function.invFunOn l s (Nat.log 2 n))
  have ha (i) (hi : i ∈ s) (n) (hn : n ∈ J i) : a n = c i := by
    dsimp only [a]
    rw [hlog i n hn, hl.leftInvOn_invFunOn hi]
  have hb (n) (hn : n ∈ s.biUnion J) : ‖a n‖ ≤ 1 := by
    obtain ⟨i, hi, hn⟩ := Finset.mem_biUnion.mp hn
    rw [ha i hi n hn]
    exact hc i hi
  refine le_of_eq_of_le ?_ (hB.eLpNorm_sum_haarFun_smul_smul_haarCoeff_le hp ht hg _ a hb)
  congr 1
  funext t
  rw [Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [ha i hi n hn, smul_comm]

omit [CompleteSpace X] in
private theorem randomHaarShiftGeneration_haarStep_on_cell
    {f : ℝ → X} {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2) (T : ℤ) (q : ℤ) (l : ℕ)
    {t : I} (ht : (t : ℝ) < 1)
    (hg : Integrable (fun u : I ↦ f (r * randomDyadicOffset ω T +
      q • ((2 : ℝ) ^ T * r) + (2 : ℝ) ^ T * r * u))) :
    randomHaarShiftGeneration haarStep f r (T - l) ω
      (r * randomDyadicOffset ω T + q • ((2 : ℝ) ^ T * r) + (2 : ℝ) ^ T * r * t) =
      ∑ n ∈ Finset.Ico (2 ^ l) (2 ^ (l + 1)), haarFun n t •
        haarCoeff (fun u : I ↦ f (r * randomDyadicOffset ω T +
          q • ((2 : ℝ) ^ T * r) + (2 : ℝ) ^ T * r * u)) n := by
  have hk (u : ℝ) : haarStep u =
      ∑ i ∈ Finset.range (2 ^ 0), (1 : ℝ) * haarStep (2 ^ 0 * u - i) := by simp
  have h (N : ℕ) := sum_haarShiftGeneration_eq_sum_sum_haarBlockGenerator_smul_haarCoeff
    (d := 0) (c := fun _ ↦ 1) hk (L := (2 : ℝ) ^ T * r) (by positivity)
    (r * randomDyadicOffset ω T) q N ht hg
  -- Subtract consecutive prefix expansions to isolate the requested level.
  have h' := h (l + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h l] at h'
  rw [randomHaarShiftGeneration_eq_haarShiftGeneration _ _ hr, add_left_cancel h']
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [haarBlockGenerator_zero_depth, one_mul,
    Nat.sub_add_cancel (Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hn).1)]

/-- Contractive scalar multipliers of distinct generations of the original Haar expansion
are bounded by the UMD cube constant on every realization of the grid. -/
theorem UMD.CubeBound.eLpNorm_sum_smul_randomHaarShiftGeneration_haarStep_le
    (hB : UMD.CubeBound 𝕜 X p B) (hp : 1 ≤ p) (ht : p ≠ ∞) {f : ℝ → X}
    (hf : MemLp f p volume) {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2)
    (s : Finset ι) (j : ι → ℤ) (hj : InjOn j s) (c : ι → 𝕜)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    eLpNorm (fun x ↦ ∑ i ∈ s, c i • randomHaarShiftGeneration haarStep f r (j i) ω x)
      p volume ≤ B * eLpNorm f p volume := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  -- Read the selected scales as distinct depths below the coarsest one.
  let T := s.sup' hs j
  let l (i) := (T - j i).toNat
  have he (i) (hi : i ∈ s) : T - l i = j i := by
    have hji : j i ≤ T := Finset.le_sup' j hi
    dsimp only [l]
    omega
  have hl : InjOn l s := fun i hi k hk hik ↦
    hj hi hk (by rw [← he i hi, ← he k hk, hik])
  let L := (2 : ℝ) ^ T * r
  have hL : 0 < L := by unfold L; positivity
  let a := r * randomDyadicOffset ω T
  rw [volume_eq_sum_restrict_Ico_add_zsmul a hL]
  refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun q ↦ ?_
  let φ (t : I) := a + q • L + L * t
  have hg : MemLp (f ∘ φ) p volume := (memLp_comp_unitInterval_add_mul_iff hL).2 (hf.restrict _)
  rw [← eLpNorm_comp_unitInterval_add_mul_le_mul_iff hL]
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (hB.eLpNorm_sum_smul_haar_level_le
    hp ht hg s l hl c hc)
  filter_upwards [unitInterval.ae_coe_lt_one] with t ht'
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← he i hi, randomHaarShiftGeneration_haarStep_on_cell hr ω T q (l i) ht'
    (hg.integrable hp)]
  simp only [Function.comp_def, φ, a, L]

/-- **Even Haar convolutions.** At any positive base scale, every finite combination
of distinct dyadic dilates of the Haar autocorrelation with coefficients of modulus at
most one has operator norm at most the UMD cube constant. -/
theorem UMD.CubeBound.eLpNorm_sum_smul_dyadic_convolution_haarStep_le
    (hB : UMD.CubeBound 𝕜 X p B) (hp : 1 ≤ p) (ht : p ≠ ∞) {f : ℝ → X}
    (hf : MemLp f p volume) {r : ℝ} (hr : 0 < r) (s : Finset ι) (j : ι → ℤ)
    (hj : InjOn j s) (c : ι → 𝕜) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    eLpNorm (fun x ↦ ∑ i ∈ s, c i •
      ((fun t ↦ ((2 : ℝ) ^ j i * r)⁻¹ * shiftCorrelation haarStep
        (t / ((2 : ℝ) ^ j i * r))) ⋆ f) x) p volume ≤ B * eLpNorm f p volume :=
  eLpNorm_sum_smul_dyadic_convolution_comp_le_of_randomHaarShiftGeneration_bound
    hp ht hr measurable_haarStep norm_haarStep_le support_haarStep_subset
    (hf.locallyIntegrable hp) s j id measurable_id (fun i _ ↦ c i)
    (fun _ ↦ aestronglyMeasurable_const) _ (.of_forall fun ω ↦
      hB.eLpNorm_sum_smul_randomHaarShiftGeneration_haarStep_le hp ht hf hr ω s j hj c hc)

end TauCeti
