/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Convergence
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Reflexive
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Reflexive
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Trim
import TauCeti.Probability.Martingale.Convergence.RadonNikodym

/-!
# Almost everywhere convergence of Haar block shifts

Replace each cancellative Haar function by a bounded real combination of its descendants
at a fixed depth. The ordered partial sums form a martingale for the dyadic filtration
sampled at the descendant block boundaries. Finite upper and lower real-sign randomized
martingale bounds give almost everywhere convergence for every Bochner `Lᵖ` input, with
the product bound on the limit, uniformly in the depth and the descendant coefficients.
The pointwise limit agrees with the existing unconditional sum in `Lᵖ`.

The coefficients may vary between parent cells. Depth zero includes the even Haar
shift and depth one includes Petermichl's odd shift. Complex Banach spaces are treated
as real spaces; no separability of the fibre is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (Haar shifts).
-/

public noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {r : ℕ} {a : ℕ → ℝ} {p : ℝ≥0∞} {A B : ℝ≥0}

/-- Ordered bounded-depth Haar block shifts of any Bochner `Lᵖ` input converge almost
everywhere. The limit satisfies the product estimate for the lower and upper real-sign
randomized martingale bounds, independently of the depth and the descendant coefficients. -/
theorem exists_ae_tendsto_sum_range_haarBlockGenerator_smul_haarCoeff
    (ha : ∀ j, 0 < j → |a j| ≤ 1)
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : I → E} (hf : MemLp f p) :
    ∃ g : I → E, MemLp g p ∧ eLpNorm g p volume ≤ (A * B : ℝ≥0) * eLpNorm f p volume ∧
      ∀ᵐ x, Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
        haarBlockGenerator r a n x • haarCoeff f (n + 1)) atTop (𝓝 (g x)) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let F := dyadicFiltration.comp (τ := fun n : ℕ ↦ 2 ^ r * (n + 1))
    ((monotone_id.add_const 1).const_mul (Nat.zero_le _))
  have hR : @HasRNPWith I (⨆ n, F n) E _ _ (volume.trim (iSup_le F.le)) :=
    (hasRNPWith_of_surjective_inclusionInDoubleDual
      (hB.surjective_inclusionInDoubleDual (𝕜 := ℝ) hp_top) (volume : Measure I)).trim
        (iSup_le F.le)
  have hbound (N : ℕ) :
      eLpNorm (fun x ↦ ∑ n ∈ Finset.range N,
        haarBlockGenerator r a n x • haarCoeff f (n + 1)) p volume ≤
        (A * B : ℝ≥0) * eLpNorm f p volume := by
    simpa only [← Fin.sum_univ_eq_sum_range] using
      eLpNorm_sum_haarBlockGenerator_smul_haarCoeff_le (r := r) ha hA hB hp hp_top hf N
  have htop : (A * B : ℝ≥0) * eLpNorm f p volume ≠ ∞ := by finiteness
  have hm := martingale_sum_range_haarBlockGenerator_smul r a (fun n ↦ haarCoeff f (n + 1))
  obtain ⟨g, -, hg, hlim⟩ :=
    hm.exists_ae_tendsto_of_hasRNPWith_of_eLpNorm_le hR hp hbound htop
  refine ⟨g, ?_, hg, hlim⟩
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    (hg.trans_lt (lt_top_iff_ne_top.mpr htop))

/-- The ordered pointwise Haar block shift converges almost everywhere to the representative
of its unconditional `Lᵖ` sum. Thus the norm and pointwise constructions give the same shift. -/
theorem ae_tendsto_sum_range_haarBlockGenerator_smul_haarCoeff
    [Fact (1 ≤ p)] (ha : ∀ j, 0 < j → |a j| ≤ 1)
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : p ≠ ∞) (f : Lp E p (volume : Measure I)) :
    ∀ᵐ x, Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      haarBlockGenerator r a n x • haarCoeff f (n + 1)) atTop
      (𝓝 ((∑' n, haarBlockShiftTermLp p r a n (haarCoeff f (n + 1))) x)) := by
  obtain ⟨g, -, -, hg⟩ := exists_ae_tendsto_sum_range_haarBlockGenerator_smul_haarCoeff (r := r)
    ha hA hB Fact.out hp (Lp.memLp f)
  have hsum :=
    (summable_haarBlockShiftTermLp_haarCoeff (r := r) ha hA hB hp f).hasSum.tendsto_sum_nat
  have hmeasure := (tendstoInMeasure_of_tendsto_Lp hsum).congr_left
    (fun N ↦ sum_haarBlockShiftTermLp_ae_eq r a (Finset.range N)
      (fun n ↦ haarCoeff f (n + 1)))
  have heq := tendstoInMeasure_ae_unique hmeasure
    (tendstoInMeasure_of_tendsto_ae (fun N ↦
      (Finset.stronglyMeasurable_fun_sum _ fun n _ ↦
        (measurable_haarBlockGenerator r a n).stronglyMeasurable.smul_const
          (haarCoeff f (n + 1))).aestronglyMeasurable) hg)
  filter_upwards [hg, heq] with x hx he
  rwa [he]

end TauCeti.unitInterval
