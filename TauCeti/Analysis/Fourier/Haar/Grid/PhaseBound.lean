/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Steinhaus
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Steinhaus
import TauCeti.Analysis.Fourier.Haar.Grid.Shift
import TauCeti.MeasureTheory.Constructions.UnitInterval.Affine
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Lebesgue.AffineLine

/-!
# One-sided phase estimates for dyadic Haar convolutions

An upper Steinhaus estimate on zero-start Paley–Walsh cubes bounds phase-randomized
Haar generations on every translated dyadic grid of the line. The same constant bounds
the randomized convolutions obtained by averaging grids. The generator can be any
measurable function supported on the unit cell and bounded by one. In particular,
the even correlation of the Haar step gives the convolution estimate used to localize
frequency projections to dyadic bands.

The cell transfer uses the single-generation identity on each top cell from
`TauCeti.Analysis.Fourier.Haar.Grid.Shift`. The generator contraction and averaging
are those of `TauCeti.Analysis.Fourier.Haar.Grid.Steinhaus`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 and Lemma 5.3.21.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal Convolution unitInterval

namespace TauCeti

open _root_.TauCeti.unitInterval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ} {C : ℝ≥0∞} {f : ℝ → X}

section Generations

variable {q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
  (hC : UMD.SteinhausCubeUpperBound X p q C)
  (hf : MemLp f q volume)

include hp hq hC hf

/-- On the line, the upper Steinhaus cube bound controls any distinct generations
below a common top scale, uniformly in the length and position of the top cells. -/
theorem eLpNorm_steinhausMoment_haarShiftGeneration_haarStep_le
    {L : ℝ} (hL : 0 < L) (a : ℝ) {m : ℕ} {ℓ : Fin m → ℕ} (hℓ : Function.Injective ℓ) :
    eLpNorm (fun x ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin m ↦
      haarShiftGeneration haarStep (fun y ↦ f (L / 2 ^ ℓ i * y))
        (a / (L / 2 ^ ℓ i)) (x / (L / 2 ^ ℓ i))))) q volume ≤ C * eLpNorm f q volume := by
  rw [volume_eq_sum_restrict_Ico_add_zsmul a hL]
  refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun b ↦ ?_
  let φ : I → ℝ := fun s ↦ a + b • L + L * (s : ℝ)
  have hg : MemLp (f ∘ φ) q volume := (memLp_comp_unitInterval_add_mul_iff hL).2 (hf.restrict _)
  rw [← eLpNorm_comp_unitInterval_add_mul_le_mul_iff hL]
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_)
    (eLpNorm_steinhausMoment_sum_Ico_haarFun_smul_haarCoeff_le hp hq hC hg hℓ)
  filter_upwards [unitInterval.ae_coe_lt_one] with t ht
  simp only [Function.comp_apply, φ]
  refine congrArg ENNReal.ofReal (congrArg (steinhausMoment p) (funext fun i ↦ ?_))
  have hk : ∀ u : ℝ, haarStep u =
      ∑ j ∈ Finset.range (2 ^ 0), (1 : ℝ) * haarStep (2 ^ (0 : ℕ) * u - j) := by simp
  rw [haarShiftGeneration_eq_sum_haarBlockGenerator_smul_haarCoeff_on_cell
    (d := 0) (c := fun _ ↦ 1) hk hL a b (ℓ i) ht (hg.integrable hq)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [haarBlockGenerator_zero_depth, one_mul,
    Nat.sub_add_cancel (Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hj).1), Function.comp_def]

/-- On every realization of the grid digits, independently randomized Haar generations
at distinct integer scales obey the upper cube estimate. -/
theorem eLpNorm_steinhausMoment_randomHaarShiftGeneration_haarStep_le
    {r : ℝ} (hr : 0 < r) (ω : ℤ → Fin 2) {m : ℕ} {j : Fin m → ℤ}
    (hj : Function.Injective j) :
    eLpNorm (fun x ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin m ↦
      randomHaarShiftGeneration haarStep f r (j i) ω x))) q volume ≤ C * eLpNorm f q volume := by
  obtain ⟨T, hT⟩ := (Set.finite_range j).bddAbove
  let ℓ (i : Fin m) := (T - j i).toNat
  have he (i : Fin m) : j i = T - ℓ i := by
    have := hT (Set.mem_range_self i)
    unfold ℓ
    omega
  have hℓ : Function.Injective ℓ := fun i k h ↦ hj (by rw [he i, he k, h])
  refine le_of_eq_of_le (congrArg (fun g ↦ eLpNorm g q volume) ?_)
    (eLpNorm_steinhausMoment_haarShiftGeneration_haarStep_le hp hq hC hf
      (L := (2 : ℝ) ^ T * r) (by positivity) (r * randomDyadicOffset ω T) hℓ)
  funext x
  refine congrArg ENNReal.ofReal (congrArg (steinhausMoment p) (funext fun i ↦ ?_))
  rw [he i, randomHaarShiftGeneration_eq_haarShiftGeneration haarStep f hr]

end Generations

/-- The upper zero-start Paley–Walsh phase estimate bounds the joint spatial and phase
norm of dyadic correlation convolutions at any finite collection of distinct scales.
The constant is unchanged for every positive base scale and every measurable generator
supported on the unit cell with modulus at most one. Taking `k = haarStep` gives the
even Haar convolutions. -/
theorem eLpNorm_sum_phase_smul_dyadic_convolution_prod_le
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} {ε : ι → Ω → Circle}
    (hε : IndependentPhases μ ε) (hp : 1 ≤ p)
    (hC : UMD.SteinhausCubeUpperBound X p (ENNReal.ofReal p) C)
    {k : ℝ → ℝ} (hk : Measurable k) (hkn : ∀ t, ‖k t‖ ≤ 1)
    (hks : Function.support k ⊆ Ico 0 1) (hf : MemLp f (ENNReal.ofReal p) volume)
    {r : ℝ} (hr : 0 < r) {j : ι → ℤ} (hj : Function.Injective j) :
    eLpNorm (fun z : ℝ × Ω ↦ ∑ i, (ε i z.2 : ℂ) •
      ((fun t ↦ ((2 : ℝ) ^ j i * r)⁻¹ *
        shiftCorrelation k (t / ((2 : ℝ) ^ j i * r))) ⋆ f) z.1)
          (ENNReal.ofReal p) (volume.prod μ) ≤ C * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine
    eLpNorm_sum_phase_smul_dyadic_convolution_prod_le_of_randomHaarShiftGeneration_haarStep_bound
      hε hp' ENNReal.ofReal_ne_top hk hkn hks (hf.locallyIntegrable hp') hr j _
      (Filter.Eventually.of_forall fun ω ↦ ?_)
  have := hε.independent.isProbabilityMeasure
  let G (i : ι) := randomHaarShiftGeneration haarStep f r (j i) ω
  have hG (i : ι) : AEStronglyMeasurable (G i) volume :=
    ((stronglyMeasurable_randomHaarShiftGeneration measurable_haarStep
      hf.aestronglyMeasurable r (j i)).comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hm := (aestronglyMeasurable_sum_smul_prod (fun i y ↦ (ε i y : ℂ)) G
    (μ := μ) (fun i ↦ (hε.measurable i).subtypeVal.aestronglyMeasurable) hG).prod_swap
  refine le_of_eq_of_le (eLpNorm_prod_eq_eLpNorm_eLpNorm hm) ?_
  let e := Fintype.equivFin ι
  refine le_of_eq_of_le (congrArg (fun g ↦ eLpNorm g (ENNReal.ofReal p) volume) ?_)
    (eLpNorm_steinhausMoment_randomHaarShiftGeneration_haarStep_le hp hp' hC hf hr ω
      (hj.comp e.symm.injective))
  funext x
  exact hε.eLpNorm_sum_smul_eq_ofReal_steinhausMoment e (fun i ↦ G i x) p

end TauCeti
