/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin
public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Trace
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Rectangle.RademacherLocalization
import TauCeti.Analysis.Normed.Lp.MeasurableSpace

/-!
# Randomized localization of Mihlin symbols to Whitney cubes

The face expansion of a piecewise Mihlin symbol gives a randomized multiplier estimate on
the dilates of one Whitney shape. A line Hilbert multiplier bound on either the input or
output fibre suffices. The estimate retains the derivative cuts and the jumps between cubes,
and the dyadic scales may repeat.

The face coefficients retain their Rademacher bounds. Integrating their rectangular
projections and summing over coordinate subsets costs the sum of the mixed derivative
bounds times the dimension-th power of the Hilbert bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {d X Y : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private def facePoint (s : d → Fin 4) (k : ℤ) (A : Finset d) (t : d → ℝ) : d → ℝ :=
  A.piecewise (fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k + 2 ^ k * t i)
    (fun i ↦ (dyadicWhitneyPosition s i : ℝ) * 2 ^ k)

private def faceTrace (cuts : ℤ → (d → Fin 4) → d → Finset ℝ)
    (D : Finset d → EuclideanSpace ℝ d → X →L[ℂ] Y)
    (s : d → Fin 4) (k : ℤ) (A : Finset d) (t : d → ℝ) : X →L[ℂ] Y :=
  ((2 : ℝ) ^ k) ^ A.card •
    extendFrom (univ.pi fun i ↦ Ioo ((dyadicWhitneyPosition s i : ℝ) * 2 ^ k)
        ((dyadicWhitneyPosition s i + 1) * 2 ^ k) \ (cuts k s i : Set ℝ))
      (fun y ↦ D A (WithLp.toLp 2 y)) (facePoint s k A t)

omit [Fintype d] in
private theorem facePoint_bounds (s : d → Fin 4) (k : ℤ) (A : Finset d)
    {t : d → ℝ} (ht : t ∈ Icc 0 1) (i : d) :
    (dyadicWhitneyPosition s i : ℝ) * 2 ^ k ≤ facePoint s k A t i ∧
      facePoint s k A t i ≤ (dyadicWhitneyPosition s i + 1) * 2 ^ k := by
  have hti : 0 ≤ t i ∧ t i ≤ 1 := ⟨ht.1 i, ht.2 i⟩
  have hl := zpow_pos (two_pos : (0 : ℝ) < 2) k
  by_cases hi : i ∈ A <;> simp only [facePoint, Finset.piecewise, hi, ↓reduceIte] <;>
    constructor <;> nlinarith

private theorem ae_face_rectangle (s : d → Fin 4) (k : ℤ) (A : Finset d)
    (ξ : EuclideanSpace ℝ d) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : d → ℝ) 1),
      (∀ i, facePoint s k A t i < ξ i ∧ ξ i < (dyadicWhitneyPosition s i + 1) * 2 ^ k) ↔
        WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) ∧
          ∀ i ∈ A, (dyadicWhitneyPosition s i : ℝ) * 2 ^ k + 2 ^ k * t i ≤ ξ i := by
  -- At a fixed frequency, replacing a closed face cutoff by an open rectangle changes
  -- only coordinate hyperplanes in the face parameter.
  have hne : ∀ᵐ t : d → ℝ ∂volume, ∀ i,
      t i ≠ (ξ i - (dyadicWhitneyPosition s i : ℝ) * 2 ^ k) / 2 ^ k := by
    simpa only [volume_pi] using ae_all_iff.mpr fun i ↦
      Measure.ae_eval_ne (fun _ ↦ volume) i
        ((ξ i - (dyadicWhitneyPosition s i : ℝ) * 2 ^ k) / 2 ^ k)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with t ht hti
  have hface (i : d) (hi : i ∈ A) : facePoint s k A t i ≠ ξ i := by
    intro heq
    apply hti i
    simp only [facePoint, Finset.piecewise, hi, ↓reduceIte] at heq
    apply (eq_div_iff (zpow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0))).mpr
    nlinarith
  rw [interior_dyadicCube]
  constructor
  · intro h
    refine ⟨fun i _ ↦ ⟨(facePoint_bounds s k A ht i).1.trans_lt (h i).1, (h i).2⟩, ?_⟩
    intro i hi
    simpa only [facePoint, Finset.piecewise, hi, ↓reduceIte] using (h i).1.le
  · rintro ⟨hQ, hA⟩ i
    refine ⟨?_, (hQ i (mem_univ i)).2⟩
    by_cases hi : i ∈ A
    · exact lt_of_le_of_ne (by simpa [facePoint, hi] using hA i hi) (hface i hi)
    · simpa [facePoint, hi] using (hQ i (mem_univ i)).1

variable [CompleteSpace Y]

private theorem indicator_eq_sum_integral_faceTrace {p : ℝ}
    {cuts : ℤ → (d → Fin 4) → d → Finset ℝ}
    {D : Finset d → EuclideanSpace ℝ d → X →L[ℂ] Y} {K : Finset d → ℝ≥0}
    (hp : 0 < p) (hD : IsMihlinFamily p cuts D K)
    {s : d → Fin 4} (hs : s ∈ dyadicWhitneyShapes) (k : ℤ)
    (h0 : ContinuousOn (D ∅)
      (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))))
    (ξ : EuclideanSpace ℝ d) :
    (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))).indicator (D ∅) ξ =
      ∑ A : Finset d, ∫ t in Icc (0 : d → ℝ) 1,
        (faceTrace cuts D s k A t).comp (rectangleProjectionSymbol X (facePoint s k A t)
          (fun i ↦ (dyadicWhitneyPosition s i + 1) * 2 ^ k) ξ) := by
  classical
  have heq (A : Finset d) :
      (∫ t in Icc (0 : d → ℝ) 1,
        (faceTrace cuts D s k A t).comp (rectangleProjectionSymbol X (facePoint s k A t)
          (fun i ↦ (dyadicWhitneyPosition s i + 1) * 2 ^ k) ξ)) =
      ∫ t in Icc (0 : d → ℝ) 1,
        if WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s)) ∧
            ∀ i ∈ A, (dyadicWhitneyPosition s i : ℝ) * 2 ^ k + 2 ^ k * t i ≤ ξ i
          then faceTrace cuts D s k A t else 0 := by
    apply integral_congr_ae
    filter_upwards [ae_face_rectangle s k A ξ] with t ht
    simp only [rectangleProjectionSymbol_apply, ht]
    split_ifs <;> simp
  simp_rw [heq]
  by_cases hξ : WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s))
  · simp only [indicator, mem_preimage, hξ, ↓reduceIte, true_and]
    convert hD.eq_sum_smul_setIntegral_extendFrom hp hs h0 hξ using 1
    apply Finset.sum_congr rfl
    intro A _
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [faceTrace, facePoint]
    split_ifs <;> simp
  · simp [hξ]

private theorem exists_faceTrace_representatives {p : ℝ}
    {cuts : ℤ → (d → Fin 4) → d → Finset ℝ}
    {D : Finset d → EuclideanSpace ℝ d → X →L[ℂ] Y} {K : Finset d → ℝ≥0}
    (hp : 1 ≤ p) (hD : IsMihlinFamily p cuts D K)
    {s : d → Fin 4} (hs : s ∈ dyadicWhitneyShapes)
    (h0 : ∀ k, ContinuousOn (D ∅)
      (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s)))) :
    ∃ F : Finset d → ℤ → (d → ℝ) → X →L[ℂ] Y,
      (∀ A k, StronglyMeasurable (F A k)) ∧
      (∀ A k, faceTrace cuts D s k A =ᵐ[volume.restrict (Icc (0 : d → ℝ) 1)] F A k) ∧
      ∀ A, ∀ᵐ t ∂volume.restrict (Icc (0 : d → ℝ) 1),
        RadBound p (range fun k ↦ F A k t) (K A) := by
  have hm (A : Finset d) (k : ℤ) :
      AEStronglyMeasurable (faceTrace cuts D s k A) (volume.restrict (Icc (0 : d → ℝ) 1)) := by
    refine ((hD.aestronglyMeasurable_extendFrom_piecewise (zero_lt_one.trans_le hp) hs
      (h0 k) A).const_smul (((2 : ℝ) ^ k) ^ A.card)).congr ?_
    exact .of_forall fun _ ↦ rfl
  -- There are countably many scales, so one null set suffices for all representatives.
  refine ⟨fun A k ↦ (hm A k).mk _, fun A k ↦ (hm A k).stronglyMeasurable_mk,
    fun A k ↦ (hm A k).ae_eq_mk, fun A ↦ ?_⟩
  filter_upwards [hD.ae_radBound_extendFrom_piecewise hp hs h0 A,
    ae_all_iff.mpr fun k ↦ (hm A k).ae_eq_mk] with t ht heq
  have he : (fun k ↦ faceTrace cuts D s k A t) = fun k ↦ (hm A k).mk _ t := funext heq
  rw [← he]
  exact ht

private def faceIntegral (s : d → Fin 4) (k : ℤ) (A : Finset d)
    (F : (d → ℝ) → X →L[ℂ] Y) (ξ : EuclideanSpace ℝ d) : X →L[ℂ] Y :=
  ∫ t in Icc (0 : d → ℝ) 1, (F t).comp
    (rectangleProjectionSymbol X (facePoint s k A t)
      (fun i ↦ (dyadicWhitneyPosition s i + 1) * 2 ^ k) ξ)

omit [CompleteSpace Y] in
private theorem isFourierSymbol_faceIntegral (s : d → Fin 4) (k : ℤ) (A : Finset d)
    {F : (d → ℝ) → X →L[ℂ] Y} (hF : StronglyMeasurable F)
    (hi : IntegrableOn F (Icc (0 : d → ℝ) 1)) :
    IsFourierSymbol volume (faceIntegral s k A F) := by
  classical
  have hS : MeasurableSet {z : (d → ℝ) × EuclideanSpace ℝ d |
      ∀ i, facePoint s k A z.1 i < z.2 i ∧ z.2 i < (dyadicWhitneyPosition s i + 1) * 2 ^ k} :=
    PiLp.measurableSet_parameter_rectangle (facePoint s k A) (fun _ i ↦
      (dyadicWhitneyPosition s i + 1) * 2 ^ k)
      (fun i ↦ by simp only [facePoint, Finset.piecewise]; split_ifs <;> fun_prop)
      (fun _ ↦ measurable_const)
  have hm : StronglyMeasurable (Function.uncurry fun t ξ ↦ (F t).comp
      (rectangleProjectionSymbol X (facePoint s k A t)
        (fun i ↦ (dyadicWhitneyPosition s i + 1) * 2 ^ k) ξ)) := by
    convert (hF.comp_measurable measurable_fst).indicator hS using 1
    ext1 z
    rcases z with ⟨t, ξ⟩
    simp only [Function.uncurry_apply_pair, rectangleProjectionSymbol_apply,
      indicator, mem_ofPred_eq, Function.comp_apply]
    split_ifs <;> simp
  apply isFourierSymbol_integral hm hi.norm
  intro t ξ
  rw [rectangleProjectionSymbol_apply]
  split_ifs <;> simp

variable [CompleteSpace X]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C : ℝ≥0} {ι : Type*} [Fintype ι]

private theorem randomized_faceIntegral_le
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (s : d → Fin 4) (A : Finset d) (k : ι → ℤ)
    (F : ℤ → (d → ℝ) → X →L[ℂ] Y) (hF : ∀ j, StronglyMeasurable (F j))
    {K : ℝ≥0} (hrad : ∀ᵐ t ∂volume.restrict (Icc (0 : d → ℝ) 1),
      RadBound p.toReal (range fun j ↦ F j t) K)
    (g : ι → EuclideanSpace ℝ d → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ faceIntegral s (k i) A (F (k i)) ξ (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      C ^ Fintype.card d * K * eLpNorm
        (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1)
        p (volume.prod (Measure.pi fun _ ↦ ν)) := by
  classical
  have : IsFiniteMeasure (volume.restrict (Icc (0 : d → ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hb := eLpNorm_sum_fourierInv_integral_operator_rectangleProjection_le (ν := ν)
    hH hp hp_top (fun i ↦ facePoint s (k i) A)
    (fun i _ j ↦ (dyadicWhitneyPosition s j + 1) * 2 ^ k i)
    (fun i j ↦ by simp only [facePoint, Finset.piecewise]; split_ifs <;> fun_prop)
    (fun _ _ ↦ measurable_const) (fun i ↦ F (k i)) (fun i ↦ hF (k i))
    (fun _ ↦ K) (integrable_const _) (hrad.mono fun t ht ↦
      ht.mono (range_comp_subset_range k (F · t)) le_rfl) g hg hgp
  simpa only [faceIntegral, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc_pi, Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one,
    Finset.prod_const_one, mul_one] using hb

private theorem randomized_whitney_family_le
    {cuts : ℤ → (d → Fin 4) → d → Finset ℝ}
    {D : Finset d → EuclideanSpace ℝ d → X →L[ℂ] Y} {K : Finset d → ℝ≥0}
    (hD : IsMihlinFamily p.toReal cuts D K)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (s : d → Fin 4) (hs : s ∈ dyadicWhitneyShapes)
    (h0 : ∀ k, ContinuousOn (D ∅)
      (WithLp.ofLp ⁻¹' interior (dyadicCube k (dyadicWhitneyPosition s))))
    (k : ι → ℤ) (g : ι → EuclideanSpace ℝ d → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((WithLp.ofLp ⁻¹' interior (dyadicCube (k i) (dyadicWhitneyPosition s))).indicator
        (D ∅) ξ) (g i ξ)) z.1) p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (C ^ Fintype.card d * ∑ A, K A : ℝ≥0) * eLpNorm
        (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1)
        p (volume.prod (Measure.pi fun _ ↦ ν)) := by
  classical
  have : IsFiniteMeasure (volume.restrict (Icc (0 : d → ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hpR : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  obtain ⟨F, hF, heF, hrad⟩ := exists_faceTrace_representatives hpR hD hs h0
  have hi (A : Finset d) (j : ℤ) : IntegrableOn (F A j) (Icc (0 : d → ℝ) 1) :=
    Integrable.of_bound (hF A j).aestronglyMeasurable (K A)
      ((hrad A).mono fun t ht ↦ ht.norm_le (zero_lt_one.trans_le hpR) (mem_range_self j))
  let T (A : Finset d) (i : ι) := faceIntegral s (k i) A (F A (k i))
  have hsym (A : Finset d) (i : ι) : IsFourierSymbol volume (T A i) :=
    isFourierSymbol_faceIntegral s (k i) A (hF A (k i)) (hi A (k i))
  have heq (i : ι) (ξ : EuclideanSpace ℝ d) :
      (WithLp.ofLp ⁻¹' interior (dyadicCube (k i) (dyadicWhitneyPosition s))).indicator (D ∅) ξ =
        ∑ A, T A i ξ := by
    rw [indicator_eq_sum_integral_faceTrace (zero_lt_one.trans_le hpR) hD hs (k i) (h0 (k i))]
    apply Finset.sum_congr rfl
    intro A _
    exact integral_congr_ae ((heF A (k i)).mono fun t ht ↦
      congrArg (fun U : X →L[ℂ] Y ↦ U.comp (rectangleProjectionSymbol X
        (facePoint s (k i) A t) (fun j ↦ (dyadicWhitneyPosition s j + 1) * 2 ^ k i) ξ)) ht)
  have hfourier (i : ι) :
      𝓕⁻ (fun ξ ↦ ((WithLp.ofLp ⁻¹' interior (dyadicCube (k i) (dyadicWhitneyPosition s))).indicator
        (D ∅) ξ) (g i ξ)) = ∑ A, 𝓕⁻ (fun ξ ↦ T A i ξ (g i ξ)) := by
    have happly (ξ : EuclideanSpace ℝ d) :
        (∑ A, T A i ξ) (g i ξ) = ∑ A, T A i ξ (g i ξ) :=
      map_sum (ContinuousLinearMap.apply ℂ Y (g i ξ)) _ _
    simp_rw [heq, happly]
    have hfun : (fun ξ ↦ ∑ A, T A i ξ (g i ξ)) = ∑ A, (fun ξ ↦ T A i ξ (g i ξ)) := by
      ext ξ
      simp only [Finset.sum_apply]
    rw [hfun]
    exact Real.fourierInv_finsetSum _ (fun A _ ↦ (hsym A i).integrable_apply (hg i))
  have hterm (A : Finset d) :=
    randomized_faceIntegral_le (ν := ν) hH hp hp_top s A k (F A) (hF A) (hrad A) g hg hgp
  have hsum : (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((WithLp.ofLp ⁻¹' interior (dyadicCube (k i) (dyadicWhitneyPosition s))).indicator
        (D ∅) ξ) (g i ξ)) z.1) =
      ∑ A : Finset d, (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (fun ξ ↦ T A i ξ (g i ξ)) z.1) := by
    ext z
    simp only [hfourier, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_comm
  rw [hsum]
  refine (eLpNorm_sum_le hp).trans ((Finset.sum_le_sum fun A _ ↦ hterm A).trans_eq ?_)
  simp [← Finset.sum_mul, ← Finset.mul_sum]

/-- A Mihlin symbol localized to dyadic cubes of one Whitney shape has randomized bound
`C^d B`, where `C` is a line Hilbert multiplier bound on either fibre and `B` is the Mihlin
bound. The half-open cubes may have repeated scales. Derivatives may have the coordinate
cuts allowed by `MihlinBound`, and no compatibility between adjacent cubes is required. -/
theorem MihlinBound.randomized_whitney_cutoff_le
    {m : EuclideanSpace ℝ d → X →L[ℂ] Y} {B : ℝ≥0} (hm : MihlinBound p.toReal m B)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (s : d → Fin 4) (hs : s ∈ dyadicWhitneyShapes) (k : ι → ℤ)
    (g : ι → EuclideanSpace ℝ d → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator
        m ξ) (g i ξ)) z.1) p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (C ^ Fintype.card d * B : ℝ≥0) * eLpNorm
        (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1)
        p (volume.prod (Measure.pi fun _ ↦ ν)) := by
  classical
  obtain ⟨cuts, D, K, hDm, hK, hD⟩ := hm.exists_isMihlinFamily
  have heq (j : ℤ) :
      (WithLp.ofLp ⁻¹' interior (dyadicCube j (dyadicWhitneyPosition s))).indicator m =ᵐ[volume]
        (WithLp.ofLp ⁻¹' dyadicCube j (dyadicWhitneyPosition s)).indicator m := by
    have hQ : interior (dyadicCube j (dyadicWhitneyPosition s)) =ᵐ[volume]
        dyadicCube j (dyadicWhitneyPosition s) := by
      rw [interior_dyadicCube, dyadicCube_eq_pi, volume_pi]
      exact Measure.pi_Ioo_ae_eq_pi_Icc.trans Measure.pi_Ico_ae_eq_pi_Icc.symm
    filter_upwards [(PiLp.volume_preserving_ofLp d).quasiMeasurePreserving.ae hQ] with ξ hξ
    simp only [indicator, mem_preimage]
    rw [hξ]
  have hfourier (i : ι) :
      𝓕⁻ (fun ξ ↦ ((WithLp.ofLp ⁻¹' interior (dyadicCube (k i) (dyadicWhitneyPosition s))).indicator
        (D ∅) ξ) (g i ξ)) =
      𝓕⁻ (fun ξ ↦ ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator
        m ξ) (g i ξ)) := by
    rw [hDm]
    exact funext (Real.fourierInv_congr_ae ((heq (k i)).mono fun ξ hξ ↦
      congrArg (fun U : X →L[ℂ] Y ↦ U (g i ξ)) hξ))
  have hb := randomized_whitney_family_le (ν := ν) hD hH hp hp_top s hs
    (fun j ↦ by rw [hDm]; exact hm.continuousOn j s hs) k g hg hgp
  simp only [hfourier] at hb
  exact hb.trans (by gcongr)

/-- The smaller of the two line Hilbert multiplier norms controls randomized localization
on one Whitney shape. It suffices that either norm is finite. The constant is `h^d B`,
including when the other Hilbert transform is unbounded. -/
theorem MihlinBound.randomized_whitney_cutoff_le_min
    {m : EuclideanSpace ℝ d → X →L[ℂ] Y} {B : ℝ≥0} (hm : MihlinBound p.toReal m B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hfin : fourierMultiplierNorm p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ≠ ∞ ∨
      fourierMultiplierNorm p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) ≠ ∞)
    (s : d → Fin 4) (hs : s ∈ dyadicWhitneyShapes) (k : ι → ℤ)
    (g : ι → EuclideanSpace ℝ d → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator
        m ξ) (g i ξ)) z.1) p (volume.prod (Measure.pi fun _ ↦ ν)) ≤
      (min (fourierMultiplierNorm p
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
        (fourierMultiplierNorm p
          (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y))) ^ Fintype.card d * B *
        eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1)
          p (volume.prod (Measure.pi fun _ ↦ ν)) := by
  let NX := fourierMultiplierNorm p
    (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)
  let NY := fourierMultiplierNorm p
    (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y)
  have hmin : min NX NY ≠ ∞ := by
    rcases hfin with hX | hY
    · exact ne_top_of_le_ne_top hX (min_le_left _ _)
    · exact ne_top_of_le_ne_top hY (min_le_right _ _)
  have hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) (min NX NY).toNNReal ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) (min NX NY).toNNReal := by
    rcases le_total NX NY with h | h
    · left
      apply fourierMultiplierBound_iff_norm_le.mpr
      rw [ENNReal.coe_toNNReal hmin, min_eq_left h]
    · right
      apply fourierMultiplierBound_iff_norm_le.mpr
      rw [ENNReal.coe_toNNReal hmin, min_eq_right h]
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_toNNReal hmin, mul_assoc] using
    hm.randomized_whitney_cutoff_le (ν := ν) hH hp hp_top s hs k g hg hgp

end TauCeti
