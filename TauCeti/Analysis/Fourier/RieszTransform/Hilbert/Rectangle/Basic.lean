/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Indicator

/-!
# Rectangular frequency projections from Hilbert transforms

A projection onto a bounded open frequency rectangle is a product of coordinate interval
projections. Away from the boundary hyperplanes, it is an alternating sum of modulations
of the tensor Hilbert symbol, with coefficient `(i / 2)^d`.

A line Hilbert multiplier bound `C` gives the rectangular projection bound `C^d` on
arbitrary complex Banach fibres. The estimate is independent of the rectangle's location
and side lengths, and includes empty rectangles and the zero-dimensional identity.
These are the sharp localization operators used in higher-dimensional frequency decompositions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.5.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {d X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The operator-valued Fourier symbol projecting onto the rectangle with coordinate
intervals `(a i, b i)`. In dimension zero it is the identity. -/
def rectangleProjectionSymbol (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (a b : d → ℝ) : EuclideanSpace ℝ d → X →L[ℂ] X :=
  {ξ | ∀ i, a i < ξ i ∧ ξ i < b i}.indicator (fun _ ↦ ContinuousLinearMap.id ℂ X)

open Classical in
/-- The rectangle symbol is the identity precisely inside all its coordinate intervals. -/
@[simp]
theorem rectangleProjectionSymbol_apply (a b : d → ℝ) (ξ : EuclideanSpace ℝ d) :
    rectangleProjectionSymbol X a b ξ =
      if ∀ i, a i < ξ i ∧ ξ i < b i then ContinuousLinearMap.id ℂ X else 0 := by
  classical
  simp only [rectangleProjectionSymbol, indicator, mem_ofPred_eq]

/-- Applying the rectangle symbol to a function restricts it to the open rectangle. -/
theorem rectangleProjectionSymbol_apply_eq_indicator (a b : d → ℝ)
    (g : EuclideanSpace ℝ d → X) :
    (fun ξ ↦ rectangleProjectionSymbol X a b ξ (g ξ)) =
      {ξ : EuclideanSpace ℝ d | ∀ j, a j < ξ j ∧ ξ j < b j}.indicator g := by
  rw [rectangleProjectionSymbol, Set.indicator_continuousLinearMap_id_apply]

/-- Composing an operator with the rectangle symbol restricts the constant operator
family to the open rectangle. -/
theorem comp_rectangleProjectionSymbol_eq_indicator
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (a b : d → ℝ) (A : X →L[ℂ] Y) :
    (fun ξ ↦ A.comp (rectangleProjectionSymbol X a b ξ)) =
      {ξ : EuclideanSpace ℝ d | ∀ j, a j < ξ j ∧ ξ j < b j}.indicator (fun _ ↦ A) := by
  simpa only [rectangleProjectionSymbol, ContinuousLinearMap.comp_id] using
    (comp_indicator_const (s := {ξ : EuclideanSpace ℝ d | ∀ j, a j < ξ j ∧ ξ j < b j})
      (ContinuousLinearMap.id ℂ X) A.comp A.comp_zero)

/-- One empty coordinate interval makes the entire rectangle projection zero. -/
theorem rectangleProjectionSymbol_eq_zero {a b : d → ℝ} (i : d) (hi : b i ≤ a i) :
    rectangleProjectionSymbol X a b = 0 := by
  ext ξ x
  have hn : ¬ ∀ j, a j < ξ j ∧ ξ j < b j := by
    intro h
    exact (not_lt_of_ge hi) ((h i).1.trans (h i).2)
  simp [rectangleProjectionSymbol_apply, hn]

/-- Replacing each upper endpoint by its maximum with the lower endpoint leaves the
rectangle projection unchanged, including when a coordinate interval is empty. -/
@[simp]
theorem rectangleProjectionSymbol_max (a b : d → ℝ) :
    rectangleProjectionSymbol X a (fun i ↦ max (a i) (b i)) =
      rectangleProjectionSymbol X a b := by
  classical
  by_cases hab : ∀ i, a i ≤ b i
  · simp only [max_eq_right (hab _)]
  · obtain ⟨i, hi⟩ := not_forall.mp hab
    have hba := le_of_not_ge hi
    rw [rectangleProjectionSymbol_eq_zero (X := X) i (max_le le_rfl hba),
      rectangleProjectionSymbol_eq_zero i hba]

/-- In dimension zero the rectangle projection is the identity symbol. -/
@[simp]
theorem rectangleProjectionSymbol_of_isEmpty [IsEmpty d] (a b : d → ℝ) :
    rectangleProjectionSymbol X a b = fun _ ↦ ContinuousLinearMap.id ℂ X := by
  funext ξ
  simp [rectangleProjectionSymbol_apply]

/-- Rectangle symbols factor into the scalar coordinate interval symbols. -/
theorem rectangleProjectionSymbol_eq_prod [Fintype d] (a b : d → ℝ)
    (ξ : EuclideanSpace ℝ d) :
    rectangleProjectionSymbol X a b ξ =
      (∏ i, (intervalProjectionSymbol ℂ (a i) (b i) (ξ i)) 1) •
        ContinuousLinearMap.id ℂ X := by
  classical
  simp only [intervalProjectionSymbol_apply_one, Fintype.prod_boole,
    rectangleProjectionSymbol_apply]
  split_ifs <;> simp

/-- The rectangle symbol is strongly measurable in operator norm. -/
@[fun_prop]
theorem stronglyMeasurable_rectangleProjectionSymbol [Countable d] (a b : d → ℝ) :
    StronglyMeasurable (rectangleProjectionSymbol X a b) := by
  apply stronglyMeasurable_const.indicator
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hm : Measurable (fun ξ : EuclideanSpace ℝ d ↦ ξ i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (d → ℝ))
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)

variable [Fintype d]

/-- The half-open and open rectangle projection symbols agree almost everywhere.
This allows exact partitions by half-open boxes without changing multiplier bounds. -/
theorem rectangleProjectionSymbol_ae_eq_indicator_pi_Ico (a b : d → ℝ) :
    rectangleProjectionSymbol X a b =ᵐ[volume]
      (WithLp.ofLp ⁻¹' Set.pi univ fun i ↦ Ico (a i) (b i)).indicator
        (fun _ ↦ ContinuousLinearMap.id ℂ X) := by
  have he : Set.pi univ (fun i ↦ Ioo (a i) (b i)) =ᵐ[volume]
      Set.pi univ (fun i ↦ Ico (a i) (b i)) :=
    Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ico
  have hopen : {ξ : EuclideanSpace ℝ d | ∀ i, a i < ξ i ∧ ξ i < b i} =
      WithLp.ofLp ⁻¹' Set.pi univ fun i ↦ Ioo (a i) (b i) := by
    ext ξ
    simp
  rw [rectangleProjectionSymbol, hopen]
  exact indicator_ae_eq_of_ae_eq_set
    ((PiLp.volume_preserving_ofLp d).quasiMeasurePreserving.preimage_ae_eq he)

/-- Rectangular projection symbols are uniformly essentially bounded and measurable on
each vector, whether or not the projection is bounded on the chosen `Lᵖ` space. -/
theorem isFourierSymbol_rectangleProjectionSymbol (a b : d → ℝ) :
    IsFourierSymbol volume (rectangleProjectionSymbol X a b) := by
  refine isFourierSymbol_iff.mpr ⟨⟨1, .of_forall fun ξ ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [rectangleProjectionSymbol_apply]
    split_ifs
    · exact ContinuousLinearMap.norm_id_le
    · simp
  · exact ((ContinuousLinearMap.apply ℂ X x).continuous.comp_stronglyMeasurable
      (stronglyMeasurable_rectangleProjectionSymbol a b)).aestronglyMeasurable

/-- A rectangle projection is an alternating sum of the tensor Hilbert symbols translated
to its corners, almost everywhere. Each subset chooses the upper rather than lower
endpoint in the corresponding coordinates. -/
theorem rectangleProjectionSymbol_ae_eq_sum_rieszSymbol_prod [DecidableEq d]
    {a b : d → ℝ} (hab : ∀ i, a i ≤ b i) :
    rectangleProjectionSymbol X a b =ᵐ[volume]
      fun ξ ↦ (Complex.I / 2) ^ Fintype.card d •
        ∑ s ∈ (Finset.univ : Finset d).powerset,
          ((-1 : ℂ) ^ s.card *
            (∏ i ∈ Finset.univ \ s, rieszSymbol (1 : ℝ) (ξ i - a i)) *
            ∏ i ∈ s, rieszSymbol (1 : ℝ) (ξ i - b i)) • ContinuousLinearMap.id ℂ X := by
  have heq (i : d) : ∀ᵐ ξ : EuclideanSpace ℝ d ∂volume,
      intervalProjectionSymbol ℂ (a i) (b i) (ξ i) = (Complex.I / 2) •
        (rieszSymbol (1 : ℝ) (ξ i - a i) • ContinuousLinearMap.id ℂ ℂ -
          rieszSymbol (1 : ℝ) (ξ i - b i) • ContinuousLinearMap.id ℂ ℂ) := by
    have hq := (Measure.quasiMeasurePreserving_eval
      (fun _ : d ↦ (volume : Measure ℝ)) i).comp
        (PiLp.volume_preserving_ofLp d).quasiMeasurePreserving
    simpa only [Function.comp_apply, Function.eval_apply] using hq.ae
      (intervalProjectionSymbol_ae_eq_smul_sub_rieszSymbol (X := ℂ) (hab i))
  filter_upwards [ae_all_iff.mpr heq] with ξ hξ
  have hi (i : d) : (intervalProjectionSymbol ℂ (a i) (b i) (ξ i)) 1 =
      (Complex.I / 2) *
        (rieszSymbol (1 : ℝ) (ξ i - a i) - rieszSymbol (1 : ℝ) (ξ i - b i)) := by
    simpa using congrArg (fun A : ℂ →L[ℂ] ℂ ↦ A 1) (hξ i)
  rw [rectangleProjectionSymbol_eq_prod]
  simp_rw [hi]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_sub,
    mul_smul, Finset.sum_smul]

variable [CompleteSpace X] {p : ℝ≥0∞} {C : ℝ≥0}

/-- The tensor product of coordinate Hilbert symbols has the dimension-th power of a line
Hilbert bound. This includes the identity in dimension zero. -/
theorem FourierMultiplierBound.rieszSymbol_prod
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : p ≠ 0) :
    FourierMultiplierBound p
      (fun ξ : EuclideanSpace ℝ d ↦
        (∏ i, rieszSymbol (1 : ℝ) (ξ i)) • ContinuousLinearMap.id ℂ X)
      (C ^ Fintype.card d) := by
  classical
  have hi (i : d) : FourierMultiplierBound p
      (fun ξ : EuclideanSpace ℝ d ↦
        rieszSymbol (1 : ℝ) (ξ i) • ContinuousLinearMap.id ℂ X) C := by
    have hv : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    simpa only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] using
      (fourierMultiplierBound_comp_inner_iff hp hv
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X)).mpr h
  simpa only [Finset.prod_const, Finset.card_univ] using
    (fourierMultiplierBound_finsetProd (s := Finset.univ) (C := fun _ ↦ C)
      (fun i _ ↦ hi i))

/-- A line Hilbert bound controls every bounded rectangular projection with its
dimension-th power. The fibre need not be UMD or a Hilbert space. -/
theorem FourierMultiplierBound.rectangleProjection_of_hilbert
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (a b : d → ℝ) :
    FourierMultiplierBound p (rectangleProjectionSymbol X a b) (C ^ Fintype.card d) := by
  classical
  have hi (i : d) : FourierMultiplierBound p
      (fun ξ : EuclideanSpace ℝ d ↦ intervalProjectionSymbol X (a i) (b i) (ξ i)) C := by
    have hv : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    simpa only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] using
      (fourierMultiplierBound_comp_inner_iff
        ((zero_lt_one.trans_le hp).ne') hv (intervalProjectionSymbol X (a i) (b i))).mpr
          (h.intervalProjection_of_hilbert hp (a i) (b i))
  have hb := fourierMultiplierBound_finsetProd (s := Finset.univ)
    (m := fun i (ξ : EuclideanSpace ℝ d) ↦ (intervalProjectionSymbol ℂ (a i) (b i) (ξ i)) 1)
    (C := fun _ ↦ C) (fun i _ ↦ by simpa only [intervalProjectionSymbol_one_smul_id] using hi i)
  simpa only [← rectangleProjectionSymbol_eq_prod, Finset.prod_const,
    Finset.card_univ] using hb

/-- A line Hilbert bound controls the projection onto any product of half-open intervals
by its dimension-th power. -/
theorem FourierMultiplierBound.indicator_pi_Ico_of_hilbert
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (a b : d → ℝ) :
    FourierMultiplierBound p
      (((WithLp.ofLp ⁻¹' Set.pi univ fun i ↦ Ico (a i) (b i)) : Set (EuclideanSpace ℝ d)).indicator
        (fun _ ↦ ContinuousLinearMap.id ℂ X)) (C ^ Fintype.card d) :=
  (h.rectangleProjection_of_hilbert hp a b).congr
    (rectangleProjectionSymbol_ae_eq_indicator_pi_Ico a b)

/-- Every rectangular frequency projection has multiplier norm at most the dimension-th
power of the line Hilbert norm, allowing infinite norms and dimension zero. -/
theorem fourierMultiplierNorm_rectangleProjectionSymbol_le_hilbert_pow
    (hp : 1 ≤ p) (a b : d → ℝ) :
    fourierMultiplierNorm p (rectangleProjectionSymbol X a b) ≤
      fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) ^ Fintype.card d := by
  cases isEmpty_or_nonempty d with
  | inl hd =>
    rw [rectangleProjectionSymbol_of_isEmpty]
    simpa only [Fintype.card_of_isEmpty, pow_zero, ENNReal.coe_one] using
      (fourierMultiplierBound_id (V := EuclideanSpace ℝ d) (X := X) (p := p)).norm_le
  | inr hd =>
    by_cases hfin : fourierMultiplierNorm p
        (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) = ∞
    · rw [hfin, ENNReal.top_pow Fintype.card_ne_zero]
      exact le_top
    · have hb := (fourierMultiplierBound_norm_toNNReal hfin).rectangleProjection_of_hilbert
        hp a b
      simpa only [ENNReal.coe_pow, ENNReal.coe_toNNReal hfin] using hb.norm_le

end TauCeti
