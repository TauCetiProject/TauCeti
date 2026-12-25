/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
public import TauCeti.Probability.Process.Variation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.MeasureTheory.VectorMeasure.Random

/-!
# Finite-horizon vector measures of adapted processes

For strongly adapted processes valued in a complete normed group with BV paths on a finite
horizon, fixed-set evaluations of the derivative vector measure are strongly measurable at the
horizon. This supplies finite-variation integrators without assuming that the original path is
increasing or globally BV. The open initial endpoint excludes an initial atom.

For continuous real paths, the predictable variation parts from
`MeasureTheory.StronglyAdapted.exists_stieltjesFunction_sub_stieltjesFunction` identify it with
the difference of the parts' restricted Stieltjes measures via
`BoundedVariationOn.vectorMeasureIcc_eq_toSignedMeasure_sub`.

On a time index which may have gaps, as `ℕ`, and for right-continuous paths of bounded variation,
the restriction to `(a, t]` of the Stieltjes vector measure of the path is measurable at time `t`,
and so are the integrals over `(a, t]` of strongly progressive processes: the integral process
`t ↦ ∫ᵛ s in Ioc a t, K s ω ∂[B; dX(ω)]` is strongly adapted.
-/

public section

open MeasureTheory Set

namespace MeasureTheory.StronglyAdapted

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
  [CompactIccSpace R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R] [DenselyOrdered R]
  {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {ℱ : Filtration R m} {X : R → Ω → E} {a b : R}

/-- Every fixed-set evaluation of the finite-horizon Stieltjes vector measure of a strongly
adapted process with BV paths on that horizon is strongly measurable at the horizon.
No moments or path regularity outside the horizon are required. -/
theorem stronglyMeasurable_vectorMeasureIcc_apply (hX : StronglyAdapted ℱ X)
    (hab : a ≤ b)
    (hv : ∀ ω, BoundedVariationOn (fun t => X t ω) (Icc a b)) (s : Set R) :
    StronglyMeasurable[ℱ b] (fun ω => (hv ω).vectorMeasureIcc hab s) := by
  let : MeasurableSpace Ω := ℱ b
  exact BoundedVariationOn.stronglyMeasurable_vectorMeasureIcc_apply hab
    (fun _ ht => hX.stronglyMeasurable_le ht.2) hv s

/-- Every fixed-set evaluation of the finite-horizon Stieltjes vector measure of an
adapted process in a second-countable Borel space with BV paths on that horizon is measurable
at the horizon. No moments or path regularity outside the horizon are required. -/
theorem _root_.MeasureTheory.Adapted.measurable_vectorMeasureIcc_apply
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hX : Adapted ℱ X) (hab : a ≤ b)
    (hv : ∀ ω, BoundedVariationOn (fun t => X t ω) (Icc a b)) (s : Set R) :
    Measurable[ℱ b] (fun ω => (hv ω).vectorMeasureIcc hab s) := by
  let : MeasurableSpace Ω := ℱ b
  exact BoundedVariationOn.measurable_vectorMeasureIcc_apply hab
    (fun _ ht => hX.measurable_le ht.2) hv s

end MeasureTheory.StronglyAdapted

/-! ### Time indices with gaps -/

section Gaps

variable {ι Ω E F G : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [CompactIccSpace ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F]
  [NormedAddCommGroup G] {ℱ : Filtration ι m} {X : ι → Ω → F} {K : ι → Ω → E} {a t : ι}

/-- The variation of the Stieltjes vector measure of a right-continuous path of bounded variation
on `(a, t]` is the increment from `a` to `t` of the variation process. -/
theorem BoundedVariationOn.variation_real_stieltjesMeasure_Ioc {ω : Ω}
    (hv : BoundedVariationOn (X · ω) univ) (hc : IsRightContinuous (X · ω)) (hat : a ≤ t) :
    hv.stieltjesMeasure.variation.real (Ioc a t) = TauCeti.variationProcess X a t ω := by
  rw [measureReal_def, hv.variation_stieltjesMeasure_Ioc_of_isRightContinuous hc,
    TauCeti.variationProcess_of_le hat]

namespace MeasureTheory

/-- The masses which the Stieltjes vector measures of the paths of a strongly adapted process, with
right-continuous paths of bounded variation, give to subsets of `(a, t]` are strongly measurable at
time `t`. -/
theorem StronglyAdapted.stronglyMeasurable_restrict_Ioc_stieltjesMeasure_apply
    (hX : StronglyAdapted ℱ X) (hv : ∀ ω, BoundedVariationOn (X · ω) univ)
    (hc : ∀ ω, IsRightContinuous (X · ω)) (a t : ι) (s : Set ι) :
    StronglyMeasurable[ℱ t] fun ω ↦ (hv ω).stieltjesMeasure.restrict (Ioc a t) s := by
  let : MeasurableSpace Ω := ℱ t
  have hIoc (u v : ι) (hv' : v ≤ t) :
      StronglyMeasurable fun ω ↦ (hv ω).stieltjesMeasure (Ioc u v) := by
    rcases le_total u v with huv | huv
    · simp_rw [fun ω ↦ (hv ω).stieltjesMeasure_Ioc_of_isRightContinuous (hc ω) huv]
      exact (hX.stronglyMeasurable_le hv').sub (hX.stronglyMeasurable_le (huv.trans hv'))
    · simp [Ioc_eq_empty_of_le huv, stronglyMeasurable_const]
  refine VectorMeasure.stronglyMeasurable_apply_of_isPiSystem _
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ι)) (isPiSystem_Ioc id id) ?_ ?_ s
  · simp_rw [VectorMeasure.restrict_apply _ measurableSet_Ioc MeasurableSet.univ, univ_inter]
    exact hIoc a t le_rfl
  · rintro _ ⟨u, v, -, rfl⟩
    simp_rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc, Ioc_inter_Ioc]
    exact hIoc _ _ inf_le_right

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-- **Adaptedness of the Stieltjes integral process.** Let `X` be strongly adapted with
right-continuous paths of bounded variation, and `K` strongly progressive with paths integrable
against those of `X`. Then the process `t ↦ ∫ᵛ s in Ioc a t, K s ω ∂[B; dX(ω)]` is strongly
adapted. -/
theorem IsStronglyProgressive.stronglyAdapted_setIntegral_stieltjesMeasure
    (hK : IsStronglyProgressive ℱ K) (hX : StronglyAdapted ℱ X)
    (hv : ∀ ω, BoundedVariationOn (X · ω) univ) (hc : ∀ ω, IsRightContinuous (X · ω)) (a : ι)
    (hKi : ∀ ω t, (hv ω).stieltjesMeasure.IntegrableOn (K · ω) (Ioc a t))
    (B : E →L[ℝ] F →L[ℝ] G) :
    StronglyAdapted ℱ fun t ω ↦ ∫ᵛ s in Ioc a t, K s ω ∂[B; (hv ω).stieltjesMeasure] := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  -- on `(a, t]`, the process `K` is equal to `s ↦ K (min s t)`, which is measurable at time `t`
  have hW : StronglyMeasurable fun p : ι × Ω ↦ K (min p.1 t) p.2 :=
    (hK t).comp_measurable (((measurable_fst.min measurable_const).subtype_mk
      (h := fun p ↦ min_le_right p.1 t)).prodMk measurable_snd)
  have hEq (ω : Ω) : EqOn (K · ω) (fun s ↦ K (min s t) ω) (Ioc a t) := fun s hs ↦ by
    simp only [min_eq_left hs.2]
  beta_reduce
  rw [funext fun ω ↦ VectorMeasure.setIntegral_congr_fun (B := B)
    (μ := (hv ω).stieltjesMeasure) (hEq ω)]
  refine hW.integral_randomVectorMeasure_prod_left (fun s _ ↦
    hX.stronglyMeasurable_restrict_Ioc_stieltjesMeasure_apply hv hc a t s) (fun ω ↦ ?_) B
  refine (hKi ω t).congr ?_
  rw [VectorMeasure.variation_restrict measurableSet_Ioc]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hEq ω hs

end MeasureTheory

end Gaps
