/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Invariant
public import TauCeti.Probability.Ergodic.PointwiseErgodic
public import TauCeti.Probability.Kernel.ProbabilityMeasure
import TauCeti.Probability.Ergodic.InvariantSigma
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# Ergodic decomposition of a measurable endomorphism

Conditioning a measure-preserving endomorphism on its invariant σ-algebra gives the ergodic
component measures. The kernel is the usual conditional expectation kernel. Ergodicity is
detected by Birkhoff averages on a countable generating set algebra.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (2023), Theorem 2.5, pp. 43–44.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set MeasurableSpace
open TauCeti.Probability
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace TauCeti

section Components

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}

/-- The law of a point conditioned on the invariant σ-algebra of an endomorphism. -/
noncomputable abbrev ergodicComponentKernel (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) :
    @Kernel X X (invariants T) ‹MeasurableSpace X› :=
  condExpKernel μ (invariants T)

/-- For every integrable observable, conditional expectation on the invariant σ-algebra
is its integral against the corresponding component law almost everywhere. -/
theorem condExp_invariants_ae_eq_integral_ergodicComponentKernel {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : X → F}
    (hf : Integrable f μ) :
    μ[f | invariants T] =ᵐ[μ] fun x ↦ ∫ y, f y ∂ergodicComponentKernel μ T x :=
  condExp_ae_eq_integral_condExpKernel (invariants_le T) hf

/-- Averaging the component laws reconstructs the original measure. -/
theorem ergodicComponentKernel_comp_trim (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) :
    ergodicComponentKernel μ T ∘ₘ μ.trim (invariants_le T) = μ :=
  condExpKernel_comp_trim (invariants_le T)

/-- The component laws `TauCeti.ergodicComponentKernel μ T` as a kernel on the ambient σ-algebra,
rather than on the invariant σ-algebra. -/
noncomputable def ambientErgodicComponentKernel (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) :
    Kernel X X :=
  (ergodicComponentKernel μ T).comap id (measurable_id'' (invariants_le T))

/-- The fibres of the ambient component kernel are the component laws. -/
@[simp]
theorem ambientErgodicComponentKernel_apply (μ : Measure X) [IsFiniteMeasure μ] (T : X → X)
    (x : X) : ambientErgodicComponentKernel μ T x = ergodicComponentKernel μ T x := by
  rw [ambientErgodicComponentKernel, Kernel.comap_apply, id_eq]

/-- The component laws are probability measures. -/
instance isMarkovKernel_ambientErgodicComponentKernel (μ : Measure X) [IsFiniteMeasure μ]
    (T : X → X) : IsMarkovKernel (ambientErgodicComponentKernel μ T) := by
  unfold ambientErgodicComponentKernel
  infer_instance

/-- Averaging the component laws over the original measure reconstructs it. -/
@[simp]
theorem ambientErgodicComponentKernel_comp (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) :
    ambientErgodicComponentKernel μ T ∘ₘ μ = μ := by
  rw [ambientErgodicComponentKernel]
  exact Probability.comap_condExpKernel_comp (invariants_le T)

/-- The components of a measure-preserving endomorphism are invariant almost surely. -/
theorem _root_.MeasureTheory.MeasurePreserving.ae_measurePreserving_ergodicComponentKernel
    (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, MeasurePreserving T (ergodicComponentKernel μ T x) (ergodicComponentKernel μ T x) := by
  filter_upwards [Probability.map_condExpKernel_ae_eq_of_invariant (m := invariants T) hT
    fun s hs ↦ by rw [(measurableSet_invariants.1 hs).2]] with x hx
  exact ⟨hT.measurable, hx⟩

/-- Almost every component of a measurable measure-preserving endomorphism is ergodic. -/
theorem _root_.MeasureTheory.MeasurePreserving.ae_ergodic_ergodicComponentKernel
    (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, Ergodic T (ergodicComponentKernel μ T x) := by
  let S := generateSetAlgebra (countableGeneratingSet X)
  have hgen : ‹MeasurableSpace X› = generateFrom S :=
    (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
  let f (A : MeasureTheory.ProbabilityMeasureCodeIndex X) : X → ℝ :=
    A.val.indicator (fun _ ↦ 1)
  have hf (A : MeasureTheory.ProbabilityMeasureCodeIndex X) : Integrable (f A) μ :=
    (integrable_const _).indicator (MeasureTheory.measurableSet_probabilityMeasureCodeIndex A)
  have hpt (A : MeasureTheory.ProbabilityMeasureCodeIndex X) :
      ∀ᵐ x ∂μ, ∀ᵐ y ∂ergodicComponentKernel μ T x,
        Tendsto (fun n ↦ birkhoffAverage ℝ T (f A) n y) atTop
          (𝓝 ((ergodicComponentKernel μ T x).real A.val)) := by
    let g := μ[f A | invariants T]
    have hg : Measurable[invariants T] g := stronglyMeasurable_condExp.measurable
    filter_upwards [ae_ae_condExpKernel (invariants_le T)
      (hT.ae_tendsto_birkhoffAverage_condExp (hf A)),
      ae_ae_eq_condExpKernel_of_measurable (invariants_le T) hg,
      condExp_invariants_ae_eq_integral_ergodicComponentKernel (T := T) (hf A)] with x h₁ h₂ h₃
    filter_upwards [h₁, h₂] with y hy hy'
    have hA := MeasureTheory.measurableSet_probabilityMeasureCodeIndex A
    have hval : g y = (ergodicComponentKernel μ T x).real A.val :=
      hy'.trans (h₃.trans (integral_indicator_one hA))
    simpa only [← hval] using hy
  filter_upwards [hT.ae_measurePreserving_ergodicComponentKernel, ae_all_iff.2 hpt] with x hx h
  let ν := ergodicComponentKernel μ T x
  apply hx.ergodic_of_condExp_indicator
    isSetAlgebra_generateSetAlgebra.isSetRing.isSetSemiring.isPiSystem
    isSetAlgebra_generateSetAlgebra.univ_mem hgen
  intro A hA
  let a : MeasureTheory.ProbabilityMeasureCodeIndex X := ⟨A, hA⟩
  have hi : Integrable (f a) ν :=
    (integrable_const _).indicator (MeasureTheory.measurableSet_probabilityMeasureCodeIndex a)
  filter_upwards [hx.ae_tendsto_birkhoffAverage_condExp hi, h a] with y hy h'y
  exact tendsto_nhds_unique hy h'y

/-- The conditional-expectation identities on measurable indicators determine an almost surely
probability-valued family up to almost-everywhere equality. -/
theorem ae_eq_ergodicComponentKernel_of_indicator {ν : X → Measure X}
    (hν : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (h : ∀ s : Set X, MeasurableSet s →
      μ[s.indicator (fun _ ↦ (1 : ℝ)) | invariants T] =ᵐ[μ] fun x ↦ (ν x).real s) :
    ∀ᵐ x ∂μ, ν x = ergodicComponentKernel μ T x :=
  ae_eq_condExpKernel_of_indicator (invariants_le T) hν h

/-- Each measurable event has measure equal to its average over the component laws. -/
theorem measure_eq_lintegral_ergodicComponentKernel {s : Set X} (hs : MeasurableSet s) :
    μ s = ∫⁻ x, ergodicComponentKernel μ T x s ∂μ :=
  measure_eq_lintegral_condExpKernel (invariants_le T) hs

end Components

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- The component kernel of an ergodic probability measure is almost everywhere constant
with that same probability measure. -/
theorem _root_.Ergodic.ae_ergodicComponentKernel_eq_of_ergodic (hT : Ergodic T μ) :
    ∀ᵐ x ∂μ, ergodicComponentKernel μ T x = μ :=
  ae_condExpKernel_eq_of_forall_zero_or_one (invariants_le T) fun _ hs ↦
    hT.toPreErgodic.prob_eq_zero_or_one (measurableSet_invariants.1 hs).1.nullMeasurableSet
      (by rw [(measurableSet_invariants.1 hs).2])

end TauCeti
