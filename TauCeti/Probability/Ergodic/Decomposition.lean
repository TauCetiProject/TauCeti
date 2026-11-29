/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Invariant
public import TauCeti.Probability.Ergodic.PointwiseErgodic
import TauCeti.Probability.Ergodic.InvariantSigma
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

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
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace TauCeti

section Kernel

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A conditional kernel is almost surely concentrated on a single value of each
measurable observable of the conditioning σ-algebra. -/
private theorem ae_ae_eq_condExpKernel_of_measurable {Y : Type*} [MeasurableSpace Y]
    [MeasurableEq Y] {f : X → Y} (hm : m ≤ mX) (hf : Measurable[m] f) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, f y = f x := by
  apply ae_of_ae_trim hm
  refine Measure.ae_ae_of_ae_compProd (p := fun z : X × X ↦ f z.2 = f z.1) ?_
  rw [compProd_trim_condExpKernel hm]
  have h₁ : @Measurable (X × X) Y (m.prod mX) _ (f ∘ Prod.fst) := hf.comp measurable_fst
  have h₂ : @Measurable (X × X) Y (m.prod mX) _ (f ∘ Prod.snd) :=
    (hf.mono hm le_rfl).comp measurable_snd
  let : MeasurableSpace (X × X) := m.prod mX
  exact (ae_map_iff ((measurable_id'' hm).prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun h₂ h₁)).2 (Eventually.of_forall fun _ ↦ rfl)

/-- Every ambient almost-sure property also holds almost surely for almost every
conditional measure. -/
private theorem ae_ae_condExpKernel {p : X → Prop} (hm : m ≤ mX) (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, p y := by
  apply ae_of_ae_trim hm
  apply Measure.ae_ae_of_ae_comp (κ := condExpKernel μ m)
  rw [condExpKernel_comp_trim hm]
  exact hp

end Kernel

section Ergodic

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- If the invariant conditional expectations of a generating π-system of indicators are
almost surely constant, the transformation is ergodic. -/
theorem ergodic_of_condExp_indicator {S : Set (Set X)}
    (hT : MeasurePreserving T μ μ) (hS : IsPiSystem S) (hU : univ ∈ S)
    (hgen : mX = generateFrom S)
    (h : ∀ A ∈ S, μ[A.indicator (fun _ ↦ (1 : ℝ)) | invariants T] =ᵐ[μ]
      fun _ ↦ μ.real A) :
    Ergodic T μ := by
  apply Ergodic.of_preimage_eq hT
  intro B hBm hBi
  have hB : MeasurableSet[invariants T] B := measurableSet_invariants.2 ⟨hBm, hBi⟩
  have heq : μ.restrict B = μ B • μ := by
    apply Measure.ext_of_generateFrom_of_cover_subset hgen hS
      (T := {univ}) (singleton_subset_iff.2 hU) (countable_singleton _) (by simp)
      (by simp only [mem_singleton_iff]; rintro _ rfl; exact measure_ne_top _ _)
    intro A hA
    have hAm : MeasurableSet A := hgen.ge A (measurableSet_generateFrom hA)
    have htop : (μ B • μ) A ≠ ∞ := by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) htop).1
    have hi : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const _).indicator hAm
    calc
      (μ.restrict B).real A = ∫ x in B, A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
        (integral_indicator_one hAm).symm
      _ = ∫ x in B, (μ[A.indicator (fun _ ↦ (1 : ℝ)) | invariants T]) x ∂μ :=
        (setIntegral_condExp (invariants_le T) hi hB).symm
      _ = ∫ _ in B, μ.real A ∂μ := integral_congr_ae (ae_restrict_of_ae (h A hA))
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul]
        change (μ B).toReal * (μ A).toReal = ((μ B • μ) A).toReal
        rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  have hzero : μ B * μ Bᶜ = 0 := by
    have hb := congrArg (fun ν : Measure X ↦ ν Bᶜ) heq
    rwa [Measure.restrict_apply hBm.compl, compl_inter_self, measure_empty,
      smul_apply, smul_eq_mul, eq_comm] at hb
  rw [eventuallyEmptyOrUniv_iff]
  exact (mul_eq_zero.1 hzero).symm.imp (fun h ↦ ae_iff.2 h)
    (fun h ↦ ae_iff.2 (by simpa using h))

end Ergodic

section Components

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {T : X → X}

/-- The law of a point conditioned on the invariant σ-algebra of an endomorphism. -/
noncomputable abbrev ergodicComponentKernel (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) :
    @Kernel X X (invariants T) ‹MeasurableSpace X› :=
  condExpKernel μ (invariants T)

/-- For every integrable observable, conditional expectation on the invariant σ-algebra
is its integral against the corresponding component law almost everywhere. -/
theorem condExp_invariants_ae_eq_integral_ergodicComponentKernel {f : X → ℝ} (hf : Integrable f μ) :
    μ[f | invariants T] =ᵐ[μ] fun x ↦ ∫ y, f y ∂ergodicComponentKernel μ T x :=
  condExp_ae_eq_integral_condExpKernel (invariants_le T) hf

/-- Averaging the component laws reconstructs the original measure. -/
theorem ergodicComponentKernel_comp_trim (μ : Measure X) [IsFiniteMeasure μ] (T : X → X) :
    ergodicComponentKernel μ T ∘ₘ μ.trim (invariants_le T) = μ :=
  condExpKernel_comp_trim (invariants_le T)

/-- The components of a measure-preserving endomorphism are invariant almost surely. -/
theorem ae_measurePreserving_ergodicComponentKernel (hT : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, MeasurePreserving T (ergodicComponentKernel μ T x) (ergodicComponentKernel μ T x) := by
  filter_upwards [Probability.map_condExpKernel_ae_eq_of_invariant (m := invariants T) hT
    fun s hs ↦ by rw [(measurableSet_invariants.1 hs).2]] with x hx
  exact ⟨hT.measurable, hx⟩

/-- Almost every component of a measurable measure-preserving endomorphism is ergodic. -/
theorem ae_ergodic_ergodicComponentKernel (hT : MeasurePreserving T μ μ) :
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
  filter_upwards [ae_measurePreserving_ergodicComponentKernel hT, ae_all_iff.2 hpt] with x hx h
  let ν := ergodicComponentKernel μ T x
  apply ergodic_of_condExp_indicator hx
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
    ∀ᵐ x ∂μ, ν x = ergodicComponentKernel μ T x := by
  have htest (A : MeasureTheory.ProbabilityMeasureCodeIndex X) :
      ∀ᵐ x ∂μ, (ν x).real A.val = (ergodicComponentKernel μ T x).real A.val := by
    have hA := MeasureTheory.measurableSet_probabilityMeasureCodeIndex A
    let f := A.val.indicator (fun _ ↦ (1 : ℝ))
    have hf : Integrable f μ := (integrable_const _).indicator hA
    filter_upwards [h A.val hA,
      condExp_invariants_ae_eq_integral_ergodicComponentKernel (T := T) hf] with x hx h'x
    exact hx.symm.trans (h'x.trans (integral_indicator_one hA))
  filter_upwards [hν, ae_all_iff.2 htest] with x hprob hx
  have hP (A : MeasureTheory.ProbabilityMeasureCodeIndex X) :
      ν x A.val = ergodicComponentKernel μ T x A.val :=
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 (hx A)
  let P : ProbabilityMeasure X := ⟨ν x, hprob⟩
  let Q : ProbabilityMeasure X := ⟨ergodicComponentKernel μ T x, inferInstance⟩
  have he : P = Q := MeasureTheory.probabilityMeasureCode_injective (funext fun A ↦ by
    rw [MeasureTheory.probabilityMeasureCode_apply, MeasureTheory.probabilityMeasureCode_apply]
    exact hP A)
  exact congrArg (fun p : ProbabilityMeasure X ↦ (p : Measure X)) he

/-- Each measurable event has measure equal to its average over the component laws. -/
theorem measure_eq_lintegral_ergodicComponentKernel {s : Set X} (hs : MeasurableSet s) :
    μ s = ∫⁻ x, ergodicComponentKernel μ T x s ∂μ := by
  have h := congrArg (fun ν : Measure X ↦ ν s) (ergodicComponentKernel_comp_trim μ T)
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_trim (invariants_le T) (Kernel.measurable_coe _ hs)] at h
  exact h.symm

end Components

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- The component kernel of an ergodic probability measure is almost everywhere constant
with that same probability measure. -/
theorem ae_ergodicComponentKernel_eq_of_ergodic (hT : Ergodic T μ) :
    ∀ᵐ x ∂μ, ergodicComponentKernel μ T x = μ := by
  have h := ae_eq_ergodicComponentKernel_of_indicator (T := T) (ν := fun _ ↦ μ)
    (.of_forall fun _ ↦ inferInstance) fun s hs ↦
      (hT.toPreErgodic.condExp_invariants_ae_eq_integral (s.indicator (fun _ ↦ (1 : ℝ)))).trans
        (.of_forall fun _ ↦ integral_indicator_one hs)
  exact h.mono fun _ hx ↦ hx.symm

end TauCeti
