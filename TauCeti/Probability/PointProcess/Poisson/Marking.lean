/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.PointProcess.Marking.Law
public import TauCeti.Probability.PointProcess.Poisson.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.LocallyFinite
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# The Poisson Marking Theorem

Attaching mutually independent marks with location-dependent Markov kernel `κ : Kernel X E` to the
occurrences of a Poisson random measure `N` with intensity `Λ` yields a Poisson random measure on
`X × E` with composition-product intensity `Λ ⊗ₘ κ`, whose ground projection recovers `N` almost
surely.

Three levels of generality are provided:

* For any random measure `M` that is a `κ`-marking of `N` in the sense of
  `TauCeti.Probability.IsMarking`, a property of the joint law of `N` and `M`,
  `IsPoissonRandomMeasure.isPoissonRandomMeasure_of_isMarking` shows that `M` is Poisson with
  intensity `Λ ⊗ₘ κ`, for s-finite `Λ`. The next two results apply it to explicit constructions.
* Given a measurable optional occurrence enumeration `e : Ω → ι → Option X` representing `N`
  almost everywhere, `IsPoissonRandomMeasure.compProd_optionalTupleMarking` constructs the marked
  Poisson random measure directly on `P ⊗ₘ (κ.optionalTupleMarking ι).comap e he` for any s-finite
  intensity `Λ` on an arbitrary measurable space `X`, with no standard Borel or simplicity
  assumption.
* On a standard Borel ground space `X` with σ-finite intensity `Λ`,
  `IsPoissonRandomMeasure.exists_isMarkovKernel_marking` constructs a realization-level Markov
  kernel `η : Kernel (Measure X) (Measure (X × E))` (without assuming an enumeration in advance) by
  combining almost-sure integrality and measurable occurrence enumeration on the spanning sets of
  `Λ`, applied to `(Ω, P)` via `P ⊗ₘ η.comap N hN.measurable`. Atomic intensities and repeated
  occurrences at one location are allowed. The marked realization is a `κ`-marking of `N`
  (`IsPoissonRandomMeasure.exists_isMarkovKernel_isMarking`).

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Chapter 5, Theorem 5.6 (Marking Theorem).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

section Law

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  {P : Measure Ω} {N : Ω → Measure X} {M : Ω → Measure (X × E)} {Λ : Measure X} {κ : Kernel X E}

/-- **The Poisson Marking Theorem for markings in law** (Last–Penrose, Theorem 5.6). Every
`κ`-marking of a Poisson random measure with s-finite intensity `Λ` is a Poisson random measure with
intensity `Λ ⊗ₘ κ`, however the marks are constructed. -/
theorem IsPoissonRandomMeasure.isPoissonRandomMeasure_of_isMarking [SFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ) [IsMarkovKernel κ] (hM : IsMarking P N M κ) :
    IsPoissonRandomMeasure P M (Λ ⊗ₘ κ) := by
  refine isPoissonRandomMeasure_of_laplaceFunctional hM.measurable_right fun f hf ↦ ?_
  rw [hM.laplaceFunctional_eq hf, hN.laplaceFunctional_eq_expNeg (measurable_markExponent hf),
    Measure.lintegral_compProd (by fun_prop)]
  congr 2
  refine lintegral_congr fun a ↦ ?_
  have hle := lintegral_coe_expNeg_le_one (μ := κ a) fun b ↦ f (a, b)
  rw [coe_expNeg_markExponent, lintegral_sub (by fun_prop) (hle.trans_lt ENNReal.one_lt_top).ne
      (ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)),
    lintegral_const, measure_univ, one_mul]

end Law

section Enumeration

variable {Ω X E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  [Countable ι] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- **Enumeration-relative Poisson Marking Theorem.** Independently marking an almost-everywhere
optional occurrence enumeration of a Poisson random measure with s-finite intensity `Λ` by a
Markov kernel `κ` produces a Poisson random measure with intensity `Λ ⊗ₘ κ`. Neither standard
Borel structure on `X` nor simplicity of `N` is required. -/
theorem IsPoissonRandomMeasure.compProd_optionalTupleMarking [SFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X E) [IsMarkovKernel κ]
    {e : Ω → ι → Option X} (he : Measurable e)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (e ω i).elim 0 Measure.dirac)) :
    IsPoissonRandomMeasure (P ⊗ₘ (κ.optionalTupleMarking ι).comap e he) Prod.snd (Λ ⊗ₘ κ) := by
  let := hN.isProbabilityMeasure
  exact (hN.compProd_fst _).isPoissonRandomMeasure_of_isMarking
    (isMarking_compProd_optionalTupleMarking hN.measurable he hae)

/-- Marginal form of `IsPoissonRandomMeasure.compProd_optionalTupleMarking`: the mixture of
marked laws over `P` along an almost-everywhere measurable optional enumeration is a canonical
Poisson random measure on `Measure (X × E)` with intensity `Λ ⊗ₘ κ`. -/
theorem IsPoissonRandomMeasure.bind_optionalTupleMarking [SFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X E) [IsMarkovKernel κ]
    {e : Ω → ι → Option X} (he : AEMeasurable e P)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (e ω i).elim 0 Measure.dirac)) :
    IsPoissonRandomMeasure (P.bind fun ω ↦ κ.optionalTupleMarking ι (e ω)) id (Λ ⊗ₘ κ) := by
  let := hN.isProbabilityMeasure
  have hbind : (P.bind fun ω ↦ κ.optionalTupleMarking ι (e ω)) =
      P.bind fun ω ↦ κ.optionalTupleMarking ι (he.mk e ω) :=
    Measure.bind_congr_right (he.ae_eq_mk.mono fun _ hω ↦ congrArg (κ.optionalTupleMarking ι) hω)
  rw [hbind]
  let η := (κ.optionalTupleMarking ι).comap (he.mk e) he.measurable_mk
  have hmap : (P ⊗ₘ η).map Prod.snd = P.bind (fun ω ↦ κ.optionalTupleMarking ι (he.mk e ω)) := by
    rw [← Measure.snd, Measure.snd_compProd]
    simp only [η, Kernel.coe_comap, Function.comp_def]
  have hae' : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (he.mk e ω i).elim 0 Measure.dirac) := by
    filter_upwards [hae, he.ae_eq_mk] with ω hω hmk
    simpa only [← hmk] using hω
  exact (hN.compProd_optionalTupleMarking κ he.measurable_mk hae').of_identDistrib measurable_id
    ⟨measurable_snd.aemeasurable, measurable_id.aemeasurable, by rw [Measure.map_id, hmap]⟩

/-- On a countably generated ground space with σ-finite intensity `Λ`, projecting an optional-tuple
marked realization onto the first coordinate recovers the entire ground realization `N z.1` almost
surely. -/
theorem IsPoissonRandomMeasure.ae_map_fst_compProd_optionalTupleMarking
    [MeasurableSpace.CountablyGenerated X] [SigmaFinite Λ]
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X E) [IsMarkovKernel κ]
    {e : Ω → ι → Option X} (he : Measurable e)
    (hae : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (e ω i).elim 0 Measure.dirac)) :
    ∀ᵐ z ∂(P ⊗ₘ (κ.optionalTupleMarking ι).comap e he), z.2.map Prod.fst = N z.1 :=
  κ.ae_map_fst_compProd_optionalTupleMarking he hae (measurableSet_spanningSets Λ)
    (iUnion_spanningSets Λ) hN.ae_ne_top_spanningSets

end Enumeration

section StandardBorel

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace E] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]

/-- **Realization-level marking kernels are markings.** For any Poisson random measure `N` with
σ-finite intensity `Λ` on a standard Borel space `X` and any Markov kernel `κ : Kernel X E`, there
is a realization-level Markov kernel `η : Kernel (Measure X) (Measure (X × E))` such that under
`P ⊗ₘ η.comap N hN.measurable` the second coordinate is a `κ`-marking of `N`, whose ground
projection almost surely equals `N`. Because `η` acts on `Measure X` alone, the marked realization
is conditionally independent of `Ω` given `N`. Atomic intensities and multiple occurrences at one
location are allowed. -/
theorem IsPoissonRandomMeasure.exists_isMarkovKernel_isMarking
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X E) [IsMarkovKernel κ] :
    ∃ η : Kernel (Measure X) (Measure (X × E)),
      IsMarkovKernel η ∧
      IsMarking (P ⊗ₘ η.comap N hN.measurable) (fun z ↦ N z.1) Prod.snd κ ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.map Prod.fst = N z.1 := by
  let := hN.isProbabilityMeasure
  have hN' : IsPoissonRandomMeasure (P.map N) id Λ :=
    hN.of_identDistrib measurable_id
      ⟨hN.measurable.aemeasurable, measurable_id.aemeasurable, Measure.map_id.symm⟩
  obtain ⟨e, he, hae⟩ := measurable_id.aemeasurable.exists_ae_occurrence_enumeration_of_cover
    hN'.ae_isIntegerValued (spanningSets Λ) (measurableSet_spanningSets Λ) (iUnion_spanningSets Λ)
    hN'.ae_ne_top_spanningSets
  have haeN : ∀ᵐ ω ∂P, N ω = Measure.sum (fun i ↦ (e (N ω) i).elim 0 Measure.dirac) :=
    ae_of_ae_map hN.measurable.aemeasurable hae
  refine ⟨(κ.optionalTupleMarking ℕ).comap e he, inferInstance, ?_, ?_⟩
  · rw [← Kernel.comap_comp_right]
    exact isMarking_compProd_optionalTupleMarking hN.measurable (he.comp hN.measurable) haeN
  · rw [← Kernel.comap_comp_right]
    exact hN.ae_map_fst_compProd_optionalTupleMarking κ (he.comp hN.measurable) haeN

/-- **The Poisson Marking Theorem** (Last–Penrose, Theorem 5.6). For any Poisson random measure `N`
with σ-finite intensity `Λ` on a standard Borel space `X` and any Markov kernel `κ : Kernel X E`,
there exists a realization-level Markov kernel `η : Kernel (Measure X) (Measure (X × E))` such that
under `P ⊗ₘ η.comap N hN.measurable`, the second coordinate is a Poisson random measure with
intensity `Λ ⊗ₘ κ` whose ground projection almost surely equals `N`. Because `η` acts on `Measure X`
alone, the marked realization is conditionally independent of `Ω` given `N`. Atomic intensities and
multiple occurrences at one location are allowed. -/
theorem IsPoissonRandomMeasure.exists_isMarkovKernel_marking
    (hN : IsPoissonRandomMeasure P N Λ) (κ : Kernel X E) [IsMarkovKernel κ] :
    ∃ η : Kernel (Measure X) (Measure (X × E)),
      IsMarkovKernel η ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) Prod.snd (Λ ⊗ₘ κ) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.map Prod.fst = N z.1 := by
  obtain ⟨η, hη, hM, hproj⟩ := hN.exists_isMarkovKernel_isMarking κ
  exact ⟨η, hη, (hN.compProd_fst _).isPoissonRandomMeasure_of_isMarking hM, hproj⟩

/-- Independent i.i.d. marking specialization of
`IsPoissonRandomMeasure.exists_isMarkovKernel_marking`: attaching independent marks with common
probability law `Q` via a realization-level Markov kernel produces a Poisson random measure with
product intensity `Λ.prod Q` whose ground projection recovers `N` almost surely. -/
theorem IsPoissonRandomMeasure.exists_isMarkovKernel_marking_prod
    (hN : IsPoissonRandomMeasure P N Λ) (Q : Measure E) [IsProbabilityMeasure Q] :
    ∃ η : Kernel (Measure X) (Measure (X × E)),
      IsMarkovKernel η ∧
      IsPoissonRandomMeasure (P ⊗ₘ η.comap N hN.measurable) Prod.snd (Λ.prod Q) ∧
      ∀ᵐ z ∂(P ⊗ₘ η.comap N hN.measurable), z.2.map Prod.fst = N z.1 := by
  let := hN.isProbabilityMeasure
  obtain ⟨η, hη, hP, hproj⟩ := hN.exists_isMarkovKernel_marking (Kernel.const X Q)
  rw [Measure.compProd_const] at hP
  exact ⟨η, hη, hP, hproj⟩

end StandardBorel

end TauCeti.Probability
