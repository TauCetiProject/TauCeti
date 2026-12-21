/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.PointProcess.Marking.Optional
public import TauCeti.Probability.PointProcess.Poisson.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.LocallyFinite
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Intensity
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# The Poisson Marking Theorem

Attaching mutually independent marks with location-dependent Markov kernel `κ : Kernel X E` to the
occurrences of a Poisson random measure `N` with intensity `Λ` yields a Poisson random measure on
`X × E` with composition-product intensity `Λ ⊗ₘ κ`, whose ground projection recovers `N` almost
surely.

The following forms are provided:

* Given a measurable optional occurrence enumeration `e : Ω → ι → Option X` representing `N`
  almost everywhere, `IsPoissonRandomMeasure.compProd_optionalTupleMarking` constructs the marked
  Poisson random measure directly on `P ⊗ₘ (κ.optionalTupleMarking ι).comap e he` for any s-finite
  intensity `Λ` on an arbitrary measurable space `X`, with no standard Borel or simplicity
  assumption.
* `isPoissonRandomMeasure_germGrainMeasure` handles a given independent sequence of marks
  with common law for an enumerated process, deriving s-finiteness from the enumeration.
* On a standard Borel ground space `X` with σ-finite intensity `Λ`,
  `IsPoissonRandomMeasure.exists_isMarkovKernel_marking` constructs a realization-level Markov
  kernel `η : Kernel (Measure X) (Measure (X × E))` (without assuming an enumeration in advance) by
  combining almost-sure integrality and measurable occurrence enumeration on the spanning sets of
  `Λ`, applied to `(Ω, P)` via `P ⊗ₘ η.comap N hN.measurable`. Atomic intensities and repeated
  occurrences at one location are allowed.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Chapter 5, Theorem 5.6 (Marking Theorem).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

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
  refine isPoissonRandomMeasure_of_laplaceFunctional measurable_snd fun f hf ↦ ?_
  rw [Measure.laplaceFunctional_def, Measure.lintegral_compProd (by fun_prop)]
  simp_rw [Kernel.comap_apply,
    Kernel.lintegral_expNeg_optionalTupleMarking_eq_expNeg_lintegral κ _ hf]
  rw [lintegral_congr_ae (hae.mono fun ω hω ↦ by rw [← hω]),
    ← Measure.laplaceFunctional_def, hN.laplaceFunctional_eq_expNeg (by fun_prop),
    Measure.lintegral_compProd (by fun_prop)]
  congr 2
  refine lintegral_congr fun a ↦ ?_
  have hle := lintegral_coe_expNeg_le_one (μ := κ a) fun b ↦ f (a, b)
  rw [ENNReal.coe_expNeg_toENNReal_neg_log hle,
    lintegral_sub (by fun_prop) (hle.trans_lt ENNReal.one_lt_top).ne
      (ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)),
    lintegral_const, measure_univ, one_mul]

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

section Marking

variable {Ω E M : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace M]
  {P : Measure Ω} {κ : Ω → ℕ∞} {X : Ω → ℕ → E} {G : Ω → ℕ → M}

/-- For a fixed enumeration of germs, independent marks with law `Q` give the germ-grain measure
the law of the independent marking of the germs that are present. -/
private theorem map_infinitePi_germGrainMeasure (Q : Measure M) [IsProbabilityMeasure Q] (k : ℕ∞)
    (x : ℕ → E) :
    (Measure.infinitePi fun _ : ℕ ↦ Q).map (fun g ↦
      Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < k then Measure.dirac (x n, g n) else 0) =
      (Kernel.const E Q).optionalTupleMarking ℕ
        fun n ↦ if (n : ℕ∞) < k then some (x n) else none := by
  -- the marked occurrence with index `n`, as a function of its mark
  let f (n : ℕ) (m : M) : Measure (E × M) := if (n : ℕ∞) < k then Measure.dirac (x n, m) else 0
  have hf (n : ℕ) : Measurable (f n) :=
    Measurable.ite (MeasurableSet.const _) (Measure.measurable_dirac.comp measurable_prodMk_left)
      measurable_const
  have hmark (n : ℕ) : (Kernel.const E Q).optionalMark
      (if (n : ℕ∞) < k then some (x n) else none) = Q.map (f n) := by
    by_cases hn : (n : ℕ∞) < k
    · simp only [f, hn, ite_true, Kernel.optionalMark_some, Kernel.prod_apply, Kernel.id_apply,
        Kernel.const_apply, Measure.dirac_prod]
      exact Measure.map_map Measure.measurable_dirac measurable_prodMk_left
    · simp [f, hn]
  rw [Kernel.optionalTupleMarking_apply]
  simp only [hmark]
  rw [← Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ Q) hf,
    Measure.map_map Measure.measurable_sum (by fun_prop)]
  rfl

/-- **Independent marking of an enumerated Poisson process.** If the germs `X n`, `n < κ`, form a
Poisson random measure with intensity `Λ`, and the sequence `G` of marks is independent of
`(κ, X)` and has independent entries with law `Q`, then the germ-grain measure is a Poisson
random measure with intensity `Λ ⊗ Q`. No finiteness of `Λ` is assumed: the intensity of an
enumerated point process is s-finite. -/
theorem isPoissonRandomMeasure_germGrainMeasure {Λ : Measure E} {Q : Measure M}
    [IsProbabilityMeasure Q] (hX : ∀ n, Measurable fun ω ↦ X ω n)
    (hG : ∀ n, Measurable fun ω ↦ G ω n)
    (hN : IsPoissonRandomMeasure P
      (fun ω ↦ Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ ω then Measure.dirac (X ω n) else 0) Λ)
    (hind : P.map (fun ω ↦ ((κ ω, X ω), G ω)) =
      (P.map fun ω ↦ (κ ω, X ω)).prod (Measure.infinitePi fun _ : ℕ ↦ Q)) :
    IsPoissonRandomMeasure P (fun ω ↦ Measure.sum fun n : ℕ ↦
      if (n : ℕ∞) < κ ω then Measure.dirac (X ω n, G ω n) else 0) (Λ.prod Q) := by
  have hκ : Measurable κ := MeasureTheory.measurable_count_of_measurable_sum_dirac hN.measurable
  -- the intensity of an enumerated point process is s-finite
  have : SFinite Λ := by
    have := hN.isProbabilityMeasure
    rw [← hN.intensity_eq, Measure.intensity_sum_ite_dirac hκ.aemeasurable
      (fun n ↦ (hX n).aemeasurable)]
    infer_instance
  let e (ω : Ω) (n : ℕ) : Option E := if (n : ℕ∞) < κ ω then some (X ω n) else none
  have he : Measurable e := Measurable.of_eval fun n ↦
    Measurable.ite (hκ (MeasurableSet.of_discrete (s := Ioi (n : ℕ∞))))
      (Option.measurable_some.comp (hX n)) measurable_const
  have hmarked := hN.bind_optionalTupleMarking (Kernel.const E Q) (e := e) he.aemeasurable
    (ae_of_all _ fun ω ↦ congrArg Measure.sum (funext fun n ↦ by dsimp only [e]; split_ifs <;> rfl))
  rw [Measure.compProd_const] at hmarked
  have hgerm : Measurable fun ω ↦ (κ ω, X ω) := hκ.prodMk (Measurable.of_eval hX)
  -- the germ-grain measure as a function of the enumeration and the marks
  let F (a : ℕ∞ × (ℕ → E)) (g : ℕ → M) :=
    Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < a.1 then Measure.dirac (a.2 n, g n) else 0
  have hF : Measurable (Function.uncurry F) := by
    exact MeasureTheory.measurable_sum_ite_dirac
      (X := fun p : (ℕ∞ × (ℕ → E)) × (ℕ → M) ↦ fun n ↦ (p.1.2 n, p.2 n))
      measurable_fst.fst (fun n ↦ by fun_prop)
  have hjoint := hgerm.prodMk (Measurable.of_eval hG)
  have hmeas := hF.comp hjoint
  refine hmarked.of_identDistrib hmeas ⟨measurable_id.aemeasurable, hmeas.aemeasurable, ?_⟩
  change _ = P.map (Function.uncurry F ∘ fun ω ↦ ((κ ω, X ω), G ω))
  rw [Measure.map_id, ← Measure.map_map hF hjoint, hind,
    Measure.map_uncurry_prod_eq_bind_map _ _ hF.aemeasurable,
    Measure.bind_map hgerm.aemeasurable
      (MeasureTheory.measurable_map_of_measurable_uncurry hF).aemeasurable]
  exact congrArg (Measure.bind P) (funext fun ω ↦
    (map_infinitePi_germGrainMeasure Q (κ ω) (X ω)).symm)

end Marking

section StandardBorel

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace E] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]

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
    exact hN.compProd_optionalTupleMarking κ (he.comp hN.measurable) haeN
  · rw [← Kernel.comap_comp_right]
    exact hN.ae_map_fst_compProd_optionalTupleMarking κ (he.comp hN.measurable) haeN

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
