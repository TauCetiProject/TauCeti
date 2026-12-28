/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.Filtration.Measurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.PiSystem
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Order.Fin.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# The Markov property of a process

A process `X` has the *Markov property* if, given its values at finitely many times, the conditional
probability of an event `X t ∈ U` at a later time `t` depends only on the last of these values. This
file defines this property for processes with values in a measurable space, without reference to
transition kernels or to a filtration. For a finite measure and linearly ordered times it proves
that one can condition on the whole past instead of a finite history, and that `X t ∈ U` can be
replaced by any event, or any integrable variable, which depends on the present and the future.
The past up to time `s` is `MeasureTheory.Filtration.naturalOfMeasurable X hX s`.

The Markov property of the path law of a homogeneous chain with a given transition kernel is treated
in `TauCeti.Probability.MarkovChain.MarkovProperty`.

## Main definitions

* `TauCeti.Probability.IsMarkovProcess`: the Markov property in terms of finite histories.

## Main results

* `TauCeti.Probability.IsMarkovProcess.condExp_past_ae_eq`: for a Markov process, conditioning a
  function of the present and the future on the past up to time `s` is the same as conditioning it
  on `X s`.
* `TauCeti.Probability.isMarkovProcess_iff_forall_past`: the Markov property in terms of the whole
  past.
* `TauCeti.Probability.isMarkovProcess_tfae`: equivalent forms of the Markov property, with
  functions of one later value and with functions of the whole future.
* `TauCeti.Probability.isMarkovProcess_iff_forall_strictMono`: the Markov property in terms of
  strictly increasing finite sequences of times.
* `MeasureTheory.Adapted.isMarkovProcess_of_indep_sub`: an adapted process whose increments are
  independent of the past is a Markov process.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §2.5.
* O. Kallenberg, *Foundations of Modern Probability*, second edition, Springer, 2002, Chapter 8.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {ι Ω E F : Type*} {m mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
  {X : ι → Ω → E} {P : Measure Ω} {s t : ι}

/-- The **Markov property** of a process `X` under the measure `P`: every `X t` is measurable, and
for every finite set `H` of times with greatest element `s`, every `t > s` and every measurable set
`U`, the conditional probability of `X t ∈ U` given the values `X r`, `r ∈ H`, is almost surely
equal to the one given `X s` alone. -/
structure IsMarkovProcess [Preorder ι] (X : ι → Ω → E) (P : Measure Ω) : Prop where
  /-- Every `X t` is measurable. -/
  measurable (t : ι) : Measurable (X t)
  /-- Given the values at finitely many times with last time `s`, the conditional probability that
  `X t` lies in `U`, for a later time `t`, is the one given `X s` alone. -/
  condExp_indicator_finset {H : Finset ι} {s t : ι} (hs : IsGreatest (H : Set ι) s) (hst : s < t)
    {U : Set E} (hU : MeasurableSet U) :
    P[(X t ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | ⨆ r ∈ H, mE.comap (X r)] =ᵐ[P]
      P[(X t ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | mE.comap (X s)]

namespace IsMarkovProcess

/-- For a Markov process under a finite measure and `s < t`, the conditional probability of
`X t ∈ U` given the whole past up to time `s` is almost surely equal to the one given `X s`. -/
theorem condExp_indicator_past [Preorder ι] [IsFiniteMeasure P] (h : IsMarkovProcess X P)
    (hst : s < t) {U : Set E} (hU : MeasurableSet U) :
    P[(X t ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) |
        Filtration.naturalOfMeasurable X h.measurable s] =ᵐ[P]
      P[(X t ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | mE.comap (X s)] := by
  classical
  have hint : Integrable ((X t ⁻¹' U).indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const 1).indicator (h.measurable t hU)
  refine MeasureTheory.condExp_ae_eq_condExp_of_isPiSystem_of_forall_setIntegral_eq
    ((Filtration.naturalOfMeasurable_le_iff X h.measurable _).1 le_rfl s).comap_le
    ((Filtration.naturalOfMeasurable X h.measurable).le s)
    ((Filtration.naturalOfMeasurable_apply X h.measurable s).trans
      (generateFrom_piiUnionInter_measurableSet _ (Iic s)).symm)
    (isPiSystem_piiUnionInter _ (fun r ↦ @MeasurableSpace.isPiSystem_measurableSet Ω
      (mE.comap (X r))) _) ?_
  rintro _ ⟨H, hH, f, hf, rfl⟩
  -- the cylinder is an event of the finite history `insert s H`
  have hK : ⨆ r ∈ insert s H, mE.comap (X r) ≤ mΩ :=
    iSup₂_le fun r _ ↦ (h.measurable r).comap_le
  have hA : MeasurableSet[⨆ r ∈ insert s H, mE.comap (X r)] (⋂ r ∈ H, f r) :=
    Finset.measurableSet_biInter _ fun r hr ↦
      le_iSup₂_of_le (f := fun r (_ : r ∈ insert s H) ↦ mE.comap (X r)) r
        (Finset.mem_insert_of_mem hr) le_rfl _ (hf r hr)
  rw [← setIntegral_condExp hK hint hA]
  refine integral_congr_ae (ae_restrict_of_ae (h.condExp_indicator_finset ⟨by simp, ?_⟩ hst hU))
  intro r hr
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hr) with rfl | hr
  · exact le_rfl
  · exact hH hr

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Z : Ω → F}

section PartialOrder

variable [PartialOrder ι] [IsFiniteMeasure P]

/-- Conditioning a function of `X t` on the past up to time `s ≤ t` is the same as conditioning it
on `X s`. -/
private theorem condExp_past_of_aestronglyMeasurable_comap (h : IsMarkovProcess X P) (hst : s ≤ t)
    (hZ : AEStronglyMeasurable[mE.comap (X t)] Z P) :
    P[Z | Filtration.naturalOfMeasurable X h.measurable s] =ᵐ[P] P[Z | mE.comap (X s)] := by
  have hm (r : ι) : mE.comap (X r) ≤ mΩ := (h.measurable r).comap_le
  have hle : mE.comap (X s) ≤ Filtration.naturalOfMeasurable X h.measurable s :=
    ((Filtration.naturalOfMeasurable_le_iff X h.measurable _).1 le_rfl s).comap_le
  have hle' := (Filtration.naturalOfMeasurable X h.measurable).le s
  rcases hst.eq_or_lt with rfl | hst
  · by_cases hZi : Integrable Z P
    · exact (condExp_of_aestronglyMeasurable' hle' (hZ.mono hle) hZi).trans
        (condExp_of_aestronglyMeasurable' (hm s) hZ hZi).symm
    · simp only [condExp_of_not_integrable hZi, Filter.EventuallyEq.rfl]
  · refine MeasureTheory.condExp_ae_eq_condExp_of_isPiSystem_of_forall_indicator (hm s) hle'
      (C := {A | MeasurableSet[mE.comap (X t)] A}) (fun A hA ↦ hm t A hA)
      (@MeasurableSpace.isPiSystem_measurableSet Ω (mE.comap (X t))) ?_
      (by rwa [@MeasurableSpace.generateFrom_measurableSet Ω (mE.comap (X t))])
    rintro _ ⟨U, hU, rfl⟩
    exact h.condExp_indicator_past hst hU

/-- If conditioning `Z` on the past up to time `t` is the same as conditioning it on `X t`, then the
same holds at every earlier time `s`. -/
private theorem condExp_past_of_condExp_past (h : IsMarkovProcess X P) (hst : s ≤ t)
    (hZ : P[Z | Filtration.naturalOfMeasurable X h.measurable t] =ᵐ[P] P[Z | mE.comap (X t)]) :
    P[Z | Filtration.naturalOfMeasurable X h.measurable s] =ᵐ[P] P[Z | mE.comap (X s)] := by
  let ℱ := Filtration.naturalOfMeasurable X h.measurable
  have hle : mE.comap (X s) ≤ ℱ t :=
    (((Filtration.naturalOfMeasurable_le_iff X h.measurable _).1 le_rfl).measurable_le hst).comap_le
  calc P[Z | ℱ s]
      =ᵐ[P] P[P[Z | ℱ t] | ℱ s] := (condExp_condExp_of_le (ℱ.mono hst) (ℱ.le t)).symm
    _ =ᵐ[P] P[P[Z | ℱ t] | mE.comap (X s)] :=
        h.condExp_past_of_aestronglyMeasurable_comap hst
          ⟨_, stronglyMeasurable_condExp, hZ⟩
    _ =ᵐ[P] P[Z | mE.comap (X s)] := condExp_condExp_of_le hle (ℱ.le t)

/-- For a Markov process under a finite measure, `s ≤ t` and a function `f` which is almost
everywhere strongly measurable for the law of `X t`, conditioning `f (X t)` on the past up to time
`s` is almost surely the same as conditioning it on `X s`. -/
theorem condExp_comp_past_ae_eq (h : IsMarkovProcess X P) (hst : s ≤ t) {f : E → F}
    (hf : AEStronglyMeasurable f (P.map (X t))) :
    P[fun ω ↦ f (X t ω) | Filtration.naturalOfMeasurable X h.measurable s] =ᵐ[P]
      P[fun ω ↦ f (X t ω) | mE.comap (X s)] :=
  h.condExp_past_of_aestronglyMeasurable_comap hst
    ⟨_, hf.stronglyMeasurable_mk.comp_measurable (comap_measurable (X t)),
      ae_of_ae_map (h.measurable t).aemeasurable hf.ae_eq_mk⟩

end PartialOrder

section LinearOrder

variable [LinearOrder ι] [IsFiniteMeasure P]

/-- For an event which is a finite intersection of events depending on one value at a time `r ≥ s`,
conditioning on the past up to time `s` is the same as conditioning on `X s`. -/
private theorem condExp_indicator_cylinder (h : IsMarkovProcess X P) (H : Finset ι) {f : ι → Set Ω}
    (hf : ∀ r ∈ H, MeasurableSet[mE.comap (X r)] (f r)) :
    ∀ s, (∀ r ∈ H, s ≤ r) →
      P[(⋂ r ∈ H, f r).indicator (fun _ ↦ (1 : ℝ)) |
          Filtration.naturalOfMeasurable X h.measurable s] =ᵐ[P]
        P[(⋂ r ∈ H, f r).indicator (fun _ ↦ (1 : ℝ)) | mE.comap (X s)] := by
  classical
  have hm (r : ι) : mE.comap (X r) ≤ mΩ := (h.measurable r).comap_le
  induction H using Finset.induction_on_min with
  | empty =>
    intro s _
    simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, indicator_univ]
    rw [condExp_const ((Filtration.naturalOfMeasurable X h.measurable).le s), condExp_const (hm s)]
  | insert a H ha ih =>
    intro s hs
    have hfH (r) (hr : r ∈ H) := hf r (Finset.mem_insert_of_mem hr)
    have hfa := hf a (Finset.mem_insert_self a H)
    refine h.condExp_past_of_condExp_past (hs a (Finset.mem_insert_self a H)) ?_
    have hi : Integrable ((⋂ r ∈ H, f r).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const 1).indicator (Finset.measurableSet_biInter _ fun r hr ↦ hm r _ (hfH r hr))
    rw [Finset.set_biInter_insert, ← indicator_indicator]
    -- the event at time `a` is known at time `a`, the later ones are handled by induction
    have hle : mE.comap (X a) ≤ Filtration.naturalOfMeasurable X h.measurable a :=
      ((Filtration.naturalOfMeasurable_le_iff X h.measurable _).1 le_rfl a).comap_le
    refine (MeasureTheory.condExp_indicator hi (hle _ hfa)).trans
      (.trans ?_ (condExp_indicator hi hfa).symm)
    filter_upwards [ih hfH a fun r hr ↦ (ha r hr).le] with ω hω
    simp only [indicator_apply, hω]

/-- **The Markov property for the whole future.** Let `X` be a Markov process under a finite
measure, and let `Z` be almost everywhere strongly measurable for the σ-algebra of the values `X r`,
`r ≥ s`. Then conditioning `Z` on the past up to time `s` is almost surely the same as conditioning
it on `X s`. -/
theorem condExp_past_ae_eq (h : IsMarkovProcess X P)
    (hZ : AEStronglyMeasurable[⨆ r ∈ Ici s, mE.comap (X r)] Z P) :
    P[Z | Filtration.naturalOfMeasurable X h.measurable s] =ᵐ[P] P[Z | mE.comap (X s)] := by
  have hm (r : ι) : mE.comap (X r) ≤ mΩ := (h.measurable r).comap_le
  refine MeasureTheory.condExp_ae_eq_condExp_of_isPiSystem_of_forall_indicator (hm s)
    ((Filtration.naturalOfMeasurable X h.measurable).le s)
    (C := piiUnionInter (fun r ↦ {A | MeasurableSet[mE.comap (X r)] A}) (Ici s)) ?_
    (isPiSystem_piiUnionInter _ (fun r ↦ @MeasurableSpace.isPiSystem_measurableSet Ω
      (mE.comap (X r))) _) ?_
    (by rwa [generateFrom_piiUnionInter_measurableSet fun r ↦ mE.comap (X r)])
  · rintro _ ⟨H, -, f, hf, rfl⟩
    exact Finset.measurableSet_biInter _ fun r hr ↦ hm r _ (hf r hr)
  · rintro _ ⟨H, hH, f, hf, rfl⟩
    exact h.condExp_indicator_cylinder H hf s fun r hr ↦ hH hr

/-- Let `X` be a Markov process under a finite measure, `m` a σ-algebra which contains the one of
`X s` and is contained in the past up to time `s`, and `Z` almost everywhere strongly measurable for
the σ-algebra of the values `X r`, `r ≥ s`. Then conditioning `Z` on `m` is almost surely the same
as conditioning it on `X s`. -/
theorem condExp_ae_eq_of_le_of_le (h : IsMarkovProcess X P)
    (hsm : mE.comap (X s) ≤ m) (hm : m ≤ Filtration.naturalOfMeasurable X h.measurable s)
    (hZ : AEStronglyMeasurable[⨆ r ∈ Ici s, mE.comap (X r)] Z P) :
    P[Z | m] =ᵐ[P] P[Z | mE.comap (X s)] :=
  MeasureTheory.condExp_ae_eq_of_le_of_le hsm hm
    ((Filtration.naturalOfMeasurable X h.measurable).le s) (h.condExp_past_ae_eq hZ)

end LinearOrder

end IsMarkovProcess

/-- Under a finite measure, a process with measurable values has the Markov property if and only if,
for all `s < t` and every measurable set `U`, the conditional probability of `X t ∈ U` given the
whole past up to time `s` is almost surely equal to the one given `X s`. -/
theorem isMarkovProcess_iff_forall_past [Preorder ι] [IsFiniteMeasure P]
    (hX : ∀ t, Measurable (X t)) :
    IsMarkovProcess X P ↔ ∀ s t : ι, s < t → ∀ U : Set E, MeasurableSet U →
      P[(X t ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | Filtration.naturalOfMeasurable X hX s] =ᵐ[P]
        P[(X t ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | mE.comap (X s)] :=
  ⟨fun h _ _ hst _ hU ↦ h.condExp_indicator_past hst hU, fun h ↦ ⟨hX, fun hs hst U hU ↦
    MeasureTheory.condExp_ae_eq_of_le_of_le
      (le_iSup₂_of_le (f := fun r (_ : r ∈ _) ↦ mE.comap (X r)) _ hs.1 le_rfl)
      (iSup₂_le fun _ hr ↦ (((Filtration.naturalOfMeasurable_le_iff X hX _).1
        le_rfl).measurable_le (hs.2 hr)).comap_le)
      ((Filtration.naturalOfMeasurable X hX).le _) (h _ _ hst U hU)⟩⟩

/-- **Equivalent forms of the Markov property.** For a process with measurable values, a finite
measure and linearly ordered times, the following are equivalent:

1. the Markov property;
2. for every finite set `H` of times with greatest element `s`, every `t > s` and every real
   measurable function `f` with `f (X t)` integrable, conditioning `f (X t)` on the values at the
   times in `H` is almost surely the same as conditioning it on `X s`;
3. for all `s < t` and every measurable set `U`, the conditional probability of `X t ∈ U` given the
   whole past up to time `s` is almost surely equal to the one given `X s`;
4. for every `s` and every real integrable variable `Z` which is measurable for the σ-algebra of the
   values `X r`, `r ≥ s`, conditioning `Z` on the whole past up to time `s` is almost surely the
   same as conditioning it on `X s`. -/
theorem isMarkovProcess_tfae [LinearOrder ι] [IsFiniteMeasure P] (hX : ∀ t, Measurable (X t)) :
    [IsMarkovProcess X P,
      ∀ (H : Finset ι) (s t : ι), IsGreatest (H : Set ι) s → s < t → ∀ f : E → ℝ, Measurable f →
        Integrable (fun ω ↦ f (X t ω)) P →
          P[fun ω ↦ f (X t ω) | ⨆ r ∈ H, mE.comap (X r)] =ᵐ[P]
            P[fun ω ↦ f (X t ω) | mE.comap (X s)],
      ∀ s t : ι, s < t → ∀ U : Set E, MeasurableSet U →
        P[(X t ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | Filtration.naturalOfMeasurable X hX s] =ᵐ[P]
          P[(X t ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) | mE.comap (X s)],
      ∀ (s : ι) (Z : Ω → ℝ), Measurable[⨆ r ∈ Ici s, mE.comap (X r)] Z → Integrable Z P →
        P[Z | Filtration.naturalOfMeasurable X hX s] =ᵐ[P] P[Z | mE.comap (X s)]].TFAE := by
  tfae_have 1 ↔ 3 := isMarkovProcess_iff_forall_past hX
  tfae_have 1 → 4 := fun h s Z hZ _ ↦
    h.condExp_past_ae_eq hZ.stronglyMeasurable.aestronglyMeasurable
  tfae_have 4 → 3 := fun h s t hst U hU ↦ h s _
    (measurable_const.indicator (le_iSup₂_of_le (f := fun r (_ : r ∈ Ici s) ↦ mE.comap (X r)) t
      hst.le le_rfl _ ⟨U, hU, rfl⟩)) ((integrable_const 1).indicator (hX t hU))
  tfae_have 1 → 2 := fun h H s t hs hst f hf _ ↦
    h.condExp_ae_eq_of_le_of_le
      (le_iSup₂_of_le (f := fun r (_ : r ∈ H) ↦ mE.comap (X r)) s hs.1 le_rfl)
      (iSup₂_le fun _ hr ↦ (((Filtration.naturalOfMeasurable_le_iff X hX _).1
        le_rfl).measurable_le (hs.2 hr)).comap_le) ((hf.comp (comap_measurable (X t))).mono
        (le_iSup₂_of_le (f := fun r (_ : r ∈ Ici s) ↦ mE.comap (X r)) t hst.le le_rfl)
          le_rfl).stronglyMeasurable.aestronglyMeasurable
  tfae_have 2 → 1 := fun h ↦ ⟨hX, fun {H s t} hs hst U hU ↦ by
    have hind : (fun ω ↦ U.indicator (fun _ ↦ (1 : ℝ)) (X t ω)) =
        (X t ⁻¹' U).indicator fun _ ↦ 1 :=
      funext fun _ ↦ (indicator_comp_right (X t) (g := fun _ ↦ (1 : ℝ))).symm
    have := h H s t hs hst (U.indicator fun _ ↦ 1) (measurable_const.indicator hU)
      (by rw [hind]; exact (integrable_const 1).indicator (hX t hU))
    rwa [hind] at this⟩
  tfae_finish

/-- A process with measurable values and linearly ordered times has the Markov property if and only
if, for every strictly increasing sequence `τ 0 < ⋯ < τ n < τ (n + 1)` of times and every measurable
set `U`, the conditional probability of `X (τ (n + 1)) ∈ U` given `X (τ 0), …, X (τ n)` is almost
surely equal to the one given `X (τ n)`. -/
theorem isMarkovProcess_iff_forall_strictMono [LinearOrder ι] (hX : ∀ t, Measurable (X t)) :
    IsMarkovProcess X P ↔ ∀ (n : ℕ) (τ : Fin (n + 2) → ι), StrictMono τ → ∀ U : Set E,
      MeasurableSet U →
        P[(X (τ (Fin.last _)) ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) |
            ⨆ i : Fin (n + 1), mE.comap (X (τ i.castSucc))] =ᵐ[P]
          P[(X (τ (Fin.last _)) ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) |
            mE.comap (X (τ (Fin.last n).castSucc))] := by
  classical
  refine ⟨fun h n τ hτ U hU ↦ ?_, fun h ↦ ⟨hX, fun {H s t} hs hst U hU ↦ ?_⟩⟩
  · have hH : ⨆ i : Fin (n + 1), mE.comap (X (τ i.castSucc)) =
        ⨆ r ∈ Finset.univ.image fun i : Fin (n + 1) ↦ τ i.castSucc, mE.comap (X r) := by
      rw [Finset.iSup_finset_image]
      simp only [Finset.mem_univ, iSup_pos]
    rw [hH]
    refine h.condExp_indicator_finset ⟨by simp, ?_⟩ (hτ (Fin.castSucc_lt_last _)) hU
    rintro _ hr
    obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), τ i.castSucc = _ := by simpa using hr
    exact hτ.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))
  · obtain ⟨n, hn⟩ : ∃ n, H.card = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem hs.1)
    have he := (H.orderEmbOfFin hn).strictMono
    have hmem (i) : H.orderEmbOfFin hn i ≤ s := hs.2 (H.orderEmbOfFin_mem hn i)
    have hlast : H.orderEmbOfFin hn (Fin.last n) = s :=
      (Finset.orderEmbOfFin_last hn n.succ_pos).trans ((H.isGreatest_max' _).unique hs)
    have hH : ⨆ r ∈ H, mE.comap (X r) = ⨆ i, mE.comap (X (H.orderEmbOfFin hn i)) := by
      rw [← iSup_range (f := H.orderEmbOfFin hn) (g := fun r ↦ mE.comap (X r)),
        Finset.range_orderEmbOfFin]
      exact Finset.iSup_coe _ _
    have := h n (Fin.snoc (α := fun _ ↦ ι) (H.orderEmbOfFin hn) t)
      (_root_.Fin.strictMono_snoc he fun i ↦ (hmem i).trans_lt hst) U hU
    simpa only [Fin.snoc_last, Fin.snoc_castSucc, hlast, ← hH] using this

/-- **Independent increments give the Markov property.** Let `X` be a process with values in a group
which is adapted to the filtration `ℱ`. If the increment `X t - X s` is independent of `ℱ s` for all
`s < t`, then `X` is a Markov process under the finite measure `P`. -/
theorem _root_.MeasureTheory.Adapted.isMarkovProcess_of_indep_sub [Preorder ι] [IsFiniteMeasure P]
    [AddGroup E] [MeasurableSub₂ E] {ℱ : Filtration ι mΩ} (hX : Adapted ℱ X)
    (h : ∀ ⦃s t : ι⦄, s < t → Indep (mE.comap (X t - X s)) (ℱ s) P) :
    IsMarkovProcess X P := by
  have : MeasurableAdd₂ E := TauCeti.measurableAdd₂_of_measurableSub₂
  have hXm (r : ι) : Measurable (X r) := hX.measurable
  refine (isMarkovProcess_iff_forall_past hXm).2 fun s t hst U hU ↦ ?_
  have hpast : Filtration.naturalOfMeasurable X hXm s ≤ ℱ s :=
    (Filtration.naturalOfMeasurable_le_iff X hXm ℱ).2 hX s
  refine (indep_of_indep_of_le_right (h hst) hpast).symm.condExp_eq_of_le_of_stronglyMeasurable_sup
    ((Filtration.naturalOfMeasurable_le_iff X hXm _).1 le_rfl s).comap_le
    ((Filtration.naturalOfMeasurable X hXm).le s) ((hXm t).sub (hXm s)).comap_le ?_
    ((integrable_const 1).indicator (hXm t hU))
  -- `X t` is the sum of the present value and the increment
  have hsum : Measurable[mE.comap (X s) ⊔ mE.comap (X t - X s)] (X t) := by
    have := ((comap_measurable (X t - X s)).mono le_sup_right le_rfl).add
      ((comap_measurable (X s)).mono le_sup_left le_rfl)
    rwa [sub_add_cancel] at this
  exact stronglyMeasurable_const.indicator (hsum hU)

end TauCeti.Probability
