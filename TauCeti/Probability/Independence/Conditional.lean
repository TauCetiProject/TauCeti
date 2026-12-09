/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Mul
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Independence.Pi
import TauCeti.Probability.Kernel.CondDistrib

/-!
# Conditional independence and the indicator conditional-expectation projection

The two directions relating Mathlib's `ProbabilityTheory.CondIndep` to the "drop-information"
identity `μ[𝟙_H | mF ⊔ mG] =ᵐ μ[𝟙_H | mG]` on conditional expectations of indicators, together with
the generic contraction-independence identity that feeds them:

* `condIndep_of_indicator_condExp_eq` — builds `CondIndep mG mF mH` from that criterion (for all
  `mH`-measurable `H`).
* `condExp_indicator_sup_eq_of_condIndep` — the converse projection: from `CondIndep mG mF mH`,
  conditioning an `mH`-measurable indicator on the join `mF ⊔ mG` collapses to conditioning on `mG`.
* `condIndep_of_condIndep_of_le_of_le` — weak union: conditional independence persists
  when the conditioning σ-algebra is enlarged by information from one side.
* `condExp_indicator_eq_of_law_eq_of_comap_le` — Kallenberg's contraction-independence identity
  (Lemma 1.3): if the pair laws agree, `(X, W) =ᵈ (X, W')`, and `σ(W) ≤ σ(W')`, then conditioning
  the indicator of `X ⁻¹' A` on the finer `σ(W')` equals conditioning on the coarser `σ(W)`.  Its
  pair-law/L² machinery is generic conditional-expectation infrastructure, kept `private` here.
* `iCondIndep_of_condIndep_compl` — a family is conditionally independent if each member is
  conditionally independent of all the others together. It turns local deletion arguments into
  simultaneous conditional independence.
* `CondIndepFun.map_prod_eq_compProd_prodMkRight` — the joint-law form of conditional
  independence: if `Z` and `X` are conditionally independent given `W`, the joint law of
  `((W, Z), X)` is the law of `(W, Z)` composed with the kernel of `X` given `W`, ignoring `Z`.
  The Aldous--Hoover cell and block coding steps use it.
* `CondIndepFun.congr` — conditional independence only depends on the random variables up to
  almost sure equality.
* `ProbabilityTheory.condDistrib_comp_prodMk_ae_eq_of_indepFun` and
  `ProbabilityTheory.condIndepFun_comp_prodMk_iff_of_indepFun` — for an input `X` independent of
  the observation `Y`, the conditional law of `f (Y, X)` given `Y = y` is the law of `f (y, X)`,
  and conditional independence of `f (Y, X)` and `g (Y, X)` given `Y` is almost sure
  independence of `f (y, X)` and `g (y, X)`.
* `condIndep_sup_self_right` — the conditioning σ-algebra may be joined to one side of a
  conditional independence.
* `condIndepFun_restrict_iff_cylinderEvents` — conditional independence of finite coordinate
  blocks is conditional independence of the σ-algebras they generate.

The first four results feed the de Finetti block-product factorisation / prefix-deletion drop-info
step — the standard conditional-independence characterisation of the de Finetti route; see
Kallenberg, *Probabilistic Symmetries and Invariance Principles* (Springer, 2005). Adapted from
`cameronfreer/exchangeability` (`Probability/CondExp.lean`, pin
`e0532e59ceff23edab44dda9ab0655debbc9cc22`).

`ProbabilityTheory.condIndepFun_iff_measure_fibers` gives a pointwise fiber criterion for
countable observations with measurable singletons.

The complement criterion turns one-cell deletion arguments into conditional independence of all
visible array cells given the crossing strips.

For a random path `x : ι → α` over a countable index type, two further results specialize these
criteria to the coordinate restrictions `s.domRestrict x`:

* `condIndepFun_domRestrict_of_subset` — weak union for coordinate restrictions: conditioning on
  more coordinates from the second side preserves conditional independence.
* `condIndepFun_domRestrict_of_reindexing` — if a law-preserving reindexing of the coordinates
  fixes those in `C` and reads the coordinates in `D` off those in `R ⊆ D`, then the coordinates
  in `C` are conditionally independent of those in `D` given those in `R`;
  `condIndepFun_domRestrict_of_finite_reindexing` extends this to an infinite set of coordinates
  from its finite subsets. These are the local conditional-independence principles behind the
  Aldous--Hoover representation of exchangeable arrays, where the reindexings come from the
  symmetry of the array law.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace TauCeti

namespace Probability

/-- Pointwise product with the constant-`1` indicator of `s` restricts a function to the
indicator of `s`. Lets indicator products be rewritten without pointwise case splits. -/
private lemma mul_indicator_one_eq_indicator {Ω : Type*} (s : Set Ω) (φ : Ω → ℝ) :
    φ * s.indicator (fun _ ↦ (1 : ℝ)) = s.indicator φ := by
  funext ω
  rw [Pi.mul_apply, ← Set.indicator_mul_right]
  simp

/-- **Conditional independence from the drop-information criterion.** If conditioning `𝟙_H` on
`mF ⊔ mG` is a.e. the same as conditioning on `mG` (for every `mH`-measurable `H`), then `mF` and
`mH` are conditionally independent given `mG`. -/
theorem condIndep_of_indicator_condExp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ) (h : ∀ H, MeasurableSet[mH] H →
      μ[H.indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mG]
        =ᵐ[μ] μ[H.indicator (fun _ ↦ (1 : ℝ)) | mG]) :
    CondIndep mG mF mH hmG μ := by
  classical
  refine (condIndep_iff mG mF mH hmG hmF hmH μ).2 ?_
  intro tF tH htF htH
  set f1 : Ω → ℝ := tF.indicator (fun _ : Ω ↦ (1 : ℝ)) with hf1
  set f2 : Ω → ℝ := tH.indicator (fun _ : Ω ↦ (1 : ℝ)) with hf2
  -- The product of the two indicators is the indicator of the intersection; named once and reused.
  have h_f1f2 : (fun ω ↦ f1 ω * f2 ω) = (tF ∩ tH).indicator (fun _ ↦ (1 : ℝ)) := by
    rw [hf1, hf2]
    exact (Set.inter_indicator_one (s := tF) (t := tH) (M₀ := ℝ)).symm
  have hf1_int : Integrable f1 μ := Integrable.indicator (integrable_const (1 : ℝ)) (hmF _ htF)
  have hf2_int : Integrable f2 μ := Integrable.indicator (integrable_const (1 : ℝ)) (hmH _ htH)
  have hf1_aesm : AEStronglyMeasurable[mF ⊔ mG] f1 μ :=
    ((stronglyMeasurable_const.indicator htF).aestronglyMeasurable).mono
      (le_sup_left : mF ≤ mF ⊔ mG)
  have hProj : μ[f2 | mF ⊔ mG] =ᵐ[μ] μ[f2 | mG] := h tH htH
  have h_tower : μ[(fun ω ↦ f1 ω * f2 ω) | mG]
      =ᵐ[μ] μ[ μ[(fun ω ↦ f1 ω * f2 ω) | mF ⊔ mG] | mG] := by
    simpa using (condExp_condExp_of_le (μ := μ) (hm₁₂ := le_sup_right) (hm₂ := sup_le hmF hmG)
      (f := fun ω ↦ f1 ω * f2 ω)).symm
  have hf1f2_int : Integrable (fun ω ↦ f1 ω * f2 ω) μ := by
    rw [h_f1f2]
    exact Integrable.indicator (integrable_const (1 : ℝ))
      (MeasurableSet.inter (hmF _ htF) (hmH _ htH))
  have h_pull_middle : μ[(fun ω ↦ f1 ω * f2 ω) | mF ⊔ mG] =ᵐ[μ] f1 * μ[f2 | mF ⊔ mG] :=
    condExp_mul_of_aestronglyMeasurable_left (μ := μ) (m := mF ⊔ mG) hf1_aesm hf1f2_int hf2_int
  have h_middle_to_G : μ[(fun ω ↦ f1 ω * f2 ω) | mF ⊔ mG] =ᵐ[μ] f1 * μ[f2 | mG] :=
    h_pull_middle.trans <| Filter.EventuallyEq.mul Filter.EventuallyEq.rfl hProj
  have hf1_condExp_int : Integrable (f1 * μ[f2 | mG]) μ := by
    have heq : f1 * μ[f2 | mG] = tF.indicator (fun ω ↦ μ[f2 | mG] ω) := by
      rw [hf1, mul_comm]
      exact mul_indicator_one_eq_indicator tF _
    rw [heq]
    exact Integrable.indicator (integrable_condExp (μ := μ) (m := mG) (f := f2)) (hmF _ htF)
  have h_pull_outer : μ[f1 * μ[f2 | mG] | mG] =ᵐ[μ] μ[f1 | mG] * μ[f2 | mG] :=
    condExp_mul_of_aestronglyMeasurable_right (μ := μ) (m := mG)
      (stronglyMeasurable_condExp (μ := μ) (m := mG) (f := f2)).aestronglyMeasurable
      hf1_condExp_int hf1_int
  have h_prod : μ[(fun ω ↦ f1 ω * f2 ω) | mG] =ᵐ[μ] μ[f1 | mG] * μ[f2 | mG] :=
    h_tower.trans ((condExp_congr_ae h_middle_to_G).trans h_pull_outer)
  rw [h_f1f2] at h_prod
  simpa only [hf1, hf2] using h_prod

/-- Multiplying by the constant-`1` indicator of `s` trades a product against a restriction:
integrating `φ * 1_s` over `t` is integrating `φ` over the rectangle `s ∩ t`. -/
private lemma setIntegral_mul_indicator_one {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {s : Set Ω} (hs : MeasurableSet[m0] s) (t : Set Ω) (φ : Ω → ℝ) :
    ∫ x in t, (φ * s.indicator fun _ ↦ (1 : ℝ)) x ∂μ = ∫ x in s ∩ t, φ x ∂μ := by
  rw [mul_indicator_one_eq_indicator, setIntegral_indicator hs, Set.inter_comm]

/-- If the conditional expectation of a product splits, then over a `mG`-measurable set one
factor may be replaced by its conditional expectation without changing the integral. The
splitting hypothesis is what conditional independence supplies at the call site. -/
private lemma setIntegral_condExp_mul_eq_setIntegral_mul {Ω : Type*} {m0 mG : MeasurableSpace Ω}
    (hmG : mG ≤ m0) {μ : @Measure Ω m0} [SigmaFinite (μ.trim hmG)]
    {f g : Ω → ℝ} {t : Set Ω} (ht : MeasurableSet[mG] t)
    (hsplit : μ[f * g | mG] =ᵐ[μ] μ[f | mG] * μ[g | mG])
    (hint_ceg : Integrable (μ[f | mG] * g) μ) (hint_g : Integrable g μ)
    (hint_fg : Integrable (f * g) μ) :
    ∫ x in t, (μ[f | mG] * g) x ∂μ = ∫ x in t, (f * g) x ∂μ := by
  have h_pull : μ[(μ[f | mG]) * g | mG] =ᵐ[μ] (μ[f | mG]) * μ[g | mG] :=
    condExp_mul_of_aestronglyMeasurable_left
      stronglyMeasurable_condExp.aestronglyMeasurable hint_ceg hint_g
  calc ∫ x in t, (μ[f | mG] * g) x ∂μ
      = ∫ x in t, μ[(μ[f | mG]) * g | mG] x ∂μ := (setIntegral_condExp hmG hint_ceg ht).symm
    _ = ∫ x in t, μ[f * g | mG] x ∂μ :=
        setIntegral_congr_ae (hmG _ ht) <| by
          filter_upwards [h_pull, hsplit] with x h1 h2 _
          rw [h1, h2]
    _ = ∫ x in t, (f * g) x ∂μ := setIntegral_condExp hmG hint_fg ht

/-- Rectangle step for `condExp_indicator_sup_eq_of_condIndep`: over a rectangle `tF ∩ tG` (`tF`
`mF`-measurable, `tG` `mG`-measurable), the conditional expectation given `mG` of an
`mH`-measurable indicator integrates to the same value as the indicator itself. -/
private lemma setIntegral_condExp_indicator_eq_on_rectangle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ) (hCI : CondIndep mG mF mH hmG μ)
    {H : Set Ω} (hH : MeasurableSet[mH] H)
    {tF tG : Set Ω} (htF : MeasurableSet[mF] tF) (htG : MeasurableSet[mG] tG) :
    ∫ x in tF ∩ tG, (μ[H.indicator (fun _ ↦ (1 : ℝ)) | mG]) x ∂μ
      = ∫ x in tF ∩ tG, H.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
  classical
  set f : Ω → ℝ := H.indicator (fun _ ↦ (1 : ℝ)) with hf_def
  set gB : Ω → ℝ := tF.indicator (fun _ ↦ (1 : ℝ)) with hgB_def
  have htF_m0 : MeasurableSet[mΩ] tF := hmF _ htF
  have hint_ceg : Integrable (μ[f | mG] * gB) μ := by
    rw [hgB_def, mul_indicator_one_eq_indicator]
    exact integrable_condExp.indicator htF_m0
  have hfg : (f * gB) = (tF ∩ H).indicator (fun _ ↦ (1 : ℝ)) := by
    rw [hgB_def, mul_indicator_one_eq_indicator, hf_def, Set.indicator_indicator]
  have hprod_int : Integrable (f * gB) μ := by
    rw [hfg]
    exact Integrable.indicator (integrable_const 1) ((hmF _ htF).inter (hmH _ hH))
  -- Conditional independence of `mF` and `mH` given `mG` splits the conditional expectation of
  -- the rectangle indicator into the two factors.
  have hprodf : μ[f * gB | mG] =ᵐ[μ] μ[f | mG] * μ[gB | mG] := by
    rw [hfg]
    exact ((condIndep_iff mG mF mH hmG hmF hmH μ).mp hCI _ _ htF hH).trans
      (Filter.EventuallyEq.of_eq (mul_comm _ _))
  calc ∫ x in tF ∩ tG, (μ[f | mG]) x ∂μ
      = ∫ x in tG, (μ[f | mG] * gB) x ∂μ := (setIntegral_mul_indicator_one htF_m0 _ _).symm
    _ = ∫ x in tG, (f * gB) x ∂μ :=
        setIntegral_condExp_mul_eq_setIntegral_mul hmG htG hprodf hint_ceg
          (Integrable.indicator (integrable_const 1) htF_m0) hprod_int
    _ = ∫ x in tF ∩ tG, f x ∂μ := setIntegral_mul_indicator_one htF_m0 _ _

/-- Under conditional independence, the conditional expectation `μ[𝟙_H | mG]` has the same
integral as `𝟙_H` over every `mF ⊔ mG`-measurable set. -/
private lemma setIntegral_condExp_indicator_eq_of_measurableSet_sup {Ω : Type*}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω} (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG μ) {H : Set Ω} (hH : MeasurableSet[mH] H)
    {s : Set Ω} (hs : MeasurableSet[mF ⊔ mG] s) :
    ∫ x in s, (μ[H.indicator (fun _ ↦ (1 : ℝ)) | mG]) x ∂μ
      = ∫ x in s, H.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
  classical
  set f : Ω → ℝ := H.indicator (fun _ ↦ (1 : ℝ))
  have hmFG_le : mF ⊔ mG ≤ mΩ := sup_le hmF hmG
  have hf_int : Integrable f μ := Integrable.indicator (integrable_const (1 : ℝ)) (hmH _ hH)
  -- Induct over the π-system of rectangles `tF ∩ tG` generating the join.
  apply MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ ∫ x in s, (μ[f | mG]) x ∂μ = ∫ x in s, f x ∂μ)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet mF mG)
    (MeasurableSpace.isPiSystem_inter_measurableSet mF mG)
  · simp
  · rintro t ⟨tF, tG, htF, htG, rfl⟩
    exact setIntegral_condExp_indicator_eq_on_rectangle hmF hmG hmH hCI hH htF htG
  · intro t htm ht_ind
    have h_add : ∫ x in t, (μ[f | mG]) x ∂μ + ∫ x in tᶜ, (μ[f | mG]) x ∂μ
        = ∫ x, (μ[f | mG]) x ∂μ :=
      integral_add_compl₀ (hmFG_le _ htm).nullMeasurableSet integrable_condExp
    have h_add' : ∫ x in t, f x ∂μ + ∫ x in tᶜ, f x ∂μ = ∫ x, f x ∂μ :=
      integral_add_compl₀ (hmFG_le _ htm).nullMeasurableSet hf_int
    rw [ht_ind] at h_add
    have h_total : ∫ x, (μ[f | mG]) x ∂μ = ∫ x, f x ∂μ := integral_condExp hmG
    linarith
  · intro t_seq hdisjoint htm_seq ht_ind_seq
    have hd : Pairwise (Function.onFun Disjoint t_seq) := hdisjoint
    have h1 := hasSum_integral_iUnion (fun i ↦ hmFG_le _ (htm_seq i)) hd
      (integrable_condExp : Integrable (μ[f | mG]) μ).integrableOn
    have h2 := hasSum_integral_iUnion (fun i ↦ hmFG_le _ (htm_seq i)) hd hf_int.integrableOn
    exact h1.unique ((funext ht_ind_seq : (fun i ↦ ∫ x in t_seq i, (μ[f | mG]) x ∂μ)
      = fun i ↦ ∫ x in t_seq i, f x ∂μ) ▸ h2)
  · exact hs

/-- **Projection from conditional independence.** If `mF` and `mH` are conditionally independent
given `mG` (in the sense of Mathlib's `ProbabilityTheory.CondIndep`), then conditioning the
indicator of an `mH`-measurable set `H` on the join `mF ⊔ mG` collapses to conditioning on `mG`.
This is the converse of `condIndep_of_indicator_condExp_eq`. -/
theorem condExp_indicator_sup_eq_of_condIndep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {mF mG mH : MeasurableSpace Ω}
    (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ) (hCI : CondIndep mG mF mH hmG μ)
    {H : Set Ω} (hH : MeasurableSet[mH] H) :
    μ[H.indicator (fun _ ↦ (1 : ℝ)) | mF ⊔ mG]
      =ᵐ[μ]
    μ[H.indicator (fun _ ↦ (1 : ℝ)) | mG] := by
  have hf_int : Integrable (H.indicator (fun _ ↦ (1 : ℝ))) μ :=
    Integrable.indicator (integrable_const (1 : ℝ)) (hmH _ hH)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sup_le hmF hmG) hf_int
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦
      setIntegral_condExp_indicator_eq_of_measurableSet_sup hmF hmG hmH hCI hH hs)
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_right)).symm

/-- **Conditional independence persists when the conditioning information is enlarged inside one
side.** If `mF` and `mH` are conditionally independent given `mG`, and
`mG ≤ mG' ≤ mH`, then they are conditionally independent given `mG'`.

This is the weak-union property of conditional independence, in the nested form most useful for
random fields: one may reveal additional information from the `mH` side without creating a
dependence on `mF`. -/
theorem condIndep_of_condIndep_of_le_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mG' mH : MeasurableSpace Ω} (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ)
    (hmH : mH ≤ mΩ) (h : CondIndep mG mF mH hmG μ) (hGG' : mG ≤ mG')
    (hG'H : mG' ≤ mH) :
    CondIndep mG' mF mH (hG'H.trans hmH) μ := by
  apply CondIndep.symm
  refine condIndep_of_indicator_condExp_eq hmH (hG'H.trans hmH) hmF ?_
  intro F hF
  rw [sup_eq_left.mpr hG'H]
  have hdrop := condExp_indicator_sup_eq_of_condIndep hmH hmG hmF h.symm hF
  rw [sup_eq_left.mpr (hGG'.trans hG'H)] at hdrop
  exact hdrop.trans
    (TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_le hGG' hG'H hmH hdrop).symm

/-- **The conditioning information may be added to one side.** If `mF` and `mH` are conditionally
independent given `mG`, then `mF` is conditionally independent of the join `mH ⊔ mG` given `mG`. -/
theorem condIndep_sup_self_right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {mF mG mH : MeasurableSpace Ω} (hmF : mF ≤ mΩ) (hmG : mG ≤ mΩ)
    (hmH : mH ≤ mΩ) (h : CondIndep mG mF mH hmG μ) :
    CondIndep mG mF (mH ⊔ mG) hmG μ := by
  apply CondIndep.symm
  refine condIndep_of_indicator_condExp_eq (sup_le hmH hmG) hmG hmF fun F hF ↦ ?_
  rw [sup_assoc, sup_idem]
  exact condExp_indicator_sup_eq_of_condIndep hmH hmG hmF h.symm hF

/-! ### Kallenberg Lemma 1.3 (contraction-independence)

The pair-law/L² machinery below is generic conditional-expectation infrastructure: its hypotheses
mention only measurable maps, equality of pair laws, and the σ-algebra ordering `σ(W) ≤ σ(W')` —
never contractability. The support lemmas stay `private`; the contraction-independence
conclusion is public so the de Finetti prefix-deletion file can reuse it across the module boundary.
-/

variable {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]
  {μ : Measure Ω}

/-- From the pair-law equality `(X, W) =ᵈ (X, W')`, extract the marginal `W =ᵈ W'`. -/
private lemma marginal_law_eq_of_pair_law (X : Ω → α) (W W' : Ω → γ)
    (hX : Measurable X) (hW : Measurable W) (hW' : Measurable W')
    (h_law : Measure.map (fun ω ↦ (X ω, W ω)) μ = Measure.map (fun ω ↦ (X ω, W' ω)) μ) :
    Measure.map W μ = Measure.map W' μ := by
  have h := congrArg (Measure.map (Prod.snd : α × γ → γ)) h_law
  rwa [Measure.map_map measurable_snd (hX.prodMk hW),
    Measure.map_map measurable_snd (hX.prodMk hW')] at h

/-- If the pair laws agree, `(X, W) =ᵈ (X, W')`, the indicator of `X ⁻¹' A` has the same integral
over `W ⁻¹' B` as over `W' ⁻¹' B`. -/
private lemma setIntegral_indicator_preimage_eq_of_pair_law (X : Ω → α) (W W' : Ω → γ)
    (hX : Measurable X) (hW : Measurable W) (hW' : Measurable W')
    (h_law : Measure.map (fun ω ↦ (X ω, W ω)) μ = Measure.map (fun ω ↦ (X ω, W' ω)) μ)
    {A : Set α} (hA : MeasurableSet A) {B : Set γ} (hB : MeasurableSet B) :
    ∫ ω in W ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
      = ∫ ω in W' ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  rw [setIntegral_indicator (hX hA), setIntegral_indicator (hX hA),
    setIntegral_const, setIntegral_const]
  congr 1
  rw [Set.inter_comm (W ⁻¹' B), Set.inter_comm (W' ⁻¹' B)]
  rw [← Set.mk_preimage_prod X W, ← Set.mk_preimage_prod X W']
  have h_meas1 : μ ((fun ω ↦ (X ω, W ω)) ⁻¹' (A ×ˢ B))
      = (Measure.map (fun ω ↦ (X ω, W ω)) μ) (A ×ˢ B) :=
    (Measure.map_apply (hX.prodMk hW) (hA.prod hB)).symm
  have h_meas2 : μ ((fun ω ↦ (X ω, W' ω)) ⁻¹' (A ×ˢ B))
      = (Measure.map (fun ω ↦ (X ω, W' ω)) μ) (A ×ˢ B) :=
    (Measure.map_apply (hX.prodMk hW') (hA.prod hB)).symm
  simp only [Measure.real, ENNReal.toReal_eq_toReal_iff]
  left
  rw [h_meas1, h_meas2, h_law]

/-- Set-integral of a Doob–Dynkin factor: if `g ∘ W` represents `μ[φ | comap W]`, the integral of
`g` over `B` against `Measure.map W μ` equals the integral of `φ` over `W ⁻¹' B`. -/
private lemma setIntegral_map_eq_setIntegral_preimage_of_condExp_comp
    {W : Ω → γ} (hW : Measurable W) [SigmaFinite (μ.trim (measurable_iff_comap_le.mp hW))]
    {g : γ → ℝ} (hg : AEStronglyMeasurable g (Measure.map W μ))
    {φ : Ω → ℝ} (hφ_int : Integrable φ μ)
    (hg_eq : μ[φ | MeasurableSpace.comap W inferInstance] = g ∘ W)
    {B : Set γ} (hB : MeasurableSet B) :
    ∫ y in B, g y ∂(Measure.map W μ) = ∫ ω in W ⁻¹' B, φ ω ∂μ := by
  have hmW_le : MeasurableSpace.comap W inferInstance ≤ ‹MeasurableSpace Ω› :=
    measurable_iff_comap_le.mp hW
  calc ∫ y in B, g y ∂(Measure.map W μ)
      = ∫ ω in W ⁻¹' B, g (W ω) ∂μ :=
          setIntegral_map hB hg hW.aemeasurable
    _ = ∫ ω in W ⁻¹' B, μ[φ | MeasurableSpace.comap W inferInstance] ω ∂μ :=
          setIntegral_congr_fun (hW hB) fun ω _ ↦ (congrFun hg_eq ω).symm
    _ = ∫ ω in W ⁻¹' B, φ ω ∂μ :=
          setIntegral_condExp hmW_le hφ_int
            (MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩)

/-- Doob–Dynkin for a conditional expectation on a comap σ-algebra: `μ[φ | comap W]` factors as
`g ∘ W` for a strongly measurable `g`, integrable against the pushforward. -/
private lemma exists_stronglyMeasurable_integrable_condExp_comap_eq_comp
    {W : Ω → γ} (hW : AEMeasurable W μ) (φ : Ω → ℝ) :
    ∃ g : γ → ℝ, StronglyMeasurable g ∧ Integrable g (Measure.map W μ) ∧
      μ[φ | MeasurableSpace.comap W inferInstance] = g ∘ W := by
  obtain ⟨g, hg_sm, hg_eq⟩ :=
    (stronglyMeasurable_condExp :
      StronglyMeasurable[MeasurableSpace.comap W inferInstance]
        (μ[φ | MeasurableSpace.comap W inferInstance])).exists_eq_measurable_comp
  refine ⟨g, hg_sm, ?_, hg_eq⟩
  refine (integrable_map_measure hg_sm.aestronglyMeasurable hW).mpr ?_
  rw [← hg_eq]
  exact integrable_condExp

/-- Push the square of a conditional expectation through its Doob–Dynkin factorisation: the
integral of `μ[φ | comap W]²` against `μ` is the integral of `g²` against the pushforward. -/
private lemma integral_mul_self_condExp_comap_eq_integral_sq_map
    {W : Ω → γ} (hW : AEMeasurable W μ) {g : γ → ℝ}
    (hg : AEStronglyMeasurable g (Measure.map W μ)) {φ : Ω → ℝ}
    (hg_eq : μ[φ | MeasurableSpace.comap W inferInstance] = g ∘ W) :
    ∫ ω, (μ[φ | MeasurableSpace.comap W inferInstance]) ω
        * (μ[φ | MeasurableSpace.comap W inferInstance]) ω ∂μ
      = ∫ y, (g y) ^ 2 ∂(Measure.map W μ) := by
  calc ∫ ω, (μ[φ | MeasurableSpace.comap W inferInstance]) ω
          * (μ[φ | MeasurableSpace.comap W inferInstance]) ω ∂μ
      = ∫ ω, (g (W ω)) ^ 2 ∂μ := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [hg_eq, Function.comp_apply, pow_two]
    _ = ∫ y, (g y) ^ 2 ∂(Measure.map W μ) :=
        (integral_map hW (hg.pow 2)).symm

/-- The Doob–Dynkin factors of the two conditional expectations agree a.e. on the common law: the
pair law makes their set-integrals over corresponding preimages match, and an integrable function
is determined a.e. by those. -/
private lemma ae_eq_of_condExp_comap_comp_of_pair_law [IsFiniteMeasure μ] (X : Ω → α) (W W' : Ω → γ)
    (hX : Measurable X) (hW : Measurable W) (hW' : Measurable W')
    (h_law : Measure.map (fun ω ↦ (X ω, W ω)) μ = Measure.map (fun ω ↦ (X ω, W' ω)) μ)
    {A : Set α} (hA : MeasurableSet A) {g₁ g₂ : γ → ℝ}
    (hg₁_sm : AEStronglyMeasurable g₁ (Measure.map W μ))
    (hg₂_sm : AEStronglyMeasurable g₂ (Measure.map W' μ))
    (hg₁_int : Integrable g₁ (Measure.map W μ)) (hg₂_int : Integrable g₂ (Measure.map W μ))
    (hμ₁_eq : μ[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))
      | MeasurableSpace.comap W inferInstance] = g₁ ∘ W)
    (hμ₂_eq : μ[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))
      | MeasurableSpace.comap W' inferInstance] = g₂ ∘ W') :
    g₁ =ᵐ[Measure.map W μ] g₂ := by
  have hρ_eq : Measure.map W μ = Measure.map W' μ :=
    marginal_law_eq_of_pair_law X W W' hX hW hW' h_law
  have hφ_int : Integrable ((X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) μ :=
    Integrable.indicator (integrable_const 1) (hX hA)
  refine Integrable.ae_eq_of_forall_setIntegral_eq g₁ g₂ hg₁_int hg₂_int fun B hB _ ↦ ?_
  calc ∫ y in B, g₁ y ∂(Measure.map W μ)
      = ∫ ω in W ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
        setIntegral_map_eq_setIntegral_preimage_of_condExp_comp hW hg₁_sm
          hφ_int hμ₁_eq hB
    _ = ∫ ω in W' ⁻¹' B, (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
        setIntegral_indicator_preimage_eq_of_pair_law X W W' hX hW hW' h_law hA hB
    _ = ∫ y in B, g₂ y ∂(Measure.map W μ) := by
        rw [hρ_eq]
        exact (setIntegral_map_eq_setIntegral_preimage_of_condExp_comp
          hW' hg₂_sm hφ_int hμ₂_eq hB).symm

/-- Helper for Kallenberg 1.3: the square-integrals of the two conditional expectations agree. -/
private lemma integral_sq_condExp_eq_of_pair_law [IsFiniteMeasure μ] (X : Ω → α) (W W' : Ω → γ)
    (hX : Measurable X) (hW : Measurable W) (hW' : Measurable W')
    (h_law : Measure.map (fun ω ↦ (X ω, W ω)) μ = Measure.map (fun ω ↦ (X ω, W' ω)) μ)
    {A : Set α} (hA : MeasurableSet A) :
    ∫ ω, (μ[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))
            | MeasurableSpace.comap W inferInstance]) ω
        * (μ[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))
            | MeasurableSpace.comap W inferInstance]) ω ∂μ
      = ∫ ω, (μ[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))
              | MeasurableSpace.comap W' inferInstance]) ω
          * (μ[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))
              | MeasurableSpace.comap W' inferInstance]) ω ∂μ := by
  have hρ_eq : Measure.map W μ = Measure.map W' μ :=
    marginal_law_eq_of_pair_law X W W' hX hW hW' h_law
  set φ : Ω → ℝ := (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) with _
  -- Doob–Dynkin factorisation `μ₁ = g₁ ∘ W`, `μ₂ = g₂ ∘ W'`.
  obtain ⟨g₁, hg₁_sm, hg₁_int, hμ₁_eq⟩ :=
    exists_stronglyMeasurable_integrable_condExp_comap_eq_comp (μ := μ) hW.aemeasurable φ
  obtain ⟨g₂, hg₂_sm, hg₂_int, hμ₂_eq⟩ :=
    exists_stronglyMeasurable_integrable_condExp_comap_eq_comp (μ := μ) hW'.aemeasurable φ
  have hg₂_int' : Integrable g₂ (Measure.map W μ) := by
    rw [hρ_eq]
    exact hg₂_int
  have hg_eq := ae_eq_of_condExp_comap_comp_of_pair_law X W W' hX hW hW' h_law hA
    hg₁_sm.aestronglyMeasurable hg₂_sm.aestronglyMeasurable hg₁_int hg₂_int' hμ₁_eq hμ₂_eq
  -- Push the square through the two factorisations; the middle step is `hg_eq`.
  calc ∫ ω, (μ[φ | MeasurableSpace.comap W inferInstance]) ω
          * (μ[φ | MeasurableSpace.comap W inferInstance]) ω ∂μ
      = ∫ y, (g₁ y) ^ 2 ∂(Measure.map W μ) :=
        integral_mul_self_condExp_comap_eq_integral_sq_map hW.aemeasurable
          hg₁_sm.aestronglyMeasurable hμ₁_eq
    _ = ∫ y, (g₂ y) ^ 2 ∂(Measure.map W μ) := by
        refine integral_congr_ae ?_
        filter_upwards [hg_eq] with y hy
        rw [hy]
    _ = ∫ y, (g₂ y) ^ 2 ∂(Measure.map W' μ) := by rw [hρ_eq]
    _ = ∫ ω, (μ[φ | MeasurableSpace.comap W' inferInstance]) ω
          * (μ[φ | MeasurableSpace.comap W' inferInstance]) ω ∂μ :=
        (integral_mul_self_condExp_comap_eq_integral_sq_map hW'.aemeasurable
          hg₂_sm.aestronglyMeasurable hμ₂_eq).symm

/-- The conditional expectation of a `0/1` indicator is bounded by `1` in norm almost everywhere,
on any sub-σ-algebra: the indicator itself is, and conditioning does not increase the bound. -/
private lemma ae_norm_condExp_indicator_le_one {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (m' : MeasurableSpace Ω) {s : Set Ω} :
    ∀ᵐ ω ∂μ, ‖μ[s.indicator (fun _ ↦ (1 : ℝ)) | m'] ω‖ ≤ 1 :=
  ae_bdd_norm_condExp_of_ae_bdd_norm (m := m') <| Filter.Eventually.of_forall fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω

/-- **Kallenberg Lemma 1.3 (contraction-independence).** If `(X, W) =ᵈ (X, W')` and
`σ(W) ≤ σ(W')` (so `W` is a contraction of `W'`), then conditioning the indicator of `X` on the
finer `σ(W')` equals conditioning on the coarser `σ(W)`, almost everywhere. -/
theorem condExp_indicator_eq_of_law_eq_of_comap_le [IsFiniteMeasure μ] (X : Ω → α) (W W' : Ω → γ)
    (hX : Measurable X) (hW' : Measurable W')
    (h_law : Measure.map (fun ω ↦ (X ω, W ω)) μ = Measure.map (fun ω ↦ (X ω, W' ω)) μ)
    (h_le : MeasurableSpace.comap W inferInstance ≤ MeasurableSpace.comap W' inferInstance)
    {A : Set α} (hA : MeasurableSet A) :
    μ[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W' inferInstance]
      =ᵐ[μ]
    μ[(X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap W inferInstance] := by
  have hW : Measurable W :=
    measurable_iff_comap_le.mpr (h_le.trans (measurable_iff_comap_le.mp hW'))
  have h_sq_eq_raw := integral_sq_condExp_eq_of_pair_law X W W' hX hW hW' h_law hA
  set φ : Ω → ℝ := (X ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) with hφ_def
  let mW : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance
  let mW' : MeasurableSpace Ω := MeasurableSpace.comap W' inferInstance
  have hmW_le : mW ≤ _ := measurable_iff_comap_le.mp hW
  have hmW'_le : mW' ≤ _ := measurable_iff_comap_le.mp hW'
  have hσW : SigmaFinite (μ.trim hmW_le) :=
    (inferInstance : IsFiniteMeasure (μ.trim hmW_le)).toSigmaFinite
  have hσW' : SigmaFinite (μ.trim hmW'_le) :=
    (inferInstance : IsFiniteMeasure (μ.trim hmW'_le)).toSigmaFinite
  have _ : Integrable φ μ := Integrable.indicator (integrable_const 1) (hX hA)
  set μ₁ := μ[φ | mW] with hμ₁_def
  set μ₂ := μ[φ | mW'] with hμ₂_def
  have h_tower : μ[μ₂ | mW] =ᵐ[μ] μ₁ := condExp_condExp_of_le h_le hmW'_le
  have hμ₁_int : Integrable μ₁ μ := integrable_condExp
  have hμ₂_int : Integrable μ₂ μ := integrable_condExp
  have hμ₁_bound : ∀ᵐ ω ∂μ, ‖μ₁ ω‖ ≤ 1 := by
    rw [hμ₁_def, hφ_def]
    exact ae_norm_condExp_indicator_le_one mW
  have hμ₂_bound : ∀ᵐ ω ∂μ, ‖μ₂ ω‖ ≤ 1 := by
    rw [hμ₂_def, hφ_def]
    exact ae_norm_condExp_indicator_le_one mW'
  have hμ₁sq_int : Integrable (fun ω ↦ μ₁ ω * μ₁ ω) μ :=
    hμ₁_int.bdd_mul hμ₁_int.aestronglyMeasurable hμ₁_bound
  have hμ₂sq_int : Integrable (fun ω ↦ μ₂ ω * μ₂ ω) μ :=
    hμ₂_int.bdd_mul hμ₂_int.aestronglyMeasurable hμ₂_bound
  have hμ₂μ₁_int : Integrable (fun ω ↦ μ₂ ω * μ₁ ω) μ :=
    hμ₁_int.bdd_mul hμ₂_int.aestronglyMeasurable hμ₂_bound
  -- Cross term `∫ μ₂ μ₁ = ∫ μ₁ μ₁` via pull-out and the tower property.
  have h_cross : ∫ ω, μ₂ ω * μ₁ ω ∂μ = ∫ ω, μ₁ ω * μ₁ ω ∂μ := by
    have hμ₁_meas : StronglyMeasurable[mW] μ₁ := stronglyMeasurable_condExp
    have h_pullout := condExp_mul_of_stronglyMeasurable_right (m := mW) hμ₁_meas hμ₂μ₁_int hμ₂_int
    calc ∫ ω, μ₂ ω * μ₁ ω ∂μ
        = ∫ ω, μ[fun ω ↦ μ₂ ω * μ₁ ω | mW] ω ∂μ := (integral_condExp hmW_le).symm
      _ = ∫ ω, μ[μ₂ | mW] ω * μ₁ ω ∂μ := integral_congr_ae h_pullout
      _ = ∫ ω, μ₁ ω * μ₁ ω ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [h_tower] with ω hω
          rw [hω]
  have h_sq_eq : ∫ ω, μ₁ ω * μ₁ ω ∂μ = ∫ ω, μ₂ ω * μ₂ ω ∂μ := h_sq_eq_raw
  -- `μ₁ =ᵐ μ₂` from the polarisation `∫ (μ₂ - μ₁)² = ∫ μ₂² - 2 ∫ μ₂ μ₁ + ∫ μ₁² = 0`.
  exact (ae_eq_of_integral_mul_eq_of_integral_sq_eq hμ₁sq_int hμ₂sq_int
    h_cross h_sq_eq).symm

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]
  {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
  {m : ι → MeasurableSpace Ω}

/-- A family is conditionally independent when each member is conditionally independent of all
the others together, given the same conditioning sigma-algebra. This criterion applies when
local independence is proved by removing one coordinate from a process. -/
theorem iCondIndep_of_condIndep_compl
    (h : ∀ i, CondIndep m' (m i) (⨆ j : {j : ι // j ≠ i}, m j.val)
      (mΩ := mΩ) hm' μ) :
    iCondIndep m' hm' m μ := by
  classical
  intro s f hf
  induction s using Finset.induction_on with
  | empty =>
      exact Filter.Eventually.of_forall fun a => by simp
  | @insert a s ha ih =>
    have hrest : MeasurableSet[⨆ j : {j : ι // j ≠ a}, m j.val]
        (⋂ j ∈ s, f j) := by
      apply Finset.measurableSet_biInter
      intro j hj
      exact (le_iSup (fun k : {k : ι // k ≠ a} => m k.val)
        ⟨j, fun hja => ha (hja ▸ hj)⟩) (f j)
          (hf j (Finset.mem_insert_of_mem hj))
    filter_upwards [h a (f a) (⋂ j ∈ s, f j) (hf a (Finset.mem_insert_self _ _)) hrest,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)] with x h1 h2
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, h1, h2]

end Probability

end TauCeti

namespace TauCeti.Probability

variable {ι : Type*} {X : ι → Type*} [Countable ι]
  [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
  {P : Measure (∀ i, X i)} [IsFiniteMeasure P]

/-- Conditional independence of the coordinate blocks `x_A` and `x_B` given `x_S` is conditional
independence of the σ-algebras generated by the coordinates in `A` and in `B` given the one
generated by the coordinates in `S`. -/
theorem condIndepFun_restrict_iff_cylinderEvents {A B S : Finset ι} :
    A.restrict ⟂ᵢ[S.restrict, Finset.measurable_restrict S; P] B.restrict ↔
      CondIndep (cylinderEvents (X := X) ↑S) (cylinderEvents ↑A) (cylinderEvents ↑B)
        cylinderEvents_le_pi P := by
  simp only [condIndepFun_iff_condIndep, TauCeti.MeasureTheory.cylinderEvents_coe_eq_comap_restrict]

end TauCeti.Probability

namespace TauCeti.Probability

/-! ### Conditional independence of coordinate restrictions -/

variable {ι α : Type*} [Countable ι] [MeasurableSpace α] [StandardBorelSpace α]
  {ρ : Measure (ι → α)} [IsFiniteMeasure ρ]

/-- **Weak union for coordinate restrictions.** If `f` is conditionally independent of the
coordinates in `D` given those in `R`, then it stays so given the coordinates in any `H` with
`R ⊆ H ⊆ D`. -/
theorem condIndepFun_domRestrict_of_subset {β : Type*} [MeasurableSpace β]
    {f : (ι → α) → β} (hf : Measurable f) {R H D : Set ι}
    (h : f ⟂ᵢ[R.domRestrict, Set.measurable_restrict _; ρ] D.domRestrict)
    (hRH : R ⊆ H) (hHD : H ⊆ D) :
    f ⟂ᵢ[H.domRestrict, Set.measurable_restrict _; ρ] D.domRestrict := by
  have hle : ∀ {s t : Set ι}, s ⊆ t →
      MeasurableSpace.comap (s.domRestrict (π := fun _ ↦ α)) inferInstance ≤
        MeasurableSpace.comap (t.domRestrict (π := fun _ ↦ α)) inferInstance := fun hst ↦ by
    rw [← Set.domRestrict₂_comp_domRestrict hst, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Set.measurable_restrict₂ hst).comap_le
  rw [condIndepFun_iff_condIndep] at h ⊢
  exact condIndep_of_condIndep_of_le_of_le hf.comap_le (Set.measurable_restrict _).comap_le
    (Set.measurable_restrict _).comap_le h (hle hRH) (hle hHD)

/-- **Conditional independence from a law-preserving reindexing.** Let `r` reindex the coordinates
of a random path `x : ι → α` without changing its law. If `r` fixes every coordinate in `C` and
maps the coordinates in `D` into `R ⊆ D`, then the coordinates in `C` are conditionally
independent of those in `D` given those in `R`. -/
theorem condIndepFun_domRestrict_of_reindexing {C R D : Set ι} (hRD : R ⊆ D) (r : ι → ι)
    (hr : ρ.map (fun x i ↦ x (r i)) = ρ) (hfix : ∀ i ∈ C, r i = i) (hinto : Set.MapsTo r D R) :
    C.domRestrict ⟂ᵢ[R.domRestrict, Set.measurable_restrict _; ρ] D.domRestrict := by
  let H : (ι → α) → ι → α := fun x i ↦ x (r i)
  have hH : Measurable H := Measurable.of_eval fun i ↦ measurable_pi_apply (r i)
  have hfixed : ∀ x, C.domRestrict (H x) = C.domRestrict x := fun x ↦ by
    funext c
    simp only [Set.domRestrict_apply, H, hfix c.val c.property]
  let K : (R → α) → D → α := fun y q ↦ y ⟨r q, hinto q.property⟩
  have hK : Measurable K := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  let W : (ι → α) → D → α := K ∘ R.domRestrict
  have hW_eq : W = fun x ↦ D.domRestrict (H x) := (rfl)
  have hWR : MeasurableSpace.comap W inferInstance ≤
      MeasurableSpace.comap (R.domRestrict (π := fun _ ↦ α)) inferInstance := by
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hK.comap_le
  have hRD' : MeasurableSpace.comap (R.domRestrict (π := fun _ ↦ α)) inferInstance ≤
      MeasurableSpace.comap (D.domRestrict (π := fun _ ↦ α)) inferInstance := by
    rw [← Set.domRestrict₂_comp_domRestrict hRD, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Set.measurable_restrict₂ hRD).comap_le
  -- Reindexing fixes the `C`-coordinates and turns the `D`-coordinates into `W`, which is read
  -- off the `R`-coordinates; Kallenberg's contraction-independence lemma then drops `D` to `R`.
  have hpair : ρ.map (fun x ↦ (C.domRestrict x, W x)) =
      ρ.map (fun x ↦ (C.domRestrict x, D.domRestrict x)) := by
    have hcomp : (fun x ↦ (C.domRestrict x, W x)) =
        (fun x ↦ (C.domRestrict x, D.domRestrict x)) ∘ H := by
      funext x
      exact Prod.ext (hfixed x).symm (congrFun hW_eq x)
    rw [hcomp, ← Measure.map_map (by fun_prop) hH, hr]
  rw [condIndepFun_iff_condIndep]
  refine CondIndep.symm ?_
  refine condIndep_of_indicator_condExp_eq (Set.measurable_restrict D).comap_le
    (Set.measurable_restrict R).comap_le (Set.measurable_restrict C).comap_le ?_
  rintro _ ⟨A, hA, rfl⟩
  rw [sup_eq_left.mpr hRD']
  have hcontr := condExp_indicator_eq_of_law_eq_of_comap_le C.domRestrict W D.domRestrict
    (Set.measurable_restrict C) (Set.measurable_restrict D) hpair (hWR.trans hRD') hA
  exact hcontr.trans (TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_le hWR hRD'
    (Set.measurable_restrict D).comap_le hcontr).symm

/-- **Conditional independence from law-preserving reindexings of finite coordinate sets.** The
coordinates in `U` are conditionally independent of those in `D` given those in `R ⊆ D` as soon as
every finite subset of `U` is fixed by some law-preserving reindexing that maps `D` into `R`. The
reindexing may depend on the finite subset. -/
theorem condIndepFun_domRestrict_of_finite_reindexing {R D U : Set ι} (hRD : R ⊆ D)
    (hreindex : ∀ C : Set ι, C.Finite → C ⊆ U →
      ∃ r : ι → ι, ρ.map (fun x i ↦ x (r i)) = ρ ∧ (∀ i ∈ C, r i = i) ∧ Set.MapsTo r D R) :
    U.domRestrict ⟂ᵢ[R.domRestrict, Set.measurable_restrict _; ρ] D.domRestrict := by
  classical
  apply Kernel.IndepFun.process_indepFun
    (fun i : U ↦ measurable_pi_apply i.val) (Set.measurable_restrict _)
  intro F
  let C : Set ι := Subtype.val '' (F : Set U)
  have hC : C.Finite := F.finite_toSet.image Subtype.val
  have hCU : C ⊆ U := by rintro i ⟨j, _, rfl⟩; exact j.property
  suffices h : C.domRestrict ⟂ᵢ[R.domRestrict, Set.measurable_restrict _; ρ]
      D.domRestrict by
    exact h.comp (Measurable.of_eval fun i : F ↦
      measurable_pi_apply (⟨i.val.val, ⟨i.val, i.property, rfl⟩⟩ : C)) measurable_id
  obtain ⟨r, hr, hfix, hinto⟩ := hreindex C hC hCU
  exact condIndepFun_domRestrict_of_reindexing hRD r hr hfix hinto

end TauCeti.Probability

namespace ProbabilityTheory

open MeasureTheory

/-- Conditional independence only depends on the random variables up to almost sure
equality. -/
theorem CondIndepFun.congr {Ω δ δ' : Type*} {m' mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {hm' : m' ≤ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    [MeasurableSpace δ] [MeasurableSpace δ'] {f f' : Ω → δ} {g g' : Ω → δ'}
    (h : CondIndepFun m' hm' f g μ) (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    CondIndepFun m' hm' f' g' μ := by
  -- Conditional independence is kernel independence for `condExpKernel` and the trimmed measure.
  simp only [CondIndepFun] at h ⊢
  refine Kernel.IndepFun.congr' h ?_ ?_ <;>
  · apply Measure.ae_ae_of_ae_comp
    rwa [condExpKernel_comp_trim]

/-- Conditional independence of two coordinate selections depends only on their ranges. -/
theorem condIndepFun_select_select_iff_range {Ω' β' γ κ τ : Type*}
    {m' mΩ : MeasurableSpace Ω'} [StandardBorelSpace Ω'] [MeasurableSpace γ]
    (hm' : m' ≤ mΩ) {μ : Measure Ω'} [IsFiniteMeasure μ]
    (F : Ω' → β' → γ) (p : κ → β') (q : τ → β') :
    CondIndepFun m' hm' (fun ω k ↦ F ω (p k)) (fun ω t ↦ F ω (q t)) μ ↔
      CondIndepFun m' hm' (fun ω (c : Set.range p) ↦ F ω c)
        (fun ω (c : Set.range q) ↦ F ω c) μ := by
  simpa only [CondIndepFun] using
    Kernel.indepFun_select_select_iff_range (K := condExpKernel μ m')
      (μ := μ.trim hm') F p q

/-- The joint singleton mass equals the conditioning singleton mass times the two conditional
singleton probabilities exactly when the cross-multiplied fiber identity holds. -/
private theorem map_prod_apply_singleton_eq_compProd_iff
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α]
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace γ] [Nonempty γ]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → β} {g : Ω → γ} {k : Ω → α}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) (a : α) (b : β) (c : γ) :
    μ.map (fun y => (k y, f y, g y)) {(a, b, c)} =
      ((μ.map k) ⊗ₘ (condDistrib f k μ ×ₖ condDistrib g k μ)) {(a, b, c)} ↔
      μ (k ⁻¹' {a}) * μ (k ⁻¹' {a} ∩ (f ⁻¹' {b} ∩ g ⁻¹' {c})) =
        μ (k ⁻¹' {a} ∩ f ⁻¹' {b}) * μ (k ⁻¹' {a} ∩ g ⁻¹' {c}) := by
  let j := fun x => (k x, f x, g x)
  have hj : Measurable j := hk.prodMk (hf.prodMk hg)
  let ν := (μ.map k) ⊗ₘ (condDistrib f k μ ×ₖ condDistrib g k μ)
  have hν :
      ν {(a, b, c)} = (condDistrib f k μ a {b} *
        condDistrib g k μ a {c}) * μ.map k {a} := by
    rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod
      (MeasurableSet.singleton _) (MeasurableSet.singleton _), lintegral_singleton,
      ← Set.singleton_prod_singleton, Kernel.prod_apply_prod]
  have hjmass : μ.map j {(a, b, c)} = μ (k ⁻¹' {a} ∩ (f ⁻¹' {b} ∩ g ⁻¹' {c})) := by
    rw [Measure.map_apply hj (.singleton _)]
    simp only [j, ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  have hkx : μ.map k {a} = μ (k ⁻¹' {a}) := Measure.map_apply hk (.singleton _)
  -- Name the joint map and product measure so their singleton evaluation lemmas match.
  change μ.map j {(a, b, c)} = ν {(a, b, c)} ↔ _
  by_cases hz : μ.map k {a} = 0
  · have hzero (s : Set Ω) : μ (k ⁻¹' {a} ∩ s) = 0 :=
      measure_mono_null Set.inter_subset_left (hkx ▸ hz)
    simp [hν, hjmass, hz, ← hkx, hzero]
  · have ht : μ.map k {a} ≠ ∞ := measure_ne_top _ _
    rw [hν, condDistrib_apply_singleton_of_ne_zero hf hk b (hkx ▸ hz),
      condDistrib_apply_singleton_of_ne_zero hg hk c (hkx ▸ hz)]
    rw [hjmass, ← hkx]
    let m := μ.map k {a}
    let p := μ (k ⁻¹' {a} ∩ f ⁻¹' {b})
    let q := μ (k ⁻¹' {a} ∩ g ⁻¹' {c})
    have hprod : m⁻¹ * p * (m⁻¹ * q) * m = m⁻¹ * (p * q) := calc
      _ = m⁻¹ * (p * q) * (m⁻¹ * m) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hz ht, mul_one]
    rw [hprod, ← ENNReal.mul_right_inj hz ht, ENNReal.mul_inv_cancel_left hz ht]

/-- For measurable observations into countable spaces with measurable singletons,
`CondIndepFun` is equivalent to the cross-multiplied fiber identity at every sample point. -/
theorem condIndepFun_iff_measure_fibers
    {Ω α β γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    [Countable α] [Countable β] [Countable γ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → β} {g : Ω → γ} {k : Ω → α}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    f ⟂ᵢ[k, hk; μ] g ↔ ∀ x,
      μ (k ⁻¹' {k x}) * μ (k ⁻¹' {k x} ∩ (f ⁻¹' {f x} ∩ g ⁻¹' {g x})) =
        μ (k ⁻¹' {k x} ∩ f ⁻¹' {f x}) * μ (k ⁻¹' {k x} ∩ g ⁻¹' {g x}) := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · rw [condIndepFun_iff _ hk.comap_le f g hf hg]
    simp [Measure.eq_zero_of_isEmpty μ, Filter.EventuallyEq]
  have : Nonempty β := hΩ.map f
  have : Nonempty γ := hΩ.map g
  let j := fun x => (k x, f x, g x)
  have hj : Measurable j := hk.prodMk (hf.prodMk hg)
  let ν := (μ.map k) ⊗ₘ (condDistrib f k μ ×ₖ condDistrib g k μ)
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hf hg hk,
    ← Measure.compProd_eq_comp_prod]
  -- Use the local names to compare the two measures on and off the range of the joint map.
  change μ.map j = ν ↔ _
  have hpoint (x : Ω) := map_prod_apply_singleton_eq_compProd_iff (μ := μ) hf hg hk
    (k x) (f x) (g x)
  refine ⟨fun h x => (hpoint x).mp (congrArg (fun m : Measure _ => m {j x}) h), fun h => ?_⟩
  apply Measure.eq_of_le_of_measure_univ_eq
  · have hle (t : α × β × γ) : μ.map j {t} ≤ ν {t} := by
      by_cases ht : t ∈ Set.range j
      · obtain ⟨x, rfl⟩ := ht
        exact ((hpoint x).mpr (h x)).le
      · rw [Measure.map_apply hj (.singleton _), Set.preimage_singleton_eq_empty.mpr ht,
          measure_empty]
        exact zero_le
    rw [Measure.le_iff]
    intro s hs
    rw [← (μ.map j).tsum_indicator_apply_singleton s hs, ← ν.tsum_indicator_apply_singleton s hs]
    exact tsum_le_tsum (fun t => Set.indicator_le_indicator (hle t))
  · simp [ν, Measure.compProd_apply_univ, Measure.map_apply_of_aemeasurable,
      hj.aemeasurable, hk.aemeasurable]

variable {Ω β β' γ : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ] [MeasurableSpace β] [MeasurableSpace β'] [MeasurableSpace γ]
  [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace β']
  {X : Ω → β} {Z : Ω → β'} {W : Ω → γ}

/-- If `X` and `Z` are conditionally independent given `W`, then the joint law of `((W, Z), X)`
disintegrates as the law of `(W, Z)` followed by the kernel of `X` given `W`, with the extra
coordinate `Z` ignored. -/
theorem CondIndepFun.map_prod_eq_compProd_prodMkRight (hX : Measurable X) (hZ : Measurable Z)
    (hW : Measurable W) (h : Z ⟂ᵢ[W, hW; μ] X) :
    μ.map (fun ω => ((W ω, Z ω), X ω)) =
      μ.map (fun ω => (W ω, Z ω)) ⊗ₘ (condDistrib X W μ).prodMkRight β' := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty μ]
  · have : Nonempty β' := ⟨Z ω₀⟩
    exact (condDistrib_ae_eq_iff_measure_eq_compProd (hW.prodMk hZ).aemeasurable
      hX.aemeasurable _).1 ((condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hX hZ hW).1 h)

section IndependentInput

variable {Ω U W V V' : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace W]
  [MeasurableSpace V] [MeasurableSpace V'] {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure U}
  [IsProbabilityMeasure ν] {X : Ω → U} {Y : Ω → W}

/-- **Conditioning on an observation with an independent input.** If `X` has law `ν` and is
independent of `Y`, then almost surely the conditional law of `f (Y, X)` given `Y = y` is the
image of `ν` under `f (y, ·)`. -/
theorem condDistrib_comp_prodMk_ae_eq_of_indepFun [StandardBorelSpace V] [Nonempty V]
    (hY : AEMeasurable Y P) (hL : HasLaw X ν P) (hI : IndepFun X Y P) {f : W × U → V}
    (hf : Measurable f) :
    ∀ᵐ y ∂P.map Y, condDistrib (fun ω ↦ f (Y ω, X ω)) Y P y = ν.map fun u ↦ f (y, u) := by
  have : IsProbabilityMeasure P := hL.isProbabilityMeasure
  have hX := hL.aemeasurable
  let κ : Kernel W V := (Kernel.id ×ₖ Kernel.const W ν).map f
  have hκ (y : W) : κ y = ν.map fun u ↦ f (y, u) := by
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hf (by fun_prop), Function.comp_def]
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hf
  have hae : condDistrib (fun ω ↦ f (Y ω, X ω)) Y P =ᵐ[P.map Y] κ := by
    apply condDistrib_ae_eq_of_measure_eq_compProd hY (hf.comp_aemeasurable (hY.prodMk hX))
    let g : W × U → W × V := fun z ↦ (z.1, f z)
    have hg : Measurable g := measurable_fst.prodMk hf
    have hmap :=
      (indepFun_iff_map_prod_eq_prod_map_map hY hX).mp hI.symm
    rw [hL.map_eq] at hmap
    -- `fun ω ↦ (Y ω, f (Y ω, X ω))` is `g ∘ (Y, X)` by definition of `g`.
    change P.map (g ∘ fun ω ↦ (Y ω, X ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hY.prodMk hX), hmap]
    ext s hs
    rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.compProd_apply hs]
    refine lintegral_congr fun y ↦ ?_
    rw [hκ, Measure.map_apply (f := fun u ↦ f (y, u)) (by fun_prop) (measurable_prodMk_left hs),
      Set.preimage_preimage, Set.preimage_preimage]
  filter_upwards [hae] with y hy
  rw [hy, hκ]

/-- **Conditional independence with an independent input.** If `X` has law `ν` and is
independent of `Y`, then `f (Y, X)` and `g (Y, X)` are conditionally independent given `Y`
exactly when, for almost every `y`, `f (y, ·)` and `g (y, ·)` are independent under `ν`. -/
theorem condIndepFun_comp_prodMk_iff_of_indepFun [StandardBorelSpace Ω]
    [StandardBorelSpace V] [StandardBorelSpace V']
    (hY : Measurable Y) (hL : HasLaw X ν P) (hI : IndepFun X Y P)
    {f : W × U → V} {g : W × U → V'} (hf : Measurable f) (hg : Measurable g) :
    (fun ω ↦ f (Y ω, X ω)) ⟂ᵢ[Y, hY; P] (fun ω ↦ g (Y ω, X ω)) ↔
      ∀ᵐ y ∂P.map Y, IndepFun (fun u ↦ f (y, u)) (fun u ↦ g (y, u)) ν := by
  have : IsProbabilityMeasure P := hL.isProbabilityMeasure
  -- Replace `X` by a measurable version; both sides only see `X` up to a null set.
  have hXX : X =ᵐ[P] hL.aemeasurable.mk X := hL.aemeasurable.ae_eq_mk
  have hF : (fun ω ↦ f (Y ω, X ω)) =ᵐ[P] fun ω ↦ f (Y ω, hL.aemeasurable.mk X ω) := by
    filter_upwards [hXX] with ω hω
    rw [hω]
  have hG : (fun ω ↦ g (Y ω, X ω)) =ᵐ[P] fun ω ↦ g (Y ω, hL.aemeasurable.mk X ω) := by
    filter_upwards [hXX] with ω hω
    rw [hω]
  suffices key : ∀ X : Ω → U, Measurable X → HasLaw X ν P → IndepFun X Y P →
      ((fun ω ↦ f (Y ω, X ω)) ⟂ᵢ[Y, hY; P] (fun ω ↦ g (Y ω, X ω)) ↔
        ∀ᵐ y ∂P.map Y, IndepFun (fun u ↦ f (y, u)) (fun u ↦ g (y, u)) ν) by
    rw [← key _ hL.aemeasurable.measurable_mk (hL.congr hXX.symm)
      (hI.congr hXX Filter.EventuallyEq.rfl)]
    exact ⟨fun h ↦ h.congr hF hG, fun h ↦ h.congr hF.symm hG.symm⟩
  intro X hX hL hI
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have : Nonempty V := ⟨f (Y ω₀, X ω₀)⟩
  have : Nonempty V' := ⟨g (Y ω₀, X ω₀)⟩
  have hF : Measurable fun ω ↦ f (Y ω, X ω) := hf.comp (hY.prodMk hX)
  have hG : Measurable fun ω ↦ g (Y ω, X ω) := hg.comp (hY.prodMk hX)
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hF hG hY,
    ← Measure.compProd_eq_comp_prod, ← compProd_map_condDistrib hY.aemeasurable
      (hF.prodMk hG).aemeasurable, Kernel.compProd_eq_iff]
  have hFG := condDistrib_comp_prodMk_ae_eq_of_indepFun hY.aemeasurable hL hI
    (f := fun z ↦ (f z, g z)) (hf.prodMk hg)
  have hf' := condDistrib_comp_prodMk_ae_eq_of_indepFun hY.aemeasurable hL hI hf
  have hg' := condDistrib_comp_prodMk_ae_eq_of_indepFun hY.aemeasurable hL hI hg
  apply Filter.eventually_congr
  filter_upwards [hFG, hf', hg'] with y hfg hyf hyg
  rw [Kernel.prod_apply, hfg, hyf, hyg]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hf.comp (by fun_prop)).aemeasurable
    (hg.comp (by fun_prop)).aemeasurable).symm

end IndependentInput

end ProbabilityTheory
