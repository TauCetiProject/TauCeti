/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Tendsto
import TauCeti.Probability.Independence.Basic

/-!
# Laws and independence under converging densities

Let the densities `Z i` with respect to a measure `P` converge almost everywhere to `Z₀`, along a
countably generated filter, and let the random variables `Y i` converge to `Y₀` almost everywhere
where `Z₀ ≠ 0`. Suppose that `Y i` has the law `ν i` under the measure with density `Z i`, and that
the finite measures `ν i` converge weakly to `ν₀`. If the total mass of `ν₀` is at most the integral
of `Z₀`, then `Y₀` has the law `ν₀` under the measure with density `Z₀`
(`ProbabilityTheory.hasLaw_withDensity_of_tendsto`).

If the `ν i` and `ν₀` are probability measures, if `Z₀` has integral one, and if `Y i` is
independent of a fixed σ-algebra `m` under the measure with density `Z i`, then `Y₀` is also
independent of `m` under the measure with density `Z₀`
(`ProbabilityTheory.hasLaw_and_indep_withDensity_of_tendsto`). The σ-algebra need not consist of
measurable sets. Neither convergence in `L¹` of the densities nor a common bound has to be assumed.
For a fixed measure see `ProbabilityTheory.indep_comap_of_ae_tendsto`.

The proof uses only Fatou's lemma: the integral of a continuous bounded function `g ≥ 0` against the
law of `Y₀` is at most its integral against `ν₀`. As the total masses agree, all these inequalities
are equalities (`MeasureTheory.eq_of_forall_lintegral_le_of_measure_univ_le`). For the independence
this is applied on every event of `m`.

This is how a change of measure which is known for bounded data is extended to a limit of such data,
for example in Girsanov's theorem.

## Main results

* `ProbabilityTheory.hasLaw_withDensity_of_tendsto`: laws pass to the limit.
* `ProbabilityTheory.hasLaw_and_indep_withDensity_of_tendsto`: laws and independence pass to the
  limit.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

variable {Ω E ι : Type*} {m mΩ : MeasurableSpace Ω} [TopologicalSpace E] [HasOuterApproxClosed E]
  [MeasurableSpace E] [BorelSpace E] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
  {P : Measure Ω} {Z : ι → Ω → ℝ≥0∞} {Z₀ : Ω → ℝ≥0∞} {Y : ι → Ω → E} {Y₀ : Ω → E}

/-- **Laws under converging densities.** Let the densities `Z i` converge almost everywhere to `Z₀`
along a countably generated filter, and let `Y i` converge to `Y₀` almost everywhere where
`Z₀ ≠ 0`. Let `Y i` have the law `ν i` under the measure with density `Z i`, where the finite
measures `ν i` converge weakly to `ν₀`. If the total mass of `ν₀` is at most the integral of `Z₀`,
then `Y₀` has the law `ν₀` under the measure with density `Z₀`. -/
theorem hasLaw_withDensity_of_tendsto {ν : ι → FiniteMeasure E} {ν₀ : FiniteMeasure E}
    (hν : Tendsto ν l (𝓝 ν₀)) (hZ : ∀ᶠ i in l, AEMeasurable (Z i) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (Z · ω) l (𝓝 (Z₀ ω)))
    (hYlim : ∀ᵐ ω ∂P, Z₀ ω ≠ 0 → Tendsto (Y · ω) l (𝓝 (Y₀ ω)))
    (hmass : (ν₀ : Measure E) univ ≤ ∫⁻ ω, Z₀ ω ∂P)
    (hlaw : ∀ᶠ i in l, HasLaw (Y i) (ν i) (P.withDensity (Z i))) :
    HasLaw Y₀ ν₀ (P.withDensity Z₀) := by
  have hY := hlaw.mono fun i h ↦ h.aemeasurable
  have hY₀ := aemeasurable_withDensity_of_tendsto hZ hlim hYlim hY
  refine ⟨hY₀, eq_of_forall_lintegral_le_of_measure_univ_le ?_ fun g ↦ ?_⟩
  · rwa [Measure.map_apply_of_aemeasurable hY₀ .univ, preimage_univ, withDensity_apply _ .univ,
      setLIntegral_univ]
  have hg : Measurable fun x ↦ (g x : ℝ≥0∞) := g.continuous.measurable.coe_nnreal_ennreal
  rw [lintegral_map' hg.aemeasurable hY₀]
  refine (lintegral_withDensity_le_liminf hZ hlim (hYlim.mono fun ω h h0 ↦ ENNReal.tendsto_coe.2
    ((g.continuous.tendsto _).comp (h h0))) (hY.mono fun i h ↦ hg.comp_aemeasurable h)).trans_eq ?_
  exact ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hν g).congr'
    (hlaw.mono fun i h ↦ (h.lintegral_comp hg.aemeasurable).symm)).liminf_eq

/-- **Laws and independence under converging densities.** Let the densities `Z i` converge almost
everywhere to `Z₀` along a countably generated filter, where `Z₀` has integral one, and let `Y i`
converge to `Y₀` almost everywhere where `Z₀ ≠ 0`. Under the measure with density `Z i` let `Y i`
have the law `ν i` and be independent of the σ-algebra `m`, where the probability measures `ν i`
converge weakly to the probability measure `ν₀`. Then under the measure with density `Z₀` the
variable `Y₀` has the law `ν₀` and is independent of `m`. The sets in `m` need not be measurable, so
`m` may be a completion. -/
theorem hasLaw_and_indep_withDensity_of_tendsto {ν : ι → ProbabilityMeasure E}
    {ν₀ : ProbabilityMeasure E} (hν : Tendsto ν l (𝓝 ν₀)) (hZ : ∀ᶠ i in l, AEMeasurable (Z i) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (Z · ω) l (𝓝 (Z₀ ω)))
    (hYlim : ∀ᵐ ω ∂P, Z₀ ω ≠ 0 → Tendsto (Y · ω) l (𝓝 (Y₀ ω))) (h1 : ∫⁻ ω, Z₀ ω ∂P = 1)
    (hlaw : ∀ᶠ i in l, HasLaw (Y i) (ν i) (P.withDensity (Z i)))
    (hind : ∀ᶠ i in l, Indep (.comap (Y i) inferInstance) m (P.withDensity (Z i))) :
    HasLaw Y₀ ν₀ (P.withDensity Z₀) ∧
      Indep (.comap Y₀ inferInstance) m (P.withDensity Z₀) := by
  -- pass to a sequence along which all the hypotheses hold
  obtain ⟨u, hu, h⟩ := exists_seq_forall_of_frequently (hZ.and (hlaw.and hind)).frequently
  replace hlim := hlim.mono fun ω h ↦ h.comp hu
  replace hYlim := hYlim.mono fun ω h h0 ↦ (h h0).comp hu
  set Q : ℕ → Measure Ω := fun n ↦ P.withDensity (Z (u n))
  set Q₀ := P.withDensity Z₀
  have : IsProbabilityMeasure Q₀ := isProbabilityMeasure_withDensity h1
  have (n : ℕ) : IsProbabilityMeasure (Q n) := (h n).2.1.isProbabilityMeasure_iff.2 inferInstance
  have hle {B : Set Ω} (hB : MeasurableSet B) : Q₀ B ≤ liminf (fun n ↦ Q n B) atTop := by
    simpa [Q, Q₀, ← restrict_withDensity hB] using
      lintegral_withDensity_le_liminf (μ := P.restrict B) (l := atTop) (g := fun _ _ ↦ 1)
        (g₀ := fun _ ↦ 1) (.of_forall fun n ↦ (h n).1.restrict) (ae_restrict_of_ae hlim)
        (.of_forall fun _ _ ↦ tendsto_const_nhds) (.of_forall fun _ ↦ aemeasurable_const)
  have key (A : Set Ω) (hA : MeasurableSet[m] A) : HasLaw Y₀ (Q₀ A • ν₀) (Q₀.restrict A) := by
    -- a measurable set which contains `A` and has the same mass under all the measures
    obtain ⟨B, hAB, hB, hBA⟩ :=
      exists_measurable_superset_forall_eq (fun i : Option ℕ ↦ i.elim Q₀ Q) A
    have hr (κ : Measure Ω) [IsFiniteMeasure κ] (h : κ B = κ A) :
        κ.restrict B = κ.restrict A := by
      ext C hC
      rw [Measure.restrict_apply hC, Measure.restrict_apply hC, inter_comm C, inter_comm C]
      exact (Measure.measure_inter_eq_of_measure_eq hC h.symm hAB (measure_ne_top _ _)).symm
    have hB_lim : Tendsto (fun n ↦ Q n B) atTop (𝓝 (Q₀ B)) :=
      tendsto_of_le_liminf_of_limsup_le (hle hB)
        (limsup_measure_le_of_le_liminf_measure_compl hB (hle hB.compl))
    have hB₀ : Q₀ B = Q₀ A := hBA none
    rw [← hB₀, ← hr Q₀ hB₀, restrict_withDensity hB]
    have hsmul (κ : Measure Ω) [IsFiniteMeasure κ] (η : ProbabilityMeasure E) :
        (((κ B).toNNReal • η.toFiniteMeasure : FiniteMeasure E) : Measure E) = κ B • η := by
      rw [FiniteMeasure.toMeasure_smul, ENNReal.smul_def,
        ENNReal.coe_toNNReal (measure_ne_top _ _)]
      rfl
    rw [← hsmul]
    refine hasLaw_withDensity_of_tendsto (l := atTop) (Z := fun n ↦ Z (u n))
      (Y := fun n ↦ Y (u n)) (ν := fun n ↦ (Q n B).toNNReal • (ν (u n)).toFiniteMeasure)
      (((ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hB_lim).smul
        (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp (hν.comp hu)))
      (.of_forall fun n ↦ (h n).1.restrict) (ae_restrict_of_ae hlim) (ae_restrict_of_ae hYlim)
      ?_ (.of_forall fun n ↦ ?_)
    · rw [hsmul]
      simp [Q₀, withDensity_apply _ hB]
    · have hBn : Q n B = Q n A := hBA (some n)
      rw [hsmul, ← restrict_withDensity hB, hr (Q n) hBn, hBn]
      exact (h n).2.2.hasLaw_restrict (h n).2.1 hA
  exact ⟨by simpa using key univ .univ, indep_comap_of_forall_hasLaw_restrict key⟩

end ProbabilityTheory
