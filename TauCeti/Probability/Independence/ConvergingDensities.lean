/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Independence.Basic

/-!
# Laws and independence under converging densities

Let the densities `Z i` with respect to a measure `P` converge almost everywhere to a density `Z₀`
of a probability measure, and let the random variables `Y i` converge to `Y₀` almost everywhere
where `Z₀ ≠ 0`. If for every `i` the variable `Y i` has the law `ν` and is independent of a fixed
σ-algebra `m` under the measure with density `Z i`, then `Y₀` has these two properties under the
measure with density `Z₀` (`ProbabilityTheory.hasLaw_and_indep_withDensity_of_tendsto`). Neither
convergence in `L¹` of the densities nor a common bound has to be assumed. For a fixed measure see
`ProbabilityTheory.indep_comap_of_ae_tendsto`.

The proof uses only Fatou's lemma. For an event `A` of `m` and a continuous function `g ≥ 0` it
bounds the integral of `g (Y₀)` over `A` by the product of the probability of `A` and the integral
of `g` against `ν`. As the total masses agree, all these inequalities are equalities
(`MeasureTheory.eq_of_forall_lintegral_le_of_measure_univ_le`).

This is how a change of measure which is known for bounded data is extended to a limit of such data,
for example in Girsanov's theorem.

## Main results

* `ProbabilityTheory.hasLaw_and_indep_withDensity_of_tendsto`: laws and independence pass to the
  limit.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

variable {Ω E ι : Type*} {m mΩ : MeasurableSpace Ω} [TopologicalSpace E] [PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] {l : Filter ι} [l.IsCountablyGenerated] {P : Measure Ω}
  {ν : Measure E} {Z : ι → Ω → ℝ≥0∞} {Z₀ : Ω → ℝ≥0∞} {Y : ι → Ω → E} {Y₀ : Ω → E}

/-- The limit `Y₀` is almost everywhere measurable for the measure with density `Z₀`. -/
private theorem aemeasurable_limit [l.NeBot] (hZ : ∀ i, AEMeasurable (Z i) P)
    (hZ₀ : AEMeasurable Z₀ P) (hlim : ∀ᵐ ω ∂P, Tendsto (Z · ω) l (𝓝 (Z₀ ω)))
    (hYlim : ∀ᵐ ω ∂P, Z₀ ω ≠ 0 → Tendsto (Y · ω) l (𝓝 (Y₀ ω)))
    (hY : ∀ i, AEMeasurable (Y i) (P.withDensity (Z i))) :
    AEMeasurable Y₀ (P.withDensity Z₀) := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  refine aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hY (u n)).measurable_mk.aemeasurable)
    ((ae_withDensity_iff' hZ₀).2 ?_)
  filter_upwards [hlim, hYlim, ae_all_iff.2 fun n ↦
    (ae_withDensity_iff' (hZ (u n))).1 (hY (u n)).ae_eq_mk] with ω h1 h2 h3 h0
  -- the densities at `ω` are not zero from some index on
  exact ((h2 h0).comp hu).congr' (((h1.comp hu).eventually_ne h0).mono fun n hn ↦ h3 n hn)

omit [PseudoMetrizableSpace E] in
/-- Fatou's lemma for the integrals of `g (Y i)` over the event `A` under the measures with density
`Z i`. -/
private theorem setLIntegral_withDensity_le_liminf (hm : m ≤ mΩ) (hZ : ∀ i, AEMeasurable (Z i) P)
    (hZ₀ : AEMeasurable Z₀ P) (hfin : ∀ᵐ ω ∂P, Z₀ ω ≠ ∞)
    (hY₀ : AEMeasurable Y₀ (P.withDensity Z₀)) (hlim : ∀ᵐ ω ∂P, Tendsto (Z · ω) l (𝓝 (Z₀ ω)))
    (hYlim : ∀ᵐ ω ∂P, Z₀ ω ≠ 0 → Tendsto (Y · ω) l (𝓝 (Y₀ ω)))
    (hlaw : ∀ i, HasLaw (Y i) ν (P.withDensity (Z i)))
    (hind : ∀ i, Indep (.comap (Y i) inferInstance) m (P.withDensity (Z i))) {A : Set Ω}
    (hA : MeasurableSet[m] A) (g : E →ᵇ ℝ≥0) :
    ∫⁻ ω in A, g (Y₀ ω) ∂P.withDensity Z₀ ≤
      liminf (fun i ↦ P.withDensity (Z i) A * ∫⁻ x, g x ∂ν) l := by
  have hgm {κ : Measure Ω} {f : Ω → E} (hf : AEMeasurable f κ) :
      AEMeasurable (fun ω ↦ (g (f ω) : ℝ≥0∞)) κ :=
    g.continuous.measurable.coe_nnreal_ennreal.comp_aemeasurable hf
  have hd {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {f' : Ω → E}
      (hf' : AEMeasurable f' (P.withDensity f)) :
      ∫⁻ ω in A, g (f' ω) ∂P.withDensity f = ∫⁻ ω in A, f ω * g (f' ω) ∂P := by
    rw [restrict_withDensity (hm A hA)]
    exact lintegral_withDensity_eq_lintegral_mul₀' hf.restrict
      (restrict_withDensity (hm A hA) f ▸ (hgm hf').restrict)
  have hi (i : ι) : P.withDensity (Z i) A * ∫⁻ x, g x ∂ν = ∫⁻ ω in A, Z i ω * g (Y i ω) ∂P := by
    rw [← hd (hZ i) (hlaw i).aemeasurable, ← smul_eq_mul, ← lintegral_smul_measure]
    exact ((Indep.hasLaw_restrict (hind i) (hlaw i) hA).lintegral_comp
      g.continuous.measurable.coe_nnreal_ennreal.aemeasurable).symm
  simp only [hi, hd hZ₀ hY₀]
  rcases l.eq_or_neBot with rfl | _
  · simp
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' fun i ↦
    ((hZ i).mul_of_withDensity (hgm (hlaw i).aemeasurable)).restrict)
  filter_upwards [ae_restrict_of_ae hlim, ae_restrict_of_ae hYlim, ae_restrict_of_ae hfin]
    with ω h1 h2 h3
  by_cases h0 : Z₀ ω = 0
  · simp [h0]
  exact (ENNReal.Tendsto.mul h1 (.inr ENNReal.coe_ne_top) (ENNReal.tendsto_coe.2
    ((g.continuous.tendsto _).comp (h2 h0))) (.inr h3)).liminf_eq.ge

/-- **Laws and independence under converging densities.** Let the densities `Z i` converge almost
everywhere to the density `Z₀` of a probability measure, and let `Y i` converge to `Y₀` almost
everywhere where `Z₀ ≠ 0`. If for every `i`, under the measure with density `Z i`, the variable
`Y i` has the law `ν` and is independent of the σ-algebra `m`, then under the measure with density
`Z₀` the variable `Y₀` has the law `ν` and is independent of `m`. -/
theorem hasLaw_and_indep_withDensity_of_tendsto [l.NeBot] [IsProbabilityMeasure ν] (hm : m ≤ mΩ)
    (hZ : ∀ i, AEMeasurable (Z i) P) (hlim : ∀ᵐ ω ∂P, Tendsto (Z · ω) l (𝓝 (Z₀ ω)))
    (hYlim : ∀ᵐ ω ∂P, Z₀ ω ≠ 0 → Tendsto (Y · ω) l (𝓝 (Y₀ ω))) (h1 : ∫⁻ ω, Z₀ ω ∂P = 1)
    (hlaw : ∀ i, HasLaw (Y i) ν (P.withDensity (Z i)))
    (hind : ∀ i, Indep (.comap (Y i) inferInstance) m (P.withDensity (Z i))) :
    HasLaw Y₀ ν (P.withDensity Z₀) ∧
      Indep (.comap Y₀ inferInstance) m (P.withDensity Z₀) := by
  have hZ₀ : AEMeasurable Z₀ P := aemeasurable_of_tendsto_metrizable_ae l hZ hlim
  have hY₀ := aemeasurable_limit hZ hZ₀ hlim hYlim fun i ↦ (hlaw i).aemeasurable
  have : IsProbabilityMeasure (P.withDensity Z₀) :=
    ⟨by rw [withDensity_apply _ .univ, setLIntegral_univ, h1]⟩
  have (i : ι) : IsProbabilityMeasure (P.withDensity (Z i)) :=
    (hlaw i).isProbabilityMeasure_iff.2 inferInstance
  have hfin : ∀ᵐ ω ∂P, Z₀ ω ≠ ∞ :=
    (ae_lt_top' hZ₀ (by simp [h1])).mono fun _ h ↦ h.ne
  have hfatou {A : Set Ω} (hA : MeasurableSet[m] A) := setLIntegral_withDensity_le_liminf hm hZ hZ₀
    hfin hY₀ hlim hYlim hlaw hind hA
  -- the case `g = 1`, for `A` and its complement, gives the convergence of the probabilities of `A`
  have hle {A : Set Ω} (hA : MeasurableSet[m] A) :
      P.withDensity Z₀ A ≤ liminf (fun i ↦ P.withDensity (Z i) A) l := by
    simpa using hfatou hA 1
  have hA_lim {A : Set Ω} (hA : MeasurableSet[m] A) :
      Tendsto (fun i ↦ P.withDensity (Z i) A) l (𝓝 (P.withDensity Z₀ A)) := by
    have h := limsup_measure_compl_le_of_le_liminf_measure (hm _ hA.compl) (hle hA.compl)
    rw [compl_compl] at h
    exact tendsto_of_le_liminf_of_limsup_le (hle hA) h
  have key (A : Set Ω) (hA : MeasurableSet[m] A) :
      HasLaw Y₀ (P.withDensity Z₀ A • ν) ((P.withDensity Z₀).restrict A) := by
    have hYA := hY₀.restrict (s := A)
    have : IsFiniteMeasure (P.withDensity Z₀ A • ν) := ν.smul_finite (measure_ne_top _ _)
    refine ⟨hYA, eq_of_forall_lintegral_le_of_measure_univ_le ?_ fun g ↦ ?_⟩
    · simp [Measure.map_apply_of_aemeasurable hYA .univ]
    · rw [lintegral_map' g.continuous.measurable.coe_nnreal_ennreal.aemeasurable hYA,
        lintegral_smul_measure, smul_eq_mul]
      exact (hfatou hA g).trans_eq (ENNReal.Tendsto.mul_const (hA_lim hA)
        (.inr (g.lintegral_lt_top_of_nnreal ν).ne)).liminf_eq
  exact ⟨by simpa using key univ .univ, indep_comap_of_forall_hasLaw_restrict key⟩

end ProbabilityTheory
