/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Relative-entropy projection onto a prescribed law

Let `π` be a finite measure on `Ω`, let `f : Ω → X` be measurable and let `μ` be a finite measure
on `X`. Reweighting `π` along the fibres of `f` gives
`π.fitLaw f μ = π.withDensity (fun ω ↦ dμ/d(f₊π) (f ω))`. When `μ ≪ π.map f`, `f` has law `μ`
under this measure, and among the measures `σ` on `Ω` with `σ.map f = μ` it is the one closest to
`π` in relative entropy: the relative-entropy projection (Csiszár's I-projection) onto the linear
family `{σ | σ.map f = μ}`. Without that hypothesis the law of `f` under `π.fitLaw f μ` is only
the part of `μ` absolutely continuous with respect to `π.map f`, and the family contains no
measure of finite relative entropy with respect to `π`. With `f` a coordinate projection of a
product it fits one marginal of a measure on a product, which is the half-step of iterative
proportional fitting.

The measure `π.fitLaw f μ` satisfies a Pythagorean identity: for every finite measure `σ` with
`σ.map f = μ`,
`klDiv σ π = klDiv μ (π.map f) + klDiv σ (π.fitLaw f μ)`.
It holds in `ℝ≥0∞` with no absolute-continuity or integrability hypothesis. When
`μ ≪ π.map f`, it gives minimality of the projection, and uniqueness when the minimum relative
entropy is finite. The first summand is the error of the law of `f` under `π`; the second measures
how far `σ` is from `π.fitLaw f μ`.

## Main definitions

* `MeasureTheory.Measure.fitLaw π f μ`: the measure `π` reweighted along `f` so that, when
  `μ ≪ π.map f`, the law of `f` becomes `μ`.

## Main statements

* `MeasureTheory.Measure.map_fitLaw_of_absolutelyContinuous`: if `μ ≪ π.map f`, then `f` has
  law `μ` under `π.fitLaw f μ`.
* `MeasureTheory.Measure.fitLaw_eq_self`: a measure under which `f` already has law `μ` is its
  own projection.
* `MeasureTheory.Measure.rnDeriv_fitLaw` and `MeasureTheory.Measure.fitLaw_withDensity`: the
  projection has density `dμ/d(f₊π) ∘ f` against `π`, so a law with density `g` against `f₊π` is
  fitted by the density `g ∘ f`.
* `MeasureTheory.Measure.fitLaw_of_map_eq_withDensity_exp`: if `f₊π` has density `exp u` against
  `μ`, the projection has density `exp (-u ∘ f)` against `π`.
  `MeasureTheory.Measure.fitLaw_withDensity_exp_of_map_eq_withDensity_exp` is the same for a
  measure with density `exp h`, whose projection has density `exp (h - u ∘ f)`.
* `MeasureTheory.Measure.fitLaw_apply_singleton`: when the target has measurable singletons, the
  projection multiplies the mass of each point `ω` by `μ {f ω} / π.map f {f ω}`;
  `MeasureTheory.Measure.fitLaw_real_singleton` is the same for real masses.
* `TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw`: the Pythagorean identity above.
* `TauCeti.klDiv_fitLaw`: if `μ ≪ π.map f`, the projection lies at relative entropy
  `klDiv μ (π.map f)` from `π`.
* `TauCeti.klDiv_fitLaw_le`: `klDiv (π.fitLaw f μ) π ≤ klDiv σ π` whenever `σ.map f = μ`. When
  `μ ≪ π.map f` the projection itself has law `μ`, so it minimises `klDiv · π` over the measures
  under which `f` has law `μ`.
* `TauCeti.eq_fitLaw_of_klDiv_le`: a measure under which `f` has law `μ`, of finite relative
  entropy no larger than that of the projection, is the projection; so the projection is the only
  minimiser of finite relative entropy.

## References

* I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Ann. Probability 3 (1975), 146–158, for I-projections onto linear families and their
  Pythagorean identity.
* M. Nutz, *Introduction to Entropic Optimal Transport*, lecture notes, Columbia University, 2021,
  for the marginal projections of iterative proportional fitting.
-/

public section

noncomputable section

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {π σ : Measure Ω} {f : Ω → X}
  {μ : Measure X}

/-- The measure `π` reweighted along `f` by the density `dμ/d(f₊π)` of `μ` against the law of `f`
under `π`. When `μ ≪ π.map f` and `μ` has a Lebesgue decomposition with respect to `π.map f`,
the law of `f` under `π.fitLaw f μ` is `μ`
(`MeasureTheory.Measure.map_fitLaw_of_absolutelyContinuous`). For finite measures, it is closest
to `π` in relative entropy among all measures with this law (`TauCeti.klDiv_fitLaw_le`). -/
def fitLaw (π : Measure Ω) (f : Ω → X) (μ : Measure X) : Measure Ω :=
  π.withDensity fun ω ↦ μ.rnDeriv (π.map f) (f ω)

theorem fitLaw_def (π : Measure Ω) (f : Ω → X) (μ : Measure X) :
    π.fitLaw f μ = π.withDensity fun ω ↦ μ.rnDeriv (π.map f) (f ω) :=
  (rfl)

/-- The projection only reweights `π`, so it is absolutely continuous with respect to `π`. -/
theorem fitLaw_absolutelyContinuous : π.fitLaw f μ ≪ π :=
  withDensity_absolutelyContinuous _ _

/-- The density of the projection against `π` is the density of `μ` against the law of `f`,
evaluated at `f`. -/
theorem rnDeriv_fitLaw [SigmaFinite π] (hf : Measurable f) :
    (π.fitLaw f μ).rnDeriv π =ᵐ[π] fun ω ↦ μ.rnDeriv (π.map f) (f ω) := by
  rw [fitLaw_def]
  exact rnDeriv_withDensity _ ((measurable_rnDeriv _ _).comp hf)

/-- Projecting onto a law with density `g` against the law of `f` reweights `π` by `g ∘ f`. -/
theorem fitLaw_withDensity [SigmaFinite (π.map f)] (hf : Measurable f) {g : X → ℝ≥0∞}
    (hg : AEMeasurable g (π.map f)) :
    π.fitLaw f ((π.map f).withDensity g) = π.withDensity fun ω ↦ g (f ω) := by
  rw [fitLaw_def]
  exact withDensity_congr_ae (ae_of_ae_map hf.aemeasurable (rnDeriv_withDensity₀ _ hg))

/-- If the law of `f` under `π` has density `exp u` against the target `μ`, then projecting onto `μ`
reweights `π` by `exp (-u ∘ f)`. -/
theorem fitLaw_of_map_eq_withDensity_exp [SigmaFinite (π.map f)] (hf : Measurable f) {u : X → ℝ}
    (hu : AEMeasurable u μ)
    (h : π.map f = μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (u x))) :
    π.fitLaw f μ = π.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (-u (f ω))) := by
  have hu' : AEMeasurable u (π.map f) := h ▸ hu.mono_ac (withDensity_absolutelyContinuous _ _)
  have hμ : μ = (π.map f).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-u x)) := by
    simp_rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    exact (withDensity_eq_iff_eq_withDensity_inv (by fun_prop) (by fun_prop)
      (ae_of_all _ fun x ↦ by simp [Real.exp_pos]) (ae_of_all _ fun x ↦ by simp)).1 h.symm
  conv_lhs => rw [hμ]
  exact fitLaw_withDensity hf (by fun_prop)

/-- If the law of `f` under the measure with density `exp h` against `π` has density `exp u` against
the target `μ`, then fitting this law subtracts `u ∘ f` from the log-density. -/
theorem fitLaw_withDensity_exp_of_map_eq_withDensity_exp [SigmaFinite μ] {h : Ω → ℝ} {u : X → ℝ}
    (hf : Measurable f) (hh : AEMeasurable h π) (hu : AEMeasurable u μ)
    (hmap : (π.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (h ω))).map f =
      μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (u x))) :
    (π.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (h ω))).fitLaw f μ =
      π.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (h ω + -u (f ω))) := by
  have : SigmaFinite ((π.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (h ω))).map f) := by
    rw [hmap]
    exact SigmaFinite.withDensity_ofReal _
  rw [fitLaw_of_map_eq_withDensity_exp hf hu hmap, ← withDensity_ofReal_exp_add hh]

/-- The law of `f` under `π.fitLaw f μ` is the law of `f` under `π` reweighted by `dμ/d(f₊π)`,
which is the absolutely continuous part of `μ` when `μ` has a Lebesgue decomposition with
respect to `π.map f`. -/
theorem map_fitLaw (hf : Measurable f) :
    (π.fitLaw f μ).map f = (π.map f).withDensity (μ.rnDeriv (π.map f)) := by
  rw [fitLaw_def]
  exact map_withDensity_comp hf.aemeasurable (measurable_rnDeriv _ _).aemeasurable

/-- If `μ ≪ π.map f` and `μ` has a Lebesgue decomposition with respect to `π.map f`, then
`f` has law `μ` under `π.fitLaw f μ`. -/
@[simp]
theorem map_fitLaw_of_absolutelyContinuous [μ.HaveLebesgueDecomposition (π.map f)]
    (hf : Measurable f) (hμ : μ ≪ π.map f) : (π.fitLaw f μ).map f = μ := by
  rw [map_fitLaw hf, withDensity_rnDeriv_eq _ _ hμ]

/-- The projection of any measure onto a finite law is finite: its total mass is that of the part
of `μ` absolutely continuous with respect to `π.map f`. -/
theorem isFiniteMeasure_fitLaw [IsFiniteMeasure μ] (hf : Measurable f) :
    IsFiniteMeasure (π.fitLaw f μ) where
  measure_univ_lt_top := by
    rw [← preimage_univ (f := f), ← map_apply hf MeasurableSet.univ, map_fitLaw hf,
      withDensity_apply _ MeasurableSet.univ, restrict_univ]
    exact lintegral_rnDeriv_le.trans_lt (measure_lt_top μ univ)

/-- A measure under which `f` already has law `μ` is its own projection. -/
@[simp]
theorem fitLaw_eq_self [SigmaFinite μ] (hf : Measurable f) (h : π.map f = μ) :
    π.fitLaw f μ = π := by
  subst h
  rw [fitLaw_def]
  conv_rhs => rw [← withDensity_one (μ := π)]
  exact withDensity_congr_ae (ae_of_ae_map hf.aemeasurable (rnDeriv_self _))

/-- On spaces with measurable singletons for the target, the projection reweights the mass of each
point `ω` by the ratio of the masses that `μ` and the law of `f` under `π` give to `f ω`. -/
theorem fitLaw_apply_singleton [MeasurableSingletonClass X]
    [SigmaFinite (π.map f)] [μ.HaveLebesgueDecomposition (π.map f)]
    (hf : Measurable f) (ω : Ω) :
    π.fitLaw f μ {ω} = μ {f ω} / π.map f {f ω} * π {ω} := by
  have hg : Measurable fun a ↦ μ.rnDeriv (π.map f) (f a) :=
    (measurable_rnDeriv _ _).comp hf
  have hω : π.fitLaw f μ {ω} = μ.rnDeriv (π.map f) (f ω) * π {ω} := by
    have := SigmaFinite.of_map π hf.aemeasurable ‹SigmaFinite (π.map f)›
    rw [fitLaw_def, withDensity_apply' _ {ω}, lintegral_singleton' hg ω]
  rw [hω]
  rcases eq_or_ne (π {ω}) 0 with h | h
  · rw [h, mul_zero, mul_zero]
  have hle : π {ω} ≤ π.map f {f ω} := by
    rw [map_apply hf (measurableSet_singleton _)]
    exact measure_mono (Set.singleton_subset_iff.2 rfl)
  rw [rnDeriv_eq_measure_singleton_div (ne_bot_of_le_ne_bot h hle) measure_singleton_lt_top.ne]

/-- The real-mass form of `MeasureTheory.Measure.fitLaw_apply_singleton`: the projection reweights
the real mass of each point `ω` by `μ.real {f ω} / (π.map f).real {f ω}`. -/
theorem fitLaw_real_singleton [MeasurableSingletonClass X]
    [SigmaFinite (π.map f)] [μ.HaveLebesgueDecomposition (π.map f)]
    (hf : Measurable f) (ω : Ω) :
    (π.fitLaw f μ).real {ω} = μ.real {f ω} / (π.map f).real {f ω} * π.real {ω} := by
  rw [measureReal_def, fitLaw_apply_singleton hf, ENNReal.toReal_mul, ENNReal.toReal_div]
  rfl

/-- A measure under which `f` has law `μ` is absolutely continuous with respect to the projection
`π.fitLaw f μ` exactly when it is absolutely continuous with respect to `π`. If `σ ≪ π`, then
`μ ≪ π.map f`, so `σ` does not charge the fibres where the reweighting vanishes. -/
@[simp]
theorem absolutelyContinuous_fitLaw_iff [μ.HaveLebesgueDecomposition (π.map f)]
    (hf : Measurable f) (hσ : σ.map f = μ) : σ ≪ π.fitLaw f μ ↔ σ ≪ π := by
  refine ⟨fun h ↦ h.trans fitLaw_absolutelyContinuous, fun h ↦ ?_⟩
  have hμ : μ ≪ π.map f := hσ ▸ h.map hf
  refine AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [fitLaw_def, withDensity_apply _ hs,
    setLIntegral_eq_zero_iff hs (f := fun ω ↦ μ.rnDeriv (π.map f) (f ω))
      ((measurable_rnDeriv _ _).comp hf)] at hs0
  have hpos : ∀ᵐ x ∂(σ.map f), 0 < μ.rnDeriv (π.map f) x := by
    rw [hσ]
    exact rnDeriv_pos hμ
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h.ae_le hs0, ae_of_ae_map hf.aemeasurable hpos] with ω h0 hω hωs
  exact hω.ne' (h0 hωs)

end MeasureTheory.Measure

namespace TauCeti

open Measure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {π σ : Measure Ω} {f : Ω → X}
  {μ : Measure X}

/-- Along the projection, the log-likelihood ratio of `σ` against `π` splits as that of the target
measure `μ` against `f₊π`, evaluated at `f`, plus that of `σ` against the projection. This needs
only `σ ≪ π.fitLaw f μ`: `f` need not have law `μ` under `σ`, and `μ` need not be absolutely
continuous with respect to `f₊π`. -/
private theorem llr_ae_eq_llr_comp_add [IsFiniteMeasure π] [IsFiniteMeasure σ]
    [IsFiniteMeasure μ] (hf : Measurable f) (h : σ ≪ π.fitLaw f μ) :
    llr σ π =ᵐ[σ] fun ω ↦ llr μ (π.map f) (f ω) + llr σ (π.fitLaw f μ) ω := by
  have := isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  have hσπ : σ ≪ π := h.trans fitLaw_absolutelyContinuous
  filter_upwards [llr_add_llr h hσπ, hσπ.ae_le (rnDeriv_fitLaw (π := π) (μ := μ) hf)]
    with ω hω hd
  rw [← hω, Pi.add_apply, add_comm]
  simp only [llr_def, hd]

/-- **Pythagorean identity for the relative-entropy projection onto a prescribed law.** If `f` has
law `μ` under a finite measure `σ`, then
`klDiv σ π = klDiv μ (π.map f) + klDiv σ (π.fitLaw f μ)`.
The identity holds in `ℝ≥0∞` with no absolute-continuity or integrability hypothesis: each side is
infinite exactly when the other is. -/
theorem klDiv_eq_klDiv_map_add_klDiv_fitLaw [IsFiniteMeasure π] [IsFiniteMeasure σ]
    (hf : Measurable f) (hσ : σ.map f = μ) :
    klDiv σ π = klDiv μ (π.map f) + klDiv σ (π.fitLaw f μ) := by
  have : IsFiniteMeasure μ := hσ ▸ isFiniteMeasure_map σ f
  have := isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  -- If the law of `f` already has infinite relative entropy, so does `σ`, by data processing.
  by_cases hμ : klDiv μ (π.map f) = ∞
  · rw [hμ, _root_.top_add, ← top_le_iff, ← hμ, ← hσ]
    exact klDiv_map_le σ π hf
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hμ
  -- Otherwise `σ ≪ π` and `σ ≪ π.fitLaw f μ` are equivalent.
  by_cases hσπ : σ ≪ π
  swap
  · rw [klDiv_of_not_ac hσπ, klDiv_of_not_ac fun h ↦ hσπ (h.trans fitLaw_absolutelyContinuous),
      _root_.add_top]
  have hσπ' := (absolutelyContinuous_fitLaw_iff hf hσ).2 hσπ
  have hllr := llr_ae_eq_llr_comp_add hf hσπ'
  have hint_comp : Integrable (fun ω ↦ llr μ (π.map f) (f ω)) σ :=
    (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable hf.aemeasurable).1
      (hσ ▸ hint)
  -- And the two log-likelihood ratios differ by an integrable function.
  by_cases hint' : Integrable (llr σ (π.fitLaw f μ)) σ
  swap
  · refine (klDiv_of_not_integrable fun h ↦ hint' ?_).trans (by rw [klDiv_of_not_integrable hint',
      _root_.add_top])
    refine (h.sub hint_comp).congr ?_
    filter_upwards [hllr] with ω hω
    simp [hω]
  have hint_σπ : Integrable (llr σ π) σ := (hint_comp.add hint').congr hllr.symm
  rw [klDiv_of_ac_of_integrable hσπ hint_σπ, klDiv_of_ac_of_integrable hac hint,
    klDiv_of_ac_of_integrable hσπ' hint',
    ← ENNReal.ofReal_add (integral_llr_add_sub_measure_univ_nonneg hac hint)
      (integral_llr_add_sub_measure_univ_nonneg hσπ' hint')]
  congr 1
  have hmass : (π.fitLaw f μ).real univ = μ.real univ := by
    conv_rhs => rw [← map_fitLaw_of_absolutelyContinuous hf hac]
    rw [map_measureReal_apply hf MeasurableSet.univ, preimage_univ]
  rw [integral_congr_ae hllr, integral_add hint_comp hint', hmass,
    ← integral_map hf.aemeasurable (measurable_llr _ _).aestronglyMeasurable, hσ,
    map_measureReal_apply hf MeasurableSet.univ, preimage_univ, ← hσ,
    map_measureReal_apply hf MeasurableSet.univ, preimage_univ]
  ring

/-- The projection `π.fitLaw f μ` lies at relative entropy `klDiv μ (π.map f)` from `π`: fitting
the law of `f` costs exactly the relative entropy of the target law against the current one. -/
theorem klDiv_fitLaw [IsFiniteMeasure π] [IsFiniteMeasure μ] (hf : Measurable f)
    (hμ : μ ≪ π.map f) : klDiv (π.fitLaw f μ) π = klDiv μ (π.map f) := by
  have := isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  rw [klDiv_eq_klDiv_map_add_klDiv_fitLaw hf (map_fitLaw_of_absolutelyContinuous hf hμ),
    klDiv_self, add_zero]

/-- **Minimality of the relative-entropy projection.** The relative entropy of `π.fitLaw f μ` to
`π` is at most that of any finite measure under which `f` has law `μ`. When `μ ≪ π.map f` the
reweighted measure has law `μ` itself (`map_fitLaw_of_absolutelyContinuous`), so it is a minimiser
over that family; otherwise every such measure has infinite relative entropy to `π`. -/
theorem klDiv_fitLaw_le [IsFiniteMeasure π] [IsFiniteMeasure σ] (hf : Measurable f)
    (hσ : σ.map f = μ) : klDiv (π.fitLaw f μ) π ≤ klDiv σ π := by
  have : IsFiniteMeasure μ := hσ ▸ isFiniteMeasure_map σ f
  rw [klDiv_eq_klDiv_map_add_klDiv_fitLaw hf hσ]
  by_cases hμ : μ ≪ π.map f
  · exact (klDiv_fitLaw hf hμ).trans_le le_self_add
  · simp [hμ]

/-- **Uniqueness of the relative-entropy projection.** A finite measure under which `f` has law
`μ`, at finite relative entropy from `π` no larger than that of the projection, is the projection.
-/
theorem eq_fitLaw_of_klDiv_le [IsFiniteMeasure π] [IsFiniteMeasure σ] (hf : Measurable f)
    (hσ : σ.map f = μ) (h : klDiv σ π ≤ klDiv (π.fitLaw f μ) π) (hne : klDiv σ π ≠ ∞) :
    σ = π.fitLaw f μ := by
  have : IsFiniteMeasure μ := hσ ▸ isFiniteMeasure_map σ f
  have := isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  have hdecomp := klDiv_eq_klDiv_map_add_klDiv_fitLaw (π := π) hf hσ
  have hμ : μ ≪ π.map f := by
    by_contra hμ
    simp [hdecomp, hμ] at hne
  rw [klDiv_fitLaw hf hμ] at h
  have hfin : klDiv μ (π.map f) ≠ ∞ := ne_top_of_le_ne_top hne (hdecomp ▸ le_self_add)
  refine (klDiv_eq_zero_iff (μ := σ) (ν := π.fitLaw f μ)).1 ?_
  rw [hdecomp] at h
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hfin (h.trans_eq (add_zero _).symm))

end TauCeti
