/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.ExtendedKernel
public import TauCeti.Probability.LineEnsemble.Ordering
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.TracyWidom
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Determinantal.Map
import TauCeti.Probability.RandomMeasure.LocalFiniteness

/-!
# The Airy line ensemble and its one-point law

A stationary Airy line ensemble is a random continuous family of curves `A₀ > A₁ > ⋯` on `ℝ`,
indexed here by `ℕ` with curve `0` on top, whose points at finitely many times
`τ₀ < ⋯ < τ_(m-1)` form a determinantal point process on `Fin m × ℝ` with the extended Airy kernel
`TauCeti.extendedAiryKernel` (`TauCeti.IsStationaryAiryLineEnsemble`). This is a condition on the
law of the ensemble (`TauCeti.isStationaryAiryLineEnsemble_map_iff`); the existence of the ensemble
is a theorem of Corwin and Hammond and is not proved here.

At a single time the points form the Airy point process, the determinantal process on `ℝ` with the
Airy kernel, and by the ordering of the curves the top curve is at most `s` exactly when there is
no point in `(s, ∞)`. So the top curve has the GUE Tracy–Widom distribution at every time,
`P(A₀(t) ≤ s) = F₂(s)`.

The two other normalisations in use are the parabolic ensemble `R_i(t) = A_i(t) - t²` and the
rate-one ensemble `ℒ_i(t) = 2^{-1/2} R_i(t)`, whose top curves have the one-point distribution
functions `F₂(s + t²)` and `F₂(√2 s + t²)`.

## Main definitions

* `TauCeti.IsStationaryAiryLineEnsemble`: the defining property of a stationary Airy line ensemble.
* `TauCeti.parabolicAiry`, `TauCeti.rateOneAiry`: the parabolic and rate-one normalisations.

## Main results

* `TauCeti.IsStationaryAiryLineEnsemble.exists_isDeterminantal_airyKernel`: the points at one time
  form a determinantal point process with the Airy kernel.
* `TauCeti.IsStationaryAiryLineEnsemble.measure_le`: `P(A₀(t) ≤ s) = F₂(s)`.
* `TauCeti.IsStationaryAiryLineEnsemble.hasLaw_tracyWidomTwoMeasure`: `A₀(t)` has the GUE
  Tracy–Widom law.
* `TauCeti.isStationaryAiryLineEnsemble_map_iff`: the defining property only depends on the law.
* `TauCeti.IsStationaryAiryLineEnsemble.comp_add_right`: invariance of the defining property under
  time shifts.
* `TauCeti.IsStationaryAiryLineEnsemble.measure_parabolicAiry_le`,
  `TauCeti.IsStationaryAiryLineEnsemble.measure_rateOneAiry_le`: the one-point laws of the other two
  normalisations.

## References

* I. Corwin and A. Hammond, *Brownian Gibbs property for Airy line ensembles*, Invent. Math. 195
  (2014), 441–508, Theorem 3.1.
* A. Aggarwal and J. Huang, *Edge statistics for lozenge tilings of polygons, II: Airy line
  ensemble*, Forum Math. Pi 13 (2025), Definition 2.7.
* D. Dauvergne, J. Ortmann and B. Virág, *The directed landscape*, Acta Math. 229 (2022), 201–285,
  §1, for the parabolic normalisation.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → C(ℕ × ℝ, ℝ)}

/-- A stationary Airy line ensemble: a random continuous family of curves on `ℝ` indexed by `ℕ`,
almost surely strictly ordered with curve `0` on top, such that for all times `τ₀ < ⋯ < τ_(m-1)`
the point measure `∑ⱼ ∑ᵢ δ_(j, A_i(τⱼ))` on `Fin m × ℝ` is almost surely equal to a determinantal
point process with the extended Airy kernel `((j, x), (j', y)) ↦ K(τⱼ, x; τⱼ', y)` and reference
measure counting measure times Lebesgue measure. -/
structure IsStationaryAiryLineEnsemble (P : Measure Ω) (A : Ω → C(ℕ × ℝ, ℝ)) : Prop where
  /-- The ensemble is a random variable for the Borel structure of the compact-open topology. -/
  measurable : Measurable A
  /-- Almost surely the curves are strictly ordered at every time. -/
  ae_isStrictlyOrdered : ∀ᵐ ω ∂P, (A ω).IsStrictlyOrdered
  /-- At every increasing finite family of times the points form a determinantal point process with
  the extended Airy kernel. -/
  exists_isDeterminantal (m : ℕ) (τ : Fin m → ℝ) (hτ : StrictMono τ) :
    ∃ N : Ω → PointMeasure (Fin m × ℝ),
      (∀ᵐ ω ∂P, (N ω : Measure (Fin m × ℝ)) =
        Measure.sum fun p : Fin m × ℕ ↦ Measure.dirac (p.1, A ω (p.2, τ p.1))) ∧
      IsDeterminantal P N
        (fun p q : Fin m × ℝ ↦ extendedAiryKernel (τ p.1) p.2 (τ q.1) q.2)
        (Measure.count.prod volume)

/-- The parabolic normalisation `R_i(t) = L_i(t) - t²` of a family of curves `L`. When `A` is a
stationary Airy line ensemble, `ω ↦ parabolicAiry (A ω)` is the parabolic Airy line ensemble. -/
def parabolicAiry (L : C(ℕ × ℝ, ℝ)) : C(ℕ × ℝ, ℝ) :=
  L - (⟨fun t ↦ t ^ 2, by fun_prop⟩ : C(ℝ, ℝ)).comp .snd

@[simp]
theorem parabolicAiry_apply (L : C(ℕ × ℝ, ℝ)) (p : ℕ × ℝ) :
    parabolicAiry L p = L p - p.2 ^ 2 := (rfl)

/-- The rate-one normalisation `ℒ_i(t) = 2^{-1/2} (L_i(t) - t²)` of a family of curves `L`. When
`A` is a stationary Airy line ensemble, `ω ↦ rateOneAiry (A ω)` is the ensemble of Corwin and
Hammond, Theorem 3.1. -/
def rateOneAiry (L : C(ℕ × ℝ, ℝ)) : C(ℕ × ℝ, ℝ) :=
  (√2)⁻¹ • parabolicAiry L

@[simp]
theorem rateOneAiry_apply (L : C(ℕ × ℝ, ℝ)) (p : ℕ × ℝ) :
    rateOneAiry L p = (√2)⁻¹ * (L p - p.2 ^ 2) := (rfl)

/-- The parabolic normalisation is continuous in the family of curves, for the compact-open
topology. In particular, it takes a random line ensemble to a random line ensemble. -/
@[fun_prop]
theorem continuous_parabolicAiry : Continuous parabolicAiry :=
  continuous_id.sub continuous_const

/-- The rate-one normalisation is continuous in the family of curves, for the compact-open
topology. In particular, it takes a random line ensemble to a random line ensemble. -/
@[fun_prop]
theorem continuous_rateOneAiry : Continuous rateOneAiry :=
  (continuous_const_smul _).comp continuous_parabolicAiry

/-- The parabolic normalisation is strictly ordered exactly when the family of curves is. -/
@[simp]
theorem isStrictlyOrdered_parabolicAiry_iff {L : C(ℕ × ℝ, ℝ)} :
    (parabolicAiry L).IsStrictlyOrdered ↔ L.IsStrictlyOrdered := by
  simp [parabolicAiry]

/-- The rate-one normalisation is strictly ordered exactly when the family of curves is. -/
@[simp]
theorem isStrictlyOrdered_rateOneAiry_iff {L : C(ℕ × ℝ, ℝ)} :
    (rateOneAiry L).IsStrictlyOrdered ↔ L.IsStrictlyOrdered := by
  simp [rateOneAiry]

namespace IsStationaryAiryLineEnsemble

/-- A stationary Airy line ensemble lives on a probability space. -/
theorem isProbabilityMeasure (hA : IsStationaryAiryLineEnsemble P A) : IsProbabilityMeasure P :=
  (hA.exists_isDeterminantal 0 finZeroElim (Subsingleton.strictMono _)).choose_spec.2
    |>.isProbabilityMeasure

/-- **The Airy point process.** At each time `t` the point measure `∑ᵢ δ_(A_i(t))` of a stationary
Airy line ensemble is almost surely equal to a determinantal point process on `ℝ` with the Airy
kernel and Lebesgue reference measure. -/
theorem exists_isDeterminantal_airyKernel (hA : IsStationaryAiryLineEnsemble P A) (t : ℝ) :
    ∃ N : Ω → PointMeasure ℝ,
      (∀ᵐ ω ∂P, (N ω : Measure ℝ) = Measure.sum fun i : ℕ ↦ Measure.dirac (A ω (i, t))) ∧
      IsDeterminantal P N airyKernel volume := by
  obtain ⟨N, hN, hdet⟩ := hA.exists_isDeterminantal 1 (fun _ ↦ t) (Subsingleton.strictMono _)
  let e : Fin 1 × ℝ ≃ₜ ℝ := Homeomorph.uniqueProd (Fin 1) ℝ
  refine ⟨fun ω ↦ (N ω).map e, hN.mono fun ω hω ↦ ?_, ?_⟩
  · ext B hB
    rw [PointMeasure.map_apply, hω, Measure.sum_apply _ (e.measurable hB), Measure.sum_apply _ hB,
      ← (Equiv.uniqueProd ℕ (Fin 1)).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    rw [Measure.dirac_apply' _ (e.measurable hB), Measure.dirac_apply' _ hB]
    by_cases hp : A ω (p.2, t) ∈ B <;> simp [e, indicator, hp]
  · have hμ : (Measure.count.prod volume : Measure (Fin 1 × ℝ)).map e = volume := by
      simp [e, Measure.map_snd_prod]
    have he (x : ℝ) : (e.symm x).2 = x := by
      simpa only [e, Homeomorph.coe_uniqueProd] using e.apply_symm_apply x
    simpa only [extendedAiryKernel_self_time, hμ, he] using hdet.map_homeomorph e

/-- **The one-point law of the Airy line ensemble.** The top curve of a stationary Airy line
ensemble has the GUE Tracy–Widom distribution at every time: `P(A₀(t) ≤ s) = F₂(s)`. -/
theorem measureReal_le (hA : IsStationaryAiryLineEnsemble P A) (t s : ℝ) :
    P.real {ω | A ω (0, t) ≤ s} = tracyWidomTwo s := by
  obtain ⟨N, hN, hdet⟩ := hA.exists_isDeterminantal_airyKernel t
  rw [← hdet.measureReal_count_Ioi_eq_zero_eq_tracyWidomTwo s]
  refine measureReal_congr ?_
  filter_upwards [hN, hA.ae_isStrictlyOrdered] with ω hω hord
  -- No curve is above `s` at time `t` exactly when the top one is not.
  rw [PointMeasure.count_eq_zero_iff, hω, Measure.sum_apply _ measurableSet_Ioi,
    tsum_eq_zero_iff]
  simp only [Measure.dirac_apply' _ measurableSet_Ioi, indicator_apply_eq_zero, mem_Ioi,
    Pi.one_apply, one_ne_zero, imp_false, not_lt]
  exact ⟨fun h i ↦ ((hord.strictAnti t).antitone (Nat.zero_le i)).trans h, fun h ↦ h 0⟩

/-- **The one-point law of the Airy line ensemble**, as an extended nonnegative real:
`P(A₀(t) ≤ s) = F₂(s)`. -/
theorem measure_le (hA : IsStationaryAiryLineEnsemble P A) (t s : ℝ) :
    P {ω | A ω (0, t) ≤ s} = ENNReal.ofReal (tracyWidomTwo s) := by
  have := hA.isProbabilityMeasure
  rw [← hA.measureReal_le t s, ofReal_measureReal]

/-- **The one-point law of the parabolic Airy line ensemble**: `P(R₀(t) ≤ s) = F₂(s + t²)`. -/
theorem measure_parabolicAiry_le (hA : IsStationaryAiryLineEnsemble P A) (t s : ℝ) :
    P {ω | parabolicAiry (A ω) (0, t) ≤ s} = ENNReal.ofReal (tracyWidomTwo (s + t ^ 2)) := by
  simp only [← hA.measure_le t, parabolicAiry_apply, sub_le_iff_le_add]

/-- **The one-point law of the rate-one Airy line ensemble**: `P(ℒ₀(t) ≤ s) = F₂(√2 s + t²)`. -/
theorem measure_rateOneAiry_le (hA : IsStationaryAiryLineEnsemble P A) (t s : ℝ) :
    P {ω | rateOneAiry (A ω) (0, t) ≤ s} = ENNReal.ofReal (tracyWidomTwo (√2 * s + t ^ 2)) := by
  simp only [← hA.measure_le t, rateOneAiry_apply, inv_mul_le_iff₀ (Real.sqrt_pos.2 two_pos),
    sub_le_iff_le_add]

/-- **The one-point law of the Airy line ensemble**, as a law: the top curve has the GUE Tracy–Widom
law at every time. -/
theorem hasLaw_tracyWidomTwoMeasure (hA : IsStationaryAiryLineEnsemble P A) (t : ℝ) :
    HasLaw (fun ω ↦ A ω (0, t)) tracyWidomTwoMeasure P := by
  have := hA.isProbabilityMeasure
  have hm : Measurable fun ω ↦ A ω (0, t) := (ContinuousMap.measurable_eval _).comp hA.measurable
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hm.aemeasurable).2 this
  refine ⟨hm.aemeasurable, Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun s ↦ ?_)⟩
  rw [cdf_tracyWidomTwoMeasure, Measure.cdf_map _ _ hm.aemeasurable]
  exact hA.measureReal_le t s

/-- **Time shifts of a stationary Airy line ensemble** are stationary Airy line ensembles, since
the extended Airy kernel depends on the times only through their difference. -/
theorem comp_add_right (hA : IsStationaryAiryLineEnsemble P A) (c : ℝ) :
    IsStationaryAiryLineEnsemble P
      fun ω ↦ (A ω).comp ((ContinuousMap.id ℕ).prodMap (.addRight c)) where
  measurable := (ContinuousMap.continuous_precomp _).measurable.comp hA.measurable
  ae_isStrictlyOrdered := hA.ae_isStrictlyOrdered.mono fun _ h ↦ h.comp _ _ strictMono_id
  exists_isDeterminantal m τ hτ := by
    simpa only [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, ContinuousMap.id_apply,
      ContinuousMap.coe_addRight, Prod.map_apply, extendedAiryKernel_add_right] using
      hA.exists_isDeterminantal m (fun j ↦ τ j + c) (hτ.add_const c)

end IsStationaryAiryLineEnsemble

/-- **Being a stationary Airy line ensemble is a property of the law.** A random family of curves
on `Ω'` is a stationary Airy line ensemble for the image of `P` under a measurable map `g` exactly
when its composition with `g` is one for `P`. -/
theorem isStationaryAiryLineEnsemble_map_iff {Ω' : Type*} [MeasurableSpace Ω'] {g : Ω → Ω'}
    {A : Ω' → C(ℕ × ℝ, ℝ)} (hg : Measurable g) (hA : Measurable A) :
    IsStationaryAiryLineEnsemble (P.map g) A ↔ IsStationaryAiryLineEnsemble P (A ∘ g) := by
  refine ⟨fun h ↦ ⟨hA.comp hg, ae_of_ae_map hg.aemeasurable h.ae_isStrictlyOrdered,
    fun m τ hτ ↦ ?_⟩, fun h ↦ ⟨hA, ?_, fun m τ hτ ↦ ?_⟩⟩
  · obtain ⟨N, hN, hdet⟩ := h.exists_isDeterminantal m τ hτ
    refine ⟨N ∘ g, ae_of_ae_map hg.aemeasurable hN, ?_⟩
    rw [← isDeterminantal_map_iff (hdet.measurable.comp hg),
      ← Measure.map_map hdet.measurable hg]
    exact hdet.map
  · exact (ae_map_iff hg.aemeasurable
      (hA ContinuousMap.measurableSet_isStrictlyOrdered)).2 h.ae_isStrictlyOrdered
  · obtain ⟨N, hN, hdet⟩ := h.exists_isDeterminantal m τ hτ
    -- The point measure is a measurable function of the curves, almost surely locally finite.
    let F (x : Ω') : Measure (Fin m × ℝ) :=
      Measure.sum fun p : Fin m × ℕ ↦ Measure.dirac (p.1, A x (p.2, τ p.1))
    have hF : Measurable F := MeasureTheory.measurable_sum_dirac.comp <| Measurable.of_eval fun p ↦
      measurable_const.prodMk ((ContinuousMap.measurable_eval _).comp hA)
    have hfin : ∀ᵐ x ∂P.map g, F x ∈ range (PointMeasure.toMeasure (S := Fin m × ℝ)) := by
      have hmem (x : Ω') (hx : IsLocallyFiniteMeasure (F x)) : F x ∈ range PointMeasure.toMeasure :=
        ⟨.mk (F x) (.sum fun _ ↦ Measure.isIntegerValued_dirac _), PointMeasure.toMeasure_mk _ _⟩
      refine ((ae_map_iff hg.aemeasurable (hF measurableSet_isLocallyFiniteMeasure)).2 ?_).mono hmem
      filter_upwards [hN] with ω hω
      have : IsLocallyFiniteMeasure (N ω : Measure (Fin m × ℝ)) := inferInstance
      rwa [hω] at this
    obtain ⟨G, hG, hGr, hFG⟩ := hF.aemeasurable.exists_ae_eq_range_subset hfin (range_nonempty _)
    choose N' hN' using fun x ↦ hGr (mem_range_self x)
    have hN'm : Measurable N' := PointMeasure.measurable_iff.2 (by simpa only [hN'] using hG)
    refine ⟨N', hFG.symm.mono fun x hx ↦ (hN' x).trans hx, ?_⟩
    rw [← isDeterminantal_map_iff hN'm, Measure.map_map hN'm hg,
      Measure.map_congr (g := N) ?_]
    · exact hdet.map
    · filter_upwards [hN, ae_of_ae_map hg.aemeasurable hFG] with ω hω hFω
      exact PointMeasure.ext ((hN' _).trans (hFω.symm.trans hω.symm))

end TauCeti
