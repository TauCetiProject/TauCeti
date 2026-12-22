/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.ExtendedKernel
public import TauCeti.Probability.Determinantal.TracyWidom
public import TauCeti.Probability.LineEnsemble.Ordering
import TauCeti.Probability.Determinantal.Map

/-!
# The Airy line ensemble and its one-point law

A stationary Airy line ensemble is a random continuous family of curves `A₀ > A₁ > ⋯` on `ℝ`,
indexed here by `ℕ` with curve `0` on top, whose points at finitely many times
`τ₀ < ⋯ < τ_(m-1)` form a determinantal point process on `Fin m × ℝ` with the extended Airy kernel
`TauCeti.extendedAiryKernel`. This is a condition on the law of the ensemble
(`TauCeti.IsStationaryAiryLineEnsemble`); the existence of the ensemble is a theorem of Corwin and
Hammond and is not proved here.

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

open MeasureTheory Set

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

/-- The parabolic normalisation `R_i(t) = A_i(t) - t²` of a line ensemble `A`. When `A` is a
stationary Airy line ensemble, `R` is the parabolic Airy line ensemble. -/
def parabolicAiry (A : Ω → C(ℕ × ℝ, ℝ)) (ω : Ω) : C(ℕ × ℝ, ℝ) :=
  A ω - ⟨fun p ↦ p.2 ^ 2, by fun_prop⟩

omit [MeasurableSpace Ω] in
@[simp]
theorem parabolicAiry_apply (A : Ω → C(ℕ × ℝ, ℝ)) (ω : Ω) (p : ℕ × ℝ) :
    parabolicAiry A ω p = A ω p - p.2 ^ 2 := (rfl)

/-- The rate-one normalisation `ℒ_i(t) = 2^{-1/2} (A_i(t) - t²)` of a line ensemble `A`. When `A`
is a stationary Airy line ensemble, `ℒ` is the ensemble of Corwin and Hammond, Theorem 3.1. -/
def rateOneAiry (A : Ω → C(ℕ × ℝ, ℝ)) (ω : Ω) : C(ℕ × ℝ, ℝ) :=
  (√2)⁻¹ • parabolicAiry A ω

omit [MeasurableSpace Ω] in
@[simp]
theorem rateOneAiry_apply (A : Ω → C(ℕ × ℝ, ℝ)) (ω : Ω) (p : ℕ × ℝ) :
    rateOneAiry A ω p = (√2)⁻¹ * (A ω p - p.2 ^ 2) := (rfl)

/-- The parabolic normalisation of a measurable line ensemble is measurable. -/
@[fun_prop]
theorem measurable_parabolicAiry (hA : Measurable A) : Measurable (parabolicAiry A) :=
  (continuous_id.sub continuous_const).measurable.comp hA

/-- The rate-one normalisation of a measurable line ensemble is measurable. -/
@[fun_prop]
theorem measurable_rateOneAiry (hA : Measurable A) : Measurable (rateOneAiry A) :=
  (continuous_const_smul _).measurable.comp (measurable_parabolicAiry hA)

omit [MeasurableSpace Ω] in
/-- The parabolic normalisation is strictly ordered exactly when the ensemble is. -/
@[simp]
theorem isStrictlyOrdered_parabolicAiry_iff {ω : Ω} :
    (parabolicAiry A ω).IsStrictlyOrdered ↔ (A ω).IsStrictlyOrdered := by
  rw [← ContinuousMap.isStrictlyOrdered_smul_add_comp_snd_iff (L := A ω) one_pos
    ⟨fun t ↦ -t ^ 2, by fun_prop⟩]
  congr! 1
  ext p
  simp [sub_eq_add_neg]

omit [MeasurableSpace Ω] in
/-- The rate-one normalisation is strictly ordered exactly when the ensemble is. -/
@[simp]
theorem isStrictlyOrdered_rateOneAiry_iff {ω : Ω} :
    (rateOneAiry A ω).IsStrictlyOrdered ↔ (A ω).IsStrictlyOrdered := by
  rw [← isStrictlyOrdered_parabolicAiry_iff (A := A),
    ← ContinuousMap.isStrictlyOrdered_smul_add_comp_snd_iff (L := parabolicAiry A ω)
      (inv_pos.2 (Real.sqrt_pos.2 two_pos)) 0]
  congr! 1
  ext p
  simp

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
    P {ω | parabolicAiry A ω (0, t) ≤ s} = ENNReal.ofReal (tracyWidomTwo (s + t ^ 2)) := by
  simp only [← hA.measure_le t, parabolicAiry_apply, sub_le_iff_le_add]

/-- **The one-point law of the rate-one Airy line ensemble**: `P(ℒ₀(t) ≤ s) = F₂(√2 s + t²)`. -/
theorem measure_rateOneAiry_le (hA : IsStationaryAiryLineEnsemble P A) (t s : ℝ) :
    P {ω | rateOneAiry A ω (0, t) ≤ s} = ENNReal.ofReal (tracyWidomTwo (√2 * s + t ^ 2)) := by
  simp only [← hA.measure_le t, rateOneAiry_apply, inv_mul_le_iff₀ (Real.sqrt_pos.2 two_pos),
    sub_le_iff_le_add]

/-- **Time shifts of a stationary Airy line ensemble** are stationary Airy line ensembles, since
the extended Airy kernel depends on the times only through their difference. -/
theorem comp_add_right (hA : IsStationaryAiryLineEnsemble P A) (c : ℝ) :
    IsStationaryAiryLineEnsemble P
      fun ω ↦ (A ω).comp ((ContinuousMap.id ℕ).prodMap (.addRight c)) where
  measurable := (ContinuousMap.continuous_precomp _).measurable.comp hA.measurable
  ae_isStrictlyOrdered := hA.ae_isStrictlyOrdered.mono fun _ h ↦ h.comp _ _ strictMono_id
  exists_isDeterminantal m τ hτ := by
    simpa using hA.exists_isDeterminantal m (fun j ↦ τ j + c) (hτ.add_const c)

end IsStationaryAiryLineEnsemble

end TauCeti
