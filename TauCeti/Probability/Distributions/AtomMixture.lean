/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.Distributions.Dirac

/-!
# Mixtures with one atom

This file develops the real distribution formulas for `MeasureTheory.Measure.atomMixture`, whose
generic measure and integration API is in `TauCeti.MeasureTheory.Measure.AtomMixture`. For a
probability measure, the results compute the cdf, mean, variance, moment-generating function, and
characteristic function. They also compute the quantile: above the mixture's cdf at the atom, or
when the atom is not to the right of the result, it is the base quantile at the level obtained by
removing and rescaling the added weight, and when the base law has no mass below the atom, it stays
at the atom through the combined mass there. The upper quantile is likewise a base upper quantile
when the atom is not to the left of it. These
formulas allow atomic and continuous parts to be handled without pretending that the whole
mixture has a density.

The formulas live in `MeasureTheory.Measure` and support dot notation on the base measure,
for example `μ.cdf_atomMixture` and `μ.mgf_id_atomMixture`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal unitInterval

namespace MeasureTheory.Measure

/-! ### Distribution and moment formulas -/

/-- The cdf of an atom mixture is the corresponding convex combination of the step cdf and the
cdf of the original law. -/
theorem cdf_atomMixture (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (w : unitInterval) (x : ℝ) :
    cdf (μ.atomMixture c w) x =
      (w : ℝ) * (if c ≤ x then 1 else 0) + (1 - (w : ℝ)) * cdf μ x := by
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, Measure.atomMixture_apply _ _ _
    measurableSet_Iic]
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
  rw [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (unitInterval.nonneg w),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (unitInterval.le_one w))]
  · split_ifs <;> simp
  all_goals finiteness

/-- The cdf at the added atom is the combined mass of the new atom and the base law's atom there,
provided the base law has no mass below that point. -/
theorem cdf_atomMixture_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (hμ : μ (Iio c) = 0) (w : unitInterval) :
    cdf (μ.atomMixture c w) c =
      (w : ℝ) + (1 - (w : ℝ)) * μ.real {c} := by
  have hμreal : μ.real (Iio c) = 0 := by simp [Measure.real, hμ]
  rw [cdf_atomMixture, ite_eq_left le_rfl, mul_one, cdf_eq_real, ← Iio_union_right,
    measureReal_union (s₁ := Iio c) (s₂ := {c}) (by simp)
      (measurableSet_singleton c),
    hμreal, zero_add]

/-- If the base law has no mass below the added atom, the cdf of the atom mixture vanishes strictly
below the atom. -/
theorem cdf_atomMixture_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (hμ : μ (Iio c) = 0) (w : unitInterval) {x : ℝ} (hx : x < c) :
    cdf (μ.atomMixture c w) x = 0 := by
  rw [cdf_atomMixture, ite_eq_right hx.not_ge, cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ hμ hx]
  simp

/-- The mean of an atom mixture is the convex combination of the component means. -/
theorem integral_id_atomMixture (μ : Measure ℝ) (c : ℝ) (w : unitInterval)
    (hμ : Integrable id μ) :
    ∫ x, x ∂μ.atomMixture c w =
      (w : ℝ) * c + (1 - (w : ℝ)) * ∫ x, x ∂μ := by
  simpa only [id_eq, smul_eq_mul] using μ.integral_atomMixture c w id hμ

/-- The second raw moment of an atom mixture is the convex combination of the component second
moments. -/
theorem integral_sq_atomMixture (μ : Measure ℝ) (c : ℝ) (w : unitInterval)
    (hμ : Integrable (fun x => x ^ 2) μ) :
    ∫ x, x ^ 2 ∂μ.atomMixture c w =
      (w : ℝ) * c ^ 2 + (1 - (w : ℝ)) * ∫ x, x ^ 2 ∂μ := by
  simpa only [smul_eq_mul] using μ.integral_atomMixture c w (fun x => x ^ 2) hμ

/-- The variance of an atom mixture is the within-component variance plus the variance caused by
separating the atom from the component mean. -/
theorem variance_id_atomMixture (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    (w : unitInterval) (hμ : MemLp id 2 μ) :
    variance id (μ.atomMixture c w) =
      (1 - (w : ℝ)) * variance id μ +
        (w : ℝ) * (1 - (w : ℝ)) * (c - ∫ x, x ∂μ) ^ 2 := by
  have hdirac : MemLp id 2 (Measure.dirac c) := memLp_dirac (by simp)
  have hmix : MemLp id 2 (μ.atomMixture c w) := by
    rw [Measure.atomMixture_def]
    exact (hdirac.smul_measure (by simp)).add_measure (hμ.smul_measure (by simp))
  rw [variance_eq_sub hmix, variance_eq_sub hμ]
  simp only [Pi.pow_apply, id_eq]
  rw [μ.integral_id_atomMixture _ _ (hμ.integrable one_le_two),
    μ.integral_sq_atomMixture _ _ hμ.integrable_sq]
  ring

private theorem mgf_atomMixture_of_integrable (μ : Measure ℝ) (c : ℝ)
    (w : unitInterval) (t : ℝ)
    (hμ : Integrable (fun x => Real.exp (t * x)) μ) :
    mgf id (μ.atomMixture c w) t =
      (w : ℝ) * Real.exp (t * c) + (1 - (w : ℝ)) * mgf id μ t := by
  simpa [mgf] using μ.integral_atomMixture c w (fun x => Real.exp (t * x)) hμ

/-- The exact exponential-integrability domain of an atom mixture.  A pure atom has every
exponential moment; otherwise the domain is that of the base component. -/
theorem integrableExpSet_id_atomMixture (μ : Measure ℝ) (c : ℝ) (w : unitInterval) :
    integrableExpSet id (μ.atomMixture c w) =
      if w = 1 then Set.univ else integrableExpSet id μ := by
  by_cases hw : w = 1
  · subst w
    ext t
    simp only [Measure.atomMixture_one, integrableExpSet, Set.mem_ofPred_eq]
    exact iff_true_intro (integrable_dirac (by finiteness))
  · simp only [hw, ↓reduceIte]
    ext t
    exact μ.integrable_atomMixture_iff c hw

/-- The moment-generating function of an atom mixture is the convex combination of the component
moment-generating functions throughout the mixture's exact exponential-integrability domain. -/
theorem mgf_id_atomMixture (μ : Measure ℝ) (c : ℝ) (w : unitInterval) (t : ℝ)
    (ht : t ∈ integrableExpSet id (μ.atomMixture c w)) :
    mgf id (μ.atomMixture c w) t =
      (w : ℝ) * Real.exp (t * c) + (1 - (w : ℝ)) * mgf id μ t := by
  by_cases hw : w = 1
  · subst w
    simp [mgf, Measure.atomMixture_def]
  · exact μ.mgf_atomMixture_of_integrable c w t
      ((μ.integrable_atomMixture_iff c hw).mp ht)

/-- The cumulant-generating function of an atom mixture is the logarithm of the weighted sum of
component mgfs, rather than a mixture of their cumulant-generating functions. -/
theorem cgf_id_atomMixture (μ : Measure ℝ) (c : ℝ) (w : unitInterval) (t : ℝ)
    (ht : t ∈ integrableExpSet id (μ.atomMixture c w)) :
    cgf id (μ.atomMixture c w) t =
      Real.log ((w : ℝ) * Real.exp (t * c) + (1 - (w : ℝ)) * mgf id μ t) := by
  rw [cgf, μ.mgf_id_atomMixture c w t ht]

/-- The characteristic function of an atom mixture is the convex combination of the component
characteristic functions. -/
theorem charFun_atomMixture (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ)
    (w : unitInterval) (t : ℝ) :
    charFun (μ.atomMixture c w) t =
      (w : ℝ) * Complex.exp (t * c * Complex.I) +
        (1 - (w : ℝ)) * charFun μ t := by
  have hμ : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) ?_
    filter_upwards with x
    convert le_rfl
    simp [← Complex.ofReal_mul]
  simpa [charFun_apply_real] using
    μ.integral_atomMixture c w (fun x : ℝ => Complex.exp (t * x * Complex.I)) hμ

/-! ### Quantiles -/

section Quantile

open TauCeti.Probability

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ} {w : unitInterval} {u : ℝ}

/-- Up to the combined atom at a lower support boundary, the quantile of an atom mixture is that
boundary point. -/
theorem quantile_atomMixture_eq_atom (hμ : μ (Iio c) = 0)
    (hu : 0 < u)
    (hle : u ≤ (w : ℝ) + (1 - (w : ℝ)) * μ.real {c}) :
    (μ.atomMixture c w).quantile u = c := by
  have hu_one : u ≤ 1 := hle.trans (cdf_atomMixture_atom μ c hμ w ▸ cdf_le_one _ c)
  calc
    (μ.atomMixture c w).quantile u = (dirac c).quantile u :=
      quantile_eq_of_le_cdf_iff _ _ fun x => by
        by_cases hx : c ≤ x
        · rw [TauCeti.Probability.cdf_dirac, ite_eq_left hx]
          constructor
          · exact fun _ => hu_one
          · exact fun _ => hle.trans <| by
              rw [← cdf_atomMixture_atom μ c hμ w]
              exact monotone_cdf _ hx
        · rw [TauCeti.Probability.cdf_dirac, ite_eq_right hx,
            cdf_atomMixture_of_lt μ c hμ w (lt_of_not_ge hx)]
    _ = c := quantile_dirac c hu hu_one

/-- If the base cdf stays below the rescaled level `(u - w) / (1 - w)` strictly to the left of the
added atom, the quantile of the atom mixture at level `u` is the quantile of the base law at the
rescaled level. -/
theorem quantile_atomMixture_of_forall_cdf_lt
    (h : ∀ x < c, cdf μ x < (u - (w : ℝ)) / (1 - (w : ℝ))) :
    (μ.atomMixture c w).quantile u =
      μ.quantile ((u - (w : ℝ)) / (1 - (w : ℝ))) := by
  have hden : 0 < 1 - (w : ℝ) := by
    refine (sub_nonneg.2 (unitInterval.le_one w)).lt_of_ne' fun h0 => ?_
    have := h (c - 1) (by linarith)
    rw [h0, div_zero] at this
    exact this.not_ge (cdf_nonneg μ _)
  refine quantile_eq_of_le_cdf_iff _ _ fun x => ?_
  rw [μ.cdf_atomMixture]
  by_cases hx : c ≤ x
  · rw [ite_eq_left hx, div_le_iff₀ hden]
    constructor <;> intro h <;> linarith
  · have hlt := h x (not_le.1 hx)
    refine iff_of_false (fun hu => ?_) hlt.not_ge
    rw [ite_eq_right hx] at hu
    rw [lt_div_iff₀ hden] at hlt
    linarith [unitInterval.nonneg w]

/-- Above the mixture's cdf at the added atom, remove the added weight and rescale the probability
level to obtain the quantile of the base law. -/
theorem quantile_atomMixture_of_lt (hu : u ≤ 1)
    (hlt : (w : ℝ) + (1 - (w : ℝ)) * cdf μ c < u) :
    (μ.atomMixture c w).quantile u =
      μ.quantile ((u - (w : ℝ)) / (1 - (w : ℝ))) := by
  have hw : w ≠ 1 := by
    rintro rfl
    norm_num at hlt
    exact hlt.not_ge hu
  have hden : 0 < 1 - (w : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hw)
  refine quantile_atomMixture_of_forall_cdf_lt fun x hx =>
    (monotone_cdf μ hx.le).trans_lt ((lt_div_iff₀ hden).2 ?_)
  linarith

/-- Above the added weight, an atom which is not to the right of the base quantile at the rescaled
level `(u - w) / (1 - w)` leaves that quantile: it is the quantile of the atom mixture at level `u`.
For `u > 1`, and for `u = 1` when the base cdf does not reach `1`, both quantiles have the junk
value `0`. -/
theorem quantile_atomMixture_of_le_quantile (hwu : (w : ℝ) < u)
    (hc : c ≤ μ.quantile ((u - (w : ℝ)) / (1 - (w : ℝ)))) :
    (μ.atomMixture c w).quantile u =
      μ.quantile ((u - (w : ℝ)) / (1 - (w : ℝ))) := by
  rcases (unitInterval.le_one w).eq_or_lt with hw | hw
  · rw [quantile_of_one_lt _ (hw ▸ hwu), hw, sub_self, div_zero, quantile_of_nonpos μ le_rfl]
  · refine quantile_atomMixture_of_forall_cdf_lt fun x hx => not_le.1 fun h => ?_
    exact (hx.trans_le hc).not_ge ((quantile_le_iff_of_nonempty μ
      (div_pos (sub_pos.2 hwu) (sub_pos.2 hw)) ⟨x, h⟩).2 h)

/-- Below the level `1 - w`, an atom of weight `w ≠ 1` which is not to the left of the base upper
quantile at the rescaled level `u / (1 - w)` leaves that upper quantile: it is the upper quantile
of the atom mixture at level `u`. For `u < 0`, and for `u = 0` when the base cdf is positive, both
have the junk value `0`. -/
theorem upperQuantile_atomMixture_of_upperQuantile_le (hw : w ≠ 1) (hu : u < 1 - (w : ℝ))
    (hc : μ.upperQuantile (u / (1 - (w : ℝ))) ≤ c) :
    (μ.atomMixture c w).upperQuantile u = μ.upperQuantile (u / (1 - (w : ℝ))) := by
  have hden : 0 < 1 - (w : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hw)
  rw [upperQuantile_def] at hc
  rw [upperQuantile_def, upperQuantile_def]
  set S := {x | u / (1 - (w : ℝ)) < cdf μ x} with hS
  have hmem : ∀ x, x ∈ S ↔ u < (1 - (w : ℝ)) * cdf μ x := fun x => by
    rw [hS, mem_ofPred_eq, div_lt_iff₀ hden, mul_comm]
  have hne : S.Nonempty := nonempty_setOf_lt_cdf μ ((div_lt_one hden).2 hu)
  have hsub : S ⊆ {x | u < cdf (μ.atomMixture c w) x} := fun x hx => by
    rw [mem_ofPred_eq, μ.cdf_atomMixture]
    refine ((hmem x).1 hx).trans_le (le_add_of_nonneg_left (mul_nonneg (unitInterval.nonneg w) ?_))
    split_ifs <;> simp
  by_cases hb : BddBelow S
  · have hle : ∀ x, u < cdf (μ.atomMixture c w) x → sInf S ≤ x := fun x hx => by
      rcases le_or_gt c x with hcx | hcx
      · exact hc.trans hcx
      · rw [μ.cdf_atomMixture, ite_eq_right hcx.not_ge, mul_zero, zero_add] at hx
        exact csInf_le hb ((hmem x).2 hx)
    exact le_antisymm (csInf_le_csInf ⟨_, hle⟩ hne hsub) (le_csInf (hne.mono hsub) hle)
  · rw [Real.sInf_of_not_bddBelow hb, Real.sInf_of_not_bddBelow fun h => hb (h.mono hsub)]

/-- The quantile of an atom mixture at a lower support boundary: it is the boundary point through
the combined atom there and otherwise is the rescaled quantile of the base law. This includes the
pure-atom endpoint `w = 1`. -/
theorem quantile_atomMixture (hμ : μ (Iio c) = 0) (w : unitInterval)
    (hu : u ∈ Ioc 0 1) :
    (μ.atomMixture c w).quantile u =
      if u ≤ (w : ℝ) + (1 - (w : ℝ)) * μ.real {c} then c
      else μ.quantile ((u - (w : ℝ)) / (1 - (w : ℝ))) := by
  split_ifs with h
  · exact quantile_atomMixture_eq_atom hμ hu.1 h
  · have hcdf : cdf μ c = μ.real {c} := by simpa using cdf_atomMixture_atom μ c hμ 0
    exact quantile_atomMixture_of_lt hu.2 (hcdf ▸ lt_of_not_ge h)

end Quantile

end MeasureTheory.Measure
