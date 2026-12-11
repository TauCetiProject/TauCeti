/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Integral.Lebesgue.Dirac

/-!
# Full conditionals and the positivity condition

The sites form a type `S` and the state space at site `i` is a measurable space `E i` with a
reference measure `ρ i`; a configuration is `x : ∀ i, E i`, and a law is given by a density
`π : (∀ i, E i) → ℝ≥0`, not necessarily normalized. Following Besag, full conditionals are
computed pointwise from the density:

* `TauCeti.siteNormalizer ρ π i x = ∫⁻ z, π (x with x_i := z) ∂ρ i`;
* `TauCeti.fullConditional ρ π i x y = π (x with x_i := y) / siteNormalizer ρ π i x`,

both in `ℝ≥0∞` and independent of `x i`. Where the normalizer is `0` or `∞` the full conditional
is the junk value of the division. `TauCeti.marginalMass π i a` is the total mass `∑'` of the
configurations with `x i = a`, and
`TauCeti.SatisfiesPositivity π` says that every configuration whose coordinates all have
positive marginal mass has positive mass (Besag, §2, p. 195; Gaetan and Guyon, (2.9), p. 66).

## Main results

* `TauCeti.lintegral_fullConditional`: where the normalizer is nonzero and finite, the full
  conditional is a probability density with respect to `ρ i`.
* `TauCeti.fullConditional_div_fullConditional`: where the normalizer is nonzero and finite,
  ratios of full conditionals are ratios of the density.
* `TauCeti.fullConditional_smul`: full conditionals do not change when the density is multiplied
  by a nonzero constant.
* `TauCeti.satisfiesPositivity_of_ne_zero`: a positive density satisfies the positivity
  condition.
* `TauCeti.mul_eq_mul_of_fullConditional_eq`: two densities with the same full conditional at
  `(i, x)`, the normalizer of the first being nonzero and finite there, are proportional on the
  configurations that differ from `x` only at `i`.
* `TauCeti.apply_update_ne_zero_of_fullConditional_eq`: equal full conditionals on two fibres
  transport nonvanishing density at a common site value, assuming the first normalizer is finite.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010.

The definitions follow `MSSS/Lattice/MarkovField.lean` of https://github.com/bjbraams/lean-MSSS
(`fullConditional`, `marginal`, `SatisfiesPositivity`), recast for densities against a product
of reference measures with values in `ℝ≥0∞`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} {E : S → Type*}

section FullConditional

variable [DecidableEq S] [∀ i, MeasurableSpace (E i)]

/-- The normalizer `∫ π(x with x_i := z) dρ_i(z)` of the full conditional at site `i` and
configuration `x`; it does not depend on `x i`. -/
def siteNormalizer (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0) (i : S) (x : ∀ i, E i) :
    ℝ≥0∞ :=
  ∫⁻ z, (π (Function.update x i z) : ℝ≥0∞) ∂ρ i

/-- The full conditional density `π_i(y ∣ x_{-i}) = π(x with x_i := y) / siteNormalizer ρ π i x`
with respect to `ρ i`. Where the normalizer is `0` or `∞` it is the junk value of the division
in `ℝ≥0∞`. -/
def fullConditional (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0) (i : S) (x : ∀ i, E i)
    (y : E i) : ℝ≥0∞ :=
  π (Function.update x i y) / siteNormalizer ρ π i x

variable {ρ : ∀ i, Measure (E i)} {π π' : (∀ i, E i) → ℝ≥0} {i : S} {x : ∀ i, E i}

theorem siteNormalizer_def (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0) (i : S)
    (x : ∀ i, E i) :
    siteNormalizer ρ π i x = ∫⁻ z, (π (Function.update x i z) : ℝ≥0∞) ∂ρ i :=
  (rfl)

/-- A reference measure `ρ i` is σ-finite as soon as some fibre of the density is measurable,
everywhere positive, and has a finite site normalizer. -/
theorem sigmaFinite_of_siteNormalizer_ne_top
    (hπm : Measurable (fun a ↦ π (Function.update x i a)))
    (hπ : ∀ a, π (Function.update x i a) ≠ 0) (htop : siteNormalizer ρ π i x ≠ ∞) :
    SigmaFinite (ρ i) := by
  set f : E i → ℝ≥0∞ := fun a ↦ π (Function.update x i a)
  have hf : Measurable f := hπm.coe_nnreal_ennreal
  have : IsFiniteMeasure ((ρ i).withDensity f) :=
    isFiniteMeasure_withDensity (by rwa [siteNormalizer_def] at htop)
  have : SigmaFinite (((ρ i).withDensity f).withDensity fun a ↦ (f a)⁻¹) :=
    SigmaFinite.withDensity_of_ne_top' fun a ↦ ENNReal.inv_ne_top.2 (by simpa [f] using hπ a)
  rwa [withDensity_inv_same hf (ae_of_all _ fun a ↦ by simpa [f] using hπ a)
    (ae_of_all _ fun _ ↦ ENNReal.coe_ne_top)] at this

theorem fullConditional_def (ρ : ∀ i, Measure (E i)) (π : (∀ i, E i) → ℝ≥0) (i : S)
    (x : ∀ i, E i) (y : E i) :
    fullConditional ρ π i x y = π (Function.update x i y) / siteNormalizer ρ π i x :=
  (rfl)

/-- The normalizer at site `i` does not depend on the coordinate at `i`. -/
@[simp]
theorem siteNormalizer_update (a : E i) :
    siteNormalizer ρ π i (Function.update x i a) = siteNormalizer ρ π i x := by
  simp [siteNormalizer_def]

/-- The full conditional at site `i` does not depend on the coordinate at `i`. -/
@[simp]
theorem fullConditional_update (a : E i) :
    fullConditional ρ π i (Function.update x i a) = fullConditional ρ π i x := by
  funext y
  simp [fullConditional_def]

/-- With counting measures the normalizer is the sum of `π` over the values at site `i`. -/
theorem siteNormalizer_count [∀ i, MeasurableSingletonClass (E i)] :
    siteNormalizer (fun _ ↦ Measure.count) π i x =
      ∑' z : E i, (π (Function.update x i z) : ℝ≥0∞) :=
  lintegral_count _

/-- With counting measures the normalizer at a configuration of positive mass is nonzero. -/
theorem siteNormalizer_count_ne_zero [∀ i, MeasurableSingletonClass (E i)] (hx : π x ≠ 0) :
    siteNormalizer (fun _ ↦ Measure.count) π i x ≠ 0 := by
  rw [siteNormalizer_count]
  refine ((ENNReal.coe_ne_zero.mpr hx).bot_lt.trans_le ?_).ne'
  simpa only [Function.update_eq_self] using
    le_tsum (fun z : E i ↦ (π (Function.update x i z) : ℝ≥0∞)) (x i)

/-- With counting measures and finite total mass every normalizer is finite. -/
theorem siteNormalizer_count_ne_top (hfin : ∑' y, (π y : ℝ≥0∞) ≠ ∞) :
    siteNormalizer (fun _ ↦ Measure.count) π i x ≠ ∞ := by
  -- without measurable singletons the normalizer is still at most the sum over the fibre
  have hle : siteNormalizer (fun _ ↦ Measure.count) π i x ≤
      ∑' z : E i, (π (Function.update x i z) : ℝ≥0∞) := by
    rw [siteNormalizer_def, Measure.count, lintegral_sum_measure]
    exact tsum_le_tsum fun z ↦ lintegral_dirac_le z _
  exact ne_top_of_le_ne_top hfin (hle.trans (tsum_comp_le_tsum_of_injective
    (Function.update_injective x i) fun y ↦ (π y : ℝ≥0∞)))

/-- Where the normalizer is nonzero and finite, the ratio of two values of the full conditional
is the ratio of the densities: the normalizer cancels. -/
theorem fullConditional_div_fullConditional (h0 : siteNormalizer ρ π i x ≠ 0)
    (htop : siteNormalizer ρ π i x ≠ ∞) (a b : E i) :
    fullConditional ρ π i x a / fullConditional ρ π i x b =
      π (Function.update x i a) / π (Function.update x i b) := by
  simp only [fullConditional_def, div_eq_mul_inv _ (siteNormalizer ρ π i x)]
  exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr htop)
    (ENNReal.inv_ne_top.mpr h0)

/-- On a fibre with a proper normalizer, the logarithm of a ratio of positive full
conditionals is the difference of the logarithms of the two density values. -/
theorem log_fullConditional_div_fullConditional (h0 : siteNormalizer ρ π i x ≠ 0)
    (htop : siteNormalizer ρ π i x ≠ ∞) {y z : E i}
    (hy : π (Function.update x i y) ≠ 0) (hz : π (Function.update x i z) ≠ 0) :
    Real.log ((fullConditional ρ π i x y / fullConditional ρ π i x z).toReal) =
      Real.log (π (Function.update x i y)) - Real.log (π (Function.update x i z)) := by
  rw [fullConditional_div_fullConditional h0 htop, ENNReal.toReal_div,
    ENNReal.coe_toReal, ENNReal.coe_toReal,
    Real.log_div (NNReal.coe_ne_zero.2 hy) (NNReal.coe_ne_zero.2 hz)]

/-- Densities agreeing on two single-site fibres have equal normalizers on those fibres. -/
theorem siteNormalizer_congr {x' : ∀ i, E i}
    (h : ∀ y, π (Function.update x i y) = π' (Function.update x' i y)) :
    siteNormalizer ρ π i x = siteNormalizer ρ π' i x' := by
  simp only [siteNormalizer_def, h]

/-- Densities agreeing on two single-site fibres have equal full conditionals on those fibres,
including at zero or infinite normalizers. -/
theorem fullConditional_congr {x' : ∀ i, E i}
    (h : ∀ y, π (Function.update x i y) = π' (Function.update x' i y)) :
    fullConditional ρ π i x = fullConditional ρ π' i x' := by
  funext y
  rw [fullConditional_def, fullConditional_def, siteNormalizer_congr h, h y]

/-- Where the normalizer is nonzero and finite, the full conditional integrates to `1`. -/
theorem lintegral_fullConditional (h0 : siteNormalizer ρ π i x ≠ 0)
    (htop : siteNormalizer ρ π i x ≠ ∞) :
    ∫⁻ y, fullConditional ρ π i x y ∂ρ i = 1 := by
  simp only [fullConditional_def, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr h0), ← siteNormalizer_def,
    ENNReal.mul_inv_cancel h0 htop]

/-- Where the normalizer is nonzero and finite, the full conditional is the density of a
probability measure with respect to `ρ i`. -/
theorem isProbabilityMeasure_withDensity_fullConditional (h0 : siteNormalizer ρ π i x ≠ 0)
    (htop : siteNormalizer ρ π i x ≠ ∞) :
    IsProbabilityMeasure ((ρ i).withDensity (fullConditional ρ π i x)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_fullConditional h0 htop]⟩

/-- The normalizer of a multiple of the density is the multiple of the normalizer. -/
@[simp]
theorem siteNormalizer_smul (c : ℝ≥0) :
    siteNormalizer ρ (c • π) i x = c * siteNormalizer ρ π i x := by
  simp only [siteNormalizer_def, Pi.smul_apply, smul_eq_mul, ENNReal.coe_mul]
  exact lintegral_const_mul' _ _ ENNReal.coe_ne_top

/-- Full conditionals do not change when the density is multiplied by a nonzero constant. -/
@[simp]
theorem fullConditional_smul {c : ℝ≥0} (hc : c ≠ 0) :
    fullConditional ρ (c • π) i x = fullConditional ρ π i x := by
  funext y
  simp only [fullConditional_def, siteNormalizer_smul, Pi.smul_apply, smul_eq_mul,
    ENNReal.coe_mul]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top

/-- **Equal full conditionals give proportional densities on a fibre.** If `π` and `π'` have the
same full conditional at site `i` and configuration `x`, and the normalizer of `π` there is
nonzero and finite, then `π' (x with x_i := a) * π x = π (x with x_i := a) * π' x` for every
`a`. -/
theorem mul_eq_mul_of_fullConditional_eq (h0 : siteNormalizer ρ π i x ≠ 0)
    (htop : siteNormalizer ρ π i x ≠ ∞) (h : fullConditional ρ π i x = fullConditional ρ π' i x)
    (a : E i) : π' (Function.update x i a) * π x = π (Function.update x i a) * π' x := by
  set Z := siteNormalizer ρ π i x
  set Z' := siteNormalizer ρ π' i x
  have hval (b : E i) : (π (Function.update x i b) : ℝ≥0∞) / Z = π' (Function.update x i b) / Z' :=
    congrFun h b
  -- If `Z'` is `0` or `∞`, every value of `π` on the fibre vanishes, so `Z = 0`.
  have hZ' : Z' ≠ 0 ∧ Z' ≠ ∞ := by
    by_contra hbad
    have hzero (b : E i) : π (Function.update x i b) = 0 := by
      have hfin : (π (Function.update x i b) : ℝ≥0∞) / Z ≠ ∞ :=
        ENNReal.div_ne_top ENNReal.coe_ne_top h0
      rw [hval b] at hfin
      have h' : (π' (Function.update x i b) : ℝ≥0∞) / Z' = 0 := by
        rcases not_and_or.mp hbad with hz | hz <;> push Not at hz
        · rw [hz] at hfin ⊢
          by_contra hne
          exact hfin (ENNReal.div_zero (fun h ↦ hne (by simp [h])))
        · simp [hz]
      rw [← hval b, ENNReal.div_eq_zero_iff] at h'
      exact_mod_cast h'.resolve_right htop
    exact h0 (by simp [Z, siteNormalizer_def, hzero])
  have key (b : E i) :
      (π' (Function.update x i b) : ℝ≥0∞) = π (Function.update x i b) / Z * Z' := by
    rw [hval b, ENNReal.div_mul_cancel hZ'.1 hZ'.2]
  have hx' : (π' x : ℝ≥0∞) = π x / Z * Z' := by
    simpa only [Function.update_eq_self] using key (x i)
  apply ENNReal.coe_injective
  push_cast
  rw [key a, hx']
  simp only [div_eq_mul_inv]
  ring

/-- If `π` on the fibre through `x` and `π'` on the fibre through `x'` have the same full
conditional at site `i`, and the first normalizer is finite, then nonvanishing of `π` at a site
value `y` implies nonvanishing of `π'` at the same site value. -/
theorem apply_update_ne_zero_of_fullConditional_eq {x' : ∀ i, E i}
    (htop : siteNormalizer ρ π i x ≠ ∞)
    (h : fullConditional ρ π i x = fullConditional ρ π' i x') {y : E i}
    (hy : π (Function.update x i y) ≠ 0) : π' (Function.update x' i y) ≠ 0 := by
  have hne : fullConditional ρ π i x y ≠ 0 := by
    simp [fullConditional_def, ENNReal.div_eq_zero_iff, hy, htop]
  rw [h] at hne
  intro h0
  simp [fullConditional_def, h0] at hne

end FullConditional

section Positivity

/-- The marginal mass `π(x_i = a) = ∑' x with x i = a, π x` of a law. -/
def marginalMass (π : (∀ i, E i) → ℝ≥0) (i : S) (a : E i) : ℝ≥0∞ :=
  ∑' x : {x : ∀ i, E i // x i = a}, (π x : ℝ≥0∞)

/-- The **positivity condition**: every configuration whose coordinates all have positive
marginal mass has positive mass, that is, the support of `π` is the product of the supports of
its marginals. -/
def SatisfiesPositivity (π : (∀ i, E i) → ℝ≥0) : Prop :=
  ∀ x, (∀ i, marginalMass π i (x i) ≠ 0) → π x ≠ 0

variable {π : (∀ i, E i) → ℝ≥0}

theorem marginalMass_def (π : (∀ i, E i) → ℝ≥0) (i : S) (a : E i) :
    marginalMass π i a = ∑' x : {x : ∀ i, E i // x i = a}, (π x : ℝ≥0∞) :=
  (rfl)

theorem satisfiesPositivity_iff :
    SatisfiesPositivity π ↔ ∀ x, (∀ i, marginalMass π i (x i) ≠ 0) → π x ≠ 0 :=
  Iff.rfl

/-- The mass of a configuration is at most the marginal mass of each of its coordinates. -/
theorem coe_le_marginalMass (x : ∀ i, E i) (i : S) : (π x : ℝ≥0∞) ≤ marginalMass π i (x i) :=
  le_tsum (fun y : {y : ∀ i, E i // y i = x i} ↦ (π y : ℝ≥0∞)) ⟨x, rfl⟩

/-- A configuration of positive mass has coordinates of positive marginal mass. -/
theorem marginalMass_ne_zero {x : ∀ i, E i} (hx : π x ≠ 0) (i : S) :
    marginalMass π i (x i) ≠ 0 :=
  ((ENNReal.coe_ne_zero.mpr hx).bot_lt.trans_le (coe_le_marginalMass x i)).ne'

/-- The marginal mass `π(x_i = a)` vanishes exactly when every configuration `x` with
`x i = a` has mass zero. -/
theorem marginalMass_eq_zero_iff {i : S} {a : E i} :
    marginalMass π i a = 0 ↔ ∀ x : ∀ i, E i, x i = a → π x = 0 := by
  simp [marginalMass_def]

/-- A configuration with a coordinate of zero marginal mass has mass zero. -/
theorem eq_zero_of_marginalMass_eq_zero {x : ∀ i, E i} {i : S}
    (hx : marginalMass π i (x i) = 0) : π x = 0 :=
  marginalMass_eq_zero_iff.1 hx x rfl

/-- Under the positivity condition, a configuration whose coordinates are each taken from a
configuration of positive mass has positive mass. -/
theorem SatisfiesPositivity.ne_zero (hpos : SatisfiesPositivity π) {x : ∀ i, E i}
    (hx : ∀ i, ∃ y : ∀ i, E i, π y ≠ 0 ∧ y i = x i) : π x ≠ 0 :=
  hpos x fun i ↦ by
    obtain ⟨y, hy, hyi⟩ := hx i
    exact hyi ▸ marginalMass_ne_zero hy i

/-- Under the positivity condition, mixing coordinates of two configurations of positive
mass gives a configuration of positive mass. -/
theorem SatisfiesPositivity.ne_zero_of_forall_eq_or_eq (hpos : SatisfiesPositivity π)
    {x y z : ∀ i, E i} (hx : π x ≠ 0) (hy : π y ≠ 0)
    (hz : ∀ i, z i = x i ∨ z i = y i) : π z ≠ 0 := by
  refine hpos.ne_zero fun i ↦ ?_
  rcases hz i with hi | hi
  · exact ⟨x, hx, hi.symm⟩
  · exact ⟨y, hy, hi.symm⟩

/-- A positive density satisfies the positivity condition. -/
theorem satisfiesPositivity_of_ne_zero (hπ : ∀ x, π x ≠ 0) : SatisfiesPositivity π :=
  fun x _ ↦ hπ x

end Positivity

end TauCeti
