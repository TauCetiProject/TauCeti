/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Papangelou
public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
public import TauCeti.Probability.PointProcess.Gibbs.LocalEnergy
import TauCeti.Probability.PointProcess.Finite.Normalisability

/-!
# Energies and the partition function of a finite Gibbs point process

An energy is a function `H : Finset S → WithTop ℝ` on finite configurations; the value `⊤`
forbids a configuration. It is *non-degenerate* if `H ∅ < ∞`, *hereditary* if a configuration of
finite energy keeps finite energy when a point is removed, *stable* if `H x ≥ A n(x)` for a
constant `A`, and *measurable* if its finite part and the set where it is infinite are measurable
for the σ-algebra of finite configurations.

At inverse temperature `β` the Boltzmann weight `TauCeti.Probability.gibbsWeight β H x` is
`e^{-β H x}` where `H x < ∞`; where `H x = ⊤` it is `0` for `β ≠ 0` and `1` for `β = 0`, so that at
`β = 0` every configuration has weight `1`. The partition function with activity `z` on a window
`Λ` is `Z = ∫ z^{n(x)} e^{-β H x}` against the Poisson reference law `poissonConfigLaw μ Λ`.

On a space with a measurable diagonal, for a non-degenerate energy with `H x ≥ A n(x)`,
`z ≥ 0`, `β ≥ 0` and a window of finite mass on which `μ` has no atoms,
`e^{-μ(Λ)} e^{-β H ∅} ≤ Z ≤ e^{μ(Λ)(z e^{-β A} - 1)}`, so `0 < Z < ∞`. The lower bound is the
contribution of the empty configuration, and the upper bound is the Poisson series of
`(z e^{-β A})^{n(x)}`; no measurability of `H` is needed for either. At `β = 0`,
`Z = e^{(z - 1) μ(Λ)}` on such a window.

## Main definitions

* `TauCeti.Probability.IsNonDegenerate`, `TauCeti.Probability.IsHereditaryEnergy`,
  `TauCeti.Probability.IsStableEnergy`, `TauCeti.Probability.IsEnergyMeasurable`: properties of
  an energy.
* `TauCeti.Probability.gibbsWeight β H x`: the Boltzmann weight `e^{-β H x}`.
* `TauCeti.Probability.partitionFunction μ Λ z β H`: the partition function.

## Main statements

* `TauCeti.Probability.coe_gibbsWeight`: as a real number, the weight is the Boltzmann factor
  `TauCeti.Probability.boltzmann β (H x)`; and
  `TauCeti.Probability.coe_gibbsWeight_mul_gibbsWeight`: a product of two weights is the
  Boltzmann factor of the sum of the energies.
* `TauCeti.Probability.IsHereditaryEnergy.ne_top_of_subset`: a hereditary energy is finite on the
  subconfigurations of a configuration of finite energy; and
  `TauCeti.Probability.IsHereditaryEnergy.add_localEnergy`: for a hereditary energy,
  `H x + localEnergy H x ξ = H (x ∪ {ξ})` also where `H x = ⊤`.
* `TauCeti.Probability.measurable_gibbsWeight`: the weight of a measurable energy is measurable.
* `TauCeti.Probability.gibbsWeight_le_pow`: for `β ≥ 0` the weight of a configuration with
  `H x ≥ A n(x)` is at most `(e^{-β A})^{n(x)}`.
* `TauCeti.Probability.ofReal_exp_le_partitionFunction`,
  `TauCeti.Probability.partitionFunction_le`: the lower and the upper bound.
* `TauCeti.Probability.partitionFunction_pos_lt_top`: the bounds
  `e^{-μ(Λ)} e^{-β H ∅} ≤ Z ≤ e^{μ(Λ)(z e^{-β A} - 1)}`, and `0 < Z < ∞`.
* `TauCeti.Probability.IsStableEnergy.partitionFunction_ne_top`: `Z < ∞` for a stable energy and
  `β ≥ 0`, on every window.
* `TauCeti.Probability.partitionFunction_zero`: at `β = 0`, `Z = e^{(z - 1) μ(Λ)}`.

## References

* David Dereudre, *Introduction to the theory of Gibbs point processes*, in *Stochastic
  Geometry*, Lecture Notes in Mathematics 2237, Springer, 2019, Definitions 5.1 and 5.2,
  pp. 185 and 188, and p. 188.

The definitions and the finiteness of the partition function are adapted from B. Braams,
`lean-MSSS`, `MSSS/GibbsPointProcesses/Finite.lean` (<https://github.com/bjbraams/lean-MSSS>;
`gibbsWeight`, `partitionFunction`, `IsNonDegenerate`, `IsHereditaryEnergy`, `IsStableEnergy`,
`IsEnergyMeasurable`, `partitionFunction_pos_lt_top`), recast for a general intensity measure and
`ℝ≥0`-valued weights.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti.Probability

variable {S : Type*}

/-- An energy is non-degenerate when the empty configuration has finite energy. -/
def IsNonDegenerate (H : Finset S → WithTop ℝ) : Prop := H ∅ ≠ ⊤

/-- Non-degeneracy, unfolded. -/
theorem isNonDegenerate_iff {H : Finset S → WithTop ℝ} : IsNonDegenerate H ↔ H ∅ ≠ ⊤ :=
  Iff.rfl

open Classical in
/-- An energy is hereditary when removing a point from a configuration of finite energy leaves a
configuration of finite energy. -/
def IsHereditaryEnergy (H : Finset S → WithTop ℝ) : Prop :=
  ∀ x ξ, H x ≠ ⊤ → H (x.erase ξ) ≠ ⊤

/-- Heredity, unfolded. -/
theorem isHereditaryEnergy_iff [DecidableEq S] {H : Finset S → WithTop ℝ} :
    IsHereditaryEnergy H ↔ ∀ x ξ, H x ≠ ⊤ → H (x.erase ξ) ≠ ⊤ := by
  unfold IsHereditaryEnergy
  congr!

/-- An energy is stable when `H x ≥ A n(x)` for a constant `A` and every configuration `x`. -/
def IsStableEnergy (H : Finset S → WithTop ℝ) : Prop :=
  ∃ A : ℝ, ∀ x, ((A * x.card : ℝ) : WithTop ℝ) ≤ H x

/-- Stability, unfolded. -/
theorem isStableEnergy_iff {H : Finset S → WithTop ℝ} :
    IsStableEnergy H ↔ ∃ A : ℝ, ∀ x, ((A * x.card : ℝ) : WithTop ℝ) ≤ H x :=
  Iff.rfl

variable [MeasurableSpace S]

/-- An energy is measurable when its finite part and the set where it is infinite are measurable
for the σ-algebra of finite configurations. -/
def IsEnergyMeasurable (H : Finset S → WithTop ℝ) : Prop :=
  Measurable (fun x ↦ (H x).untopD 0) ∧ MeasurableSet {x | H x = ⊤}

/-- Measurability of an energy, unfolded. -/
theorem isEnergyMeasurable_iff {H : Finset S → WithTop ℝ} :
    IsEnergyMeasurable H ↔ Measurable (fun x ↦ (H x).untopD 0) ∧ MeasurableSet {x | H x = ⊤} :=
  Iff.rfl

omit [MeasurableSpace S] in
/-- The Boltzmann weight `e^{-β H x}`; where `H x = ⊤` it is `0` for `β ≠ 0` and `1` for
`β = 0`. -/
def gibbsWeight (β : ℝ) (H : Finset S → WithTop ℝ) (x : Finset S) : ℝ≥0 :=
  if h : H x = ⊤ then (if β = 0 then 1 else 0) else Real.toNNReal (Real.exp (-β * (H x).untop h))

omit [MeasurableSpace S] in
/-- The Boltzmann weight, unfolded. -/
theorem gibbsWeight_def (β : ℝ) (H : Finset S → WithTop ℝ) (x : Finset S) :
    gibbsWeight β H x =
      if h : H x = ⊤ then (if β = 0 then 1 else 0)
      else Real.toNNReal (Real.exp (-β * (H x).untop h)) :=
  (rfl)

omit [MeasurableSpace S] in
/-- As a real number, the Boltzmann weight is the Boltzmann factor `boltzmann β (H x)`. -/
theorem coe_gibbsWeight (β : ℝ) (H : Finset S → WithTop ℝ) (x : Finset S) :
    (gibbsWeight β H x : ℝ) = boltzmann β (H x) := by
  rw [gibbsWeight_def, boltzmann_def]
  split_ifs <;> simp [Real.coe_toNNReal _ (Real.exp_pos _).le]

omit [MeasurableSpace S] in
/-- As a real number, the product of the Boltzmann weights of two configurations is the
Boltzmann factor of the sum of their energies. -/
theorem coe_gibbsWeight_mul_gibbsWeight (β : ℝ) (H : Finset S → WithTop ℝ) (x y : Finset S) :
    ((gibbsWeight β H x * gibbsWeight β H y : ℝ≥0) : ℝ) = boltzmann β (H x + H y) := by
  rw [NNReal.coe_mul, coe_gibbsWeight, coe_gibbsWeight, boltzmann_add]

omit [MeasurableSpace S] in
/-- At `β = 0` every configuration has weight `1`, also where the energy is infinite. -/
@[simp]
theorem gibbsWeight_zero_left (H : Finset S → WithTop ℝ) (x : Finset S) :
    gibbsWeight 0 H x = 1 := by
  rw [← NNReal.coe_eq_one, coe_gibbsWeight, boltzmann_zero_left]

omit [MeasurableSpace S] in
/-- Where the energy is finite, the weight is `e^{-β H x}`. -/
theorem gibbsWeight_of_ne_top {β : ℝ} {H : Finset S → WithTop ℝ} {x : Finset S} (h : H x ≠ ⊤) :
    gibbsWeight β H x = Real.toNNReal (Real.exp (-β * (H x).untop h)) := by
  simp [gibbsWeight_def, h]

omit [MeasurableSpace S] in
/-- Where the energy is infinite, the weight is `0` for `β ≠ 0`. -/
theorem gibbsWeight_of_eq_top {β : ℝ} {H : Finset S → WithTop ℝ} {x : Finset S} (h : H x = ⊤)
    (hβ : β ≠ 0) : gibbsWeight β H x = 0 := by
  rw [← NNReal.coe_eq_zero, coe_gibbsWeight, h, boltzmann_top_of_ne_zero hβ]

omit [MeasurableSpace S] in
/-- A configuration of finite energy has positive Boltzmann weight. -/
theorem gibbsWeight_pos_of_ne_top {β : ℝ} {H : Finset S → WithTop ℝ} {x : Finset S}
    (h : H x ≠ ⊤) : 0 < gibbsWeight β H x := by
  rw [gibbsWeight_of_ne_top h, Real.toNNReal_pos]
  exact Real.exp_pos _

omit [MeasurableSpace S] in
/-- The Boltzmann weight vanishes exactly at infinite energy and nonzero inverse temperature. -/
@[simp]
theorem gibbsWeight_eq_zero_iff {β : ℝ} {H : Finset S → WithTop ℝ} {x : Finset S} :
    gibbsWeight β H x = 0 ↔ H x = ⊤ ∧ β ≠ 0 := by
  rw [← NNReal.coe_eq_zero, coe_gibbsWeight, boltzmann_eq_zero_iff, and_comm]

omit [MeasurableSpace S] in
/-- A hereditary energy is finite on every subconfiguration of a configuration of finite
energy. -/
theorem IsHereditaryEnergy.ne_top_of_subset {H : Finset S → WithTop ℝ}
    (hH : IsHereditaryEnergy H) {x y : Finset S} (hyx : y ⊆ x) (hx : H x ≠ ⊤) : H y ≠ ⊤ := by
  classical
  rw [← Finset.sdiff_sdiff_eq_self hyx]
  induction x \ y using Finset.induction_on with
  | empty => rwa [Finset.sdiff_empty]
  | insert ξ s _ ih =>
    rw [Finset.sdiff_insert]
    exact isHereditaryEnergy_iff.mp hH _ ξ ih

omit [MeasurableSpace S] in
/-- The Boltzmann weight of a hereditary energy is hereditary at every inverse temperature. -/
theorem IsHereditaryEnergy.isHereditary_gibbsWeight {H : Finset S → WithTop ℝ}
    (hH : IsHereditaryEnergy H) (β : ℝ) : IsHereditary (gibbsWeight β H) := by
  refine isHereditary_def.mpr fun x y hyx hx hzero ↦ ?_
  obtain ⟨hy, hβ⟩ := gibbsWeight_eq_zero_iff.mp hzero
  exact hH.ne_top_of_subset hyx (fun htop ↦ hx (gibbsWeight_of_eq_top htop hβ)) hy

omit [MeasurableSpace S] in
/-- For a hereditary energy, adding the local energy of a point to the energy of a configuration
gives the energy of the configuration with the point added, also where the energy is infinite. -/
theorem IsHereditaryEnergy.add_localEnergy [DecidableEq S] {H : Finset S → WithTop ℝ}
    (hH : IsHereditaryEnergy H) (x : Finset S) (ξ : S) :
    H x + localEnergy H x ξ = H (insert ξ x) := by
  by_cases hx : H x = ⊤
  · rw [hx, WithTop.top_add, eq_comm]
    by_contra h
    exact hH.ne_top_of_subset (Finset.subset_insert ξ x) h hx
  · exact TauCeti.Probability.add_localEnergy hx ξ

omit [MeasurableSpace S] in
/-- The weight of a finite energy value `a` is `e^{-β a}`. -/
@[simp]
theorem gibbsWeight_of_eq_coe {β : ℝ} {H : Finset S → WithTop ℝ} {x : Finset S} {a : ℝ}
    (h : H x = a) : gibbsWeight β H x = Real.toNNReal (Real.exp (-β * a)) := by
  rw [← NNReal.coe_inj, coe_gibbsWeight, h, boltzmann_coe, Real.coe_toNNReal _ (Real.exp_pos _).le]

omit [MeasurableSpace S] in
/-- At finite energy and nonzero activity, the logarithm of the weight `z^{n(x)} e^{-β H x}` is
`n(x) log z - β H x`. -/
theorem log_pow_card_mul_gibbsWeight {z : ℝ≥0} (hz : z ≠ 0) (β : ℝ) {H : Finset S → WithTop ℝ}
    {x : Finset S} (hx : H x ≠ ⊤) :
    Real.log (z ^ x.card * gibbsWeight β H x : ℝ≥0) =
      x.card * Real.log z - β * (H x).untopD 0 := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hx
  have hz' : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  rw [NNReal.coe_mul, coe_gibbsWeight, NNReal.coe_pow, ← ha, boltzmann_coe, WithTop.untopD_coe,
    Real.log_mul (pow_ne_zero _ hz') (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  ring

/-- The weight of a measurable energy is a measurable function of the configuration. -/
theorem measurable_gibbsWeight {H : Finset S → WithTop ℝ} (hH : IsEnergyMeasurable H) (β : ℝ) :
    Measurable (gibbsWeight β H) := by
  have heq : gibbsWeight β H = fun x ↦
      if H x = ⊤ then (if β = 0 then 1 else 0)
      else Real.toNNReal (Real.exp (-β * (H x).untopD 0)) := by
    funext x
    by_cases h : H x = ⊤
    · simp [gibbsWeight_def, h]
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h
      simp [← ha]
  rw [heq]
  exact Measurable.ite hH.2 measurable_const
    (Real.measurable_exp.comp (measurable_const.mul hH.1)).real_toNNReal

omit [MeasurableSpace S] in
/-- For `β ≥ 0`, the weight of a configuration with `H x ≥ A n(x)` is at most
`(e^{-β A})^{n(x)}`. -/
theorem gibbsWeight_le_pow {β : ℝ} (hβ : 0 ≤ β) {H : Finset S → WithTop ℝ} {A : ℝ}
    {x : Finset S} (hA : ((A * x.card : ℝ) : WithTop ℝ) ≤ H x) :
    gibbsWeight β H x ≤ Real.toNNReal (Real.exp (-β * A)) ^ x.card := by
  by_cases h : H x = ⊤
  · rcases eq_or_ne β 0 with rfl | hβ0
    · simp
    · simp [gibbsWeight_of_eq_top h hβ0]
  · rw [gibbsWeight_of_ne_top h, ← Real.toNNReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    refine Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 ?_)
    have hle : A * x.card ≤ (H x).untop h := (WithTop.le_untop_iff h).2 hA
    nlinarith

/-- The partition function `Z = ∫ z^{n(x)} e^{-β H x}` against the Poisson reference law with
intensity `μ` on the window `Λ`. -/
def partitionFunction (μ : Measure S) (Λ : Set S) (z : ℝ≥0) (β : ℝ)
    (H : Finset S → WithTop ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ((z ^ x.card * gibbsWeight β H x : ℝ≥0) : ℝ≥0∞) ∂poissonConfigLaw μ Λ

/-- The partition function, unfolded. -/
theorem partitionFunction_def (μ : Measure S) (Λ : Set S) (z : ℝ≥0) (β : ℝ)
    (H : Finset S → WithTop ℝ) :
    partitionFunction μ Λ z β H =
      ∫⁻ x, ((z ^ x.card * gibbsWeight β H x : ℝ≥0) : ℝ≥0∞) ∂poissonConfigLaw μ Λ :=
  (rfl)

/-- The empty configuration contributes `e^{-μ(Λ)} e^{-β H ∅}` to the partition function of a
non-degenerate energy on a window of finite mass. -/
theorem ofReal_exp_le_partitionFunction (μ : Measure S) {Λ : Set S} (hΛ : μ Λ ≠ ∞)
    {H : Finset S → WithTop ℝ} (hnd : IsNonDegenerate H) (z : ℝ≥0) (β : ℝ) :
    ENNReal.ofReal (Real.exp (-(μ Λ).toReal - β * (H ∅).untopD 0)) ≤
      partitionFunction μ Λ z β H := by
  refine le_trans (le_of_eq ?_) (apply_empty_mul_expNeg_le_lintegral_poissonConfigLaw μ Λ _)
  lift μ Λ to ℝ≥0 using hΛ with r
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hnd
  rw [Finset.card_empty, pow_zero, one_mul, gibbsWeight_of_eq_coe ha.symm, ENNReal.expNeg_coe, ← ha,
    WithTop.untopD_coe, ENNReal.coe_toReal, ENNReal.ofNNReal_toNNReal, ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

/-- For an energy with `H x ≥ A n(x)`, `β ≥ 0` and a window on which `μ` has no atoms, the
partition function is at most `e^{μ(Λ)(z e^{-β A} - 1)}`. On a window of infinite mass the
Poisson reference law, hence the partition function, is `0`. -/
theorem partitionFunction_le [MeasurableEq S] (μ : Measure S) {Λ : Set S}
    [NullSingletonClass (μ.restrict Λ)] {H : Finset S → WithTop ℝ} {A : ℝ}
    (hA : ∀ x, ((A * x.card : ℝ) : WithTop ℝ) ≤ H x) (z : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) :
    partitionFunction μ Λ z β H ≤
      ENNReal.ofReal (Real.exp ((μ Λ).toReal * (z * Real.exp (-β * A) - 1))) := by
  rcases eq_or_ne (μ Λ) ∞ with hΛ | hΛ
  · simp [partitionFunction_def, poissonConfigLaw_eq_zero_of_measure_eq_top μ hΛ]
  calc partitionFunction μ Λ z β H
      ≤ ∫⁻ x, ((z * Real.toNNReal (Real.exp (-β * A)) : ℝ≥0) : ℝ≥0∞) ^ x.card
          ∂poissonConfigLaw μ Λ := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, mul_pow]
        gcongr
        exact gibbsWeight_le_pow hβ (hA x)
    _ = _ := by
        rw [lintegral_pow_card_poissonConfigLaw μ hΛ, NNReal.coe_mul,
          Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm ((μ Λ).toReal)]

/-- **Bounds on the partition function.** For a non-degenerate energy with `H x ≥ A n(x)`,
`z ≥ 0`, `β ≥ 0` and a window `Λ` of finite mass on which `μ` has no atoms,
`e^{-μ(Λ)} e^{-β H ∅} ≤ Z ≤ e^{μ(Λ)(z e^{-β A} - 1)}`, so `0 < Z < ∞`. -/
theorem partitionFunction_pos_lt_top [MeasurableEq S] (μ : Measure S) {Λ : Set S}
    [NullSingletonClass (μ.restrict Λ)] (hΛ : μ Λ ≠ ∞) {H : Finset S → WithTop ℝ}
    (hnd : IsNonDegenerate H) {A : ℝ} (hA : ∀ x, ((A * x.card : ℝ) : WithTop ℝ) ≤ H x)
    (z : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) :
    ENNReal.ofReal (Real.exp (-(μ Λ).toReal - β * (H ∅).untopD 0)) ≤
        partitionFunction μ Λ z β H ∧
      partitionFunction μ Λ z β H ≤
        ENNReal.ofReal (Real.exp ((μ Λ).toReal * (z * Real.exp (-β * A) - 1))) ∧
      0 < partitionFunction μ Λ z β H ∧ partitionFunction μ Λ z β H < ∞ := by
  have hlo := ofReal_exp_le_partitionFunction μ hΛ hnd z β
  have hup := partitionFunction_le μ (Λ := Λ) hA z hβ
  exact ⟨hlo, hup, lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) hlo,
    lt_of_le_of_lt hup ENNReal.ofReal_lt_top⟩

/-- A stable energy has a finite partition function on every window at nonnegative inverse
temperature. -/
theorem IsStableEnergy.partitionFunction_ne_top {H : Finset S → WithTop ℝ} (hst : IsStableEnergy H)
    (μ : Measure S) (Λ : Set S) (z : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) :
    partitionFunction μ Λ z β H ≠ ∞ := by
  rcases eq_or_ne (μ Λ) ∞ with hΛ | hΛ
  · simp [partitionFunction_def, poissonConfigLaw_eq_zero_of_measure_eq_top μ hΛ]
  obtain ⟨A, hA⟩ := isStableEnergy_iff.mp hst
  rw [partitionFunction_def, ← poissonConfigLaw_toMeasurable μ Λ]
  refine (lintegral_poissonConfigLaw_lt_top_of_isRuelleStable
    (φ := fun _ ↦ z * Real.toNNReal (Real.exp (-β * A)))
    (measurableSet_toMeasurable μ Λ).nullMeasurableSet ?_ ?_).ne
  · rw [setLIntegral_const, measure_toMeasurable]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hΛ.lt_top
  · refine isRuelleStable_def.mpr ⟨1, fun x _ ↦ ?_⟩
    simp only [one_mul, Finset.prod_const, mul_pow]
    exact mul_le_mul_right (gibbsWeight_le_pow hβ (hA x)) _

/-- A non-degenerate stable energy has a positive, finite partition function on any window of
finite mass at nonnegative inverse temperature. -/
theorem IsStableEnergy.partitionFunction_pos_lt_top
    {H : Finset S → WithTop ℝ} (hst : IsStableEnergy H) (μ : Measure S) {Λ : Set S}
    (hΛ : μ Λ ≠ ∞) (hnd : IsNonDegenerate H)
    (z : ℝ≥0) {β : ℝ} (hβ : 0 ≤ β) :
    0 < partitionFunction μ Λ z β H ∧ partitionFunction μ Λ z β H < ∞ :=
  ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _))
    (ofReal_exp_le_partitionFunction μ hΛ hnd z β), (hst.partitionFunction_ne_top μ Λ z hβ).lt_top⟩

/-- At `β = 0` the partition function is `e^{(z - 1) μ(Λ)}`, for every energy, on a window of
finite mass on which `μ` has no atoms. -/
theorem partitionFunction_zero [MeasurableEq S] (μ : Measure S) {Λ : Set S}
    [NullSingletonClass (μ.restrict Λ)] (hΛ : μ Λ ≠ ∞) (z : ℝ≥0) (H : Finset S → WithTop ℝ) :
    partitionFunction μ Λ z 0 H = ENNReal.ofReal (Real.exp (((z : ℝ) - 1) * (μ Λ).toReal)) := by
  simp only [partitionFunction_def, gibbsWeight_zero_left, mul_one, ENNReal.coe_pow]
  exact lintegral_pow_card_poissonConfigLaw μ hΛ z

end TauCeti.Probability
