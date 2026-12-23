/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import TauCeti.Probability.PointProcess.Finite.ConfigLaw
public import TauCeti.Probability.PointProcess.Finite.Gibbs.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Graph
import TauCeti.Probability.PointProcess.Finite.ConfigurationBorel
import TauCeti.Probability.PointProcess.Finite.GNZ
import TauCeti.Probability.PointProcess.Finite.Poisson.Density

/-!
# The finite-volume Gibbs measure and its Georgii–Nguyen–Zessin characterisation

The Gibbs measure `TauCeti.Probability.gibbsLaw μ Λ z β H` on a window `Λ`, with activity `z`,
inverse temperature `β` and energy `H`, is the law `Z⁻¹ z^{n(x)} e^{-β H x}` against the Poisson
reference law `poissonConfigLaw μ Λ`, where `Z = partitionFunction μ Λ z β H`. It is a probability
measure when `0 < Z < ∞`, and the zero measure when `Z = ∞`. When `Z = 0` it is the zero measure
if `H` is measurable and the space has measurable diagonal. At `β = 0`, on a window of finite mass
on which `μ` has no atoms, in a space with measurable diagonal, it is the Poisson law of intensity
`z μ`, for every energy.

Its conditional intensity `gibbsIntensity z β H x ξ` is `z` times the Boltzmann factor of the local
energy of `ξ` in `x`: it is `z e^{-β (H (x ∪ {ξ}) - H x)}` where `H x < ∞`, and `z` where
`H x = ⊤`, by the convention `∞ - ∞ = 0`. At a configuration `x` of nonzero weight and a point
`ξ ∉ x` it is the Papangelou intensity of the weight `z^{n(x)} e^{-β H x}`; elsewhere the two may
differ. For a hereditary measurable energy and a window on which `μ` has no atoms, in a space with
measurable diagonal, the **Georgii–Nguyen–Zessin formula**
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_Λ E[g(ξ, X) gibbsIntensity z β H X ξ] dμ(ξ)`, for all `g ≥ 0`
measurable on every tuple space, holds for the Gibbs measure. For a non-degenerate such energy on
a window of finite mass, the formula characterises the Gibbs measure among the probability
measures on finite configurations: a solution is proportional to the measure with density
`z^{n(x)} e^{-β H x}`, so that `Z` is finite when a solution exists. In a countably separated
space this is a characterisation of the laws of random finite configurations, with jointly
measurable test functions.

## Main definitions

* `TauCeti.Probability.gibbsLaw μ Λ z β H`: the finite-volume Gibbs measure.
* `TauCeti.Probability.gibbsIntensity z β H x ξ`: the conditional intensity.

## Main statements

* `TauCeti.Probability.gibbsLaw_eq_smul`: for `Z ≠ 0` the Gibbs measure is `Z⁻¹` times the measure
  with density `z^{n(x)} e^{-β H x}`.
* `TauCeti.Probability.IsStableEnergy.isProbabilityMeasure_gibbsLaw`: for a non-degenerate stable
  energy and `β ≥ 0` the Gibbs measure on a window of finite mass is a probability measure.
* `TauCeti.Probability.gibbsLaw_zero`: the Poisson case `β = 0`.
* `TauCeti.Probability.coe_gibbsIntensity`: the conditional intensity is `z` times the Boltzmann
  factor of the local energy.
* `TauCeti.Probability.papangelou_gibbsWeight`: at a configuration of nonzero weight and a point
  outside it, the Papangelou intensity of `z^{n(x)} e^{-β H x}` is the conditional intensity.
* `TauCeti.Probability.lintegral_sum_erase_withDensity_gibbsWeight`,
  `TauCeti.Probability.lintegral_sum_erase_gibbsLaw`: the Georgii–Nguyen–Zessin formula for the
  unnormalised and for the normalised Gibbs measure.
* `TauCeti.Probability.eq_gibbsLaw_of_gnz`: a probability measure that satisfies the formula is the
  Gibbs measure.
* `TauCeti.Probability.map_eq_gibbsLaw_iff_gnz`: the characterisation of the law of a random finite
  configuration in a countably separated space.

## References

* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in *Stochastic Geometry*,
  Lecture Notes in Mathematics 2237, Springer, 2019, Definition 5.2, p. 188, Definition 5.4,
  p. 192, and Propositions 5.4 and 5.5, pp. 192–193.

The definitions are adapted from B. Braams, `lean-MSSS`, `MSSS/GibbsPointProcesses/Finite.lean`
(<https://github.com/bjbraams/lean-MSSS>).
-/

public section

noncomputable section

open MeasureTheory Function
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti.Probability

variable {S : Type*}

section Intensity

variable [DecidableEq S] {z : ℝ≥0} {β : ℝ} {H : Finset S → WithTop ℝ} {x : Finset S} {ξ : S}

/-- The conditional intensity `z e^{-β (H (x ∪ {ξ}) - H x)}` of the Gibbs measure with activity
`z`, inverse temperature `β` and energy `H`, at the configuration `x` and the point `ξ`. Where
`H x = ⊤` it is `z`, by the convention `∞ - ∞ = 0`. -/
def gibbsIntensity (z : ℝ≥0) (β : ℝ) (H : Finset S → WithTop ℝ) (x : Finset S) (ξ : S) : ℝ≥0 :=
  if H x = ⊤ then z else z * (gibbsWeight β H (insert ξ x) / gibbsWeight β H x)

/-- The conditional intensity, unfolded. -/
theorem gibbsIntensity_def (z : ℝ≥0) (β : ℝ) (H : Finset S → WithTop ℝ) (x : Finset S) (ξ : S) :
    gibbsIntensity z β H x ξ =
      if H x = ⊤ then z else z * (gibbsWeight β H (insert ξ x) / gibbsWeight β H x) :=
  (rfl)

/-- The conditional intensity is `z` at a configuration of infinite energy. -/
@[simp]
theorem gibbsIntensity_of_eq_top (hx : H x = ⊤) : gibbsIntensity z β H x ξ = z := by
  rw [gibbsIntensity_def, ite_eq_left hx]

/-- The conditional intensity at a configuration of finite energy. -/
theorem gibbsIntensity_of_ne_top (hx : H x ≠ ⊤) :
    gibbsIntensity z β H x ξ = z * (gibbsWeight β H (insert ξ x) / gibbsWeight β H x) := by
  rw [gibbsIntensity_def, ite_eq_right hx]

/-- As a real number, the conditional intensity is `z` times the Boltzmann factor of the local
energy of the point in the configuration. -/
theorem coe_gibbsIntensity (z : ℝ≥0) (β : ℝ) (H : Finset S → WithTop ℝ) (x : Finset S) (ξ : S) :
    (gibbsIntensity z β H x ξ : ℝ) = z * boltzmann β (localEnergy H x ξ) := by
  by_cases hx : H x = ⊤
  · rw [gibbsIntensity_of_eq_top hx, localEnergy_of_eq_top hx, boltzmann_zero_right, mul_one]
  · rw [gibbsIntensity_of_ne_top hx, ← papangelou_boltzmann β hx ξ, papangelou_def]
    simp only [NNReal.coe_mul, NNReal.coe_div, coe_gibbsWeight]

/-- At `β = 0` the conditional intensity is the activity `z`, for every energy. -/
@[simp]
theorem gibbsIntensity_zero (z : ℝ≥0) (H : Finset S → WithTop ℝ) (x : Finset S) (ξ : S) :
    gibbsIntensity z 0 H x ξ = z := by
  rw [← NNReal.coe_inj, coe_gibbsIntensity, boltzmann_zero_left, mul_one]

/-- **The Papangelou intensity of the Gibbs weight** `z^{n(x)} e^{-β H x}` is the conditional
intensity, at every configuration of nonzero weight and every point outside it. -/
theorem papangelou_gibbsWeight (hξ : ξ ∉ x) (hx : z ^ x.card * gibbsWeight β H x ≠ 0) :
    papangelou (fun y ↦ z ^ y.card * gibbsWeight β H y) x ξ = gibbsIntensity z β H x ξ := by
  obtain ⟨hz, hw⟩ := mul_ne_zero_iff.1 hx
  rw [papangelou_def, Finset.card_insert_of_notMem hξ, pow_succ', mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ hz]
  by_cases htop : H x = ⊤
  · -- nonzero weight at infinite energy forces `β = 0`
    obtain rfl : β = 0 := by
      by_contra hβ
      exact hw (gibbsWeight_of_eq_top htop hβ)
    simp
  · rw [gibbsIntensity_of_ne_top htop]

/-- For a hereditary energy, multiplying the weight `z^{n(x)} e^{-β H x}` by the conditional
intensity at a new point gives the weight of the configuration with the point added. -/
theorem IsHereditaryEnergy.gibbsIntensity_mul (hH : IsHereditaryEnergy H) (z : ℝ≥0) (β : ℝ)
    (hξ : ξ ∉ x) : gibbsIntensity z β H x ξ * (z ^ x.card * gibbsWeight β H x) =
      z ^ (insert ξ x).card * gibbsWeight β H (insert ξ x) := by
  by_cases hx : z ^ x.card * gibbsWeight β H x = 0
  · -- a zero weight stays zero when a point is added
    rw [hx, mul_zero, eq_comm, Finset.card_insert_of_notMem hξ, pow_succ, mul_right_comm]
    rcases mul_eq_zero.1 hx with h | h
    · simp [h]
    · simp [(hH.isHereditary_gibbsWeight β).eq_zero_of_subset (Finset.subset_insert ξ x) h]
  · rw [← papangelou_gibbsWeight hξ hx, papangelou_def, div_mul_cancel₀ _ hx]

/-- The conditional intensity of a measurable energy is measurable on every tuple space, as a
function of a point and a tuple. -/
theorem measurable_gibbsIntensity_toConfig [MeasurableSpace S] (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) (n : ℕ) :
    Measurable fun p : S × (Fin n → S) ↦ gibbsIntensity z β H (toConfig p.2) p.1 := by
  have hc : Measurable fun p : S × (Fin n → S) ↦ toConfig p.2 :=
    (measurable_toConfig n).comp measurable_snd
  have hw := measurable_gibbsWeight hH β
  simp_rw [gibbsIntensity_def]
  exact Measurable.ite ((isEnergyMeasurable_iff.1 hH).2.preimage hc) measurable_const
    (measurable_const.mul ((measurable_insert_toConfig hw n).div (hw.comp hc)))

/-- The conditional intensity of a measurable energy at a fixed point is a measurable function of
the configuration. -/
theorem measurable_gibbsIntensity [MeasurableSpace S] (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) (ξ : S) : Measurable fun x ↦ gibbsIntensity z β H x ξ :=
  (measurable_iff_measurable_comp_toConfig _).2 fun n ↦
    (measurable_gibbsIntensity_toConfig hH z β n).comp (measurable_const.prodMk measurable_id)

end Intensity

section Law

variable [MeasurableSpace S] {μ : Measure S} {Λ : Set S} {z : ℝ≥0} {β : ℝ}
  {H : Finset S → WithTop ℝ}

/-- The finite-volume Gibbs measure on the window `Λ` with activity `z`, inverse temperature `β`
and energy `H`: the law with density `Z⁻¹ z^{n(x)} e^{-β H x}` against the Poisson reference law
`poissonConfigLaw μ Λ`, where `Z = partitionFunction μ Λ z β H`. It is a probability measure when
`0 < Z < ∞` and the zero measure when `Z = ∞`. When `Z = 0` it is the zero measure if `H` is
measurable and `S` has measurable diagonal; without these conditions the density need not be
measurable, and the measure can be nonzero although `Z = 0`. -/
def gibbsLaw (μ : Measure S) (Λ : Set S) (z : ℝ≥0) (β : ℝ) (H : Finset S → WithTop ℝ) :
    Measure (Finset S) :=
  configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x

/-- The Gibbs measure, unfolded. -/
theorem gibbsLaw_def (μ : Measure S) (Λ : Set S) (z : ℝ≥0) (β : ℝ) (H : Finset S → WithTop ℝ) :
    gibbsLaw μ Λ z β H = configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x :=
  (rfl)

/-- For a measurable energy on a space with measurable diagonal, the unnormalised density
`z^{n(x)} e^{-β H x}` is measurable. -/
theorem measurable_pow_card_mul_gibbsWeight [MeasurableEq S] (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) : Measurable fun x : Finset S ↦ z ^ x.card * gibbsWeight β H x :=
  (measurable_const.pow measurable_card).mul (measurable_gibbsWeight hH β)

/-- An infinite partition function gives the zero Gibbs measure. -/
@[simp] theorem gibbsLaw_eq_zero_of_partitionFunction_eq_top
    (hZ : partitionFunction μ Λ z β H = ∞) :
    gibbsLaw μ Λ z β H = 0 := by
  rw [partitionFunction_def] at hZ
  rw [gibbsLaw_def]
  exact configLaw_eq_zero_of_lintegral_eq_top hZ

/-- For a measurable energy on a space with measurable diagonal, a zero partition function
gives the zero Gibbs measure. -/
@[simp] theorem gibbsLaw_eq_zero_of_partitionFunction_eq_zero [MeasurableEq S]
    (hH : IsEnergyMeasurable H) (hZ : partitionFunction μ Λ z β H = 0) :
    gibbsLaw μ Λ z β H = 0 := by
  rw [partitionFunction_def] at hZ
  rw [gibbsLaw_def]
  exact configLaw_eq_zero_of_lintegral_eq_zero
    (measurable_pow_card_mul_gibbsWeight hH z β).aemeasurable hZ

/-- For a measurable energy on a space with measurable diagonal, the lower integral against
the Gibbs measure is the weighted Poisson integral divided by the partition function.
The integrand need not be measurable. -/
theorem lintegral_gibbsLaw [MeasurableEq S] (hH : IsEnergyMeasurable H) (f : Finset S → ℝ≥0∞) :
    ∫⁻ x, f x ∂gibbsLaw μ Λ z β H =
      (∫⁻ x, f x * (z ^ x.card * gibbsWeight β H x : ℝ≥0) ∂poissonConfigLaw μ Λ) /
        partitionFunction μ Λ z β H := by
  rw [gibbsLaw_def, partitionFunction_def]
  exact lintegral_configLaw (measurable_pow_card_mul_gibbsWeight hH z β).aemeasurable f

/-- The Gibbs measure is a probability measure when the partition function is neither `0` nor
`∞`. -/
theorem isProbabilityMeasure_gibbsLaw (h0 : partitionFunction μ Λ z β H ≠ 0)
    (htop : partitionFunction μ Λ z β H ≠ ∞) : IsProbabilityMeasure (gibbsLaw μ Λ z β H) := by
  rw [partitionFunction_def] at h0 htop
  rw [gibbsLaw_def]
  exact isProbabilityMeasure_configLaw h0 htop

/-- On a window of finite mass, the Gibbs measure of a non-degenerate stable energy at `β ≥ 0` is
a probability measure. -/
theorem IsStableEnergy.isProbabilityMeasure_gibbsLaw (hst : IsStableEnergy H) (hΛ : μ Λ ≠ ∞)
    (hnd : IsNonDegenerate H) (z : ℝ≥0) (hβ : 0 ≤ β) :
    IsProbabilityMeasure (gibbsLaw μ Λ z β H) :=
  have h := hst.partitionFunction_pos_lt_top μ hΛ hnd z hβ
  TauCeti.Probability.isProbabilityMeasure_gibbsLaw h.1.ne' h.2.ne

/-- When the partition function `Z` is not `0`, the Gibbs measure is `Z⁻¹` times the measure with
density `z^{n(x)} e^{-β H x}` against the Poisson reference law. -/
theorem gibbsLaw_eq_smul (hZ : partitionFunction μ Λ z β H ≠ 0) :
    gibbsLaw μ Λ z β H = (partitionFunction μ Λ z β H)⁻¹ • (poissonConfigLaw μ Λ).withDensity
      fun x ↦ ((z ^ x.card * gibbsWeight β H x : ℝ≥0) : ℝ≥0∞) := by
  rw [← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hZ), gibbsLaw_def, configLaw_def,
    partitionFunction_def]
  simp only [div_eq_mul_inv, mul_comm, Pi.smul_def, smul_eq_mul]

/-- **The Poisson case.** At `β = 0` the Gibbs measure is the Poisson law of intensity `z μ`, for
every energy, on a window of finite mass on which `μ` has no atoms, in a space with measurable
diagonal. -/
theorem gibbsLaw_zero [MeasurableEq S] (μ : Measure S) {Λ : Set S}
    [NullSingletonClass (μ.restrict Λ)] (hΛ : μ Λ ≠ ∞) (z : ℝ≥0) (H : Finset S → WithTop ℝ) :
    gibbsLaw μ Λ z 0 H = poissonConfigLaw (z • μ) Λ := by
  have hz : z • μ = μ.withDensity fun _ ↦ ((z : ℝ≥0) : ℝ≥0∞) := by
    rw [withDensity_const, Measure.coe_nnreal_smul]
  have hρ : ∫⁻ _ in Λ, ((z : ℝ≥0) : ℝ≥0∞) ∂μ ≠ ∞ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hΛ
  -- The Poisson density is a constant `c` times `z^{n(x)}`; it has integral one, so `c Z = 1`.
  set c := ENNReal.ofReal (Real.exp (μ Λ).toReal) *
    ENNReal.expNeg (∫⁻ _ in Λ, ((z : ℝ≥0) : ℝ≥0∞) ∂μ)
  have hd (x : Finset S) : poissonConfigDensity μ Λ (fun _ ↦ z) x =
      c * ((z ^ x.card * gibbsWeight 0 H x : ℝ≥0) : ℝ≥0∞) := by
    simp [poissonConfigDensity_def, c, gibbsWeight_zero_left]
  have h1 := lintegral_poissonConfigDensity_eq_one μ hΛ (by fun_prop) hρ
  simp_rw [hd] at h1
  rw [lintegral_const_mul' _ _ (by finiteness)] at h1
  rw [hz, poissonConfigLaw_withDensity_eq μ hΛ (by fun_prop), gibbsLaw_def, configLaw_def]
  congr with x
  rw [hd, div_eq_mul_inv, ENNReal.eq_inv_of_mul_eq_one_left h1, mul_comm]

/-- **The Georgii–Nguyen–Zessin formula for the unnormalised Gibbs measure**, the measure with
density `z^{n(x)} e^{-β H x}` against the Poisson reference law: for a hereditary measurable energy
and a window `Λ` on which `μ` has no atoms, and for `g` measurable on every tuple space,
`∫ ∑_{ξ ∈ x} g(ξ, x ∖ {ξ}) = ∫_Λ ∫ g(ξ, x) gibbsIntensity z β H x ξ dμ(ξ)`, the inner integrals
being against that measure. -/
theorem lintegral_sum_erase_withDensity_gibbsWeight [DecidableEq S] [MeasurableEq S]
    [NullSingletonClass (μ.restrict Λ)] (hher : IsHereditaryEnergy H) (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ n, Measurable fun p : S × (Fin n → S) ↦ g p.1 (toConfig p.2)) :
    ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂(poissonConfigLaw μ Λ).withDensity
        (fun x ↦ ((z ^ x.card * gibbsWeight β H x : ℝ≥0) : ℝ≥0∞)) =
      ∫⁻ ξ in Λ, ∫⁻ x, g ξ x * gibbsIntensity z β H x ξ ∂(poissonConfigLaw μ Λ).withDensity
        (fun x ↦ ((z ^ x.card * gibbsWeight β H x : ℝ≥0) : ℝ≥0∞)) ∂μ :=
  lintegral_sum_erase_withDensity_poissonConfigLaw μ
    (l := fun x ξ ↦ gibbsIntensity z β H x ξ)
    (fun n ↦ (measurable_gibbsIntensity_toConfig hH z β n).coe_nnreal_ennreal)
    (fun x ξ hξ ↦ by exact_mod_cast hher.gibbsIntensity_mul z β hξ) hg

/-- **The Georgii–Nguyen–Zessin formula for the Gibbs measure.** For a hereditary measurable
energy and a window `Λ` on which `μ` has no atoms, and for `g` measurable on every tuple space,
`∫ ∑_{ξ ∈ x} g(ξ, x ∖ {ξ}) = ∫_Λ ∫ g(ξ, x) gibbsIntensity z β H x ξ dμ(ξ)`, the inner integrals
being against the Gibbs measure. The partition function may be `0` or `∞`. -/
theorem lintegral_sum_erase_gibbsLaw [DecidableEq S] [MeasurableEq S]
    [NullSingletonClass (μ.restrict Λ)] (hher : IsHereditaryEnergy H) (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) {g : S → Finset S → ℝ≥0∞}
    (hg : ∀ n, Measurable fun p : S × (Fin n → S) ↦ g p.1 (toConfig p.2)) :
    ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂gibbsLaw μ Λ z β H =
      ∫⁻ ξ in Λ, ∫⁻ x, g ξ x * gibbsIntensity z β H x ξ ∂gibbsLaw μ Λ z β H ∂μ := by
  by_cases hZ : partitionFunction μ Λ z β H = 0
  · simp [gibbsLaw_eq_zero_of_partitionFunction_eq_zero hH hZ]
  simp_rw [gibbsLaw_eq_smul hZ, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ),
    lintegral_sum_erase_withDensity_gibbsWeight hher hH z β hg]

/-- **The Georgii–Nguyen–Zessin formula characterises the Gibbs measure.** Let `μ` have no atoms
on the window `Λ` of finite mass, in a space with measurable diagonal, and let `H` be a
non-degenerate, hereditary, measurable energy. A probability measure `Q` on finite configurations
with `∫ ∑_{ξ ∈ x} g(ξ, x ∖ {ξ}) dQ = ∫_Λ ∫ g(ξ, x) gibbsIntensity z β H x ξ dQ dμ(ξ)` for every
`g` measurable on every tuple space is the Gibbs measure. -/
theorem eq_gibbsLaw_of_gnz [DecidableEq S] [MeasurableEq S]
    [NullSingletonClass (μ.restrict Λ)] (hΛ : μ Λ ≠ ∞) (hnd : IsNonDegenerate H)
    (hher : IsHereditaryEnergy H) (hH : IsEnergyMeasurable H) {Q : Measure (Finset S)}
    [IsProbabilityMeasure Q]
    (hQ : ∀ g : S → Finset S → ℝ≥0∞,
      (∀ n, Measurable fun p : S × (Fin n → S) ↦ g p.1 (toConfig p.2)) →
        ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂Q =
          ∫⁻ ξ in Λ, ∫⁻ x, g ξ x * gibbsIntensity z β H x ξ ∂Q ∂μ) :
    Q = gibbsLaw μ Λ z β H := by
  have hf := (measurable_pow_card_mul_gibbsWeight hH z β).coe_nnreal_ennreal
  set R := (poissonConfigLaw μ Λ).withDensity fun x ↦
    ((z ^ x.card * gibbsWeight β H x : ℝ≥0) : ℝ≥0∞) with hR
  -- The unnormalised measure `R` satisfies the same formula and has positive finite mass at `∅`.
  have hRempty : R {∅} = gibbsWeight β H ∅ * ENNReal.expNeg (μ Λ) := by
    rw [hR, withDensity_apply _ measurableSet_singleton_empty, lintegral_singleton' hf,
      poissonConfigLaw_singleton_empty]
    simp
  have hR0 : R {∅} ≠ 0 := by
    simp [hRempty, hΛ, isNonDegenerate_iff.1 hnd]
  have hRtop : R {∅} ≠ ∞ := by
    rw [hRempty]
    finiteness
  have hb : ((Q {∅} / R {∅}).toNNReal : ℝ≥0∞) = Q {∅} / R {∅} :=
    ENNReal.coe_toNNReal (ENNReal.div_ne_top (measure_ne_top _ _) hR0)
  have h : (1 : ℝ≥0) • Q = (Q {∅} / R {∅}).toNNReal • R := by
    refine smul_eq_smul_of_gnz (l := fun x ξ ↦ gibbsIntensity z β H x ξ) hQ
      (fun _ hg ↦ lintegral_sum_erase_withDensity_gibbsWeight hher hH z β hg) ?_
    rw [hb, ENNReal.coe_one, one_mul, ENNReal.div_mul_cancel hR0 hRtop]
  rw [one_smul] at h
  -- The factor is the inverse of the partition function, since `Q` has total mass one.
  have hmass : ((Q {∅} / R {∅}).toNNReal : ℝ≥0∞) * partitionFunction μ Λ z β H = 1 := by
    have hZ : partitionFunction μ Λ z β H = R Set.univ := by
      rw [partitionFunction_def, hR, withDensity_apply _ .univ, setLIntegral_univ]
    rw [hZ, ← Measure.coe_nnreal_smul_apply, ← h, measure_univ]
  rw [gibbsLaw_eq_smul (right_ne_zero_of_mul_eq_one hmass),
    ← ENNReal.eq_inv_of_mul_eq_one_left hmass]
  rw [ENNReal.smul_def] at h
  exact h

/-- **The Georgii–Nguyen–Zessin characterisation of the Gibbs measure.** Let `μ` have no atoms on
the window `Λ` of finite mass in a countably separated space, and let `H` be a non-degenerate,
hereditary, measurable energy. A random finite configuration `X` has the law
`gibbsLaw μ Λ z β H` exactly when
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_Λ E[g(ξ, X) gibbsIntensity z β H X ξ] dμ(ξ)` for every measurable
`g ≥ 0`. Stability of the energy is not needed: when the partition function is infinite, neither
side holds. -/
theorem map_eq_gibbsLaw_iff_gnz [DecidableEq S] [MeasurableSpace.CountablySeparated S] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Finset S}
    (hX : AEMeasurable X P) [NullSingletonClass (μ.restrict Λ)] (hΛ : μ Λ ≠ ∞)
    (hnd : IsNonDegenerate H) (hher : IsHereditaryEnergy H) (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) :
    P.map X = gibbsLaw μ Λ z β H ↔
      ∀ g : S → Finset S → ℝ≥0∞, Measurable (uncurry g) →
        ∫⁻ ω, ∑ ξ ∈ X ω, g ξ ((X ω).erase ξ) ∂P =
          ∫⁻ ξ in Λ, ∫⁻ ω, g ξ (X ω) * gibbsIntensity z β H (X ω) ξ ∂P ∂μ := by
  -- both sides of the formula are integrals against the law of `X`
  have hl {g : S → Finset S → ℝ≥0∞} (hg : Measurable (uncurry g)) :
      ∫⁻ ω, ∑ ξ ∈ X ω, g ξ ((X ω).erase ξ) ∂P = ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂P.map X :=
    (lintegral_map' (measurable_sum_erase hg).aemeasurable hX).symm
  have hr {g : S → Finset S → ℝ≥0∞} (hg : Measurable (uncurry g)) (ξ : S) :
      ∫⁻ ω, g ξ (X ω) * gibbsIntensity z β H (X ω) ξ ∂P =
        ∫⁻ x, g ξ x * gibbsIntensity z β H x ξ ∂P.map X :=
    (lintegral_map' (hg.of_uncurry_left.mul
      (measurable_gibbsIntensity hH z β ξ).coe_nnreal_ennreal).aemeasurable hX).symm
  refine ⟨fun h g hg ↦ ?_, fun h ↦ ?_⟩
  · simp_rw [hl hg, hr hg, h]
    exact lintegral_sum_erase_gibbsLaw hher hH z β hg.comp_toConfig_snd
  · have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
    refine eq_gibbsLaw_of_gnz hΛ hnd hher hH fun g hg ↦ ?_
    have hg' := measurable_uncurry_iff_comp_toConfig.2 hg
    simpa only [hl hg', hr hg'] using h g hg'

end Law

end TauCeti.Probability
