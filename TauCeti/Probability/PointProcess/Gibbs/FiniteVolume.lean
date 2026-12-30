/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.ConfigLaw
public import TauCeti.Probability.PointProcess.Finite.Gibbs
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
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_Λ E[g(ξ, X) gibbsIntensity z β H X ξ] dμ(ξ)`, for all measurable
`g ≥ 0`, holds for the Gibbs measure. If moreover the energy is non-degenerate and the window has
finite mass, the formula characterises the Gibbs measure among the probability measures on finite
configurations: a solution is proportional to the measure with density `z^{n(x)} e^{-β H x}`, so
that `Z` is finite when a solution exists.

## Main definitions

* `TauCeti.Probability.gibbsLaw μ Λ z β H`: the finite-volume Gibbs measure.
* `TauCeti.Probability.gibbsIntensity z β H x ξ`: the conditional intensity.

## Main statements

* `TauCeti.Probability.IsStableEnergy.isProbabilityMeasure_gibbsLaw`: for a non-degenerate stable
  energy and `β ≥ 0` the Gibbs measure on a window of finite mass is a probability measure.
* `TauCeti.Probability.gibbsLaw_zero`: the Poisson case `β = 0`.
* `TauCeti.Probability.coe_gibbsIntensity`: the conditional intensity is `z` times the Boltzmann
  factor of the local energy.
* `TauCeti.Probability.papangelou_gibbsWeight`: at a configuration of nonzero weight and a point
  outside it, the Papangelou intensity of `z^{n(x)} e^{-β H x}` is the conditional intensity.
* `TauCeti.Probability.lintegral_sum_erase_gibbsLaw`: the Georgii–Nguyen–Zessin formula for the
  Gibbs measure.
* `TauCeti.Probability.eq_gibbsLaw_iff_gnz`: a probability measure on finite configurations is the
  Gibbs measure exactly when it satisfies the formula.
* `TauCeti.Probability.map_eq_gibbsLaw_iff_gnz`: the characterisation of the law of a random finite
  configuration.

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
  rw [← NNReal.coe_inj]
  push_cast
  rw [coe_gibbsIntensity, coe_gibbsWeight, coe_gibbsWeight, ← hH.add_localEnergy x ξ,
    boltzmann_add, Finset.card_insert_of_notMem hξ, pow_succ]
  ring

/-- The conditional intensity of a measurable energy is measurable on every tuple space, as a
function of a point and a tuple. -/
theorem measurable_gibbsIntensity_toConfig [MeasurableSpace S] (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) (n : ℕ) :
    Measurable fun p : S × (Fin n → S) ↦ gibbsIntensity z β H (toConfig p.2) p.1 := by
  have hc : Measurable fun p : S × (Fin n → S) ↦ toConfig p.2 :=
    (measurable_toConfig n).comp measurable_snd
  have hw := measurable_gibbsWeight hH β
  simp_rw [gibbsIntensity_def, ← papangelou_def]
  exact Measurable.ite ((isEnergyMeasurable_iff.1 hH).2.preimage hc) measurable_const
    (measurable_const.mul (measurable_papangelou_toConfig hw n))

/-- The conditional intensity of a measurable energy is jointly measurable in the configuration
and the point. -/
theorem measurable_uncurry_gibbsIntensity [MeasurableSpace S] (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) : Measurable (uncurry (gibbsIntensity z β H)) :=
  have h : Measurable (uncurry fun ξ x ↦ gibbsIntensity z β H x ξ) :=
    measurable_uncurry_iff_comp_toConfig.2 (measurable_gibbsIntensity_toConfig hH z β)
  h.comp measurable_swap

/-- The conditional intensity of a measurable energy at a fixed point is a measurable function of
the configuration. -/
theorem measurable_gibbsIntensity [MeasurableSpace S] (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) (ξ : S) : Measurable fun x ↦ gibbsIntensity z β H x ξ :=
  (measurable_uncurry_gibbsIntensity hH z β).of_uncurry_right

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

/-- **The Poisson case.** At `β = 0` the Gibbs measure is the Poisson law of intensity `z μ`, for
every energy, on a window of finite mass on which `μ` has no atoms, in a space with measurable
diagonal. -/
theorem gibbsLaw_zero [MeasurableEq S] (μ : Measure S) {Λ : Set S}
    [NullSingletonClass (μ.restrict Λ)] (hΛ : μ Λ ≠ ∞) (z : ℝ≥0) (H : Finset S → WithTop ℝ) :
    gibbsLaw μ Λ z 0 H = poissonConfigLaw (z • μ) Λ := by
  have hz : z • μ = μ.withDensity fun _ ↦ ((z : ℝ≥0) : ℝ≥0∞) := by
    rw [withDensity_const, Measure.coe_nnreal_smul]
  rw [hz, ← configLaw_prod_eq_poissonConfigLaw μ hΛ, gibbsLaw_def]
  simp_rw [gibbsWeight_zero_left, mul_one, Finset.prod_const]

section GNZ

variable [DecidableEq S] [MeasurableEq S] [NullSingletonClass (μ.restrict Λ)]

/-- **The Georgii–Nguyen–Zessin formula for the Gibbs measure.** For a hereditary measurable
energy and a window `Λ` on which `μ` has no atoms, in a space with measurable diagonal, and for
every measurable `g ≥ 0`,
`∫ ∑_{ξ ∈ x} g(ξ, x ∖ {ξ}) = ∫_Λ ∫ g(ξ, x) gibbsIntensity z β H x ξ dμ(ξ)`, the inner integrals
being against the Gibbs measure. The partition function may be `0` or `∞`. -/
theorem lintegral_sum_erase_gibbsLaw (hher : IsHereditaryEnergy H) (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) {g : S → Finset S → ℝ≥0∞} (hg : Measurable (uncurry g)) :
    ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂gibbsLaw μ Λ z β H =
      ∫⁻ ξ in Λ, ∫⁻ x, g ξ x * gibbsIntensity z β H x ξ ∂gibbsLaw μ Λ z β H ∂μ := by
  rw [gibbsLaw_def]
  exact lintegral_sum_erase_configLaw (l := fun x ξ ↦ gibbsIntensity z β H x ξ)
    (measurable_uncurry_gibbsIntensity hH z β).coe_nnreal_ennreal
    (fun x ξ hξ ↦ by exact_mod_cast hher.gibbsIntensity_mul z β hξ) hg

/-- **The Georgii–Nguyen–Zessin formula characterises the Gibbs measure.** Let `μ` have no atoms
on the window `Λ` of finite mass, in a space with measurable diagonal, and let `H` be a
non-degenerate, hereditary, measurable energy. A probability measure `Q` on finite configurations
is the Gibbs measure exactly when
`∫ ∑_{ξ ∈ x} g(ξ, x ∖ {ξ}) dQ = ∫_Λ ∫ g(ξ, x) gibbsIntensity z β H x ξ dQ dμ(ξ)` for every
measurable `g ≥ 0`. Stability of the energy is not needed: when the partition function is infinite,
neither side holds. -/
theorem eq_gibbsLaw_iff_gnz (hΛ : μ Λ ≠ ∞) (hnd : IsNonDegenerate H)
    (hher : IsHereditaryEnergy H) (hH : IsEnergyMeasurable H) (z : ℝ≥0) (β : ℝ)
    {Q : Measure (Finset S)} [IsProbabilityMeasure Q] :
    Q = gibbsLaw μ Λ z β H ↔
      ∀ g : S → Finset S → ℝ≥0∞, Measurable (uncurry g) →
        ∫⁻ x, ∑ ξ ∈ x, g ξ (x.erase ξ) ∂Q =
          ∫⁻ ξ in Λ, ∫⁻ x, g ξ x * gibbsIntensity z β H x ξ ∂Q ∂μ := by
  rw [gibbsLaw_def]
  exact eq_configLaw_iff_gnz hΛ (l := fun x ξ ↦ gibbsIntensity z β H x ξ)
    (by simp [isNonDegenerate_iff.1 hnd])
    (measurable_uncurry_gibbsIntensity hH z β).coe_nnreal_ennreal
    (fun x ξ hξ ↦ by exact_mod_cast hher.gibbsIntensity_mul z β hξ)

/-- **The Georgii–Nguyen–Zessin characterisation of the law of a random configuration.** Let `μ`
have no atoms on the window `Λ` of finite mass, in a space with measurable diagonal, and let `H` be
a non-degenerate, hereditary, measurable energy. A random finite configuration `X` has the law
`gibbsLaw μ Λ z β H` exactly when
`E ∑_{ξ ∈ X} g(ξ, X ∖ {ξ}) = ∫_Λ E[g(ξ, X) gibbsIntensity z β H X ξ] dμ(ξ)` for every measurable
`g ≥ 0`. -/
theorem map_eq_gibbsLaw_iff_gnz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → Finset S} (hX : AEMeasurable X P) (hΛ : μ Λ ≠ ∞)
    (hnd : IsNonDegenerate H) (hher : IsHereditaryEnergy H) (hH : IsEnergyMeasurable H)
    (z : ℝ≥0) (β : ℝ) :
    P.map X = gibbsLaw μ Λ z β H ↔
      ∀ g : S → Finset S → ℝ≥0∞, Measurable (uncurry g) →
        ∫⁻ ω, ∑ ξ ∈ X ω, g ξ ((X ω).erase ξ) ∂P =
          ∫⁻ ξ in Λ, ∫⁻ ω, g ξ (X ω) * gibbsIntensity z β H (X ω) ξ ∂P ∂μ := by
  rw [gibbsLaw_def]
  exact map_eq_configLaw_iff_gnz hX hΛ (l := fun x ξ ↦ gibbsIntensity z β H x ξ)
    (by simp [isNonDegenerate_iff.1 hnd])
    (measurable_uncurry_gibbsIntensity hH z β).coe_nnreal_ennreal
    (fun x ξ hξ ↦ by exact_mod_cast hher.gibbsIntensity_mul z β hξ)

end GNZ

end Law

end TauCeti.Probability
