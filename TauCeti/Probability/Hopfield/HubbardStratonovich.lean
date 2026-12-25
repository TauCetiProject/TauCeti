/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.Combinatorics.Optimization.Hopfield.Hebb
public import TauCeti.Probability.Distributions.Gibbs.Basic
public import TauCeti.Probability.Hopfield.GaussianBinary

import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Hubbard–Stratonovich identity for the Hopfield model

The Hopfield law `TauCeti.Hopfield.hopfieldLaw` is the Gibbs measure of the Hebbian Hopfield
energy `(hebb ξ).hopfieldEnergy 0` at inverse temperature `β / N`, where `N` is the number of
sites. Since the diagonal correction in `hebb ξ` shifts the energy only by the constant `P N / 2`,
the Boltzmann weight of a configuration `x` is proportional to `exp (β N ‖overlap ξ x‖² / 2)`
(`TauCeti.Hopfield.hopfieldLaw_singleton`), with normaliser `hopfieldPartition ξ β`.

Normalising the unnormalised Gaussian–binary density `gaussBinaryWeight ξ β` gives the joint
probability law `TauCeti.Hopfield.gaussBinaryLaw` on binary visible configurations and real
hidden vectors. Its two conditional kernels are the Gaussian `hiddenKernel ξ β` and the
independent-spin `TauCeti.Hopfield.visibleKernel` driven by `tanh (visibleField ξ β z i)`.

## Main definitions

* `TauCeti.Hopfield.hopfieldLaw`: the Gibbs law of `(hebb ξ).hopfieldEnergy 0` at inverse
  temperature `β / N`.
* `TauCeti.Hopfield.visibleField`: the local input `√(β / N) ∑ μ, z μ * spin (ξ μ) i` to visible
  site `i` from hidden vector `z`.
* `TauCeti.Hopfield.gaussBinaryLaw`: the normalised joint probability law of the Gaussian–binary
  machine.
* `TauCeti.Hopfield.visibleKernel`: the Markov kernel of independent visible spins given `z`,
  with spin `+1` probability `(1 + tanh (visibleField ξ β z i)) / 2`.

## Main results

* `TauCeti.Hopfield.hopfieldEnergy_hebb_zero`:
  `(hebb ξ).hopfieldEnergy 0 x = P N / 2 - ½ ∑_μ (σ^μ · s)²`.
* `TauCeti.Hopfield.hopfieldLaw_singleton` and `TauCeti.Hopfield.hopfieldLaw_eq_withDensity`:
  explicit Boltzmann weights of the Hopfield law for every real `β`, including empty sites or
  patterns.
* `TauCeti.Hopfield.gaussBinaryLaw_eq_compProd` and `TauCeti.Hopfield.gaussBinaryLaw_map_fst`:
  for `0 ≤ β`, `gaussBinaryLaw ξ β = hopfieldLaw ξ β ⊗ₘ hiddenKernel ξ β`, so its visible
  marginal is the Hopfield law.
* `TauCeti.Hopfield.gaussBinaryLaw_map_swap`: for every real `β`, the swapped joint law is the
  hidden marginal followed by `visibleKernel ξ β`.
* `TauCeti.Hopfield.gaussBinaryLaw_map_snd_eq_withDensity`: for `0 ≤ β`, the explicit Lebesgue
  density of the hidden marginal.
* `TauCeti.Hopfield.gaussBinaryLaw_map_snd_eq_conv`: for every real `β`, the hidden marginal is
  the convolution of the pushforward of `hopfieldLaw ξ β` under `hiddenMean ξ β` with the standard
  Gaussian measure on `κ → ℝ`.
* `TauCeti.Hopfield.gaussBinaryLaw_hubbardStratonovich`: the full four-clause Hubbard–Stratonovich
  identity for `0 ≤ β`.

## References

* A. Barra, A. Bernacchia, E. Santucci and P. Contucci, *On the equivalence of Hopfield networks
  and Boltzmann machines*, Neural Networks **34** (2012), 1–9, arXiv:1105.2790v3, equations
  (2)–(5) and (9)–(11).
* A. Bovier and V. Gayrard, *Hopfield models as generalized random mean field models*,
  arXiv:cond-mat/9607103, equation (5.14).
-/

noncomputable section

public section

open Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal MeasureTheory

namespace TauCeti.Hopfield

variable {ι κ : Type*} [Fintype ι] (ξ : κ → ι → Bool)

/-! ### Hebbian Hopfield energy and the Hopfield law -/

section HopfieldLaw

variable [Fintype κ] [DecidableEq ι]

/-- The Hopfield energy of the zero-diagonal Hebbian weights with zero thresholds equals
`P N / 2 - (∑ μ, (∑ i, spin (ξ μ) i * spin x i) ^ 2) / 2`. -/
theorem hopfieldEnergy_hebb_zero (x : ι → Bool) :
    (hebb ξ).hopfieldEnergy 0 x =
      (Fintype.card κ * Fintype.card ι : ℝ) / 2 -
        (∑ μ, (∑ i, spin (ξ μ) i * spin x i) ^ 2) / 2 := by
  have hself : spin x ⬝ᵥ spin x = Fintype.card ι := by
    simp [dotProduct]
  have hdot :
      spin x ⬝ᵥ (hebb ξ *ᵥ spin x) =
        ∑ μ, (∑ i, spin (ξ μ) i * spin x i) ^ 2 - Fintype.card κ * Fintype.card ι := by
    rw [hebb_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, hself]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (spin x), ← sq, dotProduct]
  rw [Matrix.hopfieldEnergy_def, neg_zero, ising_zero_eq_dotProduct_mulVec, smul_mulVec,
    dotProduct_smul, smul_eq_mul, hdot]
  ring

/-- The Hopfield law at inverse temperature `β`: the Gibbs law of the Hebbian Hopfield energy
with zero thresholds at inverse temperature `β / N`. -/
def hopfieldLaw (β : ℝ) : Measure (ι → Bool) :=
  gibbs ((hebb ξ).hopfieldEnergy 0) (β / Fintype.card ι)

theorem hopfieldLaw_def (β : ℝ) :
    hopfieldLaw ξ β = gibbs ((hebb ξ).hopfieldEnergy 0) (β / Fintype.card ι) :=
  (rfl)

instance (β : ℝ) : IsProbabilityMeasure (hopfieldLaw ξ β) := by
  rw [hopfieldLaw_def]
  infer_instance

private theorem neg_div_mul_hopfieldEnergy_hebb_zero {β : ℝ} (hN : Fintype.card ι ≠ 0)
    (x : ι → Bool) :
    -(β / Fintype.card ι * (hebb ξ).hopfieldEnergy 0 x) =
      -(β * Fintype.card κ / 2) + β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 / 2 := by
  have hN' : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [hopfieldEnergy_hebb_zero, EuclideanSpace.real_norm_sq_eq]
  simp only [overlap_apply, spinOverlap_def, dotProduct, div_pow, ← sum_div]
  field_simp
  ring

/-- Each configuration `x` has Hopfield mass `exp (β N ‖overlap ξ x‖² / 2) / hopfieldPartition ξ β`,
for every real `β` and arbitrary finite sets of sites and patterns (including empty ones). -/
theorem hopfieldLaw_singleton (β : ℝ) (x : ι → Bool) :
    hopfieldLaw ξ β {x} =
      ENNReal.ofReal (exp (β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 / 2) /
        hopfieldPartition ξ β) := by
  rw [hopfieldLaw_def, gibbs_singleton, hopfieldPartition_def]
  by_cases hN : Fintype.card ι = 0
  · simp [hN]
  · simp_rw [neg_div_mul_hopfieldEnergy_hebb_zero ξ hN, exp_add, ← mul_sum,
      mul_div_mul_left _ _ (exp_pos _).ne']

/-- The Hopfield law as a weighted counting measure with explicit Boltzmann density. -/
theorem hopfieldLaw_eq_withDensity (β : ℝ) :
    hopfieldLaw ξ β =
      Measure.count.withDensity fun x ↦
        ENNReal.ofReal (exp (β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 / 2) /
          hopfieldPartition ξ β) := by
  refine Measure.ext_iff_singleton.2 fun x ↦ ?_
  rw [hopfieldLaw_singleton, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, Measure.count_singleton, mul_one]

end HopfieldLaw

/-! ### Normalised Gaussian–binary law and visible-side decomposition -/

section JointLaw

private theorem hiddenMean_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    hiddenMean ξ β = fun _ _ ↦ 0 := by
  ext x μ
  rw [hiddenMean_apply, sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hβ
    (Nat.cast_nonneg _)), zero_mul]

variable [Fintype κ]

/-- The normalised joint probability law of the Gaussian–binary machine on visible configurations
and hidden vectors, obtained by normalising `gaussBinaryWeight` against counting times Lebesgue
measure. -/
def gaussBinaryLaw (β : ℝ) : Measure ((ι → Bool) × (κ → ℝ)) :=
  ((Measure.count.prod volume).withDensity
      (fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)) Set.univ)⁻¹ •
    (Measure.count.prod volume).withDensity
      (fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd))

theorem gaussBinaryLaw_def (β : ℝ) :
    gaussBinaryLaw ξ β =
      ((Measure.count.prod volume).withDensity
          (fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)) Set.univ)⁻¹ •
        (Measure.count.prod volume).withDensity
          (fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)) :=
  (rfl)

private theorem gaussBinaryWeight_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    gaussBinaryWeight ξ β = gaussBinaryWeight ξ 0 := by
  ext x z
  rw [gaussBinaryWeight_def, gaussBinaryWeight_def, hiddenMean_of_nonpos ξ hβ,
    hiddenMean_of_nonpos ξ le_rfl]

private theorem gaussBinaryLaw_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    gaussBinaryLaw ξ β = gaussBinaryLaw ξ 0 := by
  simp only [gaussBinaryLaw_def, gaussBinaryWeight_of_nonpos ξ hβ]

private theorem withDensity_gaussBinaryWeight_univ_eq {β : ℝ} (hβ : 0 ≤ β) [DecidableEq ι] :
    (Measure.count.prod volume).withDensity
        (fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)) Set.univ =
      ENNReal.ofReal ((2 * π) ^ ((Fintype.card κ : ℝ) / 2) * hopfieldPartition ξ β) := by
  rw [withDensity_apply _ .univ, setLIntegral_univ, lintegral_gaussBinaryWeight ξ hβ]

private theorem withDensity_gaussBinaryWeight_univ_ne_zero (β : ℝ) :
    (Measure.count.prod volume).withDensity
      (fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)) Set.univ ≠ 0 := by
  classical
  rcases le_total 0 β with hβ | hβ
  · rw [withDensity_gaussBinaryWeight_univ_eq ξ hβ]
    exact (ENNReal.ofReal_pos.2 (mul_pos (by positivity) (hopfieldPartition_pos ξ β))).ne'
  · rw [gaussBinaryWeight_of_nonpos ξ hβ, withDensity_gaussBinaryWeight_univ_eq ξ le_rfl]
    exact (ENNReal.ofReal_pos.2 (mul_pos (by positivity) (hopfieldPartition_pos ξ 0))).ne'

private theorem withDensity_gaussBinaryWeight_univ_ne_top (β : ℝ) :
    (Measure.count.prod volume).withDensity
      (fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)) Set.univ ≠ ∞ := by
  classical
  rcases le_total 0 β with hβ | hβ
  · rw [withDensity_gaussBinaryWeight_univ_eq ξ hβ]
    exact ENNReal.ofReal_ne_top
  · rw [gaussBinaryWeight_of_nonpos ξ hβ, withDensity_gaussBinaryWeight_univ_eq ξ le_rfl]
    exact ENNReal.ofReal_ne_top

instance (β : ℝ) : IsProbabilityMeasure (gaussBinaryLaw ξ β) := by
  refine ⟨?_⟩
  rw [gaussBinaryLaw_def, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (withDensity_gaussBinaryWeight_univ_ne_zero ξ β)
    (withDensity_gaussBinaryWeight_univ_ne_top ξ β)

/-- **Visible-side Hubbard–Stratonovich decomposition.** For `0 ≤ β`, the joint law of the
Gaussian–binary machine is the Hopfield law followed by the shifted Gaussian `hiddenKernel`. -/
theorem gaussBinaryLaw_eq_compProd [DecidableEq ι] {β : ℝ} (hβ : 0 ≤ β) :
    gaussBinaryLaw ξ β = hopfieldLaw ξ β ⊗ₘ hiddenKernel ξ β := by
  have hc : 0 < (2 * π) ^ ((Fintype.card κ : ℝ) / 2) := by positivity
  have hZ : 0 < hopfieldPartition ξ β := hopfieldPartition_pos ξ β
  rw [gaussBinaryLaw_def, withDensity_gaussBinaryWeight_univ_eq ξ hβ,
    withDensity_gaussBinaryWeight ξ hβ, ← Measure.compProd_smul_left]
  congr 1
  rw [hopfieldLaw_eq_withDensity, ← withDensity_smul' _ _
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (mul_pos hc hZ)).ne')]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos (mul_pos hc hZ),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- For `0 ≤ β`, the visible marginal of the Gaussian–binary machine is the Hopfield law. -/
theorem gaussBinaryLaw_map_fst [DecidableEq ι] {β : ℝ} (hβ : 0 ≤ β) :
    (gaussBinaryLaw ξ β).map Prod.fst = hopfieldLaw ξ β := by
  rw [gaussBinaryLaw_eq_compProd ξ hβ, ← Measure.fst, Measure.fst_compProd]

end JointLaw

/-! ### Visible fields, the visible kernel, and the hidden-side decomposition -/

section VisibleKernel

variable [Fintype κ]

/-- The local field `√(β / N) ∑ μ, z μ * spin (ξ μ) i` exerted on visible site `i` by the hidden
vector `z`. -/
def visibleField (β : ℝ) (z : κ → ℝ) (i : ι) : ℝ :=
  √(β / Fintype.card ι) * ∑ μ, z μ * spin (ξ μ) i

theorem visibleField_apply (β : ℝ) (z : κ → ℝ) (i : ι) :
    visibleField ξ β z i = √(β / Fintype.card ι) * ∑ μ, z μ * spin (ξ μ) i :=
  (rfl)

/-- Bilinear symmetry of the hidden–visible coupling: pairing hidden vectors with `hiddenMean`
equals pairing visible spins with `visibleField`. -/
theorem sum_mul_hiddenMean_eq_sum_spin_mul_visibleField (β : ℝ) (x : ι → Bool) (z : κ → ℝ) :
    ∑ μ, z μ * hiddenMean ξ β x μ = ∑ i, spin x i * visibleField ξ β z i := by
  simp only [hiddenMean_apply, visibleField_apply, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

private theorem exp_boolSign_mul_eq (b : Bool) (a : ℝ) :
    exp (boolSign b * a) = (2 * cosh a) * ((1 + boolSign b * tanh a) / 2) := by
  have hc : cosh a ≠ 0 := (cosh_pos a).ne'
  cases b
  · simp only [boolSign_false, one_mul, one_add_tanh]
    field_simp
  · simp only [boolSign_true, neg_one_mul, ← sub_eq_add_neg, one_sub_tanh]
    field_simp

private theorem one_add_boolSign_mul_tanh_div_two_nonneg (b : Bool) (a : ℝ) :
    0 ≤ (1 + boolSign b * tanh a) / 2 := by
  have h1 := neg_one_lt_tanh a
  have h2 := tanh_lt_one a
  cases b <;> simp only [boolSign_false, boolSign_true] <;> linarith

/-- Factoring `gaussBinaryWeight` from the hidden side into the hidden marginal weight and the
product of single-site `tanh` probabilities. -/
theorem gaussBinaryWeight_eq_mul_prod_tanh (β : ℝ) (x : ι → Bool) (z : κ → ℝ) :
    gaussBinaryWeight ξ β x z =
      (exp (-(∑ μ, z μ ^ 2) / 2) * ∏ i, (2 * cosh (visibleField ξ β z i))) *
        ∏ i, (1 + spin x i * tanh (visibleField ξ β z i)) / 2 := by
  rw [gaussBinaryWeight_def, sum_mul_hiddenMean_eq_sum_spin_mul_visibleField, exp_add, exp_sum,
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [spin_eq_boolSign]
  exact exp_boolSign_mul_eq (x i) (visibleField ξ β z i)

/-- Given the hidden vector `z`, the visible spins are independent with spin `+1` probability
`(1 + tanh (visibleField ξ β z i)) / 2` at site `i`. -/
def visibleKernel (β : ℝ) : Kernel (κ → ℝ) (ι → Bool) :=
  Kernel.withDensity (Kernel.const (κ → ℝ) Measure.count) fun z x ↦
    ENNReal.ofReal (∏ i, (1 + spin x i * tanh (visibleField ξ β z i)) / 2)

private theorem measurable_visibleField (β : ℝ) (i : ι) :
    Measurable fun z : κ → ℝ ↦ visibleField ξ β z i := by
  simp only [visibleField_apply]
  fun_prop

private theorem measurable_visibleKernelDensity (β : ℝ) :
    Measurable fun p : (κ → ℝ) × (ι → Bool) ↦
      ENNReal.ofReal (∏ i, (1 + spin p.snd i * tanh (visibleField ξ β p.fst i)) / 2) := by
  refine measurable_from_prod_countable_left fun x ↦ ?_
  dsimp only
  refine ENNReal.continuous_ofReal.measurable.comp (Finset.measurable_prod _ fun i _ ↦ ?_)
  have hv := measurable_visibleField ξ β i
  exact (((continuous_tanh.measurable.comp hv).const_mul (spin x i)).const_add 1).div_const 2

theorem visibleKernel_apply (β : ℝ) (z : κ → ℝ) :
    visibleKernel ξ β z =
      Measure.count.withDensity fun x ↦
        ENNReal.ofReal (∏ i, (1 + spin x i * tanh (visibleField ξ β z i)) / 2) := by
  rw [visibleKernel, Kernel.withDensity_apply _ (measurable_visibleKernelDensity ξ β),
    Kernel.const_apply]

/-- The conditional probability of a visible configuration `x` given the hidden vector `z`. -/
theorem visibleKernel_singleton (β : ℝ) (z : κ → ℝ) (x : ι → Bool) :
    visibleKernel ξ β z {x} =
      ENNReal.ofReal (∏ i, (1 + spin x i * tanh (visibleField ξ β z i)) / 2) := by
  rw [visibleKernel_apply, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, Measure.count_singleton, mul_one]

instance (β : ℝ) : IsMarkovKernel (visibleKernel ξ β) := by
  classical
  refine ⟨fun z ↦ ⟨?_⟩⟩
  rw [visibleKernel_apply, withDensity_apply _ .univ, setLIntegral_univ, lintegral_count,
    tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Finset.prod_nonneg fun i _ ↦ by
      rw [spin_eq_boolSign]
      exact one_add_boolSign_mul_tanh_div_two_nonneg (x i) _]
  have hsum :
      ∑ x : ι → Bool, ∏ i, (1 + spin x i * tanh (visibleField ξ β z i)) / 2 = 1 := by
    simp_rw [spin_eq_boolSign]
    rw [← Fintype.prod_sum fun i (b : Bool) ↦
      (1 + boolSign b * tanh (visibleField ξ β z i)) / 2]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [Fintype.sum_bool, boolSign_true, boolSign_false]
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- Unnormalised hidden-side decomposition: swapping the unnormalised joint measure produces the
hidden marginal weight followed by `visibleKernel`. -/
private theorem map_swap_withDensity_gaussBinaryWeight (β : ℝ) :
    ((Measure.count.prod volume).withDensity
        fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)).map Prod.swap =
      (volume.withDensity fun z ↦ ENNReal.ofReal
        (exp (-(∑ μ, z μ ^ 2) / 2) * ∏ i, (2 * cosh (visibleField ξ β z i)))) ⊗ₘ
        visibleKernel ξ β := by
  have hw : Measurable fun z : κ → ℝ ↦
      ENNReal.ofReal (exp (-(∑ μ, z μ ^ 2) / 2) * ∏ i, (2 * cosh (visibleField ξ β z i))) := by
    refine ENNReal.continuous_ofReal.measurable.comp (Measurable.mul (by fun_prop) ?_)
    exact Finset.measurable_prod _ fun i _ ↦
      measurable_const.mul (continuous_cosh.measurable.comp (measurable_visibleField ξ β i))
  have hmap := MeasurableEquiv.map_withDensity
    (MeasurableEquiv.prodComm (α := ι → Bool) (β := κ → ℝ))
    (Measure.count.prod volume)
    (fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd))
  change ((Measure.count.prod volume).withDensity
      fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)).map Prod.swap =
    ((Measure.count.prod volume).map Prod.swap).withDensity
      fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.snd p.fst) at hmap
  have : IsMarkovKernel ((Kernel.const (κ → ℝ) Measure.count).withDensity fun z x ↦
      ENNReal.ofReal (∏ i, (1 + spin x i * tanh (visibleField ξ β z i)) / 2)) :=
    inferInstanceAs (IsMarkovKernel (visibleKernel ξ β))
  rw [hmap, Measure.prod_swap, visibleKernel,
    Measure.withDensity_compProd_withDensity hw (measurable_visibleKernelDensity ξ β),
    Measure.compProd_const]
  refine withDensity_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [gaussBinaryWeight_eq_mul_prod_tanh, ENNReal.ofReal_mul (by positivity)]

private theorem map_snd_gaussBinaryLaw_eq_smul_withDensity (β : ℝ) :
    (gaussBinaryLaw ξ β).map Prod.snd =
      ((Measure.count.prod volume).withDensity
          (fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)) Set.univ)⁻¹ •
        volume.withDensity fun z ↦ ENNReal.ofReal
          (exp (-(∑ μ, z μ ^ 2) / 2) * ∏ i, (2 * cosh (visibleField ξ β z i))) := by
  set M := (Measure.count.prod volume).withDensity
    fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)
  set ν := volume.withDensity fun z ↦ ENNReal.ofReal
    (exp (-(∑ μ, z μ ^ 2) / 2) * ∏ i, (2 * cosh (visibleField ξ β z i)))
  have hswap : (gaussBinaryLaw ξ β).map Prod.swap = ((M Set.univ)⁻¹ • ν) ⊗ₘ visibleKernel ξ β := by
    rw [gaussBinaryLaw_def, Measure.map_smul _ measurable_swap.aemeasurable,
      map_swap_withDensity_gaussBinaryWeight, ← Measure.compProd_smul_left]
  have : IsFiniteMeasure ((M Set.univ)⁻¹ • ν) := by
    refine ⟨?_⟩
    have huniv := congrArg (fun ρ ↦ ρ Set.univ) hswap
    rw [Measure.map_apply measurable_swap .univ, Set.preimage_univ, measure_univ,
      Measure.compProd_apply_univ] at huniv
    rw [← huniv]
    exact ENNReal.one_lt_top
  have hfst := congrArg (fun ρ ↦ ρ.map Prod.fst) hswap
  rw [Measure.map_map measurable_fst measurable_swap, ← Measure.fst, Measure.fst_compProd] at hfst
  exact hfst

/-- **Hidden-side Hubbard–Stratonovich decomposition.** For every real `β`, reversing the
coordinates of `gaussBinaryLaw ξ β` gives its hidden marginal followed by `visibleKernel ξ β`. -/
theorem gaussBinaryLaw_map_swap (β : ℝ) :
    (gaussBinaryLaw ξ β).map Prod.swap =
      (gaussBinaryLaw ξ β).map Prod.snd ⊗ₘ visibleKernel ξ β := by
  rw [map_snd_gaussBinaryLaw_eq_smul_withDensity, Measure.compProd_smul_left,
    ← map_swap_withDensity_gaussBinaryWeight, ← Measure.map_smul _ measurable_swap.aemeasurable,
    ← gaussBinaryLaw_def]

/-- For `0 ≤ β`, the hidden marginal of `gaussBinaryLaw ξ β` has explicit Lebesgue density
`exp (-‖z‖² / 2) * (∏ i, 2 cosh (visibleField ξ β z i)) / ((2π) ^ (|κ| / 2) * Z_N(β))`. -/
theorem gaussBinaryLaw_map_snd_eq_withDensity [DecidableEq ι] {β : ℝ} (hβ : 0 ≤ β) :
    (gaussBinaryLaw ξ β).map Prod.snd =
      volume.withDensity fun z ↦
        ENNReal.ofReal ((exp (-(∑ μ, z μ ^ 2) / 2) * ∏ i, (2 * cosh (visibleField ξ β z i))) /
          ((2 * π) ^ ((Fintype.card κ : ℝ) / 2) * hopfieldPartition ξ β)) := by
  have hpos : 0 < (2 * π) ^ ((Fintype.card κ : ℝ) / 2) * hopfieldPartition ξ β :=
    mul_pos (by positivity) (hopfieldPartition_pos ξ β)
  rw [map_snd_gaussBinaryLaw_eq_smul_withDensity, withDensity_gaussBinaryWeight_univ_eq ξ hβ,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hpos).ne')]
  refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos hpos,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]

end VisibleKernel

/-! ### Hidden marginal as a Gaussian convolution and main theorem -/

section Convolution

variable [Fintype κ]

private theorem hiddenKernel_eq_map_add (β : ℝ) (x : ι → Bool) :
    hiddenKernel ξ β x =
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1).map (hiddenMean ξ β x + ·) := by
  rw [hiddenKernel_apply]
  have hpi := Measure.pi_map_pi (μ := fun _ : κ ↦ gaussianReal 0 1)
    (f := fun μ y ↦ hiddenMean ξ β x μ + y) (fun _ ↦ (measurable_const_add _).aemeasurable)
  simp only [gaussianReal_map_const_add, zero_add] at hpi
  exact hpi.symm

private theorem map_snd_compProd_hiddenKernel (ρ : Measure (ι → Bool)) [SFinite ρ] (β : ℝ) :
    (ρ ⊗ₘ hiddenKernel ξ β).map Prod.snd =
      ρ.map (hiddenMean ξ β) ∗ Measure.pi fun _ : κ ↦ gaussianReal 0 1 := by
  have hcomp : (ρ ⊗ₘ hiddenKernel ξ β).map Prod.snd = ρ.bind (hiddenKernel ξ β) := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs),
      Measure.bind_apply hs (hiddenKernel ξ β).aemeasurable]
    rfl
  rw [hcomp]
  have hbind : ρ.bind (hiddenKernel ξ β) =
      ρ.bind fun x ↦ (Measure.pi fun _ : κ ↦ gaussianReal 0 1).map (hiddenMean ξ β x + ·) :=
    congrArg ρ.bind (funext fun x ↦ hiddenKernel_eq_map_add ξ β x)
  rw [hbind]
  exact Measure.bind_map_add_eq_conv ρ (Measure.pi fun _ : κ ↦ gaussianReal 0 1)
    (measurable_of_countable _)

/-- **Gaussian smoothing of the overlaps.** For every real `β`, the hidden marginal of
`gaussBinaryLaw ξ β` is the law of `hiddenMean ξ β X + G`, with `X` drawn from `hopfieldLaw ξ β`
and `G` an independent standard Gaussian vector on `κ → ℝ`. -/
theorem gaussBinaryLaw_map_snd_eq_conv [DecidableEq ι] (β : ℝ) :
    (gaussBinaryLaw ξ β).map Prod.snd =
      (hopfieldLaw ξ β).map (hiddenMean ξ β) ∗ Measure.pi fun _ : κ ↦ gaussianReal 0 1 := by
  rcases le_total 0 β with hβ | hβ
  · rw [gaussBinaryLaw_eq_compProd ξ hβ, map_snd_compProd_hiddenKernel]
  · rw [gaussBinaryLaw_of_nonpos ξ hβ, gaussBinaryLaw_eq_compProd ξ le_rfl,
      map_snd_compProd_hiddenKernel, hiddenMean_of_nonpos ξ le_rfl, hiddenMean_of_nonpos ξ hβ,
      Measure.map_const, Measure.map_const, measure_univ, measure_univ]

/-- **The Hubbard–Stratonovich identity for the Hopfield model.** For `0 ≤ β`:
1. the total Gaussian–binary weight is `(2π) ^ (|κ| / 2) * hopfieldPartition ξ β`;
2. `gaussBinaryLaw ξ β = hopfieldLaw ξ β ⊗ₘ hiddenKernel ξ β`, so the visible marginal is the
   Hopfield law and the hidden units given `x` are independent unit-variance Gaussians centred at
   `hiddenMean ξ β x`;
3. read from the hidden side, the joint law is its hidden marginal followed by `visibleKernel ξ β`;
4. the hidden marginal is the convolution of the `hiddenMean ξ β`-pushforward of `hopfieldLaw ξ β`
   with the standard Gaussian law on `κ → ℝ`. -/
theorem gaussBinaryLaw_hubbardStratonovich [DecidableEq ι] {β : ℝ} (hβ : 0 ≤ β) :
    ∫ p, gaussBinaryWeight ξ β p.fst p.snd ∂(Measure.count.prod volume) =
        (2 * π) ^ ((Fintype.card κ : ℝ) / 2) * hopfieldPartition ξ β ∧
      gaussBinaryLaw ξ β = hopfieldLaw ξ β ⊗ₘ hiddenKernel ξ β ∧
      (gaussBinaryLaw ξ β).map Prod.swap =
        (gaussBinaryLaw ξ β).map Prod.snd ⊗ₘ visibleKernel ξ β ∧
      (gaussBinaryLaw ξ β).map Prod.snd =
        (hopfieldLaw ξ β).map (hiddenMean ξ β) ∗ Measure.pi fun _ : κ ↦ gaussianReal 0 1 :=
  ⟨integral_gaussBinaryWeight ξ hβ, gaussBinaryLaw_eq_compProd ξ hβ,
    gaussBinaryLaw_map_swap ξ β, gaussBinaryLaw_map_snd_eq_conv ξ β⟩

end Convolution

/-! ### Sharpness of the nonnegativity hypothesis `0 ≤ β` -/

section Sharpness

private theorem hopfieldPartition_two_ones (β : ℝ) :
    hopfieldPartition (fun (_ : Fin 1) (_ : Fin 2) ↦ false) β = 2 * exp β + 2 := by
  rw [hopfieldPartition_def]
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p i ↦ if i = 0 then p.fst else p.snd
      left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsq (x : Fin 2 → Bool) :
      ‖overlap (fun (_ : Fin 1) (_ : Fin 2) ↦ false) x‖ ^ 2 =
        ((boolSign (x 0) + boolSign (x 1)) / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, overlap_apply, spinOverlap_def,
      dotProduct, Fin.sum_univ_two]
    simp [spin_eq_boolSign]
  simp only [Fintype.card_fin, Nat.cast_ofNat, hsq]
  rw [Fintype.sum_equiv e (fun x ↦ exp (β * 2 * ((boolSign (x 0) + boolSign (x 1)) / 2) ^ 2 / 2))
    (fun p : Bool × Bool ↦ exp (β * 2 * ((boolSign p.fst + boolSign p.snd) / 2) ^ 2 / 2))
    fun _ ↦ rfl]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [boolSign_false, boolSign_true]
  ring

/-- The hypothesis `0 ≤ β` cannot be dropped from the visible-side decomposition
`gaussBinaryLaw_eq_compProd` (or `gaussBinaryLaw_map_fst`): for two sites, one all-`+1` pattern
and `β = -1`, `gaussBinaryLaw` has uniform visible marginal (mass `1 / 4` on each configuration),
whereas `hopfieldLaw` assigns the all-`+1` configuration mass `e⁻¹ / (2 e⁻¹ + 2) < 1 / 4`. -/
example :
    let ξ : Fin 1 → Fin 2 → Bool := fun _ _ ↦ false
    gaussBinaryLaw ξ (-1) ≠ hopfieldLaw ξ (-1) ⊗ₘ hiddenKernel ξ (-1) := by
  intro ξ heq
  have hfst : (gaussBinaryLaw ξ (-1)).map Prod.fst = hopfieldLaw ξ (-1) := by
    rw [heq, ← Measure.fst, Measure.fst_compProd]
  have hlhs : (gaussBinaryLaw ξ (-1)).map Prod.fst {fun _ ↦ false} = ENNReal.ofReal (1 / 4) := by
    rw [gaussBinaryLaw_of_nonpos ξ (by norm_num), gaussBinaryLaw_map_fst ξ le_rfl,
      hopfieldLaw_singleton, hopfieldPartition_two_ones]
    norm_num
  have hrhs : hopfieldLaw ξ (-1) {fun _ ↦ false} =
      ENNReal.ofReal (exp (-1) / (2 * exp (-1) + 2)) := by
    rw [hopfieldLaw_singleton, hopfieldPartition_two_ones, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, overlap_apply, spinOverlap_def, dotProduct, Fin.sum_univ_two]
    simp only [ξ, spin_eq_boolSign, boolSign_false, Fintype.card_fin]
    norm_num
  have hval := congrArg (fun μ : Measure (Fin 2 → Bool) ↦ μ {fun _ ↦ false}) hfst
  rw [hlhs, hrhs, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hval
  have hexp : exp (-1 : ℝ) < 1 := by simp
  have hden : 0 < 2 * exp (-1 : ℝ) + 2 := by positivity
  rw [div_eq_div_iff (by norm_num) hden.ne'] at hval
  linarith

/-- The hypothesis `0 ≤ β` cannot be dropped from the total-weight clause of
`gaussBinaryLaw_hubbardStratonovich`: at `β = -1` on two sites with one all-`+1` pattern, the
left-hand integral is `√(2π) * 4`, whereas the right-hand side is `√(2π) * (2 e⁻¹ + 2)`. -/
example :
    let ξ : Fin 1 → Fin 2 → Bool := fun _ _ ↦ false
    ∫ p, gaussBinaryWeight ξ (-1) p.fst p.snd ∂(Measure.count.prod volume) ≠
      (2 * π) ^ ((Fintype.card (Fin 1) : ℝ) / 2) * hopfieldPartition ξ (-1) := by
  intro ξ heq
  rw [gaussBinaryWeight_of_nonpos ξ (by norm_num), integral_gaussBinaryWeight ξ le_rfl,
    hopfieldPartition_two_ones, hopfieldPartition_two_ones] at heq
  have hpos : 0 < (2 * π) ^ ((Fintype.card (Fin 1) : ℝ) / 2) := by positivity
  have hmul := mul_left_cancel₀ hpos.ne' heq
  have hexp : exp (-1 : ℝ) < 1 := by simp
  norm_num at hmul
  linarith

end Sharpness

end TauCeti.Hopfield
