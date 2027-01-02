/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.WithDensity
public import TauCeti.Probability.Distributions.Gaussian.Pi
public import TauCeti.Probability.Hopfield.Basic

/-!
# Gaussian representation of the Hopfield partition function

Couple one real hidden unit per pattern to the binary spins of the Hopfield model. For
nonnegative inverse temperature, completing the square gives the unnormalised joint measure
as the composition-product of the visible weights with a kernel of independent shifted
Gaussians (`withDensity_gaussBinaryWeight`). In particular, integrating out the hidden layer
recovers the Hopfield partition function up to the free Gaussian mass
(`integral_gaussBinaryWeight`). Neither the sites nor the patterns need be nonempty.

For nonpositive inverse temperature `β ≤ 0`, `hiddenMean` vanishes identically
(`hiddenMean_of_nonpos`) and `gaussBinaryWeight` coincides with its `β = 0` value
(`gaussBinaryWeight_of_nonpos`), so the total unnormalised mass is strictly positive and finite
for every real `β` (`lintegral_gaussBinaryWeight_pos`, `lintegral_gaussBinaryWeight_ne_top`).
Each fibre `hiddenKernel ξ β x` is the translate of the standard product Gaussian by
`hiddenMean ξ β x` (`hiddenKernel_eq_map_add`).

This is the Hubbard–Stratonovich calculation of Barra, Bernacchia, Santucci and Contucci,
*On the equivalence of Hopfield networks and Boltzmann machines*, arXiv:1105.2790v3,
(2)–(5) and (9)–(11), with unit hidden variance and coupling scaled by the inverse square
root of the number of sites. See also M. Cipollina's SpinGlass, `hubbardStratonovich_hopfield`,
for the fixed-configuration integral against a standard Gaussian probability measure.
-/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace TauCeti.Hopfield

variable {ι κ : Type*} [Fintype ι] (ξ : κ → ι → Bool)

/-- The conditional mean of hidden unit `μ` given the visible spins `x`. -/
def hiddenMean (β : ℝ) (x : ι → Bool) (μ : κ) : ℝ :=
  √(β / Fintype.card ι) * ∑ i, spin (ξ μ) i * spin x i

theorem hiddenMean_apply (β : ℝ) (x : ι → Bool) (μ : κ) :
    hiddenMean ξ β x μ = √(β / Fintype.card ι) * ∑ i, spin (ξ μ) i * spin x i :=
  (rfl)

/-- The hidden means are the overlaps scaled by `√(β N)`, including when `N = 0`. -/
theorem hiddenMean_eq_sqrt_mul_overlap (β : ℝ) (x : ι → Bool) (μ : κ) :
    hiddenMean ξ β x μ = √(β * Fintype.card ι) * overlap ξ x μ := by
  have hn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  rw [hiddenMean_apply, overlap_apply, spinOverlap_def, dotProduct, sqrt_div' _ hn,
    sqrt_mul' _ hn, div_eq_mul_inv, ← sqrt_div_self]
  ring

/-- For nonpositive `β`, the conditional hidden mean vanishes identically. -/
theorem hiddenMean_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    hiddenMean ξ β = fun _ _ ↦ 0 := by
  ext x μ
  rw [hiddenMean_apply,
    sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hβ (Nat.cast_nonneg _)), zero_mul]

variable [Fintype κ]

/-- The squared length of the hidden mean vector is twice the log Hopfield weight. -/
theorem sum_sq_hiddenMean {β : ℝ} (hβ : 0 ≤ β) (x : ι → Bool) :
    ∑ μ, hiddenMean ξ β x μ ^ 2 = β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 := by
  simp only [hiddenMean_eq_sqrt_mul_overlap, mul_pow, ← mul_sum, EuclideanSpace.real_norm_sq_eq]
  rw [sq_sqrt (by positivity)]

/-- Density of the Gaussian–binary machine before normalisation, with respect to counting
measure on visible configurations and Lebesgue measure on hidden vectors. -/
def gaussBinaryWeight (β : ℝ) (x : ι → Bool) (z : κ → ℝ) : ℝ :=
  exp (-(∑ μ, z μ ^ 2) / 2 + ∑ μ, z μ * hiddenMean ξ β x μ)

theorem gaussBinaryWeight_def (β : ℝ) (x : ι → Bool) (z : κ → ℝ) :
    gaussBinaryWeight ξ β x z = exp (-(∑ μ, z μ ^ 2) / 2 + ∑ μ, z μ * hiddenMean ξ β x μ) :=
  (rfl)

theorem gaussBinaryWeight_pos (β : ℝ) (x : ι → Bool) (z : κ → ℝ) :
    0 < gaussBinaryWeight ξ β x z := by
  rw [gaussBinaryWeight_def]
  exact exp_pos _

/-- For nonpositive `β`, the unnormalised Gaussian–binary density coincides with its `β = 0`
value, since `hiddenMean ξ β` vanishes. -/
theorem gaussBinaryWeight_of_nonpos {β : ℝ} (hβ : β ≤ 0) :
    gaussBinaryWeight ξ β = gaussBinaryWeight ξ 0 := by
  ext x z
  rw [gaussBinaryWeight_def, gaussBinaryWeight_def, hiddenMean_of_nonpos ξ hβ,
    hiddenMean_of_nonpos ξ le_rfl]

@[fun_prop]
theorem measurable_gaussBinaryWeight (β : ℝ) :
    Measurable fun p : (ι → Bool) × (κ → ℝ) ↦ gaussBinaryWeight ξ β p.1 p.2 := by
  refine measurable_from_prod_countable_right fun x ↦ ?_
  simp only [gaussBinaryWeight_def]
  fun_prop

/-- At fixed visible spins the density is the Hopfield weight times a Gaussian of mass
`(2π)^(P/2)`, where `P` is the number of patterns. -/
theorem gaussBinaryWeight_eq_mul_prod_gaussianPDFReal {β : ℝ} (hβ : 0 ≤ β) (x : ι → Bool)
    (z : κ → ℝ) :
    gaussBinaryWeight ξ β x z =
      (2 * π) ^ ((Fintype.card κ : ℝ) / 2) * exp (β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 / 2) *
        ∏ μ, gaussianPDFReal (hiddenMean ξ β x μ) 1 (z μ) := by
  rw [gaussBinaryWeight_def, Probability.exp_neg_sum_sq_div_two_add_sum_mul_eq,
    sum_sq_hiddenMean ξ hβ]

/-- Given the visible configuration, the hidden coordinates are independent normal variables
of variance one, centred at `hiddenMean`. -/
def hiddenKernel (β : ℝ) : Kernel (ι → Bool) (κ → ℝ) :=
  Kernel.ofFunOfCountable fun x ↦ Measure.pi fun μ ↦ gaussianReal (hiddenMean ξ β x μ) 1

theorem hiddenKernel_apply (β : ℝ) (x : ι → Bool) :
    hiddenKernel ξ β x = Measure.pi fun μ ↦ gaussianReal (hiddenMean ξ β x μ) 1 :=
  (rfl)

instance (β : ℝ) : IsMarkovKernel (hiddenKernel ξ β) :=
  ⟨fun x ↦ by rw [hiddenKernel_apply]; infer_instance⟩

/-- Given the visible configuration `x`, the hidden kernel is the standard product Gaussian
shifted by `hiddenMean ξ β x`. -/
theorem hiddenKernel_eq_map_add (β : ℝ) (x : ι → Bool) :
    hiddenKernel ξ β x =
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1).map (hiddenMean ξ β x + ·) := by
  have hadd : (hiddenMean ξ β x + ·) = (· + hiddenMean ξ β x) := funext (add_comm _)
  rw [hiddenKernel_apply, hadd, Probability.pi_gaussianReal_map_add_const]
  simp only [zero_add]

/-- **Unnormalised Hubbard–Stratonovich identity.** The visible weights, including the free
Gaussian mass, followed by the hidden Gaussian kernel give the full joint measure. -/
theorem withDensity_gaussBinaryWeight {β : ℝ} (hβ : 0 ≤ β) :
    (Measure.count.prod volume).withDensity
        (fun p ↦ ENNReal.ofReal (gaussBinaryWeight ξ β p.1 p.2)) =
      (Measure.count.withDensity fun x ↦ ENNReal.ofReal
        ((2 * π) ^ ((Fintype.card κ : ℝ) / 2) * exp (β * Fintype.card ι * ‖overlap ξ x‖ ^ 2 / 2)))
        ⊗ₘ hiddenKernel ξ β := by
  let g := fun (x : ι → Bool) (z : κ → ℝ) ↦ ∏ μ, gaussianPDF (hiddenMean ξ β x μ) 1 (z μ)
  have hg : Measurable (Function.uncurry g) :=
    measurable_from_prod_countable_right fun x ↦ Finset.measurable_prod _ fun μ _ ↦
      (measurable_gaussianPDF (hiddenMean ξ β x μ) 1).comp (measurable_pi_apply μ)
  have hk : hiddenKernel ξ β = (Kernel.const (ι → Bool) volume).withDensity g := by
    ext1 x
    rw [Kernel.withDensity_apply _ hg, Kernel.const_apply, hiddenKernel_apply,
      Probability.pi_gaussianReal_eq_withDensity_prod_gaussianPDF fun _ ↦ one_ne_zero, volume_pi]
  have : IsMarkovKernel ((Kernel.const (ι → Bool) volume).withDensity g) := hk ▸ inferInstance
  rw [hk, Measure.withDensity_compProd_withDensity (measurable_of_countable _) hg,
    Measure.compProd_const]
  refine withDensity_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [g, gaussianPDF_def]
  rw [gaussBinaryWeight_eq_mul_prod_gaussianPDFReal ξ hβ, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_prod_of_nonneg fun μ _ ↦ gaussianPDFReal_nonneg _ _ _]

variable [DecidableEq ι]

/-- Total mass of the unnormalised joint measure, in the form used to normalise its density. -/
theorem lintegral_gaussBinaryWeight {β : ℝ} (hβ : 0 ≤ β) :
    ∫⁻ p, ENNReal.ofReal (gaussBinaryWeight ξ β p.1 p.2) ∂(Measure.count.prod volume) =
      ENNReal.ofReal ((2 * π) ^ ((Fintype.card κ : ℝ) / 2) * hopfieldPartition ξ β) := by
  rw [← setLIntegral_univ, ← withDensity_apply _ .univ, withDensity_gaussBinaryWeight ξ hβ,
    Measure.compProd_apply_univ]
  simp only [withDensity_apply _ .univ, setLIntegral_univ, lintegral_count, tsum_fintype]
  rw [hopfieldPartition_def, mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]

omit [DecidableEq ι] in
/-- The total unnormalised Gaussian–binary weight is strictly positive for every real `β`. -/
theorem lintegral_gaussBinaryWeight_pos (β : ℝ) :
    0 < ∫⁻ p, ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)
      ∂(Measure.count.prod volume) := by
  classical
  rcases le_total 0 β with hβ | hβ
  · rw [lintegral_gaussBinaryWeight ξ hβ]
    exact ENNReal.ofReal_pos.2 (mul_pos (by positivity) (hopfieldPartition_pos ξ β))
  · rw [gaussBinaryWeight_of_nonpos ξ hβ, lintegral_gaussBinaryWeight ξ le_rfl]
    exact ENNReal.ofReal_pos.2 (mul_pos (by positivity) (hopfieldPartition_pos ξ 0))

omit [DecidableEq ι] in
/-- The total unnormalised Gaussian–binary weight is finite for every real `β`. -/
theorem lintegral_gaussBinaryWeight_ne_top (β : ℝ) :
    ∫⁻ p, ENNReal.ofReal (gaussBinaryWeight ξ β p.fst p.snd)
      ∂(Measure.count.prod volume) ≠ ∞ := by
  classical
  rcases le_total 0 β with hβ | hβ
  · rw [lintegral_gaussBinaryWeight ξ hβ]
    exact ENNReal.ofReal_ne_top
  · rw [gaussBinaryWeight_of_nonpos ξ hβ, lintegral_gaussBinaryWeight ξ le_rfl]
    exact ENNReal.ofReal_ne_top

/-- **Hubbard–Stratonovich partition identity.** Integrating over the binary visible and real
hidden layers gives the Hopfield partition function times the mass of the free Gaussian. -/
theorem integral_gaussBinaryWeight {β : ℝ} (hβ : 0 ≤ β) :
    ∫ p, gaussBinaryWeight ξ β p.1 p.2 ∂(Measure.count.prod volume) =
      (2 * π) ^ ((Fintype.card κ : ℝ) / 2) * hopfieldPartition ξ β := by
  rw [integral_eq_lintegral_of_nonneg_ae _ (measurable_gaussBinaryWeight ξ β).aestronglyMeasurable,
    lintegral_gaussBinaryWeight ξ hβ, ENNReal.toReal_ofReal]
  · exact mul_nonneg (by positivity) (hopfieldPartition_pos ξ β).le
  · exact .of_forall fun p ↦ (gaussBinaryWeight_pos ξ β p.1 p.2).le

end TauCeti.Hopfield
