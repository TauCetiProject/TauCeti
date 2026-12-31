/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Fourier.ZMod
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.CompactAbelian.Transform
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.PontryaginDual.Pairing
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The compact Fourier transform on particular groups

The compact Fourier transform `TauCeti.cft` specialises to the Fourier transforms already defined on
particular groups:

* on a compact abelian group, written multiplicatively, it is integration of `f` against the
  conjugates of the elements of the Pontryagin dual, for the normalised Haar measure
  `TauCeti.haarProb`;
* on a finite abelian group it is the average `𝔼 x, f x * conj (ψ x)`;
* on `ZMod N` it is `N⁻¹` times the discrete Fourier transform `ZMod.dft`;
* on the circle `AddCircle T` it gives the Fourier coefficients `AddCircle.fourierCoeff`.

## Main results

* `TauCeti.cft_toAddChar`: the formula over the Pontryagin dual.
* `TauCeti.cft_eq_expect`: the formula on a finite group.
* `TauCeti.cft_indicator_singleton`: the Fourier coefficients of the indicator function of a point.
* `TauCeti.cft_zmod_eq_dft`: comparison with `ZMod.dft`.
* `TauCeti.cft_haarAddCircle_eq_fourierCoeff`: comparison with
  `AddCircle.fourierCoeff`.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate ZMod

namespace TauCeti

section PontryaginDual

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The Fourier coefficient of `f` at the additive character attached to an element `χ` of the
Pontryagin dual of `Multiplicative G` is the integral of `conj χ * f` for the normalised Haar
measure of the compact group `Multiplicative G`. -/
theorem cft_toAddChar (f : G → ℂ) (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (χ : PontryaginDual (Multiplicative G)) :
    cft f μ χ.toAddChar =
      ∫ g, conj (χ g : ℂ) * f g.toAdd ∂haarProb (Multiplicative G) := by
  have h : @Eq (Measure (Multiplicative G)) μ (haarProb (Multiplicative G)) :=
    eq_haarProb_of_isMulLeftInvariant_of_isProbabilityMeasure (Multiplicative G) μ
  -- `Multiplicative G` is a type synonym of `G` with the same σ-algebra, so an integral over it is
  -- by definition the integral over `G` of the function composed with `Multiplicative.ofAdd`.
  have h_integral (F : Multiplicative G → ℂ) :
      ∫ g, F g ∂haarProb (Multiplicative G) = ∫ x, F (.ofAdd x) ∂μ := by
    rw [← h]
    rfl
  rw [h_integral, cft_def]
  simp only [PontryaginDual.toAddChar_apply, toAdd_ofAdd, mul_comm]

end PontryaginDual

section Finite

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- The Fourier coefficients of the indicator function of a point. -/
theorem cft_indicator_singleton [MeasurableSingletonClass G] (a : G) (μ : Measure G)
    (ψ : AddChar G Circle) :
    cft (({a} : Set G).indicator 1) μ ψ = μ.real {a} * conj (ψ a : ℂ) := by
  have h : (fun x ↦ ({a} : Set G).indicator (1 : G → ℂ) x * conj (ψ x : ℂ)) =
      ({a} : Set G).indicator fun x ↦ conj (ψ x : ℂ) := by
    ext x
    by_cases hx : x ∈ ({a} : Set G) <;> simp [hx]
  rw [cft_def, h, integral_indicator (measurableSet_singleton a), integral_singleton,
    Complex.real_smul]

variable [Fintype G] [MeasurableSingletonClass G] (μ : Measure G) [μ.IsAddLeftInvariant]
  [IsProbabilityMeasure μ]

/-- On a finite abelian group with its invariant probability measure, the compact Fourier transform
is the normalised discrete Fourier transform. -/
theorem cft_eq_expect (f : G → ℂ) (ψ : AddChar G Circle) :
    cft f μ ψ = 𝔼 x, f x * conj (ψ x : ℂ) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : BorelSpace G := inferInstance
  have : μ.IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ .univ
    isCompact_univ (by simp) (by simp) (by simp)
  have hμ : ProbabilityTheory.uniformOn .univ = μ :=
    Measure.isAddLeftInvariant_eq_of_measure_univ_eq _ _ (by simp)
  rw [cft_def, ← hμ, Probability.integral_uniformOn_univ_eq_expect]

end Finite

section ZMod

variable {N : ℕ} [NeZero N] (μ : Measure (ZMod N)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

/-- On `ZMod N` with its invariant probability measure, the compact Fourier transform is `N⁻¹`
times the discrete Fourier transform, under the indexing `AddChar.zmod` of the characters. -/
theorem cft_zmod_eq_dft (f : ZMod N → ℂ) (k : ZMod N) :
    cft f μ (AddChar.zmod N k) = (N : ℂ)⁻¹ • 𝓕 f k := by
  have h_zmod (j : ZMod N) : AddChar.zmod N k j = ZMod.toCircle (k * j) := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective j
    refine Circle.ext ?_
    rw [AddChar.zmod_intCast, ← Int.cast_mul (α := ZMod N), ZMod.toCircle_intCast,
      Circle.coe_exp]
    push_cast
    ring_nf
  have h (j : ZMod N) : conj (AddChar.zmod N k j : ℂ) = ZMod.stdAddChar (-(j * k)) := by
    rw [AddChar.map_neg_eq_conj, ZMod.stdAddChar_apply, mul_comm j k, h_zmod]
  simp_rw [cft_eq_expect, ZMod.dft_apply, Finset.expect_univ, h, smul_eq_mul, mul_comm (f _),
    ZMod.card, ← NNRat.cast_smul_eq_nnqsmul ℂ]
  simp

/-- Every Fourier coefficient of the indicator function of `{0}` on `ZMod N` is `1 / N`. -/
theorem cft_zmod_indicator_zero (ψ : AddChar (ZMod N) Circle) :
    cft (({0} : Set (ZMod N)).indicator 1) μ ψ = 1 / N := by
  simp [cft_eq_expect, Pi.single_apply, ← NNRat.cast_smul_eq_nnqsmul ℂ]

end ZMod

section AddCircle

variable {T : ℝ} [Fact (0 < T)]

/-- On the circle `AddCircle T`, the compact Fourier transform at the character
`x ↦ exp (2πi n x / T)` is the `n`-th Fourier coefficient. -/
theorem cft_haarAddCircle_eq_fourierCoeff (f : AddCircle T → ℂ) (n : ℤ) :
    cft f AddCircle.haarAddCircle (fourierPontryaginDual n).toAddChar =
      AddCircle.fourierCoeff f n := by
  rw [cft_def, AddCircle.fourierCoeff]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [PontryaginDual.toAddChar_apply, coe_fourierPontryaginDual, toAdd_ofAdd,
    smul_eq_mul, AddCircle.fourier_neg, mul_comm (f x)]

end AddCircle

end TauCeti

end
