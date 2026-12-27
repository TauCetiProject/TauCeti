/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Partition functions of lattice fields in a complex external field

For a coupling `J` on a finite set `V`, a single-site measure `ρ` on `ℝ` and a complex external
field `h : V → ℂ`, the partition function in the field `h` is
`Z_{V,J,ρ}(h) = ∫ exp (-H_{V,J}(φ) + ∑_x h_x φ_x) dρ^{⊗V}(φ)`. Divided by its value at `h = 0`, it
is the joint Laplace transform of the field under the Gibbs measure. Its zeros are the subject of
the Lee–Yang theorem (`TauCeti.LatticeFieldTheory.leeYang`, for the Ising single-site measure).

## Main declarations

* `TauCeti.LatticeFieldTheory.complexPartitionFunction J ρ h`: the partition function in a complex
  field. At `h = 0` it is the partition function (`complexPartitionFunction_zero_right`), it is
  even for an even `ρ` (`complexPartitionFunction_neg`), and without coupling it is the product of
  the single-site Laplace transforms (`complexPartitionFunction_zero_left`).
* `TauCeti.LatticeFieldTheory.integral_cexp_sum_gibbsMeasure`: the joint Laplace transform of the
  Gibbs measure is `Z(h) / Z(0)`; `complexMGF_sum_gibbsMeasure` is the case of a linear combination
  of the field.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.LatticeFieldTheory

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {J : Sym2 V → ℝ} {ρ : Measure ℝ}

/-- The partition function `Z_{V,J,ρ}(h) = ∫ exp (-H_{V,J}(φ) + ∑_x h_x φ_x) dρ^{⊗V}(φ)` in a
complex external field `h`. -/
def complexPartitionFunction (J : Sym2 V → ℝ) (ρ : Measure ℝ) (h : V → ℂ) : ℂ :=
  ∫ φ, Complex.exp ((-hamiltonian J φ : ℝ) + ∑ x, h x * φ x) ∂Measure.pi fun _ : V ↦ ρ

/-- The partition function in a complex field as an integral. -/
theorem complexPartitionFunction_def (J : Sym2 V → ℝ) (ρ : Measure ℝ) (h : V → ℂ) :
    complexPartitionFunction J ρ h =
      ∫ φ, Complex.exp ((-hamiltonian J φ : ℝ) + ∑ x, h x * φ x) ∂Measure.pi fun _ : V ↦ ρ := by
  rw [complexPartitionFunction]

/-- In zero field, the partition function is the one of the coupling. Both sides vanish for an
unstable triple. -/
@[simp]
theorem complexPartitionFunction_zero_right (J : Sym2 V → ℝ) (ρ : Measure ℝ) :
    complexPartitionFunction J ρ 0 = (partitionFunction J ρ).toReal := by
  rw [complexPartitionFunction_def, toReal_partitionFunction, ← integral_complex_ofReal]
  simp

/-- The partition function in a complex field depends only on the coupling between distinct
sites. -/
theorem complexPartitionFunction_congr {J' : Sym2 V → ℝ}
    (hJ : ∀ x y, x ≠ y → J s(x, y) = J' s(x, y)) (h : V → ℂ) :
    complexPartitionFunction J ρ h = complexPartitionFunction J' ρ h := by
  simp_rw [complexPartitionFunction_def, hamiltonian_congr hJ]

/-- Relabelling the sites along a bijection `e : W ≃ V` does not change the partition function in a
complex field. -/
theorem complexPartitionFunction_comp_equiv (e : W ≃ V) (J : Sym2 V → ℝ) (h : V → ℂ) :
    complexPartitionFunction (J ∘ Sym2.map e) ρ (h ∘ e) = complexPartitionFunction J ρ h := by
  have hmp : MeasurePreserving (· ∘ e) (Measure.pi fun _ : V ↦ ρ) (Measure.pi fun _ : W ↦ ρ) :=
    measurePreserving_pi_comp_equiv _ e
  have hmeas : Measurable fun φ : W → ℝ ↦
      Complex.exp ((-hamiltonian (J ∘ Sym2.map e) φ : ℝ) + ∑ x, (h ∘ e) x * φ x) := by fun_prop
  rw [complexPartitionFunction_def, complexPartitionFunction_def, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
  simp_rw [hamiltonian_comp_equiv, Function.comp_apply]
  congr! with φ
  exact Equiv.sum_comp e fun x ↦ h x * φ x

omit [DecidableEq V] in
/-- If a product of copies of `ρ` integrates the exponential of a complex function, then `ρ` is
σ-finite. -/
private theorem sigmaFinite_of_integrable_cexp_pi [Nonempty V] {f : (V → ℝ) → ℂ}
    (hf : Integrable (fun φ ↦ Complex.exp (f φ)) (Measure.pi fun _ : V ↦ ρ)) : SigmaFinite ρ := by
  rcases eq_zero_or_neZero ρ with rfl | _
  · infer_instance
  have : SigmaFinite (Measure.pi fun _ : V ↦ ρ) :=
    Measure.sigmaFinite_of_integrable_exp (f := fun φ ↦ (f φ).re)
      (by simpa only [Complex.norm_exp] using hf.norm)
  exact Measure.sigmaFinite_of_pi (μ := fun _ : V ↦ ρ) (Classical.arbitrary V)

/-- For a single-site measure that is not σ-finite the integral diverges, and the partition function
in a complex field has the value zero. -/
theorem complexPartitionFunction_of_not_sigmaFinite [Nonempty V] (hρ : ¬ SigmaFinite ρ)
    (J : Sym2 V → ℝ) (h : V → ℂ) : complexPartitionFunction J ρ h = 0 := by
  rw [complexPartitionFunction_def]
  exact integral_undef fun hi ↦ hρ (sigmaFinite_of_integrable_cexp_pi hi)

/-- For an even single-site measure, the partition function is an even function of the field. -/
@[simp]
theorem complexPartitionFunction_neg [ρ.IsNegInvariant] (J : Sym2 V → ℝ) (h : V → ℂ) :
    complexPartitionFunction J ρ (-h) = complexPartitionFunction J ρ h := by
  cases isEmpty_or_nonempty V
  · rw [Subsingleton.elim (-h) h]
  by_cases hρ : SigmaFinite ρ
  swap
  · simp_rw [complexPartitionFunction_of_not_sigmaFinite hρ]
  rw [complexPartitionFunction_def, complexPartitionFunction_def, ← integral_neg_eq_self]
  simp

/-- Without coupling, the partition function in a complex field is the product over the sites of
the Laplace transforms of the single-site measure. -/
theorem complexPartitionFunction_zero_left (h : V → ℂ) :
    complexPartitionFunction (0 : Sym2 V → ℝ) ρ h = ∏ x, complexMGF id ρ (h x) := by
  cases isEmpty_or_nonempty V
  · rw [complexPartitionFunction_def, Measure.pi_of_empty, integral_dirac]
    simp
  by_cases hρ : SigmaFinite ρ
  swap
  · -- Both sides are integrals of functions that are not integrable.
    have hz (z : ℂ) : complexMGF id ρ z = 0 := integral_undef fun hi ↦
      hρ (Measure.sigmaFinite_of_integrable_exp (f := fun φ ↦ (z * φ).re)
        (by simpa only [Complex.norm_exp, id_eq] using hi.norm))
    rw [complexPartitionFunction_of_not_sigmaFinite hρ,
      Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary V)) (hz _)]
  simp_rw [complexPartitionFunction_def, hamiltonian_zero_left, neg_zero, Complex.ofReal_zero,
    zero_add, Complex.exp_sum, complexMGF, id_eq]
  exact integral_fintype_prod_eq_prod fun x (φ : ℝ) ↦ Complex.exp (h x * φ)

/-- On at most one site, the partition function in a complex field is the product over the sites of
the Laplace transforms of the single-site measure. -/
theorem complexPartitionFunction_of_subsingleton [Subsingleton V] (J : Sym2 V → ℝ)
    (h : V → ℂ) :
    complexPartitionFunction J ρ h = ∏ x, complexMGF id ρ (h x) := by
  rw [← complexPartitionFunction_zero_left]
  exact complexPartitionFunction_congr (fun x y hxy ↦ absurd (Subsingleton.elim x y) hxy) h

/-- **The joint Laplace transform of the Gibbs measure** is the partition function in a complex
field, divided by the partition function. -/
theorem integral_cexp_sum_gibbsMeasure (J : Sym2 V → ℝ) (ρ : Measure ℝ) (h : V → ℂ) :
    ∫ φ, Complex.exp (∑ x, h x * φ x) ∂gibbsMeasure J ρ =
      complexPartitionFunction J ρ h / (partitionFunction J ρ).toReal := by
  rw [integral_gibbsMeasure, complexPartitionFunction_def, ← integral_div]
  congr with φ
  rw [Complex.real_smul, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_exp]
  ring

/-- The Laplace transform of the linear combination `∑_x q_x φ_x` of the field under the Gibbs
measure is `z ↦ Z(z q) / Z(0)`. -/
theorem complexMGF_sum_gibbsMeasure (J : Sym2 V → ℝ) (ρ : Measure ℝ) (q : V → ℝ) (z : ℂ) :
    complexMGF (fun φ : V → ℝ ↦ ∑ x, q x * φ x) (gibbsMeasure J ρ) z =
      complexPartitionFunction J ρ (fun x ↦ z * q x) / (partitionFunction J ρ).toReal := by
  rw [← integral_cexp_sum_gibbsMeasure, complexMGF]
  simp [Finset.mul_sum, mul_assoc]

end TauCeti.LatticeFieldTheory
