/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure

import TauCeti.MeasureTheory.Constructions.Pi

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
* `TauCeti.LatticeFieldTheory.IsAdmissible.differentiable_complexMGF`: the Laplace transform of an
  admissible single-site measure is entire.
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
/-- If the product of copies of `ρ` integrates a continuous function without zeros, then `ρ` is
finite on bounded intervals, and so σ-finite. -/
private theorem sigmaFinite_of_integrable_pi [Nonempty V] {F : (V → ℝ) → ℂ} (hF : Continuous F)
    (h0 : ∀ φ, F φ ≠ 0) (hi : Integrable F (Measure.pi fun _ : V ↦ ρ)) : SigmaFinite ρ := by
  have hfin (n : ℕ) : ρ (Set.Icc (-n : ℝ) n) < ⊤ := by
    obtain ⟨φ₀, -, hmin⟩ := (isCompact_univ_pi fun _ : V ↦
      isCompact_Icc (a := (-n : ℝ)) (b := n)).exists_isMinOn
        ⟨0, fun _ _ ↦ by simp⟩ hF.norm.continuousOn
    have hbox : Measure.pi (fun _ : V ↦ ρ) (Set.univ.pi fun _ ↦ Set.Icc (-n : ℝ) n) < ⊤ :=
      (measure_mono fun φ hφ ↦ hmin hφ).trans_lt
        (hi.measure_norm_ge_lt_top (norm_pos_iff.mpr (h0 φ₀)))
    have : IsFiniteMeasure (Measure.pi fun _ : V ↦ ρ.restrict (Set.Icc (-n : ℝ) n)) := by
      rw [← Measure.restrict_pi_pi_of_measurableSet _ fun _ ↦ measurableSet_Icc]
      exact ⟨by simpa using hbox⟩
    rcases eq_zero_or_neZero (ρ.restrict (Set.Icc (-n : ℝ) n)) with h | h
    · simp [Measure.restrict_eq_zero.mp h]
    · have := Measure.isFiniteMeasure_of_pi
        (μ := fun _ : V ↦ ρ.restrict (Set.Icc (-n : ℝ) n)) (Classical.arbitrary V)
      simpa using measure_lt_top (ρ.restrict (Set.Icc (-n : ℝ) n)) Set.univ
  exact ⟨⟨{
    set := fun n ↦ Set.Icc (-n : ℝ) n
    set_mem := fun _ ↦ trivial
    finite := hfin
    spanning := Set.eq_univ_of_forall fun x ↦
      Set.mem_iUnion.mpr ((exists_nat_ge |x|).imp fun _ h ↦ abs_le.mp h) }⟩⟩

/-- For a single-site measure that is not σ-finite the integral diverges, and the partition function
in a complex field has the value zero. -/
theorem complexPartitionFunction_of_not_sigmaFinite [Nonempty V] (hρ : ¬ SigmaFinite ρ)
    (J : Sym2 V → ℝ) (h : V → ℂ) : complexPartitionFunction J ρ h = 0 := by
  rw [complexPartitionFunction_def]
  exact integral_undef fun hi ↦
    hρ (sigmaFinite_of_integrable_pi (by fun_prop) (fun _ ↦ Complex.exp_ne_zero _) hi)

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
      hρ (sigmaFinite_of_integrable_pi (V := Unit) (F := fun φ ↦ Complex.exp (z * φ ()))
        (by fun_prop) (fun _ ↦ Complex.exp_ne_zero _)
        (((measurePreserving_funUnique ρ Unit).integrable_comp hi.aestronglyMeasurable).mpr hi))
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

/-- The Laplace transform of an admissible measure is entire. -/
theorem IsAdmissible.differentiable_complexMGF (hρ : IsAdmissible ρ) :
    Differentiable ℂ (complexMGF id ρ) := by
  have h : integrableExpSet id ρ = Set.univ := Set.eq_univ_of_forall hρ.integrable_exp_mul
  simpa [h, differentiableOn_univ] using differentiableOn_complexMGF (X := id) (μ := ρ)

end TauCeti.LatticeFieldTheory
