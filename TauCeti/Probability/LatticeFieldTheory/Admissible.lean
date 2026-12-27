/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.IntegrableExpMul

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.ComplexMGF
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Admissible single-site measures

A lattice scalar field on a finite set `V` is a random configuration `φ : V → ℝ` whose law is a
product `ρ^{⊗V}` of copies of a probability measure `ρ` on `ℝ`, the *single-site measure*,
reweighted by `exp (∑ J_{xy} φ_x φ_y)`. The reweighting factor grows like `exp (C ∑ φ_x²)`, so
the reweighted measure is finite for every coupling `J` exactly when `exp (c φ²)` is
`ρ`-integrable for every real `c`. This file calls such a measure *admissible* and develops the
facts about admissibility that the finite-volume Gibbs measures of φ⁴ and Ising systems rely on.

## Main declarations

* `TauCeti.LatticeFieldTheory.IsAdmissible ρ`: `φ ↦ exp (c * φ ^ 2)` is `ρ`-integrable for every
  real `c`. It is the statement that Mathlib's `ProbabilityTheory.integrableExpSet` of `φ ↦ φ ^ 2`
  is all of `ℝ` (`isAdmissible_iff_integrableExpSet`).
* Integrability: an admissible measure is finite and integrates `exp (f φ)` for every
  a.e.-measurable `f` bounded above a.e. by a quadratic (`IsAdmissible.integrable_exp_of_ae_le`),
  in particular `exp (c φ² + h φ)`. It also integrates every power and every polynomial, and every
  a.e.-strongly measurable function dominated a.e. by `C exp (c φ²)`
  (`IsAdmissible.integrable_of_ae_norm_le`).
* `IsAdmissible.differentiable_complexMGF`: the Laplace transform of an admissible measure is
  entire.
* Closure properties: admissibility passes to images under `φ ↦ s φ` and `φ ↦ φ + a`, to sums,
  finite scalar multiples and smaller measures (hence to finite convex combinations), and to tilts
  by functions bounded above by a quadratic, in particular by `φ ↦ a φ² + h φ`.
* Product formula: `∫ exp (c ∑_x φ_x²) d ρ^{⊗V} = (∫ exp (c φ²) dρ)^{|V|}`
  (`integral_exp_mul_sum_sq`), and the integrand is integrable for admissible `ρ`.
* Growth: observables of polynomial growth and products of two spins are bounded by
  `C exp (c ∑_x φ_x²)` (`norm_le_abs_mul_exp_of_le_mul_one_add_pow`, `abs_mul_le_exp_sum_sq`).
* Criteria: a finite measure carried by a bounded set is admissible, as is a measure with
  `∫ exp (|φ|^α) dρ < ∞` for some `α > 2`, and a locally finite measure with a density bounded
  near infinity by `C exp (-ψ φ)` where `ψ φ / φ² → ∞`.
* Non-example: a nondegenerate Gaussian `ProbabilityTheory.gaussianReal μ v` is not admissible
  (`not_isAdmissible_gaussianReal`), although it integrates `exp (c φ²)` for small `c > 0`.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), Section 1.3 and (2.2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.LatticeFieldTheory

/-- A single-site measure `ρ` on `ℝ` is *admissible* when `φ ↦ exp (c * φ ^ 2)` is `ρ`-integrable
for every real `c`. This makes the finite-volume Gibbs measure with single-site measure `ρ` exist
for every pair coupling. -/
def IsAdmissible (ρ : Measure ℝ) : Prop :=
  ∀ c : ℝ, Integrable (fun φ : ℝ ↦ Real.exp (c * φ ^ 2)) ρ

variable {ρ ν : Measure ℝ}

/-- The definition of admissibility, as an `Iff` for establishing and using it: `ρ` is admissible
exactly when `exp (c φ²)` is `ρ`-integrable for every real `c`. -/
theorem isAdmissible_iff :
    IsAdmissible ρ ↔ ∀ c : ℝ, Integrable (fun φ : ℝ ↦ Real.exp (c * φ ^ 2)) ρ :=
  Iff.rfl

/-- Admissibility says that the exponential moments of `φ ↦ φ ^ 2` exist for every parameter. -/
theorem isAdmissible_iff_integrableExpSet :
    IsAdmissible ρ ↔ integrableExpSet (fun φ : ℝ ↦ φ ^ 2) ρ = Set.univ := by
  simp [IsAdmissible, Set.eq_univ_iff_forall, integrableExpSet]

/-- The zero measure is admissible. -/
@[simp]
theorem isAdmissible_zero : IsAdmissible (0 : Measure ℝ) :=
  fun _ ↦ integrable_zero_measure

namespace IsAdmissible

/-- The defining property of an admissible measure. -/
theorem integrable_exp_mul_sq (hρ : IsAdmissible ρ) (c : ℝ) :
    Integrable (fun φ : ℝ ↦ Real.exp (c * φ ^ 2)) ρ :=
  hρ c

/-- For an admissible measure, a bound on the Bochner integral of `exp (c φ²)` is a bound on its
lower Lebesgue integral. -/
theorem lintegral_exp_mul_sq_le_of_integral_le (hρ : IsAdmissible ρ) {c : ℝ} {C : ℝ≥0}
    (h : ∫ φ, Real.exp (c * φ ^ 2) ∂ρ ≤ C) :
    ∫⁻ φ, ENNReal.ofReal (Real.exp (c * φ ^ 2)) ∂ρ ≤ C := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hρ.integrable_exp_mul_sq c)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_coe_nnreal

/-- An admissible measure is finite: take `c = 0`. -/
theorem isFiniteMeasure (hρ : IsAdmissible ρ) : IsFiniteMeasure ρ := by
  have h := hρ 0
  simp only [zero_mul, Real.exp_zero] at h
  exact (integrable_const_iff.mp h).resolve_left one_ne_zero

/-- An admissible measure integrates every a.e.-strongly measurable function dominated a.e. by
`C * exp (c * φ ^ 2)`. -/
theorem integrable_of_ae_norm_le {E : Type*} [NormedAddCommGroup E] (hρ : IsAdmissible ρ)
    {F : ℝ → E} (hF : AEStronglyMeasurable F ρ) (C c : ℝ)
    (hFC : ∀ᵐ φ ∂ρ, ‖F φ‖ ≤ C * Real.exp (c * φ ^ 2)) : Integrable F ρ :=
  ((hρ c).const_mul C).mono' hF hFC

/-- An admissible measure integrates `exp (f φ)` for every a.e.-measurable `f` bounded above a.e.
by a quadratic `a φ² + b`. -/
theorem integrable_exp_of_ae_le (hρ : IsAdmissible ρ) {f : ℝ → ℝ} (hf : AEMeasurable f ρ)
    (a b : ℝ) (hfab : ∀ᵐ φ ∂ρ, f φ ≤ a * φ ^ 2 + b) : Integrable (fun φ ↦ Real.exp (f φ)) ρ :=
  integrable_exp_of_ae_le_add hf (hρ a) b hfab

/-- An admissible measure integrates `exp (c φ² + h φ)` for all real `c` and `h`, since
`h φ ≤ φ² + h² / 4`. -/
theorem integrable_exp_quadratic (hρ : IsAdmissible ρ) (c h : ℝ) :
    Integrable (fun φ : ℝ ↦ Real.exp (c * φ ^ 2 + h * φ)) ρ :=
  hρ.integrable_exp_of_ae_le (by fun_prop) (c + 1) (h ^ 2 / 4)
    (ae_of_all _ fun φ ↦ by nlinarith [sq_nonneg (φ - h / 2)])

/-- An admissible measure has exponential moments of every order: the moment generating
function of the coordinate is finite everywhere. -/
theorem integrable_exp_mul (hρ : IsAdmissible ρ) (h : ℝ) :
    Integrable (fun φ : ℝ ↦ Real.exp (h * φ)) ρ := by
  simpa using hρ.integrable_exp_quadratic 0 h

/-- The Laplace transform of an admissible measure is entire. -/
theorem differentiable_complexMGF (hρ : IsAdmissible ρ) : Differentiable ℂ (complexMGF id ρ) :=
  differentiable_complexMGF_of_integrableExpSet_eq_univ
    (Set.eq_univ_of_forall hρ.integrable_exp_mul)

/-- An admissible measure has moments of every order. -/
theorem integrable_pow (hρ : IsAdmissible ρ) (n : ℕ) : Integrable (fun φ : ℝ ↦ φ ^ n) ρ :=
  integrable_pow_of_integrable_exp_mul (X := fun φ ↦ φ) one_ne_zero (hρ.integrable_exp_mul 1)
    (hρ.integrable_exp_mul (-1)) n

/-- An admissible measure integrates every polynomial. -/
theorem integrable_polynomial_eval (hρ : IsAdmissible ρ) (p : Polynomial ℝ) :
    Integrable (fun φ : ℝ ↦ p.eval φ) ρ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ ↦ (hρ.integrable_pow i).const_mul _

/-- Admissibility passes to the image under `φ ↦ s φ`. -/
theorem map_const_mul (hρ : IsAdmissible ρ) (s : ℝ) : IsAdmissible (ρ.map (s * ·)) := by
  intro c
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  convert hρ (c * s ^ 2) using 3 with φ
  rw [Function.comp_apply]
  ring_nf

/-- Admissibility passes to the image under `φ ↦ φ + a`, since `(φ + a)² ≤ 2 φ² + 2 a²`. -/
theorem map_add_const (hρ : IsAdmissible ρ) (a : ℝ) : IsAdmissible (ρ.map (· + a)) := by
  intro c
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact hρ.integrable_exp_of_ae_le (f := fun φ ↦ c * (φ + a) ^ 2) (by fun_prop) (2 * |c|)
    (2 * |c| * a ^ 2) (ae_of_all _ fun φ ↦ by
      nlinarith [mul_nonneg (abs_nonneg c) (sq_nonneg (φ - a)), le_abs_self c, sq_nonneg (φ + a)])

/-- Admissibility passes to smaller measures, in particular to restrictions. -/
theorem mono (hρ : IsAdmissible ρ) (hνρ : ν ≤ ρ) : IsAdmissible ν :=
  fun c ↦ (hρ c).mono_measure hνρ

/-- Admissibility passes to finite multiples. -/
theorem smul (hρ : IsAdmissible ρ) {r : ℝ≥0∞} (hr : r ≠ ∞) : IsAdmissible (r • ρ) :=
  fun c ↦ (hρ c).smul_measure hr

/-- Admissibility passes to tilts `ρ.tilted f` by functions bounded above a.e. by a quadratic
`a φ² + b`. -/
theorem tilted_of_ae_le (hρ : IsAdmissible ρ) {f : ℝ → ℝ} (a b : ℝ)
    (hfab : ∀ᵐ φ ∂ρ, f φ ≤ a * φ ^ 2 + b) : IsAdmissible (ρ.tilted f) := by
  by_cases hf : AEMeasurable f ρ
  swap
  · rw [tilted_of_not_aemeasurable hf]
    exact isAdmissible_zero
  have hexp (c : ℝ) : Integrable (fun φ ↦ Real.exp (f φ) * Real.exp (c * φ ^ 2)) ρ := by
    refine (hρ.integrable_exp_of_ae_le (f := fun φ ↦ f φ + c * φ ^ 2) (by fun_prop) (a + c) b
      (hfab.mono fun φ hφ ↦ by linarith)).congr (ae_of_all _ fun φ ↦ Real.exp_add _ _)
  intro c
  rw [integrable_tilted_iff (by simpa using hexp 0)]
  exact hexp c

/-- Admissibility passes to the tilt by `φ ↦ a φ² + h φ`, the measure proportional to
`exp (a φ² + h φ) ρ`. -/
theorem tilted_quadratic (hρ : IsAdmissible ρ) (a h : ℝ) :
    IsAdmissible (ρ.tilted fun φ ↦ a * φ ^ 2 + h * φ) :=
  hρ.tilted_of_ae_le (a + 1) (h ^ 2 / 4)
    (ae_of_all _ fun φ ↦ by nlinarith [sq_nonneg (φ - h / 2)])

/-- For an admissible single-site measure `ρ` and a finite set `V`, the function
`φ ↦ exp (c ∑_x φ_x²)` is integrable for the product measure `ρ^{⊗V}`. -/
theorem integrable_exp_mul_sum_sq (hρ : IsAdmissible ρ) {V : Type*} [Fintype V] (c : ℝ) :
    Integrable (fun φ : V → ℝ ↦ Real.exp (c * ∑ x, φ x ^ 2)) (Measure.pi fun _ : V ↦ ρ) := by
  have := hρ.isFiniteMeasure
  simp_rw [Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod fun _ ↦ hρ c

end IsAdmissible

/-- A sum of measures is admissible exactly when both summands are. -/
@[simp]
theorem isAdmissible_add_iff : IsAdmissible (ρ + ν) ↔ IsAdmissible ρ ∧ IsAdmissible ν := by
  simp only [IsAdmissible, integrable_add_measure, forall_and]

/-- A sum of admissible measures is admissible. -/
theorem IsAdmissible.add (hρ : IsAdmissible ρ) (hν : IsAdmissible ν) : IsAdmissible (ρ + ν) :=
  isAdmissible_add_iff.mpr ⟨hρ, hν⟩

/-- A finite sum of measures is admissible exactly when every summand is. With
`IsAdmissible.smul`, finite convex combinations of admissible measures are admissible. -/
@[simp]
theorem isAdmissible_finsetSum_iff {ι : Type*} (s : Finset ι) {ρ : ι → Measure ℝ} :
    IsAdmissible (∑ i ∈ s, ρ i) ↔ ∀ i ∈ s, IsAdmissible (ρ i) := by
  simp only [IsAdmissible, integrable_finsetSum_measure]
  exact forall_comm.trans (forall_congr' fun _ ↦ forall_comm)

/-- The product formula: `∫ exp (c ∑_x φ_x²) d ρ^{⊗V} = (∫ exp (c φ²) dρ)^{|V|}`. -/
theorem integral_exp_mul_sum_sq {V : Type*} [Fintype V] [SigmaFinite ρ] (c : ℝ) :
    ∫ φ : V → ℝ, Real.exp (c * ∑ x, φ x ^ 2) ∂(Measure.pi fun _ ↦ ρ) =
      (∫ φ, Real.exp (c * φ ^ 2) ∂ρ) ^ Fintype.card V := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  exact integral_fintype_prod_eq_pow (μ := ρ) fun φ ↦ Real.exp (c * φ ^ 2)

/-- A finite measure carried by a bounded set is admissible. -/
theorem isAdmissible_of_ae_abs_le [IsFiniteMeasure ρ] {R : ℝ} (h : ∀ᵐ φ ∂ρ, |φ| ≤ R) :
    IsAdmissible ρ := fun _ ↦
  integrable_exp_mul_of_mem_Icc (X := fun φ ↦ φ ^ 2) (a := 0) (b := R ^ 2) (by fun_prop)
    (h.mono fun φ hφ ↦ ⟨sq_nonneg φ, sq_le_sq' (abs_le.mp hφ).1 (abs_le.mp hφ).2⟩)

/-- A Dirac measure is admissible. -/
@[simp]
theorem isAdmissible_dirac (a : ℝ) : IsAdmissible (Measure.dirac a) :=
  isAdmissible_of_ae_abs_le (R := |a|) (by simp [ae_dirac_eq])

/-- A measure with `∫ exp (|φ| ^ α) dρ < ∞` for some `α > 2` is admissible, because
`c φ² ≤ |φ| ^ α + K` for a constant `K` depending on `c` and `α`. -/
theorem isAdmissible_of_integrable_exp_abs_rpow {α : ℝ} (hα : 2 < α)
    (h : Integrable (fun φ : ℝ ↦ Real.exp (|φ| ^ α)) ρ) : IsAdmissible ρ := by
  intro c
  -- With `M = max 1 c` and `R = M ^ (α - 2)⁻¹`, so that `R ^ (α - 2) = M`, the bound
  -- `c φ² ≤ M R²` holds on `|φ| ≤ R`, and `c φ² ≤ |φ| ^ (α - 2) φ² = |φ| ^ α` beyond.
  set M := max 1 c
  set R := M ^ (α - 2)⁻¹
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hRM : R ^ (α - 2) = M := Real.rpow_inv_rpow hM (by linarith)
  have hbound (φ : ℝ) : c * φ ^ 2 ≤ |φ| ^ α + M * R ^ 2 := by
    have hcM : c * φ ^ 2 ≤ M * φ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hα0 : 0 ≤ |φ| ^ α := Real.rpow_nonneg (abs_nonneg φ) α
    rcases le_or_gt |φ| R with hφ | hφ
    · nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp hφ).1 (abs_le.mp hφ).2) hM]
    · have hR : 0 ≤ R := Real.rpow_nonneg hM _
      have hφ0 : 0 < |φ| := hR.trans_lt hφ
      have hsplit : |φ| ^ α = |φ| ^ (α - 2) * φ ^ 2 := by
        rw [← sq_abs φ, ← Real.rpow_natCast, ← Real.rpow_add hφ0]
        norm_num
      have hpow : M ≤ |φ| ^ (α - 2) :=
        hRM ▸ Real.rpow_le_rpow hR hφ.le (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hpow (sq_nonneg φ), mul_nonneg hM (sq_nonneg R)]
  exact integrable_exp_of_ae_le_add (by fun_prop) h (M * R ^ 2) (ae_of_all _ hbound)

/-- A measure `volume.withDensity g`, finite on compact sets, whose density is bounded near
infinity by `C * exp (-ψ φ)` with `ψ φ / φ² → ∞`, is admissible. -/
theorem isAdmissible_withDensity {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g)
    [IsFiniteMeasureOnCompacts (volume.withDensity g)] {ψ : ℝ → ℝ} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hgψ : ∀ᶠ φ in cocompact ℝ, g φ ≤ C * ENNReal.ofReal (Real.exp (-ψ φ)))
    (hψ : Tendsto (fun φ ↦ ψ φ / φ ^ 2) (cocompact ℝ) atTop) :
    IsAdmissible (volume.withDensity g) := by
  intro c
  obtain ⟨K, hK, hKc⟩ := hasBasis_cocompact.eventually_iff.mp
    (hgψ.and (hψ.eventually_ge_atTop (|c| + 1)))
  -- Off the compact set `K`, `g φ * exp (c φ²) ≤ C * exp (-φ²)`.
  have hpt (φ : ℝ) (hφ : φ ∈ Kᶜ) :
      g φ * ‖Real.exp (c * φ ^ 2)‖ₑ ≤ C * ENNReal.ofReal (Real.exp (-1 * φ ^ 2)) := by
    obtain ⟨hgφ, hψφ⟩ := hKc hφ
    have hφ0 : φ ≠ 0 := by
      rintro rfl
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero] at hψφ
      linarith [abs_nonneg c]
    have hψφ' : (|c| + 1) * φ ^ 2 ≤ ψ φ := (le_div_iff₀ (by positivity)).mp hψφ
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    calc g φ * ENNReal.ofReal (Real.exp (c * φ ^ 2))
        ≤ C * ENNReal.ofReal (Real.exp (-ψ φ)) * ENNReal.ofReal (Real.exp (c * φ ^ 2)) := by
          gcongr
      _ = C * ENNReal.ofReal (Real.exp (-ψ φ + c * φ ^ 2)) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      _ ≤ C * ENNReal.ofReal (Real.exp (-1 * φ ^ 2)) := by
          gcongr
          nlinarith [le_abs_self c, sq_nonneg φ]
  rw [← integrableOn_univ, ← Set.union_compl_self K, integrableOn_union]
  refine ⟨(by fun_prop : Continuous fun φ : ℝ ↦ Real.exp (c * φ ^ 2)).continuousOn
    |>.integrableOn_compact hK, (by fun_prop), ?_⟩
  rw [HasFiniteIntegral, restrict_withDensity hK.isClosed.measurableSet.compl,
    lintegral_withDensity_eq_lintegral_mul₀ hg.restrict (by fun_prop)]
  calc ∫⁻ φ in Kᶜ, (g * fun φ ↦ ‖Real.exp (c * φ ^ 2)‖ₑ) φ
      ≤ ∫⁻ φ in Kᶜ, C * ENNReal.ofReal (Real.exp (-1 * φ ^ 2)) :=
        setLIntegral_mono (by fun_prop) hpt
    _ ≤ ∫⁻ φ, C * ENNReal.ofReal (Real.exp (-1 * φ ^ 2)) := setLIntegral_le_lintegral _ _
    _ = C * ∫⁻ φ, ENNReal.ofReal (Real.exp (-1 * φ ^ 2)) := lintegral_const_mul _ (by fun_prop)
    _ < ∞ := ENNReal.mul_lt_top hC.lt_top (integrable_exp_neg_mul_sq one_pos).lintegral_lt_top

/-- A Gaussian measure on `ℝ` with nonzero variance is not admissible: against
`gaussianReal μ v`, the function `exp (φ² / (2 v))` is not integrable. -/
theorem not_isAdmissible_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ IsAdmissible (gaussianReal μ v) := by
  intro h
  -- Standardize: `(gaussianReal μ v).map (fun φ ↦ (√v)⁻¹ * (φ - μ))` is `gaussianReal 0 1`.
  have hv' : (0 : ℝ) < v := by positivity
  have h1 : IsAdmissible (gaussianReal 0 1) := by
    convert (h.map_add_const (-μ)).map_const_mul (√(v : ℝ))⁻¹ using 1
    rw [gaussianReal_map_add_const, gaussianReal_map_const_mul, add_neg_cancel, mul_zero]
    congr 1
    ext
    simp [inv_pow, Real.sq_sqrt hv'.le, hv'.ne']
  have := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 (1 / 2)).mp
    (by simpa [integrableExpSet] using h1.integrable_exp_mul_sq (1 / 2))
  norm_num at this

/-! ### Observables of Gaussian growth

An observable `F` with `‖F φ‖ ≤ C exp (c ∑_x φ_x²)` is integrable for `ρ^{⊗V}` when `ρ` is
admissible. -/

section Growth

variable {V : Type*} [Fintype V]

/-- An observable of polynomial growth `‖F φ‖ ≤ C (1 + ∑_x φ_x²)^k` has at most Gaussian growth. -/
theorem norm_le_abs_mul_exp_of_le_mul_one_add_pow {E : Type*} [NormedAddCommGroup E]
    {F : (V → ℝ) → E} {C : ℝ} {k : ℕ} {φ : V → ℝ}
    (h : ‖F φ‖ ≤ C * (1 + ∑ x, φ x ^ 2) ^ k) :
    ‖F φ‖ ≤ |C| * Real.exp (k * ∑ x, φ x ^ 2) := by
  have : 0 ≤ ∑ x, φ x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  calc ‖F φ‖ ≤ C * (1 + ∑ x, φ x ^ 2) ^ k := h
    _ ≤ |C| * (1 + ∑ x, φ x ^ 2) ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * Real.exp (∑ x, φ x ^ 2) ^ k := by
      gcongr
      linarith [Real.add_one_le_exp (∑ x, φ x ^ 2)]
    _ = |C| * Real.exp (k * ∑ x, φ x ^ 2) := by rw [← Real.exp_natCast_mul]

/-- The product of two spins has at most Gaussian growth: `|φ_x φ_y| ≤ exp (∑_z φ_z²)`. -/
theorem abs_mul_le_exp_sum_sq (φ : V → ℝ) (x y : V) :
    |φ x * φ y| ≤ Real.exp (∑ z, φ z ^ 2) := by
  have h (z : V) : φ z ^ 2 ≤ ∑ z, φ z ^ 2 :=
    Finset.single_le_sum (f := fun z ↦ φ z ^ 2) (fun z _ ↦ sq_nonneg _) (Finset.mem_univ z)
  refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [abs_mul]
  nlinarith [sq_nonneg (|φ x| - |φ y|), sq_abs (φ x), sq_abs (φ y), h x, h y]

end Growth

end TauCeti.LatticeFieldTheory
