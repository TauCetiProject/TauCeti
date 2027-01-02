/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure

import TauCeti.Analysis.SpecialFunctions.Exp.FiniteProduct
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Correlation functions of finite-volume lattice fields

The correlation functions of a lattice scalar field on a finite set `V` are the expectations
`⟨φ_A⟩ = ∫ ∏_x φ_x ^ A(x) dμ_{V,J,ρ}` of monomials in the spins under the finite-volume Gibbs
measure `gibbsMeasure J ρ`, for multi-indices `A : V → ℕ`. This file shows that for an admissible
single-site measure all of them exist, together with all exponential moments, and records how they
transform under the symmetries of the coupling and under the spin flip.

## Main declarations

* `TauCeti.LatticeFieldTheory.IsAdmissible.integrable_gibbsMeasure_of_ae_norm_le`: for admissible
  `ρ`, every a.e.-strongly measurable function dominated a.e. by `C exp (c ∑_x φ_x²)` is integrable
  under every Gibbs measure. In particular
  `exp (∑_x h_x φ_x + c ∑_x φ_x²)` (`IsAdmissible.integrable_exp_quadratic_gibbsMeasure`), every
  monomial (`IsAdmissible.integrable_prod_pow_gibbsMeasure`) and every polynomial
  (`IsAdmissible.integrable_mvPolynomial_eval_gibbsMeasure`) in the spins are integrable, and
  every spin has moments of all orders (`IsAdmissible.memLp_eval_gibbsMeasure`). The monomial and
  polynomial integrability results rest on the domination of a monomial by `exp (∑_x φ_x²)`,
  `Finset.norm_prod_pow_le_prod_factorial_mul_exp_sum_sq`. Against `ρ^{⊗V}` itself, `exp (-H) F` is
  integrable for every such dominated `F` (`IsAdmissible.integrable_exp_neg_hamiltonian_smul`), in
  particular for every monomial (`IsAdmissible.integrable_prod_pow_mul_exp_neg_hamiltonian`).
* `TauCeti.LatticeFieldTheory.norm_le_abs_mul_exp_of_le_mul_one_add_pow`: an observable of
  polynomial growth, `‖F φ‖ ≤ C (1 + ∑_x φ_x²)^k`, satisfies such a domination.
* `TauCeti.LatticeFieldTheory.integral_gibbsMeasure_comp_equiv`: expectations after relabelling the
  sites along a bijection `e : W ≃ V`.
* `TauCeti.LatticeFieldTheory.measurePreserving_comp_perm_gibbsMeasure`: a permutation `g` of the
  sites with `J_{gx,gy} = J_{xy}` for `x ≠ y` preserves the Gibbs measure under `φ ↦ φ ∘ g`;
  `integral_comp_perm_gibbsMeasure` is the resulting invariance of expectations.
* `TauCeti.LatticeFieldTheory.integral_prod_pow_gibbsMeasure_eq_zero`: for an even single-site
  measure `⟨φ_A⟩ = 0` whenever `|A| = ∑_x A(x)` is odd; in particular every spin has mean zero
  (`integral_eval_gibbsMeasure`). The Gibbs measure is then invariant under
  the spin flip (`isNegInvariant_gibbsMeasure`), so `MeasureTheory.integral_eq_zero_of_odd` gives
  the same for every odd observable.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (1.11)–(1.12) and (1.17).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {ρ : Measure ℝ}
  {E : Type*} [NormedAddCommGroup E]

/-! ### Integrability -/

omit [DecidableEq V] in
/-- An observable of polynomial growth `‖F φ‖ ≤ C (1 + ∑_x φ_x²)^k` has at most Gaussian growth. -/
theorem norm_le_abs_mul_exp_of_le_mul_one_add_pow {F : (V → ℝ) → E} {C : ℝ} {k : ℕ} {φ : V → ℝ}
    (h : ‖F φ‖ ≤ C * (1 + ∑ x, φ x ^ 2) ^ k) :
    ‖F φ‖ ≤ |C| * Real.exp (k * ∑ x, φ x ^ 2) := by
  have : 0 ≤ ∑ x, φ x ^ 2 := sum_nonneg fun x _ ↦ sq_nonneg _
  calc ‖F φ‖ ≤ C * (1 + ∑ x, φ x ^ 2) ^ k := h
    _ ≤ |C| * (1 + ∑ x, φ x ^ 2) ^ k := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * Real.exp (k * ∑ x, φ x ^ 2) := by
      gcongr
      simpa [Real.rpow_natCast] using Real.one_add_rpow_le_exp this k

namespace IsAdmissible

/-- For an admissible single-site measure, `exp (c ∑_x φ_x²)` is integrable under every Gibbs
measure, for every real `c`. -/
theorem integrable_exp_mul_sum_sq_gibbsMeasure (hρ : IsAdmissible ρ) (J : Sym2 V → ℝ) (c : ℝ) :
    Integrable (fun φ : V → ℝ ↦ Real.exp (c * ∑ x, φ x ^ 2)) (gibbsMeasure J ρ) := by
  obtain ⟨K, hK⟩ := Finite.exists_le fun x ↦ ∑ y ∈ univ.erase x, |J s(x, y)|
  rw [gibbsMeasure_def,
    integrable_tilted_iff (partitionFunction_ne_top_iff.mp (hρ.partitionFunction_ne_top J))]
  refine (hρ.integrable_exp_mul_sum_sq (K / 2 + c)).mono' (by fun_prop) (ae_of_all _ fun φ ↦ ?_)
  rw [smul_eq_mul, ← Real.exp_add, Real.norm_eq_abs, Real.abs_exp, add_mul]
  gcongr
  exact neg_hamiltonian_le hK φ

/-- For an admissible single-site measure, every a.e.-strongly measurable function of the
configuration dominated a.e. by `C * exp (c * ∑ x, φ x ^ 2)` is integrable under every Gibbs
measure. -/
theorem integrable_gibbsMeasure_of_ae_norm_le (hρ : IsAdmissible ρ) {J : Sym2 V → ℝ}
    {F : (V → ℝ) → E} (hF : AEStronglyMeasurable F (gibbsMeasure J ρ)) (C c : ℝ)
    (hFC : ∀ᵐ φ ∂gibbsMeasure J ρ, ‖F φ‖ ≤ C * Real.exp (c * ∑ x, φ x ^ 2)) :
    Integrable F (gibbsMeasure J ρ) :=
  ((hρ.integrable_exp_mul_sum_sq_gibbsMeasure J c).const_mul C).mono' hF hFC

/-- For an admissible single-site measure, `exp (-H) F` is integrable against the product measure
`ρ^{⊗V}`, for every a.e.-strongly measurable function `F` of the configuration dominated a.e. by
`C * exp (c * ∑ x, φ x ^ 2)`. -/
theorem integrable_exp_neg_hamiltonian_smul [NormedSpace ℝ E] (hρ : IsAdmissible ρ)
    {F : (V → ℝ) → E} (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ρ)) {C c : ℝ}
    (hFC : ∀ᵐ φ ∂Measure.pi fun _ ↦ ρ, ‖F φ‖ ≤ C * Real.exp (c * ∑ x, φ x ^ 2))
    (J : Sym2 V → ℝ) :
    Integrable (fun φ ↦ Real.exp (-hamiltonian J φ) • F φ) (Measure.pi fun _ ↦ ρ) := by
  have hac := tilted_absolutelyContinuous (Measure.pi fun _ : V ↦ ρ) fun φ ↦ -hamiltonian J φ
  have h := hρ.integrable_gibbsMeasure_of_ae_norm_le (J := J)
    (by rw [gibbsMeasure_def]; exact hF.mono_ac hac) C c
    (by rw [gibbsMeasure_def]; exact hac.ae_le hFC)
  rwa [gibbsMeasure_def, integrable_tilted_iff
    (partitionFunction_ne_top_iff.mp (hρ.partitionFunction_ne_top J))] at h

/-- For an admissible single-site measure, every Gibbs measure integrates
`exp (∑_x h_x φ_x + c ∑_x φ_x²)`, for every field `h` and every real `c`. -/
theorem integrable_exp_quadratic_gibbsMeasure (hρ : IsAdmissible ρ) (J : Sym2 V → ℝ) (h : V → ℝ)
    (c : ℝ) :
    Integrable (fun φ : V → ℝ ↦ Real.exp (∑ x, h x * φ x + c * ∑ x, φ x ^ 2))
      (gibbsMeasure J ρ) := by
  refine hρ.integrable_gibbsMeasure_of_ae_norm_le (by fun_prop) (Real.exp (∑ x, h x ^ 2 / 4))
    (c + 1) (ae_of_all _ fun φ ↦ ?_)
  have hle : ∑ x, h x * φ x ≤ ∑ x, (h x ^ 2 / 4 + φ x ^ 2) :=
    sum_le_sum fun x _ ↦ by nlinarith [sq_nonneg (φ x - h x / 2)]
  rw [sum_add_distrib] at hle
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- For an admissible single-site measure, every Gibbs measure integrates the exponential
`exp (∑_x h_x φ_x)` of a linear form in the spins. -/
theorem integrable_exp_sum_mul_gibbsMeasure (hρ : IsAdmissible ρ) (J : Sym2 V → ℝ) (h : V → ℝ) :
    Integrable (fun φ : V → ℝ ↦ Real.exp (∑ x, h x * φ x)) (gibbsMeasure J ρ) := by
  simpa using hρ.integrable_exp_quadratic_gibbsMeasure J h 0

/-- For an admissible single-site measure, every spin has moments of all orders under every Gibbs
measure. -/
theorem memLp_eval_gibbsMeasure (hρ : IsAdmissible ρ) (J : Sym2 V → ℝ) (x : V) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun φ : V → ℝ ↦ φ x) p (gibbsMeasure J ρ) := by
  lift p to NNReal using hp
  refine memLp_of_mem_interior_integrableExpSet ?_ p
  have : integrableExpSet (fun φ : V → ℝ ↦ φ x) (gibbsMeasure J ρ) = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ by
      simpa [integrableExpSet, Pi.single_apply] using
        hρ.integrable_exp_sum_mul_gibbsMeasure J (Pi.single x t)
  simp [this]

/-- For an admissible single-site measure, every monomial `φ_A = ∏_x φ_x ^ A(x)` in the spins is
integrable under every Gibbs measure: the correlation functions exist. -/
theorem integrable_prod_pow_gibbsMeasure (hρ : IsAdmissible ρ) (J : Sym2 V → ℝ) (A : V → ℕ) :
    Integrable (fun φ : V → ℝ ↦ ∏ x, φ x ^ A x) (gibbsMeasure J ρ) :=
  hρ.integrable_gibbsMeasure_of_ae_norm_le
    (by fun_prop : Continuous fun φ : V → ℝ ↦ ∏ x, φ x ^ A x).aestronglyMeasurable
    (∏ x, (A x).factorial * Real.exp 1) 1
    (ae_of_all _ fun φ ↦ by
      simpa only [one_mul] using norm_prod_pow_le_prod_factorial_mul_exp_sum_sq univ φ A)

/-- For an admissible single-site measure, `φ_A exp (-H)` is integrable against the product
measure `ρ^{⊗V}`, for every monomial `φ_A = ∏_x φ_x ^ A(x)`. -/
theorem integrable_prod_pow_mul_exp_neg_hamiltonian (hρ : IsAdmissible ρ) (J : Sym2 V → ℝ)
    (A : V → ℕ) :
    Integrable (fun φ : V → ℝ ↦ (∏ x, φ x ^ A x) * Real.exp (-hamiltonian J φ))
      (Measure.pi fun _ ↦ ρ) := by
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using
    hρ.integrable_exp_neg_hamiltonian_smul (C := ∏ x, (A x).factorial * Real.exp 1) (c := 1)
      (by fun_prop : Continuous fun φ : V → ℝ ↦ ∏ x, φ x ^ A x).aestronglyMeasurable
      (ae_of_all _ fun φ ↦ by
        simpa only [one_mul] using norm_prod_pow_le_prod_factorial_mul_exp_sum_sq univ φ A) J

/-- For an admissible single-site measure, every polynomial in the spins is integrable under every
Gibbs measure. -/
theorem integrable_mvPolynomial_eval_gibbsMeasure (hρ : IsAdmissible ρ) (J : Sym2 V → ℝ)
    (p : MvPolynomial V ℝ) :
    Integrable (fun φ : V → ℝ ↦ MvPolynomial.eval φ p) (gibbsMeasure J ρ) := by
  simp_rw [MvPolynomial.eval_eq']
  exact integrable_finsetSum _ fun A _ ↦ (hρ.integrable_prod_pow_gibbsMeasure J A).const_mul _

end IsAdmissible

/-! ### Symmetries -/

/-- **Relabelling.** For a bijection `e : W ≃ V`, the expectation of `F` under the Gibbs measure on
`W` of the coupling `J ∘ Sym2.map e` is the expectation of `φ ↦ F (φ ∘ e)` under the Gibbs measure
on `V` of `J`. No regularity of the observable is needed. -/
theorem integral_gibbsMeasure_comp_equiv {W : Type*} [Fintype W] [DecidableEq W]
    [NormedSpace ℝ E] (e : W ≃ V) (J : Sym2 V → ℝ) (F : (W → ℝ) → E) :
    ∫ σ, F σ ∂gibbsMeasure (J ∘ Sym2.map e) ρ = ∫ φ, F (φ ∘ e) ∂gibbsMeasure J ρ := by
  rw [← gibbsMeasure_map_comp_equiv]
  exact (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) e).symm.measurableEmbedding.integral_map F

/-- **Symmetries of the coupling.** A permutation `g` of the sites that preserves the coupling
between distinct sites, `J_{gx,gy} = J_{xy}`, preserves the Gibbs measure under `φ ↦ φ ∘ g`. -/
theorem measurePreserving_comp_perm_gibbsMeasure {J : Sym2 V → ℝ} (g : Equiv.Perm V)
    (hJ : ∀ x y, x ≠ y → J s(g x, g y) = J s(x, y)) :
    MeasurePreserving (fun φ : V → ℝ ↦ φ ∘ g) (gibbsMeasure J ρ) (gibbsMeasure J ρ) :=
  ⟨by fun_prop, (gibbsMeasure_map_comp_equiv g J).trans (gibbsMeasure_congr hJ)⟩

/-- Expectations under the Gibbs measure are invariant under a permutation of the sites that
preserves the coupling between distinct sites. No regularity of the observable is needed. -/
theorem integral_comp_perm_gibbsMeasure [NormedSpace ℝ E] {J : Sym2 V → ℝ} (g : Equiv.Perm V)
    (hJ : ∀ x y, x ≠ y → J s(g x, g y) = J s(x, y)) (F : (V → ℝ) → E) :
    ∫ φ, F (φ ∘ g) ∂gibbsMeasure J ρ = ∫ φ, F φ ∂gibbsMeasure J ρ :=
  (measurePreserving_comp_perm_gibbsMeasure g hJ).integral_comp
    (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) g).symm.measurableEmbedding F

/-- **Odd correlations vanish.** For an even single-site measure, `⟨∏_x φ_x ^ A(x)⟩ = 0` when the
total degree `∑_x A(x)` is odd. -/
theorem integral_prod_pow_gibbsMeasure_eq_zero [SigmaFinite ρ] [ρ.IsNegInvariant]
    (J : Sym2 V → ℝ) {A : V → ℕ} (hA : Odd (∑ x, A x)) :
    ∫ φ, ∏ x, φ x ^ A x ∂gibbsMeasure J ρ = 0 :=
  integral_prod_pow_eq_zero_of_odd hA

/-- For an even single-site measure, every spin has mean zero under every Gibbs measure. -/
@[simp]
theorem integral_eval_gibbsMeasure [SigmaFinite ρ] [ρ.IsNegInvariant] (J : Sym2 V → ℝ) (x : V) :
    ∫ φ, φ x ∂gibbsMeasure J ρ = 0 := by
  simpa [Pi.single_apply, pow_ite] using
    integral_prod_pow_gibbsMeasure_eq_zero J (ρ := ρ) (A := Pi.single x 1) (by simp)

end TauCeti.LatticeFieldTheory
