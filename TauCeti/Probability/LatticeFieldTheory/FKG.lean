/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Lattice.Submodular
public import TauCeti.Probability.LatticeFieldTheory.Correlation
import TauCeti.MeasureTheory.Integral.FourFunctions

/-!
# The FKG inequality for lattice fields

For a finite set `V` of sites, a ferromagnetic coupling `J` (that is, `J_{xy} ≥ 0` for `x ≠ y`) and
a single-site measure `ρ`, observables `F, G : ℝ^V → ℝ` that are non-decreasing in every spin are
positively correlated under the Gibbs measure: `⟨F⟩ ⟨G⟩ ≤ ⟨F G⟩`. Unlike Griffiths' inequalities,
the FKG inequality does not ask that `ρ` be even, and it applies to functions that are not
polynomials, such as indicators of increasing events.

It holds because `φ_x φ_y` is supermodular on `ℝ^V`, so that the Hamiltonian of a ferromagnetic
coupling is submodular and the Boltzmann weight `exp (-H)` is log-supermodular. The FKG inequality
for log-supermodular densities against product measures
(`TauCeti.integral_mul_integral_le_measureReal_univ_mul_integral_mul_withDensity_pi`) then applies.

## Main declarations

* `TauCeti.LatticeFieldTheory.isSubmodular_hamiltonian`: the Hamiltonian of a
  ferromagnetic coupling is submodular.
* `TauCeti.LatticeFieldTheory.integral_mul_integral_le_integral_mul_gibbsMeasure`: the FKG
  inequality for observables `F` and `G` such that `F`, `G` and `F G` are integrable.
  `integral_mul_le_integral_mul_integral_gibbsMeasure_of_antitone` is the reverse inequality for a
  non-decreasing and a non-increasing observable.
* `TauCeti.LatticeFieldTheory.integral_mul_integral_le_integral_mul_gibbsMeasure_of_bounded`:
  the FKG inequality for bounded observables.
* `IsAdmissible.integral_mul_integral_le_integral_mul_gibbsMeasure_of_abs_le_eval`,
  in the same namespace: the FKG inequality for polynomially bounded observables and an admissible
  single-site measure. In particular, `⟨φ_x⟩ ⟨φ_y⟩ ≤ ⟨φ_x φ_y⟩`
  (`IsAdmissible.integral_eval_mul_integral_eval_le_integral_mul_gibbsMeasure`).

## References

* C. M. Fortuin, P. W. Kasteleyn and J. Ginibre, *Correlation inequalities on some partially ordered
  sets*, Comm. Math. Phys. 22 (1971), 89–103.
* J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer,
  1987, Chapter 4.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Section 3.6.
* A. D. Sokal, *An alternate constructive approach to the φ⁴₃ quantum field theory, and a possible
  destructive approach to φ⁴₄*, Ann. Inst. H. Poincaré A 37 (1982), (2.25).
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {J : Sym2 V → ℝ} {ρ : Measure ℝ}
  {F G : (V → ℝ) → ℝ}

/-- **The Hamiltonian of a ferromagnetic coupling is submodular**:
`H(φ ⊔ ψ) + H(φ ⊓ ψ) ≤ H(φ) + H(ψ)` for the coordinatewise maximum and minimum. -/
theorem isSubmodular_hamiltonian (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) :
    IsSubmodular (hamiltonian J) := by
  refine (isSubmodular_def _).2 fun φ ψ ↦ ?_
  have hmul (a b c d : ℝ) : a * b + c * d ≤ (a ⊓ c) * (b ⊓ d) + (a ⊔ c) * (b ⊔ d) := by
    rcases le_total a c with h | h <;> rcases le_total b d with h' | h' <;> simp only [h, h',
      inf_of_le_left, inf_of_le_right, sup_of_le_left, sup_of_le_right] <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  have hsum : ∑ x, ∑ y, ((if x = y then 0 else J s(x, y) * (φ x * φ y)) +
        if x = y then 0 else J s(x, y) * (ψ x * ψ y)) ≤
      ∑ x, ∑ y, ((if x = y then 0 else J s(x, y) * ((φ ⊓ ψ) x * (φ ⊓ ψ) y)) +
        if x = y then 0 else J s(x, y) * ((φ ⊔ ψ) x * (φ ⊔ ψ) y)) := by
    refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
    split_ifs with hxy
    · simp
    · simp only [Pi.inf_apply, Pi.sup_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hmul _ _ _ _) (hJ x y hxy)
  simp only [sum_add_distrib] at hsum
  simp only [hamiltonian_eq_sum_sum]
  linarith

/-- **The FKG inequality.** For a ferromagnetic coupling `J`, observables `F` and `G` that are
non-decreasing in every spin are positively correlated under the Gibbs measure,
`⟨F⟩ ⟨G⟩ ≤ ⟨F G⟩`, whenever `F`, `G` and `F G` are integrable. The single-site measure need not be
even. -/
theorem integral_mul_integral_le_integral_mul_gibbsMeasure [SigmaFinite ρ]
    (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) (hF : Monotone F) (hG : Monotone G)
    (hFi : Integrable F (gibbsMeasure J ρ)) (hGi : Integrable G (gibbsMeasure J ρ))
    (hFGi : Integrable (fun φ ↦ F φ * G φ) (gibbsMeasure J ρ)) :
    (∫ φ, F φ ∂gibbsMeasure J ρ) * ∫ φ, G φ ∂gibbsMeasure J ρ ≤
      ∫ φ, F φ * G φ ∂gibbsMeasure J ρ := by
  rcases eq_zero_or_isProbabilityMeasure (gibbsMeasure J ρ) with h | _
  · simp [h]
  have hweight (φ ψ : V → ℝ) :
      ENNReal.ofReal (Real.exp (-hamiltonian J φ)) * ENNReal.ofReal (Real.exp (-hamiltonian J ψ)) ≤
        ENNReal.ofReal (Real.exp (-hamiltonian J (φ ⊓ ψ))) *
          ENNReal.ofReal (Real.exp (-hamiltonian J (φ ⊔ ψ))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    linarith [(isSubmodular_hamiltonian hJ).apply φ ψ]
  rw [gibbsMeasure_eq_withDensity] at *
  have hw (φ ψ : V → ℝ) :
      ENNReal.ofReal (Real.exp (-hamiltonian J φ)) / partitionFunction J ρ *
          (ENNReal.ofReal (Real.exp (-hamiltonian J ψ)) / partitionFunction J ρ) ≤
        ENNReal.ofReal (Real.exp (-hamiltonian J (φ ⊓ ψ))) / partitionFunction J ρ *
          (ENNReal.ofReal (Real.exp (-hamiltonian J (φ ⊔ ψ))) / partitionFunction J ρ) := by
    simp only [div_eq_mul_inv]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (ENNReal.ofReal (Real.exp (-hamiltonian J (φ ⊓ ψ))))]
    exact mul_le_mul' (hweight φ ψ) le_rfl
  have key := integral_mul_integral_le_measureReal_univ_mul_integral_mul_withDensity_pi
    (by fun_prop) hw hF hG hFi hGi hFGi
  rwa [probReal_univ, one_mul] at key

/-- **The FKG inequality for a non-decreasing and a non-increasing observable.** For a ferromagnetic
coupling, `⟨F G⟩ ≤ ⟨F⟩ ⟨G⟩` when `F` is non-decreasing and `G` is non-increasing in every spin, and
`F`, `G` and `F G` are integrable. -/
theorem integral_mul_le_integral_mul_integral_gibbsMeasure_of_antitone [SigmaFinite ρ]
    (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) (hF : Monotone F) (hG : Antitone G)
    (hFi : Integrable F (gibbsMeasure J ρ)) (hGi : Integrable G (gibbsMeasure J ρ))
    (hFGi : Integrable (fun φ ↦ F φ * G φ) (gibbsMeasure J ρ)) :
    ∫ φ, F φ * G φ ∂gibbsMeasure J ρ ≤
      (∫ φ, F φ ∂gibbsMeasure J ρ) * ∫ φ, G φ ∂gibbsMeasure J ρ := by
  have h := integral_mul_integral_le_integral_mul_gibbsMeasure hJ hF hG.neg hFi hGi.neg
    (hFGi.neg.congr (ae_of_all _ fun φ ↦ by simp))
  simpa [integral_neg] using h

/-- **The FKG inequality for bounded observables.** For a ferromagnetic coupling `J`, a.e.-strongly
measurable observables that are a.e. bounded and non-decreasing in every spin are positively
correlated under the Gibbs measure. -/
theorem integral_mul_integral_le_integral_mul_gibbsMeasure_of_bounded [SigmaFinite ρ]
    (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) (hF : Monotone F) (hG : Monotone G)
    (hFm : AEStronglyMeasurable F (gibbsMeasure J ρ))
    (hGm : AEStronglyMeasurable G (gibbsMeasure J ρ)) {C D : ℝ}
    (hFC : ∀ᵐ φ ∂gibbsMeasure J ρ, |F φ| ≤ C) (hGD : ∀ᵐ φ ∂gibbsMeasure J ρ, |G φ| ≤ D) :
    (∫ φ, F φ ∂gibbsMeasure J ρ) * ∫ φ, G φ ∂gibbsMeasure J ρ ≤
      ∫ φ, F φ * G φ ∂gibbsMeasure J ρ := by
  have hGi : Integrable G (gibbsMeasure J ρ) := .of_bound hGm D hGD
  exact integral_mul_integral_le_integral_mul_gibbsMeasure hJ hF hG (.of_bound hFm C hFC) hGi
    (hGi.bdd_mul hFm hFC)

/-- **The FKG inequality for polynomially bounded observables.** For a ferromagnetic coupling `J`
and an admissible single-site measure, a.e.-strongly measurable observables that are non-decreasing
in every spin and a.e. bounded in absolute value by polynomials in the spins are positively
correlated under the Gibbs measure. -/
theorem IsAdmissible.integral_mul_integral_le_integral_mul_gibbsMeasure_of_abs_le_eval
    (hρ : IsAdmissible ρ) (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) (hF : Monotone F) (hG : Monotone G)
    (hFm : AEStronglyMeasurable F (gibbsMeasure J ρ))
    (hGm : AEStronglyMeasurable G (gibbsMeasure J ρ)) {p q : MvPolynomial V ℝ}
    (hFp : ∀ᵐ φ ∂gibbsMeasure J ρ, |F φ| ≤ MvPolynomial.eval φ p)
    (hGq : ∀ᵐ φ ∂gibbsMeasure J ρ, |G φ| ≤ MvPolynomial.eval φ q) :
    (∫ φ, F φ ∂gibbsMeasure J ρ) * ∫ φ, G φ ∂gibbsMeasure J ρ ≤
      ∫ φ, F φ * G φ ∂gibbsMeasure J ρ := by
  have := hρ.isFiniteMeasure
  refine integral_mul_integral_le_integral_mul_gibbsMeasure hJ hF hG
    ((hρ.integrable_mvPolynomial_eval_gibbsMeasure J p).mono' hFm hFp)
    ((hρ.integrable_mvPolynomial_eval_gibbsMeasure J q).mono' hGm hGq)
    ((hρ.integrable_mvPolynomial_eval_gibbsMeasure J (p * q)).mono' (hFm.mul hGm) ?_)
  filter_upwards [hFp, hGq] with φ hp hq
  rw [Real.norm_eq_abs, abs_mul, map_mul]
  exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)

/-- For a ferromagnetic coupling and an admissible single-site measure, even or not, any two spins
are positively correlated: `⟨φ_x⟩ ⟨φ_y⟩ ≤ ⟨φ_x φ_y⟩`. -/
theorem IsAdmissible.integral_eval_mul_integral_eval_le_integral_mul_gibbsMeasure
    (hρ : IsAdmissible ρ) (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) (x y : V) :
    (∫ φ, φ x ∂gibbsMeasure J ρ) * ∫ φ, φ y ∂gibbsMeasure J ρ ≤
      ∫ φ, φ x * φ y ∂gibbsMeasure J ρ := by
  have := hρ.isFiniteMeasure
  have hL (z : V) := hρ.memLp_eval_gibbsMeasure J z ENNReal.ofNat_ne_top (p := 2)
  have hL₁ (z : V) := memLp_one_iff_integrable.1 (hρ.memLp_eval_gibbsMeasure J z ENNReal.one_ne_top)
  exact integral_mul_integral_le_integral_mul_gibbsMeasure hJ (fun _ _ h ↦ h x) (fun _ _ h ↦ h y)
    (hL₁ x) (hL₁ y) ((hL x).integrable_mul (hL y))

end TauCeti.LatticeFieldTheory
