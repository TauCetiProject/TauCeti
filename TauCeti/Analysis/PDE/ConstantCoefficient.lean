/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Constant-coefficient differential operators

A complex polynomial `P(ξ) = Σ_α c_α ξ^α` in `d` variables defines the differential operator
`P(D) = Σ_α c_α D^α` on functions `ℝ^d → ℂ`, where `D = -i∂` and `D^α = D₁^{α₁} ⋯ D_d^{α_d}`
(`TauCeti.constCoeffOp`). With this normalisation the operator `P(D)` multiplies the Fourier
transform by the polynomial itself: for the Fourier transform `û(ξ) = ∫ e^{-i⟨x, ξ⟩} u(x) dx`,
`(P(D)u)^ = P · û`. Mathlib's Fourier transform `𝓕` has the frequency `ξ / 2π`, so that
`𝓕 (P(D)u)(ξ) = P(2πξ) 𝓕 u(ξ)` for a Schwartz function `u` (`TauCeti.fourier_constCoeffOp`).

The same computation with an exponential weight is the *Fourier–Laplace transform* of `P(D)u`.
If `w(x) = e^{τ⟨x, θ⟩} u(x)` is a Schwartz function, for a real `τ` and a real direction `θ`,
then so is `e^{τ⟨x, θ⟩} P(D)u(x)`, and its Fourier transform is

`𝓕 (e^{τ⟨·, θ⟩} P(D)u)(ξ) = P(2πξ + iτθ) 𝓕 w(ξ)`

(`TauCeti.exists_schwartzMap_exp_smul_constCoeffOp`); for a single derivative this is
`e^{τ⟨x, θ⟩} ∂ⱼu = ∂ⱼw - τθⱼ w` together with `𝓕 (∂ⱼw)(ξ) = 2πiξⱼ 𝓕 w(ξ)`
(`TauCeti.exists_schwartzMap_exp_smul_coordinateDeriv`). With Plancherel's theorem, this turns
lower bounds for `|P(ξ + iτθ)|` into weighted `L²` estimates for `P(D)`, which is how the
hyperbolic polynomials of Gårding enter the constant-coefficient Cauchy problem.

## Main declarations

* `TauCeti.constCoeffOp P u`: the operator `P(D)u = Σ_α c_α (-i)^{|α|} ∂^α u`.
* `TauCeti.constCoeffOp_add`, `TauCeti.constCoeffOp_smul`, `TauCeti.constCoeffOp_monomial`: it
  is linear in `P` and given on monomials by the iterated coordinate derivatives.
* `TauCeti.constCoeffOp_C`, `TauCeti.constCoeffOp_X`: the operators of the constants and of
  `ξⱼ`, which is `Dⱼ = -i∂ⱼ`.
* `TauCeti.exists_schwartzMap_exp_smul_coordinateDeriv`: the Fourier–Laplace transform of an
  iterated coordinate derivative.
* `TauCeti.exists_schwartzMap_exp_smul_constCoeffOp`: the Fourier–Laplace transform of `P(D)u`.
* `TauCeti.fourier_constCoeffOp`: the Fourier transform of `P(D)u` for a Schwartz function `u`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 1983,
  §7.1 and §7.3.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer, 1983,
  §12.3.
-/

public section

noncomputable section

open MvPolynomial SchwartzMap FourierTransform LineDeriv Real

namespace TauCeti

variable {d : ℕ}

/-- The constant-coefficient differential operator `P(D)u = Σ_α c_α (-i)^{|α|} ∂^α u` of a
complex polynomial `P = Σ_α c_α ξ^α`, with `D = -i∂`; here `∂^α` is the iterated coordinate
derivative along a word containing each index `j` exactly `αⱼ` times. -/
def constCoeffOp (P : MvPolynomial (Fin d) ℂ) (u : CoordinateSpace d → ℂ) :
    CoordinateSpace d → ℂ :=
  fun x ↦ ∑ α ∈ P.support,
    P.coeff α * (-Complex.I) ^ α.degree * coordinateDeriv α.toMultiset.toList u x

theorem constCoeffOp_apply (P : MvPolynomial (Fin d) ℂ) (u : CoordinateSpace d → ℂ)
    (x : CoordinateSpace d) :
    constCoeffOp P u x = ∑ α ∈ P.support,
      P.coeff α * (-Complex.I) ^ α.degree * coordinateDeriv α.toMultiset.toList u x :=
  (rfl)

/-- The sum defining `P(D)u` may be taken over any finite set of exponents containing the
support of `P`. -/
theorem constCoeffOp_apply_of_support_subset {P : MvPolynomial (Fin d) ℂ}
    {s : Finset (Fin d →₀ ℕ)} (hs : P.support ⊆ s) (u : CoordinateSpace d → ℂ)
    (x : CoordinateSpace d) :
    constCoeffOp P u x = ∑ α ∈ s,
      P.coeff α * (-Complex.I) ^ α.degree * coordinateDeriv α.toMultiset.toList u x := by
  refine Finset.sum_subset hs fun α _ hα ↦ ?_
  rw [notMem_support_iff.1 hα, zero_mul, zero_mul]

@[simp]
theorem constCoeffOp_add (P Q : MvPolynomial (Fin d) ℂ) (u : CoordinateSpace d → ℂ) :
    constCoeffOp (P + Q) u = constCoeffOp P u + constCoeffOp Q u := by
  classical
  funext x
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [Pi.add_apply, constCoeffOp_apply_of_support_subset support_add,
    constCoeffOp_apply_of_support_subset hP, constCoeffOp_apply_of_support_subset hQ,
    ← Finset.sum_add_distrib]
  simp [add_mul]

@[simp]
theorem constCoeffOp_smul (c : ℂ) (P : MvPolynomial (Fin d) ℂ) (u : CoordinateSpace d → ℂ) :
    constCoeffOp (c • P) u = c • constCoeffOp P u := by
  funext x
  rw [Pi.smul_apply, constCoeffOp_apply_of_support_subset support_smul, constCoeffOp_apply,
    Finset.smul_sum]
  simp [mul_assoc]

@[simp]
theorem constCoeffOp_monomial (α : Fin d →₀ ℕ) (c : ℂ) (u : CoordinateSpace d → ℂ) :
    constCoeffOp (monomial α c) u =
      fun x ↦ c * (-Complex.I) ^ α.degree * coordinateDeriv α.toMultiset.toList u x := by
  classical
  funext x
  simp [constCoeffOp_apply_of_support_subset support_monomial_subset, coeff_monomial]

@[simp]
theorem constCoeffOp_zero (u : CoordinateSpace d → ℂ) : constCoeffOp 0 u = 0 := by
  funext x
  simp [constCoeffOp_apply]

/-- The operator of a constant polynomial `c` is multiplication by `c`. -/
@[simp]
theorem constCoeffOp_C (c : ℂ) (u : CoordinateSpace d → ℂ) : constCoeffOp (C c) u = c • u := by
  funext x
  simp [← monomial_zero', constCoeffOp_monomial]

/-- The operator of the coordinate `ξⱼ` is `Dⱼ = -i∂ⱼ`. -/
@[simp]
theorem constCoeffOp_X (j : Fin d) (u : CoordinateSpace d → ℂ) :
    constCoeffOp (X j) u = fun x ↦ -Complex.I * fderiv ℝ u x (EuclideanSpace.single j 1) := by
  funext x
  simp [X, constCoeffOp_monomial, coordinateDeriv_singleton]

/-! ### The Fourier–Laplace transform -/

/-- The linear form `x ↦ ⟨x, θ⟩ = Σᵢ xᵢθᵢ` on `ℝ^d` as a continuous linear map. -/
private def pairingCLM (θ : Fin d → ℝ) : CoordinateSpace d →L[ℝ] ℝ :=
  ∑ i, θ i • EuclideanSpace.proj i

private theorem pairingCLM_apply (θ : Fin d → ℝ) (x : CoordinateSpace d) :
    pairingCLM θ x = ∑ i, x i * θ i := by
  simp [pairingCLM, mul_comm]

/-- **The Fourier–Laplace transform of a coordinate derivative.** If `w = e^{τ⟨·, θ⟩} u` is a
Schwartz function, then so is `e^{τ⟨·, θ⟩} ∂^l u` for every word `l` of coordinate indices, and its
Fourier transform is `𝓕 w` multiplied by `∏_{j ∈ l} (2πiξⱼ - τθⱼ)`. -/
theorem exists_schwartzMap_exp_smul_coordinateDeriv (θ : Fin d → ℝ) (τ : ℝ)
    {u : CoordinateSpace d → ℂ} (w : 𝓢(CoordinateSpace d, ℂ))
    (hw : ∀ x, w x = Real.exp (τ * ∑ i, x i * θ i) • u x) (l : List (Fin d)) :
    ∃ v : 𝓢(CoordinateSpace d, ℂ),
      (∀ x, v x = Real.exp (τ * ∑ i, x i * θ i) • coordinateDeriv l u x) ∧
      ∀ ξ, 𝓕 v ξ = (l.map fun j ↦ 2 * π * Complex.I * ξ j - τ * θ j).prod • 𝓕 w ξ := by
  induction l with
  | nil => exact ⟨w, by simpa using hw, by simp⟩
  | cons j l ih =>
    obtain ⟨v, hv, hvξ⟩ := ih
    refine ⟨∂_{EuclideanSpace.single j (1 : ℝ)} v - ((τ * θ j : ℝ) : ℂ) • v, fun x ↦ ?_,
      fun ξ ↦ ?_⟩
    · -- `∂^l u = e^{-τ⟨·, θ⟩} v`, and the product rule gives `e^{τ⟨x, θ⟩} ∂ⱼ ∂^l u = ∂ⱼ v - τθⱼ v`.
      have hl : coordinateDeriv l u = fun y ↦ Real.exp (-(τ * pairingCLM θ y)) • v y := by
        funext y
        rw [hv, pairingCLM_apply, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          one_smul]
      have hexp : HasFDerivAt (fun y ↦ Real.exp (-(τ * pairingCLM θ y)))
          (Real.exp (-(τ * pairingCLM θ x)) • -(τ • pairingCLM θ)) x :=
        (((pairingCLM θ).hasFDerivAt.const_mul τ).neg).exp
      have hderiv : HasFDerivAt (fun y ↦ Real.exp (-(τ * pairingCLM θ y)) • v y) _ x :=
        hexp.smul (v.differentiableAt (x := x)).hasFDerivAt
      have hθ : pairingCLM θ (EuclideanSpace.single j 1) = θ j := by
        simp [pairingCLM_apply, PiLp.single_apply]
      rw [coordinateDeriv_cons, hl, hderiv.fderiv, sub_apply, smul_apply,
        lineDerivOp_apply_eq_fderiv, ← pairingCLM_apply]
      have hE : Complex.exp (τ * pairingCLM θ x) * Complex.exp (-(τ * pairingCLM θ x)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      simp [hθ, Complex.real_smul]
      linear_combination
        (-fderiv ℝ v x (EuclideanSpace.single j 1) + τ * θ j * v x) * hE
    · rw [fourier_sub, fourier_smul, sub_apply, smul_apply, fourier_lineDerivOp_apply, hvξ,
        EuclideanSpace.inner_single_right, List.map_cons, List.prod_cons, smul_smul, smul_smul,
        ← sub_smul]
      simp only [conj_trivial, one_mul, Complex.ofReal_mul]
      congr 1
      ring

/-- **The Fourier–Laplace transform of `P(D)u`.** If `w = e^{τ⟨·, θ⟩} u` is a Schwartz function,
then so is `e^{τ⟨·, θ⟩} P(D)u`, and its Fourier transform is `P(2πξ + iτθ) 𝓕 w(ξ)`. -/
theorem exists_schwartzMap_exp_smul_constCoeffOp (P : MvPolynomial (Fin d) ℂ) (θ : Fin d → ℝ)
    (τ : ℝ) {u : CoordinateSpace d → ℂ} (w : 𝓢(CoordinateSpace d, ℂ))
    (hw : ∀ x, w x = Real.exp (τ * ∑ i, x i * θ i) • u x) :
    ∃ v : 𝓢(CoordinateSpace d, ℂ),
      (∀ x, v x = Real.exp (τ * ∑ i, x i * θ i) • constCoeffOp P u x) ∧
      ∀ ξ, 𝓕 v ξ = eval (fun j ↦ ((2 * π * ξ j : ℝ) : ℂ) + τ * Complex.I * θ j) P • 𝓕 w ξ := by
  choose v hv hvξ using exists_schwartzMap_exp_smul_coordinateDeriv θ τ w hw
  refine ⟨∑ α ∈ P.support, (P.coeff α * (-Complex.I) ^ α.degree) • v α.toMultiset.toList,
    fun x ↦ ?_, fun ξ ↦ ?_⟩
  · simp only [sum_apply, smul_apply, hv, constCoeffOp_apply, Finset.smul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Complex.real_smul, Complex.real_smul]
    ring
  · rw [fourier_sum, sum_apply, eval_eq, Finset.sum_smul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hlen : α.toMultiset.toList.length = α.degree := by
      rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree]
      rfl
    -- The product over the word of `α` is the monomial `∏ⱼ zⱼ^{αⱼ}`.
    have hprod (z : Fin d → ℂ) :
        (α.toMultiset.toList.map z).prod = ∏ j ∈ α.support, z j ^ α j := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
        Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _)
          (fun _ _ _ ↦ pow_add _ _ _), Finsupp.prod]
    rw [fourier_smul, smul_apply, hvξ, smul_smul, mul_assoc, ← hlen, ← List.prod_replicate,
      ← List.map_const', ← List.prod_map_mul, hprod]
    congr 2
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The Fourier transform of `P(D)u` for a Schwartz function `u` is `P(2πξ) 𝓕 u(ξ)`. -/
theorem fourier_constCoeffOp (P : MvPolynomial (Fin d) ℂ) (u : 𝓢(CoordinateSpace d, ℂ))
    (ξ : CoordinateSpace d) :
    𝓕 (constCoeffOp P u) ξ = eval (fun j ↦ ((2 * π * ξ j : ℝ) : ℂ)) P • 𝓕 u ξ := by
  obtain ⟨v, hv, hvξ⟩ := exists_schwartzMap_exp_smul_constCoeffOp P 0 0 (u := u) u (by simp)
  have hvu : (v : CoordinateSpace d → ℂ) = constCoeffOp P u := by
    funext x
    simp [hv]
  simpa [← hvu, ← fourier_coe] using hvξ ξ

end TauCeti
