/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Calculus.CoordinateDeriv.MultiIndex
import TauCeti.Analysis.Calculus.FDeriv.ExpSmul
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Data.Finsupp.Multiset

/-!
# Constant-coefficient differential operators

A complex polynomial `P(ξ) = Σ_α c_α ξ^α` in `d` variables defines the differential operator
`P(D) = Σ_α c_α D^α` on functions `ℝ^d → ℂ`, where `D = -i∂` (`MvPolynomial.constCoeffOp`). Here
`D^α` is the iterated derivative along a word containing each index `j` exactly `αⱼ` times. The
order of the letters of this word is an unspecified choice. It does not matter for a function of
class `C^{|α|}`, whose partial derivatives commute, and then `D^α = D₁^{α₁} ⋯ D_d^{α_d}` as usual.

With this normalisation the operator `P(D)` multiplies the Fourier transform by the polynomial
itself: for the Fourier transform `û(ξ) = ∫ e^{-i⟨x, ξ⟩} u(x) dx`, `(P(D)u)^ = P · û`. Mathlib's
Fourier transform `𝓕` has the frequency `ξ / 2π`, so that `𝓕 (P(D)u)(ξ) = P(2πξ) 𝓕 u(ξ)` for a
Schwartz function `u` (`MvPolynomial.fourier_constCoeffOp`).

The same computation with an exponential weight is the *Fourier–Laplace transform* of `P(D)u`.
If `w(x) = e^{τ⟨x, θ⟩} u(x)` is a Schwartz function, for a real `τ` and a real direction `θ`,
then so is `e^{τ⟨x, θ⟩} P(D)u(x)`, and its Fourier transform is

`𝓕 (e^{τ⟨·, θ⟩} P(D)u)(ξ) = P(2πξ + iτθ) 𝓕 w(ξ)`

(`MvPolynomial.exists_schwartzMap_exp_smul_constCoeffOp`); for a single derivative this is
`e^{τ⟨x, θ⟩} ∂ⱼu = ∂ⱼw - τθⱼ w` together with `𝓕 (∂ⱼw)(ξ) = 2πiξⱼ 𝓕 w(ξ)`
(`TauCeti.exists_schwartzMap_exp_smul_coordinateDeriv`). With Plancherel's theorem, this turns
lower bounds for `|P(ξ + iτθ)|` into weighted `L²` estimates for `P(D)`, which is how the
hyperbolic polynomials of Gårding enter the constant-coefficient Cauchy problem.

## Main declarations

* `MvPolynomial.constCoeffOp P u`: the operator `P(D)u = Σ_α c_α (-i)^{|α|} ∂^α u`.
* `MvPolynomial.constCoeffOp_add`, `MvPolynomial.constCoeffOp_smul`,
  `MvPolynomial.constCoeffOp_monomial`: it is linear in `P` and given on monomials by the iterated
  coordinate derivatives.
* `MvPolynomial.constCoeffOp_mul`: `(PQ)(D)u = P(D)(Q(D)u)` for sufficiently smooth `u`.
* `MvPolynomial.constCoeffOp_add_right`, `MvPolynomial.constCoeffOp_smul_right`: linearity in `u`.
* `ContDiff.constCoeffOp`, `Filter.EventuallyEq.constCoeffOp`,
  `MvPolynomial.tsupport_constCoeffOp_subset`: `P(D)` preserves smoothness, is local, and does not
  enlarge supports.
* `MvPolynomial.constCoeffOp_C`, `MvPolynomial.constCoeffOp_X`: the operators of the constants and
  of `ξⱼ`, which is `Dⱼ = -i∂ⱼ`.
* `TauCeti.exists_schwartzMap_exp_smul_coordinateDeriv`: the Fourier–Laplace transform of an
  iterated coordinate derivative.
* `MvPolynomial.exists_schwartzMap_exp_smul_constCoeffOp`: the Fourier–Laplace transform of `P(D)u`.
* `MvPolynomial.fourier_constCoeffOp`: the Fourier transform of `P(D)u` for a Schwartz function `u`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 1983,
  §7.1 and §7.3.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer, 1983,
  §12.3.
-/

public section

noncomputable section

open TauCeti MvPolynomial SchwartzMap FourierTransform LineDeriv Real
open scoped ContDiff

variable {d : ℕ}

namespace MvPolynomial

/-- The constant-coefficient differential operator `P(D)u = Σ_α c_α (-i)^{|α|} ∂^α u` of a
complex polynomial `P = Σ_α c_α ξ^α`, with `D = -i∂`; here `∂^α` is the iterated coordinate
derivative along a word containing each index `j` exactly `αⱼ` times. The order of the word is an
unspecified choice, which does not matter when `u` is of class `C^m` with `m` the total degree of
`P`: then `∂^α` is the usual partial derivative. -/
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

/-- The operator of the polynomial `1` is the identity. -/
@[simp]
theorem constCoeffOp_one (u : CoordinateSpace d → ℂ) : constCoeffOp 1 u = u := by
  rw [← C_1, constCoeffOp_C, one_smul]

@[simp]
theorem constCoeffOp_neg (P : MvPolynomial (Fin d) ℂ) (u : CoordinateSpace d → ℂ) :
    constCoeffOp (-P) u = -constCoeffOp P u := by
  rw [← neg_one_smul ℂ P, constCoeffOp_smul, neg_one_smul]

@[simp]
theorem constCoeffOp_sub (P Q : MvPolynomial (Fin d) ℂ) (u : CoordinateSpace d → ℂ) :
    constCoeffOp (P - Q) u = constCoeffOp P u - constCoeffOp Q u := by
  rw [sub_eq_add_neg, constCoeffOp_add, constCoeffOp_neg, sub_eq_add_neg]

/-- The operator of a finite sum of polynomials is the sum of their operators. -/
theorem constCoeffOp_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin d) ℂ)
    (u : CoordinateSpace d → ℂ) :
    constCoeffOp (∑ i ∈ s, P i) u = ∑ i ∈ s, constCoeffOp (P i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, constCoeffOp_add, ih]

/-! ### Dependence on the function -/

/-- The words of the monomials of `P` have length at most the total degree of `P`. -/
private theorem length_toList_le_totalDegree {P : MvPolynomial (Fin d) ℂ} {α : Fin d →₀ ℕ}
    (hα : α ∈ P.support) : α.toMultiset.toList.length ≤ P.totalDegree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset_eq_degree]
  exact le_totalDegree hα

/-- `P(D)` is additive on functions of class `C^m`, where `m` is the total degree of `P`. -/
theorem constCoeffOp_add_right (P : MvPolynomial (Fin d) ℂ) {u v : CoordinateSpace d → ℂ}
    (hu : ContDiff ℝ P.totalDegree u) (hv : ContDiff ℝ P.totalDegree v) :
    constCoeffOp P (u + v) = constCoeffOp P u + constCoeffOp P v := by
  funext x
  simp only [Pi.add_apply, constCoeffOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hle := Nat.cast_le (α := ℕ∞ω).2 (length_toList_le_totalDegree hα)
  rw [coordinateDeriv_add _ (hu.of_le hle) (hv.of_le hle), Pi.add_apply, mul_add]

/-- Scalar multiples commute with `P(D)`, with no smoothness assumption. -/
@[simp]
theorem constCoeffOp_smul_right (P : MvPolynomial (Fin d) ℂ) (c : ℂ)
    (u : CoordinateSpace d → ℂ) : constCoeffOp P (c • u) = c • constCoeffOp P u := by
  funext x
  simp only [Pi.smul_apply, constCoeffOp_apply, coordinateDeriv_const_smul, Finset.smul_sum,
    mul_smul_comm]

@[simp]
theorem constCoeffOp_neg_right (P : MvPolynomial (Fin d) ℂ) (u : CoordinateSpace d → ℂ) :
    constCoeffOp P (-u) = -constCoeffOp P u := by
  rw [← neg_one_smul ℂ u, constCoeffOp_smul_right, neg_one_smul]

/-- `P(D)` commutes with differences of functions of class `C^m`, where `m` is the total degree
of `P`. -/
theorem constCoeffOp_sub_right (P : MvPolynomial (Fin d) ℂ) {u v : CoordinateSpace d → ℂ}
    (hu : ContDiff ℝ P.totalDegree u) (hv : ContDiff ℝ P.totalDegree v) :
    constCoeffOp P (u - v) = constCoeffOp P u - constCoeffOp P v := by
  rw [sub_eq_add_neg, constCoeffOp_add_right P hu (by simpa only [Pi.neg_def] using hv.neg),
    constCoeffOp_neg_right, sub_eq_add_neg]

@[simp]
theorem constCoeffOp_zero_right (P : MvPolynomial (Fin d) ℂ) :
    constCoeffOp P (0 : CoordinateSpace d → ℂ) = 0 := by
  simpa using constCoeffOp_smul_right P 0 0

/-- If `u` is of class `C^N`, then `P(D)u` is of class `C^k` whenever `k` plus the total degree
of `P` is at most `N`. -/
theorem _root_.ContDiff.constCoeffOp_of_le {N k : ℕ∞ω} {u : CoordinateSpace d → ℂ}
    (hu : ContDiff ℝ N u) (P : MvPolynomial (Fin d) ℂ) (hk : k + P.totalDegree ≤ N) :
    ContDiff ℝ k (constCoeffOp P u) := by
  rw [funext (constCoeffOp_apply P u)]
  refine ContDiff.sum fun α hα ↦ contDiff_const.mul (hu.coordinateDeriv_of_le _ (le_trans ?_ hk))
  gcongr
  exact length_toList_le_totalDegree hα

/-- `P(D)u` is smooth if `u` is. -/
theorem _root_.ContDiff.constCoeffOp {u : CoordinateSpace d → ℂ} (hu : ContDiff ℝ ∞ u)
    (P : MvPolynomial (Fin d) ℂ) : ContDiff ℝ ∞ (constCoeffOp P u) :=
  hu.constCoeffOp_of_le P (by simp)

/-- `P(D)u` near a point only depends on the germ of `u` there. -/
theorem _root_.Filter.EventuallyEq.constCoeffOp {u v : CoordinateSpace d → ℂ}
    {x : CoordinateSpace d} (h : u =ᶠ[nhds x] v) (P : MvPolynomial (Fin d) ℂ) :
    constCoeffOp P u =ᶠ[nhds x] constCoeffOp P v := by
  have hP : ∀ᶠ y in nhds x, ∀ α ∈ P.support,
      coordinateDeriv α.toMultiset.toList u y = coordinateDeriv α.toMultiset.toList v y :=
    (Filter.eventually_all_finset _).2 fun α _ ↦ h.coordinateDeriv _
  filter_upwards [hP] with y hy
  rw [constCoeffOp_apply, constCoeffOp_apply]
  exact Finset.sum_congr rfl fun α hα ↦ by rw [hy α hα]

/-- `P(D)` does not enlarge the topological support. -/
theorem tsupport_constCoeffOp_subset (P : MvPolynomial (Fin d) ℂ) (u : CoordinateSpace d → ℂ) :
    tsupport (constCoeffOp P u) ⊆ tsupport u := by
  refine fun x ↦ not_imp_not.1 fun hx ↦ ?_
  rw [notMem_tsupport_iff_eventuallyEq] at hx ⊢
  simpa using hx.constCoeffOp P

/-- **Products of polynomials are compositions of operators**: `(PQ)(D)u = P(D)(Q(D)u)` for `u` of
class `C^m`, where `m` is the sum of the total degrees of `P` and `Q`. -/
theorem constCoeffOp_mul (P Q : MvPolynomial (Fin d) ℂ) {u : CoordinateSpace d → ℂ}
    (hu : ContDiff ℝ (P.totalDegree + Q.totalDegree) u) :
    constCoeffOp (P * Q) u = constCoeffOp P (constCoeffOp Q u) := by
  have hQ : constCoeffOp Q u = ∑ β ∈ Q.support,
      (Q.coeff β * (-Complex.I) ^ β.degree) • coordinateDeriv β.toMultiset.toList u := by
    funext x
    simp [constCoeffOp_apply]
  funext x
  rw [mul_def, Finsupp.sum, constCoeffOp_sum, constCoeffOp_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα' := length_toList_le_totalDegree hα
  rw [Finsupp.sum, constCoeffOp_sum, hQ, coordinateDeriv_sum _ fun β hβ ↦ ?_, Finset.sum_apply,
    Finset.sum_apply, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun β hβ ↦ ?_
    -- The word of `α + β` is a reordering of the word of `α` followed by the word of `β`.
    have hperm : (α.toMultiset.toList ++ β.toMultiset.toList).Perm (α + β).toMultiset.toList := by
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]
      simp only [Multiset.coe_toList, Finsupp.toMultiset_add]
    have hlen : ((α.toMultiset.toList ++ β.toMultiset.toList).length : ℕ∞ω) ≤
        P.totalDegree + Q.totalDegree := by
      rw [List.length_append]
      exact_mod_cast add_le_add hα' (length_toList_le_totalDegree hβ)
    rw [constCoeffOp_monomial, coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul,
      ← coordinateDeriv_append, hperm.coordinateDeriv_eq_of_contDiffAt (hu.of_le hlen).contDiffAt,
      map_add, pow_add]
    ring
  · refine contDiff_const.smul (hu.coordinateDeriv_of_le _ ?_)
    exact_mod_cast add_le_add hα' (length_toList_le_totalDegree hβ)

end MvPolynomial

/-! ### The Fourier–Laplace transform -/

namespace TauCeti

/-- **The Fourier–Laplace transform of a coordinate derivative.** If `w = e^{τ⟨·, θ⟩} u` is a
Schwartz function, then so is `e^{τ⟨·, θ⟩} ∂^l u` for every word `l` of coordinate indices, and its
Fourier transform is `𝓕 w` multiplied by `∏_{j ∈ l} (2πiξⱼ - τθⱼ)`. -/
theorem exists_schwartzMap_exp_smul_coordinateDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (θ : Fin d → ℝ) (τ : ℝ) {u : CoordinateSpace d → F}
    (w : 𝓢(CoordinateSpace d, F)) (hw : ∀ x, w x = Real.exp (τ * ∑ i, x i * θ i) • u x)
    (l : List (Fin d)) :
    ∃ v : 𝓢(CoordinateSpace d, F),
      (∀ x, v x = Real.exp (τ * ∑ i, x i * θ i) • coordinateDeriv l u x) ∧
      ∀ ξ, 𝓕 v ξ = (l.map fun j ↦ 2 * π * Complex.I * ξ j - τ * θ j).prod • 𝓕 w ξ := by
  induction l with
  | nil => exact ⟨w, by simpa using hw, by simp⟩
  | cons j l ih =>
    obtain ⟨v, hv, hvξ⟩ := ih
    refine ⟨∂_{EuclideanSpace.single j (1 : ℝ)} v - ((τ * θ j : ℝ) : ℂ) • v, fun x ↦ ?_,
      fun ξ ↦ ?_⟩
    · -- `∂^l u = e^{-τ⟨·, θ⟩} v`, and the product rule gives `e^{τ⟨x, θ⟩} ∂ⱼ ∂^l u = ∂ⱼ v - τθⱼ v`.
      have hθ (y : CoordinateSpace d) :
          innerSL ℝ (WithLp.toLp 2 θ : CoordinateSpace d) y = ∑ i, y i * θ i := by
        simp [PiLp.inner_apply]
      have hl : coordinateDeriv l u =
          fun y ↦ Real.exp (-(τ * innerSL ℝ (WithLp.toLp 2 θ) y)) • v y := by
        funext y
        rw [hv, hθ, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      have hφ : HasFDerivAt (fun y ↦ -(τ * innerSL ℝ (WithLp.toLp 2 θ : CoordinateSpace d) y))
          (-(τ • innerSL ℝ (WithLp.toLp 2 θ : CoordinateSpace d))) x :=
        ((innerSL ℝ (WithLp.toLp 2 θ)).hasFDerivAt.const_mul τ).neg
      rw [coordinateDeriv_cons, hl, fderiv_exp_smul_apply hφ v.differentiableAt, ← hθ]
      simp [smul_smul, Real.exp_neg, lineDerivOp_apply_eq_fderiv, -Complex.ofReal_mul,
        Complex.coe_smul, sub_eq_add_neg, EuclideanSpace.inner_single_right]
    · rw [fourier_sub, fourier_smul, sub_apply, smul_apply, fourier_lineDerivOp_apply, hvξ,
        EuclideanSpace.inner_single_right, List.map_cons, List.prod_cons, smul_smul, smul_smul,
        ← sub_smul]
      simp only [conj_trivial, one_mul, Complex.ofReal_mul]
      congr 1
      ring

end TauCeti

namespace MvPolynomial

/-- Multiplying the product of `f` over a word by `c ^ (length of the word)` puts a factor `c` on
every letter. -/
private theorem pow_length_mul_prod_map {ι M : Type*} [CommMonoid M] (c : M) (f : ι → M)
    (l : List ι) : c ^ l.length * (l.map f).prod = (l.map fun j ↦ c * f j).prod := by
  simp [List.prod_map_mul]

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
    have hlen : α.degree = α.toMultiset.toList.length := by
      rw [Multiset.length_toList, Finsupp.card_toMultiset_eq_degree]
    rw [fourier_smul, smul_apply, hvξ, smul_smul, mul_assoc, hlen, pow_length_mul_prod_map,
      Multiset.prod_map_toList, Finsupp.prod_map_toMultiset, Finsupp.prod]
    congr 2
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    push_cast
    linear_combination (-2 * π * ξ j) * Complex.I_sq

/-- The Fourier transform of `P(D)u` for a Schwartz function `u` is `P(2πξ) 𝓕 u(ξ)`. -/
theorem fourier_constCoeffOp (P : MvPolynomial (Fin d) ℂ) (u : 𝓢(CoordinateSpace d, ℂ))
    (ξ : CoordinateSpace d) :
    𝓕 (constCoeffOp P u) ξ = eval (fun j ↦ ((2 * π * ξ j : ℝ) : ℂ)) P • 𝓕 u ξ := by
  obtain ⟨v, hv, hvξ⟩ := exists_schwartzMap_exp_smul_constCoeffOp P 0 0 (u := u) u (by simp)
  have hvu : (v : CoordinateSpace d → ℂ) = constCoeffOp P u := by
    funext x
    simp [hv]
  simpa [← hvu, ← fourier_coe] using hvξ ξ

end MvPolynomial
