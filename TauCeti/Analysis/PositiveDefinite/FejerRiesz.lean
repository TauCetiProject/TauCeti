/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Circle
-- The remaining imports are proof-only: the circle exponential `Circle.exp` and its derivative,
-- `z * conj z = 1` on the circle, the coefficients, roots and values of reflected polynomials,
-- the factorization of a split polynomial through its roots, and polynomials from coefficient
-- vectors.
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Polynomial.Circle

/-!
# The Fejér–Riesz theorem

A trigonometric polynomial `p z = ∑_{|k| ≤ n} a k z ^ k` that is nonnegative on the unit circle
and not identically zero there is `‖q z‖ ^ 2` on the circle for exactly one polynomial `q` of
degree at most `n` with no zero in the open unit disc and a constant coefficient `q.coeff 0` that
is real and positive. Here `0 < q.coeff 0` is the order of the `ComplexOrder` scope, in which
`0 < c` means that `c` is real and positive.

## Main statements

* `TauCeti.existsUnique_polynomial_fejerRiesz`: the Fejér–Riesz theorem, with uniqueness of the
  outer factor `q`.

## Implementation notes

We work with the polynomial `P = ∑ k, a k X ^ (k + n)`, so that `p z = conj z ^ n * P z` on the
circle. Since `p` is real there, `P` equals its conjugate reflection `X ^ (2 n) * conj P (1 / X)`,
so its nonzero roots come in pairs `ζ`, `(conj ζ)⁻¹`. A root on the circle has multiplicity at
least two, since otherwise `p` changes sign along the circle there. Existence goes by induction on
`n`: divide out `(X - C η) * (X - C (conj η)⁻¹)` for a root `η` with `1 ≤ ‖η‖`, which divides `p` by
`‖z - η‖ ^ 2` on the circle, and multiply the outer factor of the quotient by `X - C η`.
Uniqueness goes by induction too: the product of `q` and its conjugate reflection is determined
by `‖q‖ ^ 2` on the circle, and two outer factors share each root, which can then be divided out.

## References

* Michael A. Dritschel and James Rovnyak, *The operator Fejér–Riesz theorem*, arXiv:0903.3639,
  version 1 (March 2009), published in *A Glimpse at Hilbert Space Operators*, Birkhäuser, 2010:
  §1, p. 2 (the classical Fejér–Riesz theorem); Theorem 2.1, p. 4, and the remark on uniqueness
  after its proof, p. 7.
-/

public section

open Polynomial ComplexConjugate Filter Topology Set
open scoped ComplexOrder

namespace TauCeti

namespace FejerRiesz

/-- A polynomial of degree at most `2 n` whose twisted values `conj z ^ n * P z` are
nonnegative on the circle equals its conjugate reflection of index `2 n`. -/
private lemma reflect_map_conj_eq {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ 2 * n)
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) :
    reflect (2 * n) (P.map (starRingEnd ℂ)) = P := by
  refine eq_of_eval_circle_eq fun z ↦ ?_
  rw [eval_reflect_map_conj_circle hP]
  have hreal := Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 (hnn z)).2.symm
  rw [map_mul, map_pow, starRingEnd_self_apply] at hreal
  calc (z : ℂ) ^ (2 * n) * conj (P.eval (z : ℂ))
      = (z : ℂ) ^ n * ((z : ℂ) ^ n * conj (P.eval (z : ℂ))) := by ring
    _ = ((z : ℂ) * conj (z : ℂ)) ^ n * P.eval (z : ℂ) := by rw [hreal]; ring
    _ = P.eval (z : ℂ) := by rw [Circle.coe_mul_conj, one_pow, one_mul]

/-- The top coefficient of a polynomial as in `reflect_map_conj_eq` is the conjugate of its
constant coefficient. -/
private lemma coeff_two_mul_eq {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ 2 * n)
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) :
    P.coeff (2 * n) = conj (P.coeff 0) := by
  conv_lhs => rw [← reflect_map_conj_eq hP hnn]
  rw [coeff_reflect_self, coeff_map]

/-- The roots of a polynomial as in `reflect_map_conj_eq` come in pairs `ζ`, `(conj ζ)⁻¹`. -/
private lemma eval_inv_conj_eq_zero {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ 2 * n)
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) {ζ : ℂ}
    (hroot : P.eval ζ = 0) : P.eval (conj ζ)⁻¹ = 0 := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simpa using hroot
  rw [← reflect_map_conj_eq hP hnn, ← IsRoot.def,
    isRoot_reflect_inv_iff _ (by rwa [natDegree_map]) ((_root_.map_ne_zero _).2 hζ),
    isRoot_map_iff (starRingEnd ℂ).injective]
  exact hroot

/-- For `‖η‖ = 1`, `(conj η)⁻¹ = η`. -/
private lemma inv_conj_eq_self {η : ℂ} (h : ‖η‖ = 1) : (conj η)⁻¹ = η := by
  rw [← map_inv₀, Complex.inv_eq_conj h, starRingEnd_self_apply]

/-- Nonnegativity of `conj z ^ n * P z` on the circle minus one point extends to the whole
circle, by continuity. -/
private lemma nonneg_of_forall_ne {n : ℕ} {P : ℂ[X]} (η : ℂ)
    (h : ∀ z : Circle, (z : ℂ) ≠ η → 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) (z : Circle) :
    0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ) := by
  by_cases hz : (z : ℂ) = η
  swap
  · exact h z hz
  -- the set where the values are nonnegative is closed and contains the dense set `{z}ᶜ`
  have hcl : IsClosed {w : Circle | 0 ≤ conj (w : ℂ) ^ n * P.eval (w : ℂ)} :=
    isClosed_le continuous_const (by fun_prop)
  have hsub : ({z}ᶜ : Set Circle) ⊆ {w : Circle | 0 ≤ conj (w : ℂ) ^ n * P.eval (w : ℂ)} :=
    fun w hw ↦ h w fun h' ↦ mem_compl_singleton_iff.1 hw (Circle.coe_injective (h'.trans hz.symm))
  exact hcl.closure_subset_iff.2 hsub (dense_compl_singleton z z)

/-- A root `ζ` on the circle of a polynomial `P` with `conj z ^ n * P z ≥ 0` on the circle is
a root of `P /ₘ (X - C ζ)`: the twisted values would change sign at `ζ` otherwise. -/
private lemma eval_divByMonic_eq_zero {n : ℕ} {P : ℂ[X]} (ζ : Circle)
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) (hroot : P.eval (ζ : ℂ) = 0) :
    (P /ₘ (X - C (ζ : ℂ))).eval (ζ : ℂ) = 0 := by
  set R := P /ₘ (X - C (ζ : ℂ))
  have hPR : P = (X - C (ζ : ℂ)) * R := (mul_divByMonic_eq_iff_isRoot.2 hroot).symm
  let γ : ℝ → ℂ := fun t ↦ (ζ : ℂ) * (Circle.exp t : ℂ)
  have hγ : ∀ t, γ t = ((ζ * Circle.exp t : Circle) : ℂ) := fun t ↦ (Circle.coe_mul _ _).symm
  have hderiv : HasDerivAt γ ((ζ : ℂ) * Complex.I) 0 := by
    simpa only [Circle.exp_zero, Circle.coe_one, mul_one] using
      (hasDerivAt_coe_circleExp 0).const_mul (ζ : ℂ)
  let k : ℝ → ℂ := fun t ↦ conj (γ t) ^ n * R.eval (γ t)
  have hk : Continuous k := by fun_prop
  have hlim : Tendsto (fun t ↦ slope γ 0 t * k t) (𝓝[≠] 0) (𝓝 ((ζ : ℂ) * Complex.I * k 0)) :=
    (hasDerivAt_iff_tendsto_slope.1 hderiv).mul
      (hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have heq : ∀ t, slope γ 0 t * k t =
      ((t⁻¹ : ℝ) : ℂ) * (conj (γ t) ^ n * P.eval (γ t)) := by
    intro t
    rw [slope_def_module, hPR, eval_mul]
    simp only [sub_zero, Circle.exp_zero, Circle.coe_one, mul_one, Complex.real_smul,
      Complex.ofReal_inv, map_mul, eval_sub, eval_X, eval_C, γ, k]
    ring
  have hnn' : ∀ t, 0 ≤ conj (γ t) ^ n * P.eval (γ t) := fun t ↦ by rw [hγ]; exact hnn _
  have hge : 0 ≤ (ζ : ℂ) * Complex.I * k 0 := by
    refine ge_of_tendsto (hlim.mono_left (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (mem_Ioi.1 ht))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [heq]
    exact mul_nonneg (by exact_mod_cast (inv_pos.2 (mem_Ioi.1 ht)).le) (hnn' t)
  have hle : (ζ : ℂ) * Complex.I * k 0 ≤ 0 := by
    refine le_of_tendsto (hlim.mono_left (nhdsWithin_mono _ fun t ht ↦ ne_of_lt (mem_Iio.1 ht))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [heq]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (inv_neg''.2 (mem_Iio.1 ht)).le)
      (hnn' t)
  have h0 : k 0 = 0 := by
    have := le_antisymm hle hge
    simpa [Circle.coe_ne_zero, Complex.I_ne_zero] using this
  simpa [k, γ, Circle.coe_ne_zero] using h0

/-- On the circle, dividing by `(X - C η) * (X - C (conj η)⁻¹)` divides the twisted values by
`‖z - η‖ ^ 2` and lowers the twist by one. -/
private lemma conj_pow_mul_eval_eq {n : ℕ} {η : ℂ} (hη : η ≠ 0) (R : ℂ[X]) (z : Circle) :
    conj (z : ℂ) ^ (n + 1) * ((X - C η) * ((X - C (conj η)⁻¹) * R)).eval (z : ℂ) =
      ((‖(z : ℂ) - η‖ ^ 2 : ℝ) : ℂ) * (conj (z : ℂ) ^ n * (C (-(conj η)⁻¹) * R).eval (z : ℂ)) := by
  have hc : conj η * (conj η)⁻¹ = 1 := mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hη)
  push_cast
  rw [← Complex.mul_conj', map_sub]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  linear_combination (conj (z : ℂ) ^ n * ((z : ℂ) - η) * R.eval (z : ℂ)) *
      Circle.conj_coe_mul_self z -
    (conj (z : ℂ) ^ n * ((z : ℂ) - η) * R.eval (z : ℂ)) * hc

/-- `P` has an outer factor of degree at most `n`: a polynomial `q` of degree at most `n` with no
zero in the open unit disc and `conj z ^ n * P z = ‖q z‖ ^ 2` on the circle. -/
private def HasOuterFactor (n : ℕ) (P : ℂ[X]) : Prop :=
  ∃ q : ℂ[X], q.natDegree ≤ n ∧ (∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) ∧
    ∀ z : Circle, conj (z : ℂ) ^ n * P.eval (z : ℂ) = ((‖q.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ)

/-- The case `n = 0`: a positive constant is the square of the norm of its square root. -/
private lemma hasOuterFactor_zero {P : ℂ[X]} (hP0 : P ≠ 0) (hP : P.natDegree ≤ 0)
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ 0 * P.eval (z : ℂ)) : HasOuterFactor 0 P := by
  rw [eq_C_of_natDegree_le_zero hP] at hP0 hnn ⊢
  set c := P.coeff 0
  have hc : 0 ≤ c := by simpa using hnn 1
  have hc0 : c ≠ 0 := fun h ↦ hP0 (by rw [h, C_0])
  have hcre : c = (c.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm
    (by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.1 hc).2.symm)
  have hpos : 0 < c.re := lt_of_le_of_ne (Complex.nonneg_iff.1 hc).1
    (fun h ↦ hc0 (by rw [hcre, ← h, Complex.ofReal_zero]))
  refine ⟨C (Real.sqrt c.re : ℂ), by simp, fun w _ ↦ ?_, fun z ↦ ?_⟩
  · rw [eval_C]; exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  · rw [eval_C, eval_C, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hpos.le, pow_zero, one_mul, ← hcre]

/-- Assume that each nonzero `P` of degree at most `2 n` with `conj z ^ n * P z ≥ 0` on the circle
has an outer factor of degree at most `n`. Then a nonzero `P` of degree at most `2 (n + 1)` with
`conj z ^ (n + 1) * P z ≥ 0` on the circle and `P.coeff 0 = 0` has one of degree at most
`n + 1`. -/
private lemma hasOuterFactor_of_coeff_zero {n : ℕ}
    (ih : ∀ P : ℂ[X], P ≠ 0 → P.natDegree ≤ 2 * n →
      (∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) → HasOuterFactor n P)
    {P : ℂ[X]} (hP0 : P ≠ 0) (hP : P.natDegree ≤ 2 * (n + 1))
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ (n + 1) * P.eval (z : ℂ)) (h0 : P.coeff 0 = 0) :
    HasOuterFactor (n + 1) P := by
  have htop : P.coeff (2 * (n + 1)) = 0 := by rw [coeff_two_mul_eq hP hnn, h0, map_zero]
  have hdeg : P.natDegree ≤ 2 * n + 1 := by
    by_contra hlt
    have : P.natDegree = 2 * (n + 1) := by omega
    exact hP0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, this, htop]))
  obtain ⟨P₁, rfl⟩ := X_dvd_iff.2 h0
  have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP0
  rw [natDegree_mul X_ne_zero hP₁, natDegree_X] at hdeg
  have heq : ∀ z : Circle,
      conj (z : ℂ) ^ (n + 1) * (X * P₁).eval (z : ℂ) = conj (z : ℂ) ^ n * P₁.eval (z : ℂ) := by
    intro z
    rw [eval_mul, eval_X, pow_succ]
    linear_combination (conj (z : ℂ) ^ n * P₁.eval (z : ℂ)) * Circle.conj_coe_mul_self z
  obtain ⟨q, hq1, hq2, hq3⟩ := ih P₁ hP₁ (by omega) (fun z ↦ by rw [← heq]; exact hnn z)
  exact ⟨q, hq1.trans n.le_succ, hq2, fun z ↦ by rw [heq, hq3]⟩

/-- A polynomial as in `reflect_map_conj_eq` with nonzero constant coefficient has a root `η`
with `1 ≤ ‖η‖` such that `P = (X - C η) * ((X - C (conj η)⁻¹) * R)` for a polynomial `R`. -/
private lemma exists_eq_mul_root_pair {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ 2 * (n + 1))
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ (n + 1) * P.eval (z : ℂ)) (h0 : P.coeff 0 ≠ 0) :
    ∃ (η : ℂ) (R : ℂ[X]), 1 ≤ ‖η‖ ∧ P = (X - C η) * ((X - C (conj η)⁻¹) * R) := by
  have htop : P.coeff (2 * (n + 1)) ≠ 0 := by
    rw [coeff_two_mul_eq hP hnn]; exact (_root_.map_ne_zero _).2 h0
  have hdeg : P.degree ≠ 0 := by
    intro h
    have h0 : P.natDegree = 0 := natDegree_eq_of_degree_eq_some h
    exact htop (coeff_eq_zero_of_natDegree_lt (by omega))
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P hdeg
  have hζ0 : ζ ≠ 0 := by rintro rfl; exact h0 (by rw [coeff_zero_eq_eval_zero]; exact hζ)
  -- a root of norm at least `1`
  obtain ⟨η, hη1, hη⟩ : ∃ η : ℂ, 1 ≤ ‖η‖ ∧ P.eval η = 0 := by
    by_cases h1 : 1 ≤ ‖ζ‖
    · exact ⟨ζ, h1, hζ⟩
    · refine ⟨(conj ζ)⁻¹, ?_,
        eval_inv_conj_eq_zero hP hnn hζ⟩
      rw [norm_inv, Complex.norm_conj]
      exact one_le_inv₀ (norm_pos_iff.2 hζ0) |>.2 (not_le.1 h1).le
  suffices h' : (P /ₘ (X - C η)).eval (conj η)⁻¹ = 0 from ⟨η, _, hη1, by
    rw [mul_divByMonic_eq_iff_isRoot.2 h', mul_divByMonic_eq_iff_isRoot.2 hη]⟩
  rcases hη1.lt_or_eq with hlt | heq
  · -- `η` and `(conj η)⁻¹` are distinct roots
    have h' := eval_inv_conj_eq_zero hP hnn hη
    have hne : (conj η)⁻¹ - η ≠ 0 := by
      refine sub_ne_zero.2 fun h ↦ ?_
      have : ‖(conj η)⁻¹‖ = ‖η‖ := by rw [h]
      rw [norm_inv, Complex.norm_conj] at this
      have := inv_lt_one_of_one_lt₀ hlt
      linarith
    rw [← mul_divByMonic_eq_iff_isRoot.2 hη, eval_mul, eval_sub, eval_X, eval_C] at h'
    exact (mul_eq_zero.1 h').resolve_left hne
  · -- a root on the circle has multiplicity at least two
    -- `ζ'` is `η` as a point of the circle, so `(ζ' : ℂ)` is `η` by definition
    let ζ' : Circle := ⟨η, mem_sphere_zero_iff_norm.2 heq.symm⟩
    rw [inv_conj_eq_self heq.symm]
    exact eval_divByMonic_eq_zero ζ' hnn hη

/-- Assume that each nonzero `P` of degree at most `2 n` with `conj z ^ n * P z ≥ 0` on the circle
has an outer factor of degree at most `n`. Then a nonzero `P = (X - C η) * ((X - C (conj η)⁻¹) * R)`
with `1 ≤ ‖η‖`, of degree at most `2 (n + 1)` and with `conj z ^ (n + 1) * P z ≥ 0` on the circle,
has one of degree at most `n + 1`. -/
private lemma hasOuterFactor_of_eq_mul {n : ℕ}
    (ih : ∀ P : ℂ[X], P ≠ 0 → P.natDegree ≤ 2 * n →
      (∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) → HasOuterFactor n P)
    {P R : ℂ[X]} {η : ℂ} (hη : 1 ≤ ‖η‖) (hPR : P = (X - C η) * ((X - C (conj η)⁻¹) * R))
    (hP0 : P ≠ 0) (hP : P.natDegree ≤ 2 * (n + 1))
    (hnn : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ (n + 1) * P.eval (z : ℂ)) :
    HasOuterFactor (n + 1) P := by
  have hη0 : η ≠ 0 := norm_pos_iff.1 (by linarith)
  have hR0 : R ≠ 0 := by rintro rfl; exact hP0 (by rw [hPR, mul_zero, mul_zero])
  have hdeg : R.natDegree ≤ 2 * n := by
    rw [hPR, natDegree_mul (X_sub_C_ne_zero η) (mul_ne_zero (X_sub_C_ne_zero _) hR0),
      natDegree_mul (X_sub_C_ne_zero _) hR0, natDegree_X_sub_C, natDegree_X_sub_C] at hP
    omega
  have hc : -(conj η)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero ((_root_.map_ne_zero _).2 hη0))
  have hnn₁ : ∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * (C (-(conj η)⁻¹) * R).eval (z : ℂ) := by
    refine nonneg_of_forall_ne η fun z hz ↦ ?_
    have h := hnn z
    rw [hPR, conj_pow_mul_eval_eq hη0] at h
    have hpos : 0 < ‖(z : ℂ) - η‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hz)) 2
    have hinv : (0 : ℂ) ≤ ((‖(z : ℂ) - η‖ ^ 2)⁻¹ : ℝ) := by exact_mod_cast (inv_pos.2 hpos).le
    have h' := mul_nonneg hinv h
    rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one,
      one_mul] at h'
  obtain ⟨q, hq1, hq2, hq3⟩ := ih _ (mul_ne_zero (C_ne_zero.2 hc) hR0)
    ((natDegree_C_mul_le _ _).trans hdeg) hnn₁
  refine ⟨q * (X - C η), ?_, fun w hw ↦ ?_, fun z ↦ ?_⟩
  · exact (natDegree_mul_le).trans (add_le_add hq1 (natDegree_X_sub_C η).le)
  · rw [eval_mul, eval_sub, eval_X, eval_C]
    refine mul_ne_zero (hq2 w hw) (sub_ne_zero.2 fun h ↦ ?_)
    rw [h] at hw
    linarith
  · rw [hPR, conj_pow_mul_eval_eq hη0, hq3, eval_mul, eval_sub, eval_X, eval_C, norm_mul]
    push_cast
    ring

/-- A nonzero polynomial `P` of degree at most `2 n` with `conj z ^ n * P z ≥ 0` on the circle
has an outer factor of degree at most `n`. -/
private lemma hasOuterFactor : ∀ (n : ℕ) (P : ℂ[X]), P ≠ 0 → P.natDegree ≤ 2 * n →
    (∀ z : Circle, 0 ≤ conj (z : ℂ) ^ n * P.eval (z : ℂ)) → HasOuterFactor n P
  | 0, _, hP0, hP, hnn => hasOuterFactor_zero hP0 hP hnn
  | n + 1, P, hP0, hP, hnn => by
    by_cases h0 : P.coeff 0 = 0
    · exact hasOuterFactor_of_coeff_zero (hasOuterFactor n) hP0 hP hnn h0
    · obtain ⟨η, R, hη, hPR⟩ := exists_eq_mul_root_pair hP hnn h0
      exact hasOuterFactor_of_eq_mul (hasOuterFactor n) hη hPR hP0 hP hnn

/-- The polynomial `∑ k, a k X ^ (k + n)` attached to a trigonometric polynomial. -/
private noncomputable def toPolynomial (n : ℕ) (a : ℤ → ℂ) : ℂ[X] :=
  ofFn (2 * n + 1) fun i ↦ a ((i : ℕ) - n)

/-- The polynomial attached to a trigonometric polynomial of degree `n` has degree at most
`2 n`. -/
private lemma natDegree_toPolynomial_le (n : ℕ) (a : ℤ → ℂ) :
    (toPolynomial n a).natDegree ≤ 2 * n :=
  Nat.lt_succ_iff.1 (ofFn_natDegree_lt (by omega) _)

/-- On the circle, the trigonometric polynomial is `conj z ^ n` times its attached polynomial. -/
private lemma conj_pow_mul_eval_toPolynomial (n : ℕ) (a : ℤ → ℂ) (z : Circle) :
    conj (z : ℂ) ^ n * (toPolynomial n a).eval (z : ℂ) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k := by
  have hn : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [toPolynomial, ofFn_eq_sum_monomial, eval_finsetSum, Finset.mul_sum, Int.Icc_eq_finset_map,
    Finset.sum_map, hn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [eval_monomial, Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply]
  rw [← zpow_natCast (conj (z : ℂ)) n, ← map_zpow₀, ← zpow_natCast (z : ℂ) i, mul_left_comm,
    mul_comm _ ((z : ℂ) ^ ((i : ℕ) : ℤ)),
    Complex.zpow_mul_conj_zpow_of_mem_sphere (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)),
    neg_add_eq_sub]

/-! ### Uniqueness -/

/-- For a nonzero `q` of degree at most `N` and `α ≠ 0`, the multiplicity of `α` as a root of
`q * reflect N (q.map conj)` is the sum of the multiplicities of `α` and `(conj α)⁻¹` as roots
of `q`. -/
private lemma rootMultiplicity_mul_reflect {N : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ N) (hq0 : q ≠ 0)
    {α : ℂ} (hα : α ≠ 0) :
    (q * reflect N (q.map (starRingEnd ℂ))).rootMultiplicity α =
      q.rootMultiplicity α + q.rootMultiplicity (conj α)⁻¹ := by
  have hr : reflect N (q.map (starRingEnd ℂ)) ≠ 0 := by
    rw [Ne, reflect_eq_zero_iff]
    exact Polynomial.map_ne_zero hq0
  rw [rootMultiplicity_mul (mul_ne_zero hq0 hr),
    rootMultiplicity_reflect_eq_inv _ (by rwa [natDegree_map]) hα,
    eq_rootMultiplicity_map (starRingEnd ℂ).injective (conj α)⁻¹, map_inv₀, starRingEnd_self_apply]

/-- Two nonzero polynomials `q₁`, `q₂` of degree at most `N` with no zero in the open unit disc
and `q₁ * reflect N (q₁.map conj) = q₂ * reflect N (q₂.map conj)` have the same multiplicity at
each point. -/
private lemma rootMultiplicity_eq_of_mul_reflect_eq {N : ℕ} {q₁ q₂ : ℂ[X]}
    (hq₁ : q₁.natDegree ≤ N) (hq₂ : q₂.natDegree ≤ N) (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (h₁ : ∀ w : ℂ, ‖w‖ < 1 → q₁.eval w ≠ 0) (h₂ : ∀ w : ℂ, ‖w‖ < 1 → q₂.eval w ≠ 0)
    (heq : q₁ * reflect N (q₁.map (starRingEnd ℂ)) = q₂ * reflect N (q₂.map (starRingEnd ℂ)))
    (α : ℂ) : q₁.rootMultiplicity α = q₂.rootMultiplicity α := by
  have hzero : ∀ q : ℂ[X], (∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) → ∀ w : ℂ, ‖w‖ < 1 →
      q.rootMultiplicity w = 0 := fun q hq w hw ↦ rootMultiplicity_eq_zero (hq w hw)
  have h := congrArg (rootMultiplicity α) heq
  rcases lt_trichotomy ‖α‖ 1 with hlt | h1 | hgt
  · rw [hzero q₁ h₁ α hlt, hzero q₂ h₂ α hlt]
  · -- on the circle, `(conj α)⁻¹ = α` and the multiplicity in the product is doubled
    have hα : α ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
    rw [rootMultiplicity_mul_reflect hq₁ hq₁0 hα, rootMultiplicity_mul_reflect hq₂ hq₂0 hα,
      inv_conj_eq_self h1] at h
    omega
  · -- outside the closed disc, `(conj α)⁻¹` lies in the open disc
    have hα : α ≠ 0 := norm_pos_iff.1 (by linarith)
    have hβ : ‖(conj α)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ hgt
    rw [rootMultiplicity_mul_reflect hq₁ hq₁0 hα, rootMultiplicity_mul_reflect hq₂ hq₂0 hα,
      hzero q₁ h₁ _ hβ, hzero q₂ h₂ _ hβ] at h
    omega

/-- Two polynomials `q₁`, `q₂` of degree at most `N` with no zero in the open unit disc,
`0 < q₁.coeff 0 * conj (q₂.coeff 0)` and
`q₁ * reflect N (q₁.map conj) = q₂ * reflect N (q₂.map conj)` are equal. -/
private lemma eq_of_mul_reflect_eq {N : ℕ} {q₁ q₂ : ℂ[X]} (hq₁ : q₁.natDegree ≤ N)
    (hq₂ : q₂.natDegree ≤ N) (h₁ : ∀ w : ℂ, ‖w‖ < 1 → q₁.eval w ≠ 0)
    (h₂ : ∀ w : ℂ, ‖w‖ < 1 → q₂.eval w ≠ 0) (hc : 0 < q₁.coeff 0 * conj (q₂.coeff 0))
    (heq : q₁ * reflect N (q₁.map (starRingEnd ℂ)) = q₂ * reflect N (q₂.map (starRingEnd ℂ))) :
    q₁ = q₂ := by
  have hc₁ : q₁.coeff 0 ≠ 0 := fun h ↦ by simp [h] at hc
  have hc₂ : q₂.coeff 0 ≠ 0 := fun h ↦ by simp [h] at hc
  have hq₁0 : q₁ ≠ 0 := fun h ↦ hc₁ (by rw [h, coeff_zero])
  have hq₂0 : q₂ ≠ 0 := fun h ↦ hc₂ (by rw [h, coeff_zero])
  -- both polynomials have the same roots, so they differ by their constant coefficients
  have hroots : q₁.roots = q₂.roots := by
    classical
    ext α
    rw [count_roots, count_roots]
    exact rootMultiplicity_eq_of_mul_reflect_eq hq₁ hq₂ hq₁0 hq₂0 h₁ h₂ heq α
  have e₁ := (IsAlgClosed.splits q₁).eq_C_mul_prod_roots_of_coeff_zero_ne_zero hc₁
  have e₂ := (IsAlgClosed.splits q₂).eq_C_mul_prod_roots_of_coeff_zero_ne_zero hc₂
  rw [hroots] at e₁
  set c₁ := q₁.coeff 0
  set c₂ := q₂.coeff 0
  set Q := (q₂.roots.map fun α ↦ 1 - C α⁻¹ * X).prod
  have hQ0 : Q ≠ 0 := fun hQ ↦ hq₁0 (by rw [e₁, hQ, mul_zero])
  have hQ : Q * reflect N (Q.map (starRingEnd ℂ)) ≠ 0 := by
    refine mul_ne_zero hQ0 ?_
    rw [Ne, reflect_eq_zero_iff]
    exact Polynomial.map_ne_zero hQ0
  -- the constants have the same norm, and `c₁ * conj c₂` is positive
  have hnorm : C (c₁ * conj c₁) * (Q * reflect N (Q.map (starRingEnd ℂ))) =
      C (c₂ * conj c₂) * (Q * reflect N (Q.map (starRingEnd ℂ))) := by
    rw [e₁, e₂, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, reflect_C_mul,
      reflect_C_mul] at heq
    rw [C_mul, C_mul]
    linear_combination heq
  have h := C_inj.1 (mul_right_cancel₀ hQ hnorm)
  rw [Complex.mul_conj', Complex.mul_conj'] at h
  have hn : ‖c₁‖ = ‖c₂‖ := by
    have : ‖c₁‖ ^ 2 = ‖c₂‖ ^ 2 := by exact_mod_cast h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have hx := Complex.eq_coe_norm_of_nonneg hc.le
  rw [norm_mul, Complex.norm_conj, hn, Complex.ofReal_mul, ← sq, ← Complex.mul_conj'] at hx
  rw [e₁, e₂, mul_right_cancel₀ ((_root_.map_ne_zero _).2 hc₂) hx]

end FejerRiesz

open FejerRiesz

/-- **The Fejér–Riesz theorem**, existence. A trigonometric polynomial
`∑_{|k| ≤ n} a k z ^ k` that is nonnegative on the circle and not identically zero there is
`‖q z‖ ^ 2` on the circle for a polynomial `q` of degree at most `n` with no zero in the open
unit disc and a positive constant coefficient. -/
private theorem exists_polynomial_fejerRiesz (n : ℕ) (a : ℤ → ℂ)
    (hnonneg : ∀ z : Circle, 0 ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k)
    (hne : ∃ z : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k ≠ 0) :
    ∃ q : ℂ[X], q.natDegree ≤ n ∧ (∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) ∧ 0 < q.coeff 0 ∧
      ∀ z : Circle,
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k = ((‖q.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hP0 : toPolynomial n a ≠ 0 := by
    obtain ⟨z, hz⟩ := hne
    intro h
    rw [← conj_pow_mul_eval_toPolynomial, h, eval_zero, mul_zero] at hz
    exact hz rfl
  obtain ⟨q₀, hq1, hq2, hq3⟩ := hasOuterFactor n _ hP0 (natDegree_toPolynomial_le n a)
    (fun z ↦ by rw [conj_pow_mul_eval_toPolynomial]; exact hnonneg z)
  have hc : q₀.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact hq2 0 (by simp)
  obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) * q₀.coeff 0 = ‖q₀.coeff 0‖ :=
    ⟨_, Circle.exp_neg_arg_mul_self _⟩
  refine ⟨C (u : ℂ) * q₀, (natDegree_C_mul_le _ _).trans hq1, fun w hw ↦ ?_, ?_, fun z ↦ ?_⟩
  · rw [eval_mul, eval_C]
    exact mul_ne_zero (Circle.coe_ne_zero u) (hq2 w hw)
  · rw [coeff_C_mul, hu]
    exact_mod_cast norm_pos_iff.2 hc
  · rw [← conj_pow_mul_eval_toPolynomial, hq3, eval_mul, eval_C, norm_mul, Circle.norm_coe,
      one_mul]

/-- On the circle, `q * reflect n (q.map conj)` takes the value `z ^ n * ‖q z‖ ^ 2`. -/
private lemma eval_mul_reflect_circle {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) (z : Circle) :
    (q * reflect n (q.map (starRingEnd ℂ))).eval (z : ℂ) =
      (z : ℂ) ^ n * ((‖q.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [eval_mul, eval_reflect_map_conj_circle hq, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

/-- **The Fejér–Riesz theorem.** A trigonometric polynomial `∑_{|k| ≤ n} a k z ^ k` that is
nonnegative on the circle and not identically zero there is `‖q z‖ ^ 2` on the circle for exactly
one polynomial `q` of degree at most `n` with no zero in the open unit disc and `q.coeff 0` real
and positive. Nonnegativity and positivity in `ℂ` are those of the `ComplexOrder` scope: `0 ≤ c`
means that `c` is real and nonnegative, `0 < c` that it is real and positive. -/
theorem existsUnique_polynomial_fejerRiesz (n : ℕ) (a : ℤ → ℂ)
    (hnonneg : ∀ z : Circle, 0 ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k)
    (hne : ∃ z : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k ≠ 0) :
    ∃! q : ℂ[X], q.natDegree ≤ n ∧ (∀ w : ℂ, ‖w‖ < 1 → q.eval w ≠ 0) ∧ 0 < q.coeff 0 ∧
      ∀ z : Circle,
        ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k = ((‖q.eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨q, hq⟩ := exists_polynomial_fejerRiesz n a hnonneg hne
  refine ⟨q, hq, fun q' hq' ↦ ?_⟩
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  obtain ⟨hq'1, hq'2, hq'3, hq'4⟩ := hq'
  refine eq_of_mul_reflect_eq hq'1 hq1 hq'2 hq2 ?_ ?_
  · rw [Complex.eq_coe_norm_of_nonneg hq3.le, Complex.conj_ofReal]
    exact mul_pos hq'3 (by exact_mod_cast norm_pos_iff.2 hq3.ne')
  · refine eq_of_eval_circle_eq fun z ↦ ?_
    rw [eval_mul_reflect_circle hq'1, eval_mul_reflect_circle hq1, ← hq'4, ← hq4]

end TauCeti
