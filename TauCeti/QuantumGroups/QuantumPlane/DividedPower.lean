/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
public import TauCeti.QuantumGroups.QuantumPlane.Grading

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Divided power operators on the integral quantum plane

Let `v` be a unit of a commutative ring `R`. On the quantum plane `R⟨x, y⟩ / (x y - v y x)`, with
monomial basis `y^j x^k`, this file defines the operators

* `E^(r) (y^j x^k) = [j choose r]_v y^(j - r) x^(k + r)`;
* `F^(r) (y^j x^k) = [k choose r]_v y^(j + r) x^(k - r)`,

where `[j choose r]_v` is the value at `v` of the Gaussian binomial in `ℤ[v, v⁻¹]`. No quantum
integer is inverted, so `R` can be `ℤ[v, v⁻¹]` itself, or a field in which `v` is a root of unity.
They multiply as divided powers do, `E^(r) E^(s) = [r + s choose r]_v E^(r + s)`, and preserve the
total degree.

At `v = 1` the quantum plane is the polynomial ring `R[x, y]`, its degree-`n` part is the module of
binary forms of degree `n`, and the operators `E = E^(1)`, `F = F^(1)` are the derivations `x ∂_y`
and `y ∂_x`. This is the action of `sl₂` on binary forms. The case `v = 1` is not visible for the
quantized enveloping algebra over a field, whose relations divide by `v - v⁻¹`.

## Main definitions

* `TauCeti.QuantumPlane.dividedE`, `TauCeti.QuantumPlane.dividedF`: the operators.
* `TauCeti.QuantumPlane.equivMvPolynomial`: the quantum plane at `v = 1` is `R[x, y]`.

## Main results

* `TauCeti.QuantumPlane.dividedE_mul_dividedE`, `TauCeti.QuantumPlane.dividedF_mul_dividedF`: the
  divided power relations.
* `TauCeti.QuantumPlane.dividedE_one_mul_dividedF_one_sub`: `[E, F]` acts on `y^j x^k` by
  `[k - j]_v`.
* `TauCeti.QuantumPlane.equivMvPolynomial_dividedE_one`,
  `TauCeti.QuantumPlane.equivMvPolynomial_dividedF_one`: the action at `v = 1`.
* `TauCeti.QuantumPlane.map_equivMvPolynomial_homogeneousSubmodule`: the degree-`n` part at
  `v = 1` is the module of binary forms of degree `n`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII, Section 3.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, §3.1.
-/

public section

noncomputable section

open Module

namespace TauCeti

/-- The product of Gaussian binomials that governs products of divided powers:
`[n choose s] [n - s choose r] = [r + s choose r] [n choose r + s]`. -/
theorem laurentQuantumBinomial_mul_laurentQuantumBinomial_sub (n r s : ℕ) :
    laurentQuantumBinomial n s * laurentQuantumBinomial (n - s) r =
      laurentQuantumBinomial (r + s) r * laurentQuantumBinomial n (r + s) := by
  rcases lt_or_ge n (r + s) with h | h
  · rw [laurentQuantumBinomial_eq_zero_of_lt h, mul_zero]
    rcases lt_or_ge n s with hs | hs
    · rw [laurentQuantumBinomial_eq_zero_of_lt hs, zero_mul]
    · rw [laurentQuantumBinomial_eq_zero_of_lt (by omega : n - s < r), mul_zero]
  have h₁ := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    (show s ≤ n by omega)
  have h₂ := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    (show r ≤ n - s by omega)
  have h₃ := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    (show r ≤ r + s by omega)
  have h₄ := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial h
  rw [Nat.add_sub_cancel_left] at h₃
  rw [show n - s - r = n - (r + s) by omega] at h₂
  have h0 := mul_ne_zero (mul_ne_zero (laurentQuantumFactorial_ne_zero r)
    (laurentQuantumFactorial_ne_zero s)) (laurentQuantumFactorial_ne_zero (n - (r + s)))
  refine mul_right_cancel₀ h0 ?_
  linear_combination laurentQuantumBinomial n s * laurentQuantumFactorial s * h₂ + h₁ - h₄ -
    laurentQuantumBinomial n (r + s) * laurentQuantumFactorial (n - (r + s)) * h₃

namespace QuantumPlane

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The operator `E^(r)`: `y^j x^k ↦ [j choose r]_v y^(j - r) x^(k + r)`. -/
def dividedE (r : ℕ) : End R (QuantumPlane (v : R)) :=
  (basis _).constr R fun p =>
    laurentEval v (laurentQuantumBinomial p.1 r) • basis _ (p.1 - r, p.2 + r)

/-- The operator `F^(r)`: `y^j x^k ↦ [k choose r]_v y^(j + r) x^(k - r)`. -/
def dividedF (r : ℕ) : End R (QuantumPlane (v : R)) :=
  (basis _).constr R fun p =>
    laurentEval v (laurentQuantumBinomial p.2 r) • basis _ (p.1 + r, p.2 - r)

/-- `E^(r) (y^j x^k) = [j choose r]_v y^(j - r) x^(k + r)`; this vanishes when `j < r`. -/
@[simp]
theorem dividedE_basis (r j k : ℕ) :
    dividedE v r (basis _ (j, k)) =
      laurentEval v (laurentQuantumBinomial j r) • basis _ (j - r, k + r) :=
  (basis _).constr_basis R _ (j, k)

/-- `F^(r) (y^j x^k) = [k choose r]_v y^(j + r) x^(k - r)`; this vanishes when `k < r`. -/
@[simp]
theorem dividedF_basis (r j k : ℕ) :
    dividedF v r (basis _ (j, k)) =
      laurentEval v (laurentQuantumBinomial k r) • basis _ (j + r, k - r) :=
  (basis _).constr_basis R _ (j, k)

@[simp]
theorem dividedE_zero : dividedE v 0 = 1 :=
  (basis _).ext fun ⟨j, k⟩ => by simp

@[simp]
theorem dividedF_zero : dividedF v 0 = 1 :=
  (basis _).ext fun ⟨j, k⟩ => by simp

/-- The divided power relation `E^(r) E^(s) = [r + s choose r]_v E^(r + s)`. -/
theorem dividedE_mul_dividedE (r s : ℕ) :
    dividedE v r * dividedE v s =
      laurentEval v (laurentQuantumBinomial (r + s) r) • dividedE v (r + s) :=
  (basis _).ext fun ⟨j, k⟩ => by
    rw [mul_apply_eq_comp, dividedE_basis, map_smul, dividedE_basis, LinearMap.smul_apply,
      dividedE_basis, smul_smul, smul_smul, ← map_mul, ← map_mul,
      laurentQuantumBinomial_mul_laurentQuantumBinomial_sub, Nat.sub_sub, add_assoc, add_comm s]

/-- The divided power relation `F^(r) F^(s) = [r + s choose r]_v F^(r + s)`. -/
theorem dividedF_mul_dividedF (r s : ℕ) :
    dividedF v r * dividedF v s =
      laurentEval v (laurentQuantumBinomial (r + s) r) • dividedF v (r + s) :=
  (basis _).ext fun ⟨j, k⟩ => by
    rw [mul_apply_eq_comp, dividedF_basis, map_smul, dividedF_basis, LinearMap.smul_apply,
      dividedF_basis, smul_smul, smul_smul, ← map_mul, ← map_mul,
      laurentQuantumBinomial_mul_laurentQuantumBinomial_sub, Nat.sub_sub, add_assoc, add_comm s]

/-- The commutator `[E, F]` acts on `y^j x^k` by `[k - j]_v`. -/
theorem dividedE_one_mul_dividedF_one_sub (j k : ℕ) :
    (dividedE v 1 * dividedF v 1 - dividedF v 1 * dividedE v 1) (basis _ (j, k)) =
      laurentEval v (laurentQuantumInteger ((k : ℤ) - j)) • basis _ (j, k) := by
  have hE : dividedE v 1 (dividedF v 1 (basis _ (j, k))) =
      laurentEval v (laurentQuantumInteger k * laurentQuantumInteger (j + 1)) •
        basis _ (j, k) := by
    rcases k with _ | k <;> simp [smul_smul]
  have hF : dividedF v 1 (dividedE v 1 (basis _ (j, k))) =
      laurentEval v (laurentQuantumInteger j * laurentQuantumInteger (k + 1)) •
        basis _ (j, k) := by
    rcases j with _ | j <;> simp [smul_smul]
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hE, hF, ← sub_smul, ← map_sub]
  congr 2
  refine eq_of_forall_laurentEval_eq fun K _ u hu => ?_
  have hu' : (u : K) - (u : K)⁻¹ ≠ 0 := hu
  have h1 (r : ℤ) : laurentEval u (laurentQuantumInteger r) = quantumInteger (u : K) r :=
    laurentEval_laurentQuantumInteger hu' r
  rw [map_sub, map_mul, map_mul, h1, h1, h1, h1, h1, quantumInteger_sub]
  ring

/-- `E^(r)` preserves the total degree. -/
theorem dividedE_mem_homogeneousSubmodule (r : ℕ) {n : ℕ} {a : QuantumPlane (v : R)}
    (ha : a ∈ homogeneousSubmodule _ n) : dividedE v r a ∈ homogeneousSubmodule _ n := by
  rw [homogeneousSubmodule_eq_span] at ha
  refine (Submodule.span_le (p := (homogeneousSubmodule _ n).comap (dividedE v r))).mpr ?_ ha
  rintro _ ⟨⟨j, k⟩, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, dividedE_basis]
  rcases lt_or_ge j r with h | h
  · simp [laurentQuantumBinomial_eq_zero_of_lt h]
  · have := basis_mem_homogeneousSubmodule (v : R) (j - r) (k + r)
    rw [show j - r + (k + r) = j + k by omega] at this
    exact Submodule.smul_mem _ _ this

/-- `F^(r)` preserves the total degree. -/
theorem dividedF_mem_homogeneousSubmodule (r : ℕ) {n : ℕ} {a : QuantumPlane (v : R)}
    (ha : a ∈ homogeneousSubmodule _ n) : dividedF v r a ∈ homogeneousSubmodule _ n := by
  rw [homogeneousSubmodule_eq_span] at ha
  refine (Submodule.span_le (p := (homogeneousSubmodule _ n).comap (dividedF v r))).mpr ?_ ha
  rintro _ ⟨⟨j, k⟩, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, dividedF_basis]
  rcases lt_or_ge k r with h | h
  · simp [laurentQuantumBinomial_eq_zero_of_lt h]
  · have := basis_mem_homogeneousSubmodule (v : R) (j + r) (k - r)
    rw [show j + r + (k - r) = j + k by omega] at this
    exact Submodule.smul_mem _ _ this

/-! ### The classical case `v = 1` -/

section One

open MvPolynomial

/-- The exponent vector of `y^j x^k`, with `x = X 0` and `y = X 1`. -/
private def exponentEquiv : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
  ((Equiv.prodComm ℕ ℕ).trans (finTwoArrowEquiv ℕ).symm).trans Finsupp.equivFunOnFinite.symm

private theorem monomial_exponentEquiv (j k : ℕ) :
    monomial (exponentEquiv (j, k)) (1 : R) = X 1 ^ j * X 0 ^ k := by
  have h : exponentEquiv (j, k) = Finsupp.single 1 j + Finsupp.single 0 k := by
    ext l
    fin_cases l <;> simp [exponentEquiv]
  rw [h, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

/-- The quantum plane with parameter `1` is the polynomial ring in `x = X 0` and `y = X 1`. -/
def equivMvPolynomial {q : R} (hq : q = 1) : QuantumPlane q ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofBijective (lift (X 0) (X 1) (by rw [hq, one_smul, mul_comm])) <| by
    have h : (lift (X 0) (X 1) (by rw [hq, one_smul, mul_comm]) :
        QuantumPlane q →ₐ[R] MvPolynomial (Fin 2) R).toLinearMap =
        ((basis q).equiv (basisMonomials (Fin 2) R) exponentEquiv).toLinearMap :=
      (basis q).ext fun ⟨j, k⟩ => by
        rw [AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap, Basis.equiv_apply,
          coe_basisMonomials]
        beta_reduce
        rw [monomial_exponentEquiv, QuantumPlane.basis_apply]
        simp
    have h' := congrArg DFunLike.coe h
    rw [AlgHom.coe_toLinearMap] at h'
    rw [h']
    exact LinearEquiv.bijective _

variable {q : R} (hq : q = 1)

@[simp]
theorem equivMvPolynomial_x : equivMvPolynomial hq (x q) = X 0 := by
  simp [equivMvPolynomial]

@[simp]
theorem equivMvPolynomial_y : equivMvPolynomial hq (y q) = X 1 := by
  simp [equivMvPolynomial]

@[simp]
theorem equivMvPolynomial_basis (j k : ℕ) :
    equivMvPolynomial hq (basis q (j, k)) = X 1 ^ j * X 0 ^ k := by
  simp [QuantumPlane.basis_apply]

variable {v} in
/-- At `v = 1` the operator `E` is the derivation `x ∂_y` of the polynomial ring. -/
theorem equivMvPolynomial_dividedE_one (hv : (v : R) = 1) (a : QuantumPlane (v : R)) :
    equivMvPolynomial hv (dividedE v 1 a) = X 0 * pderiv 1 (equivMvPolynomial hv a) := by
  suffices h : (equivMvPolynomial hv).toLinearMap ∘ₗ dividedE v 1 =
      LinearMap.mulLeft R (X 0) ∘ₗ (pderiv (R := R) (1 : Fin 2)).toLinearMap ∘ₗ
        (equivMvPolynomial hv).toLinearMap from LinearMap.congr_fun h a
  have hv' : v = 1 := Units.ext hv
  have hint (r : ℤ) : laurentEval v (laurentQuantumInteger r) = (r : R) := by
    rw [hv', laurentEval_one_laurentQuantumInteger]
  refine (basis _).ext fun ⟨j, k⟩ => ?_
  rcases j with _ | j
  · simp
  · simp [hint, -map_add, smul_eq_C_mul]
    ring

variable {v} in
/-- At `v = 1` the operator `F` is the derivation `y ∂_x` of the polynomial ring. -/
theorem equivMvPolynomial_dividedF_one (hv : (v : R) = 1) (a : QuantumPlane (v : R)) :
    equivMvPolynomial hv (dividedF v 1 a) = X 1 * pderiv 0 (equivMvPolynomial hv a) := by
  suffices h : (equivMvPolynomial hv).toLinearMap ∘ₗ dividedF v 1 =
      LinearMap.mulLeft R (X 1) ∘ₗ (pderiv (R := R) (0 : Fin 2)).toLinearMap ∘ₗ
        (equivMvPolynomial hv).toLinearMap from LinearMap.congr_fun h a
  have hv' : v = 1 := Units.ext hv
  have hint (r : ℤ) : laurentEval v (laurentQuantumInteger r) = (r : R) := by
    rw [hv', laurentEval_one_laurentQuantumInteger]
  refine (basis _).ext fun ⟨j, k⟩ => ?_
  rcases k with _ | k
  · simp
  · simp [hint, -map_add, smul_eq_C_mul]
    ring

/-- With parameter `1`, the degree-`n` part of the quantum plane is the module of binary forms of
degree `n`. -/
theorem map_equivMvPolynomial_homogeneousSubmodule (n : ℕ) :
    (homogeneousSubmodule q n).map (equivMvPolynomial hq).toLinearMap =
      MvPolynomial.homogeneousSubmodule (Fin 2) R n := by
  apply le_antisymm
  · rw [homogeneousSubmodule_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨j, k⟩, rfl, rfl⟩, rfl⟩
    simpa using (isHomogeneous_X_pow (R := R) (1 : Fin 2) j).mul (isHomogeneous_X_pow 0 k)
  · intro p hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg : d.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp hd)
    obtain ⟨⟨j, k⟩, rfl⟩ := exponentEquiv.surjective d
    have hjk : j + k = n := by
      rw [← hdeg, Finsupp.degree_eq_sum]
      simp [exponentEquiv, add_comm]
    rw [show ∀ c : R, monomial (exponentEquiv (j, k)) c = c • monomial (exponentEquiv (j, k)) 1 from
      fun c => by rw [smul_monomial, smul_eq_mul, mul_one], monomial_exponentEquiv]
    refine Submodule.smul_mem _ _ ⟨basis q (j, k), hjk ▸ basis_mem_homogeneousSubmodule q j k, ?_⟩
    simp

end One

end QuantumPlane

end TauCeti
