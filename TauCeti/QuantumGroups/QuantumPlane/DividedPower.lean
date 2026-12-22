/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
public import TauCeti.QuantumGroups.QuantumPlane.MvPolynomial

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

At `v = 1` the quantum plane is the polynomial ring `R[x, y]`, and the operators `E = E^(1)`,
`F = F^(1)` are the derivations `x ∂_y` and `y ∂_x`. This is the action of `sl₂` on binary forms.
The case `v = 1` is not visible for the quantized enveloping algebra over a field, whose relations
divide by `v - v⁻¹`.

The construction generalizes the operators of `E` and `F` in
`TauCeti/QuantumGroups/QuantumPlane/ModuleAlgebra.lean`, which act on the quantum plane over `ℂ`
with quantum integers of the field as coefficients. Here the coefficients are the values of Laurent
Gaussian binomials, over any commutative ring, and all divided powers are included.

## Main definitions

* `TauCeti.QuantumPlane.dividedE`, `TauCeti.QuantumPlane.dividedF`: the operators.

## Main results

* `TauCeti.QuantumPlane.dividedE_mul_dividedE`, `TauCeti.QuantumPlane.dividedF_mul_dividedF`: the
  divided power relations.
* `TauCeti.QuantumPlane.dividedE_one_mul_dividedF_one_sub`: `[E, F]` acts on `y^j x^k` by
  `[k - j]_v`.
* `TauCeti.QuantumPlane.equivMvPolynomial_dividedE_one`,
  `TauCeti.QuantumPlane.equivMvPolynomial_dividedF_one`: the action at `v = 1`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII, Section 3.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, §3.1.
-/

public section

noncomputable section

open Module

namespace TauCeti.QuantumPlane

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
    have h := congrArg (laurentEval v) (laurentQuantumBinomial_mul_laurentQuantumBinomial_sub j r s)
    simp only [map_mul] at h
    simp [smul_smul, h, Nat.sub_sub, add_assoc, add_comm s]

/-- The divided power relation `F^(r) F^(s) = [r + s choose r]_v F^(r + s)`. -/
theorem dividedF_mul_dividedF (r s : ℕ) :
    dividedF v r * dividedF v s =
      laurentEval v (laurentQuantumBinomial (r + s) r) • dividedF v (r + s) :=
  (basis _).ext fun ⟨j, k⟩ => by
    have h := congrArg (laurentEval v) (laurentQuantumBinomial_mul_laurentQuantumBinomial_sub k r s)
    simp only [map_mul] at h
    simp [smul_smul, h, Nat.sub_sub, add_assoc, add_comm s]

/-- The commutator `[E, F]` acts on `y^j x^k` by `[k - j]_v`. -/
theorem dividedE_one_mul_dividedF_one_sub (j k : ℕ) :
    (dividedE v 1 * dividedF v 1 - dividedF v 1 * dividedE v 1) (basis _ (j, k)) =
      laurentEval v (laurentQuantumInteger ((k : ℤ) - j)) • basis _ (j, k) := by
  have h := congrArg (laurentEval v) (laurentQuantumInteger_sub k j)
  simp only [map_sub, map_mul] at h
  rw [h, sub_smul, LinearMap.sub_apply]
  congr 1
  · rcases k with _ | k <;> simp [smul_smul]
  · rcases j with _ | j <;> simp [smul_smul, mul_comm]

/-- An operator preserves the total degree if it does so on the monomials. -/
private theorem map_mem_homogeneousSubmodule {T : End R (QuantumPlane (v : R))}
    (hT : ∀ j k, T (basis _ (j, k)) ∈ homogeneousSubmodule _ (j + k)) {n : ℕ}
    {a : QuantumPlane (v : R)} (ha : a ∈ homogeneousSubmodule _ n) :
    T a ∈ homogeneousSubmodule _ n := by
  rw [homogeneousSubmodule_eq_span] at ha
  refine (Submodule.span_le (p := (homogeneousSubmodule _ n).comap T)).mpr ?_ ha
  rintro _ ⟨⟨j, k⟩, rfl, rfl⟩
  exact hT j k

/-- `E^(r)` preserves the total degree. -/
theorem dividedE_mem_homogeneousSubmodule (r : ℕ) {n : ℕ} {a : QuantumPlane (v : R)}
    (ha : a ∈ homogeneousSubmodule _ n) : dividedE v r a ∈ homogeneousSubmodule _ n := by
  refine map_mem_homogeneousSubmodule v (fun j k => ?_) ha
  rcases lt_or_ge j r with h | h
  · simp [laurentQuantumBinomial_eq_zero_of_lt h]
  · rw [dividedE_basis, show j + k = j - r + (k + r) by omega]
    exact Submodule.smul_mem _ _ (basis_mem_homogeneousSubmodule _ _ _)

/-- `F^(r)` preserves the total degree. -/
theorem dividedF_mem_homogeneousSubmodule (r : ℕ) {n : ℕ} {a : QuantumPlane (v : R)}
    (ha : a ∈ homogeneousSubmodule _ n) : dividedF v r a ∈ homogeneousSubmodule _ n := by
  refine map_mem_homogeneousSubmodule v (fun j k => ?_) ha
  rcases lt_or_ge k r with h | h
  · simp [laurentQuantumBinomial_eq_zero_of_lt h]
  · rw [dividedF_basis, show j + k = j + r + (k - r) by omega]
    exact Submodule.smul_mem _ _ (basis_mem_homogeneousSubmodule _ _ _)

/-! ### The classical case `v = 1` -/

section One

open MvPolynomial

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

end One

end TauCeti.QuantumPlane
