/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Power series in a locally nilpotent endomorphism

Let `f` be an endomorphism of a module `M` over a commutative semiring `R` which is *locally
nilpotent*: every vector is killed by some power of `f`, the power depending on the vector. Then
for every formal power series `φ = ∑ aᵢ Xⁱ` over `R` the series

`φ (f) x = ∑ aᵢ • fⁱ x`

is a finite sum at every vector `x`. This defines an `R`-algebra homomorphism
`Module.End.locallyNilpotentAeval f hf : R⟦X⟧ →ₐ[R] Module.End R M`, which sends `X` to `f` and
extends polynomial evaluation `Polynomial.aeval f`.

No uniform nilpotence bound is needed. The basic example is the derivative `d / dX` of a
polynomial ring, which kills each polynomial of degree less than `n` after `n` steps but is not
nilpotent: power series in `d / dX` are the translation-invariant operators on polynomials.

Since the evaluation is multiplicative, a power series which is a unit (for instance one with
constant coefficient `1` over a field) evaluates to an automorphism of `M`, whose inverse is the
evaluation of the inverse series.

## Main definitions

* `Module.End.locallyNilpotentAeval f hf`: evaluation of power series at a locally nilpotent
  endomorphism, as an algebra homomorphism.

## Main results

* `Module.End.locallyNilpotentAeval_apply_eq_sum`: at a vector killed by `f ^ k`, the evaluation
  of `φ` is the series of `φ` truncated at length `k`.
* `Module.End.locallyNilpotentAeval_X`: the variable evaluates to `f`.
* `Module.End.locallyNilpotentAeval_coe`: on polynomials the evaluation is `Polynomial.aeval f`.
-/

public section

open Finset PowerSeries

namespace Module.End

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (f : Module.End R M)
  (hf : ∀ x, ∃ n, (f ^ n) x = 0)

/-- The series `∑ aᵢ • fⁱ x` of `φ = ∑ aᵢ Xⁱ` at `x`, truncated at some power of `f` that kills
`x`. -/
private noncomputable def aevalFun (φ : R⟦X⟧) (x : M) : M :=
  ∑ i ∈ range (hf x).choose, coeff i φ • (f ^ i) x

private theorem aevalFun_eq_sum (φ : R⟦X⟧) {x : M} {k : ℕ} (hk : (f ^ k) x = 0) :
    aevalFun f hf φ x = ∑ i ∈ range k, coeff i φ • (f ^ i) x := by
  rw [aevalFun,
    ← sum_range_smul_pow_apply_eq_of_le f (fun i ↦ coeff i φ) (hf x).choose_spec
      (le_max_left _ k),
    sum_range_smul_pow_apply_eq_of_le f (fun i ↦ coeff i φ) hk (le_max_right _ k)]

/-- The truncated series of a power series in `f` is `R`-linear. -/
private noncomputable def aevalLinearMap (φ : R⟦X⟧) : M →ₗ[R] M where
  toFun := aevalFun f hf φ
  map_add' x y := by
    obtain ⟨k, hx⟩ := hf x
    obtain ⟨l, hy⟩ := hf y
    have hx' := pow_map_zero_of_le (le_max_left k l) hx
    have hy' := pow_map_zero_of_le (le_max_right k l) hy
    have hxy : (f ^ max k l) (x + y) = 0 := by rw [map_add, hx', hy', add_zero]
    rw [aevalFun_eq_sum f hf φ hx', aevalFun_eq_sum f hf φ hy', aevalFun_eq_sum f hf φ hxy,
      ← sum_add_distrib]
    simp only [map_add, smul_add]
  map_smul' c x := by
    obtain ⟨k, hx⟩ := hf x
    have hcx : (f ^ k) (c • x) = 0 := by rw [map_smul, hx, smul_zero]
    rw [aevalFun_eq_sum f hf φ hx, aevalFun_eq_sum f hf φ hcx, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [map_smul, smul_comm]

private theorem aevalLinearMap_apply (φ : R⟦X⟧) (x : M) :
    aevalLinearMap f hf φ x = aevalFun f hf φ x :=
  (rfl)

/-- A power series in `f` maps a vector killed by `f ^ k` to a vector killed by `f ^ k`. -/
private theorem pow_aevalFun_eq_zero (φ : R⟦X⟧) {x : M} {k : ℕ} (hk : (f ^ k) x = 0) :
    (f ^ k) (aevalFun f hf φ x) = 0 := by
  rw [aevalFun_eq_sum f hf φ hk, map_sum]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, ← _root_.mul_apply_eq_comp, pow_mul_comm, _root_.mul_apply_eq_comp, hk, map_zero,
    smul_zero]

/-- Power series in `f` multiply by composition: the series of `φ ψ` is the series of `φ` applied to
the series of `ψ`. -/
private theorem aevalFun_mul (φ ψ : R⟦X⟧) (x : M) :
    aevalFun f hf (φ * ψ) x = aevalFun f hf φ (aevalFun f hf ψ x) := by
  obtain ⟨k, hk⟩ := hf x
  rw [aevalFun_eq_sum f hf φ (pow_aevalFun_eq_zero f hf ψ hk), aevalFun_eq_sum f hf ψ hk,
    aevalFun_eq_sum f hf (φ * ψ) hk]
  -- Both sides are the sum of `(aᵢ bⱼ) • fⁱ⁺ʲ x` over the pairs with `i + j < k`.
  have hleft (m : ℕ) : coeff m (φ * ψ) • (f ^ m) x =
      ∑ i ∈ range (m + 1), (coeff i φ * coeff (m - i) ψ) • (f ^ (i + (m - i))) x := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i φ * coeff j ψ),
      sum_smul]
    exact sum_congr rfl fun i hi ↦ by
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  have hright (i : ℕ) (hi : i ∈ range k) : coeff i φ • (f ^ i) (∑ j ∈ range k,
      coeff j ψ • (f ^ j) x) = ∑ j ∈ range (k - i), (coeff i φ * coeff j ψ) •
        (f ^ (i + j)) x := by
    have hki : (f ^ (k - i)) ((f ^ i) x) = 0 := by
      rw [← _root_.mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel (mem_range.mp hi).le, hk]
    have hcomm (j : ℕ) : (f ^ i) ((f ^ j) x) = (f ^ j) ((f ^ i) x) := by
      rw [← _root_.mul_apply_eq_comp, pow_mul_comm, _root_.mul_apply_eq_comp]
    simp only [map_sum, map_smul, hcomm]
    rw [sum_range_smul_pow_apply_eq_of_le f (fun j ↦ coeff j ψ) hki (Nat.sub_le k i), smul_sum]
    exact sum_congr rfl fun j _ ↦ by
      rw [smul_smul, ← _root_.mul_apply_eq_comp, ← pow_add, add_comm j]
  simp_rw [hleft]
  rw [sum_range_diag_flip k fun i j ↦ (coeff i φ * coeff j ψ) • (f ^ (i + j)) x]
  exact (sum_congr rfl hright).symm

/-- **Power series in a locally nilpotent endomorphism.** If every vector of `M` is killed by
some power of `f`, the series `φ (f) x = ∑ aᵢ • fⁱ x` of a power series `φ = ∑ aᵢ Xⁱ` is a finite
sum at every vector `x`, and `φ ↦ φ (f)` is an `R`-algebra homomorphism. -/
noncomputable def locallyNilpotentAeval : R⟦X⟧ →ₐ[R] Module.End R M where
  toFun := aevalLinearMap f hf
  map_one' := LinearMap.ext fun x ↦ by
    obtain ⟨k, hk⟩ := hf x
    rw [aevalLinearMap_apply, aevalFun_eq_sum f hf 1 (pow_map_zero_of_le k.le_succ hk),
      sum_range_succ']
    simp [coeff_one]
  map_mul' φ ψ := LinearMap.ext fun x ↦ by
    rw [_root_.mul_apply_eq_comp, aevalLinearMap_apply, aevalLinearMap_apply, aevalLinearMap_apply,
      aevalFun_mul]
  map_zero' := LinearMap.ext fun x ↦ by
    obtain ⟨k, hk⟩ := hf x
    rw [aevalLinearMap_apply, aevalFun_eq_sum f hf 0 hk]
    simp
  map_add' φ ψ := LinearMap.ext fun x ↦ by
    obtain ⟨k, hk⟩ := hf x
    rw [LinearMap.add_apply, aevalLinearMap_apply, aevalLinearMap_apply, aevalLinearMap_apply,
      aevalFun_eq_sum f hf φ hk, aevalFun_eq_sum f hf ψ hk, aevalFun_eq_sum f hf (φ + ψ) hk,
      ← sum_add_distrib]
    simp only [map_add, add_smul]
  commutes' r := LinearMap.ext fun x ↦ by
    obtain ⟨k, hk⟩ := hf x
    rw [aevalLinearMap_apply, aevalFun_eq_sum f hf _ (pow_map_zero_of_le k.le_succ hk),
      sum_range_succ', Module.algebraMap_end_apply]
    simp [coeff_C]

/-- **Power series in `f` as truncated series.** At a vector killed by `f ^ k`, the power series
`φ = ∑ aᵢ Xⁱ` in `f` is the series `∑ aᵢ • fⁱ x` truncated at length `k`. -/
theorem locallyNilpotentAeval_apply_eq_sum (φ : R⟦X⟧) {x : M} {k : ℕ} (hk : (f ^ k) x = 0) :
    locallyNilpotentAeval f hf φ x = ∑ i ∈ range k, coeff i φ • (f ^ i) x :=
  aevalFun_eq_sum f hf φ hk

/-- The variable `X` evaluates to `f`. -/
@[simp]
theorem locallyNilpotentAeval_X : locallyNilpotentAeval f hf X = f := LinearMap.ext fun x ↦ by
  obtain ⟨k, hk⟩ := hf x
  rw [locallyNilpotentAeval_apply_eq_sum f hf X (pow_map_zero_of_le (k.le_add_left 2) hk),
    sum_eq_single 1 (fun i _ hi ↦ by simp [coeff_X, hi])
      (fun h ↦ absurd (mem_range.mpr (by omega)) h)]
  simp

/-- On polynomials, evaluation at a locally nilpotent endomorphism is `Polynomial.aeval f`. -/
@[simp]
theorem locallyNilpotentAeval_coe (p : Polynomial R) :
    locallyNilpotentAeval f hf p = Polynomial.aeval f p := by
  have h : (locallyNilpotentAeval f hf).comp (Polynomial.coeToPowerSeries.algHom R) =
      Polynomial.aeval f :=
    Polynomial.algHom_ext (by simp)
  rw [← h]
  simp

end Module.End
