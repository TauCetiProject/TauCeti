/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Powers of homogeneous elements of a graded ring

In a graded semiring `⨁ i, A i`, the `d`-th power of a homogeneous element `of A i a` is
homogeneous of degree `d • i` (Mathlib's `DirectSum.ofPow`), with component in that degree
the `d`-th graded power of `a`. This file records the power as the image of its own component of
degree `d • i` (`DirectSum.of_pow_eq_of_apply`). That form avoids the graded power
`GradedMonoid.GMonoid.gnpow`, whose degree `d • i` need not reduce to the one at hand: for
`ℕ`-graded rings, the degree `d • 1` of the power of an element of degree one is equal to `d` but
not definitionally. For them the power of an element of degree one is its own component of degree
`d` (`DirectSum.of_one_pow_eq_of_apply`), so it vanishes exactly when that component does
(`DirectSum.of_one_pow_apply_ne_zero`).

Polynomials evaluated at an element `a` of degree one of an `ℕ`-graded algebra are read off degree
by degree: the component of degree `d` of `p(a)` is `p_d • aᵈ` (`DirectSum.aeval_of_one_apply`).
So evaluation is surjective as soon as each `aᵈ` spans its graded piece
(`DirectSum.surjective_aeval_of_one`), and the coefficient of degree `d` of a polynomial vanishing
at `a` is zero whenever `aᵈ ≠ 0` and the coefficients act without torsion
(`DirectSum.coeff_eq_zero_of_aeval_of_one_eq_zero`), or whenever `r ↦ r • aᵈ` is injective
(`DirectSum.coeff_eq_zero_of_aeval_of_one_eq_zero_of_injective`).
-/

public section

namespace DirectSum

variable {ι : Type*} [DecidableEq ι] [AddMonoid ι] {A : ι → Type*} [∀ i, AddCommMonoid (A i)]
  [GSemiring A]

/-- **A power of a homogeneous element is homogeneous**: the `d`-th power of an element `a` of
degree `i` is its own component of degree `d • i`. -/
theorem of_pow_eq_of_apply {i : ι} (a : A i) (d : ℕ) :
    of A i a ^ d = of A (d • i) ((of A i a ^ d) (d • i)) := by
  rw [ofPow, of_eq_same]

/-- In an `ℕ`-graded semiring, the `d`-th power of an element `a` of degree one is its own component
of degree `d`. -/
theorem of_one_pow_eq_of_apply {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)] [GSemiring A] (a : A 1)
    (d : ℕ) : of A 1 a ^ d = of A d ((of A 1 a ^ d) d) := by
  have := of_pow_eq_of_apply a d
  rwa [smul_eq_mul, mul_one] at this

/-- In an `ℕ`-graded semiring, a nonzero power `aᵈ` of an element of degree one has a nonzero
component of degree `d`. -/
theorem of_one_pow_apply_ne_zero {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)] [GSemiring A]
    {a : A 1} {d : ℕ} (h : of A 1 a ^ d ≠ 0) : (of A 1 a ^ d) d ≠ 0 := fun h0 ↦
  h (by rw [of_one_pow_eq_of_apply, h0, map_zero])

section Aeval

open Polynomial

variable {R : Type*} [CommSemiring R] {A : ℕ → Type*} [∀ i, AddCommMonoid (A i)]
  [∀ i, Module R (A i)] [GSemiring A] [GAlgebra R A]

/-- **Polynomials in an element of degree one exhaust a graded algebra** when, in every degree `d`,
the power `aᵈ` spans the graded piece `A d`. -/
theorem surjective_aeval_of_one {a : A 1}
    (h : ∀ d, Submodule.span R {(of A 1 a ^ d) d} = ⊤) :
    Function.Surjective (aeval (R := R) (of A 1 a)) := by
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of d g =>
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ((h d).symm ▸ Submodule.mem_top : g ∈ _)
    exact ⟨c • X ^ d, by rw [map_smul, aeval_X_pow, DirectSum.of_smul, ← of_one_pow_eq_of_apply]⟩
  | add y z hy hz =>
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, map_add _ _ _⟩

/-- **The component of degree `d` of a polynomial in an element `a` of degree one** is
`p_d • aᵈ`: the other terms `pᵢ • aⁱ` are homogeneous of degree `i ≠ d`. -/
theorem aeval_of_one_apply (a : A 1) (p : R[X]) (d : ℕ) :
    aeval (of A 1 a) p d = p.coeff d • (of A 1 a ^ d) d := by
  simp only [aeval_eq_sum_range, DirectSum.sum_apply, DirectSum.smul_apply]
  by_cases hdp : d ≤ p.natDegree
  · exact Finset.sum_eq_single d (fun i _ hi ↦ by
        rw [of_one_pow_eq_of_apply a i, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi), smul_zero])
      (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hdp)) h)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [of_one_pow_eq_of_apply a i, DirectSum.of_eq_of_ne _ _ _ (by
        simp only [Finset.mem_range] at hi; omega), smul_zero]

/-- **A polynomial vanishing at an element `a` of degree one has no term of degree `d` when
`aᵈ ≠ 0`**: the component of degree `d` of `∑ i, pᵢ • aⁱ = 0` is `p_d • aᵈ = 0`. -/
theorem coeff_eq_zero_of_aeval_of_one_eq_zero [IsCancelMulZero R]
    [∀ i, Module.IsTorsionFree R (A i)] {a : A 1} {p : R[X]} (hp : aeval (of A 1 a) p = 0)
    {d : ℕ} (hd : of A 1 a ^ d ≠ 0) : p.coeff d = 0 := by
  have hc := aeval_of_one_apply a p d
  rw [hp, DirectSum.zero_apply] at hc
  exact (smul_eq_zero.1 hc.symm).resolve_right (of_one_pow_apply_ne_zero hd)

/-- **A polynomial vanishing at an element `a` of degree one has no term of degree `d` when `aᵈ`
is free**, that is when `r ↦ r • aᵈ` is injective. Unlike
`DirectSum.coeff_eq_zero_of_aeval_of_one_eq_zero`, this needs no hypothesis on `R`. -/
theorem coeff_eq_zero_of_aeval_of_one_eq_zero_of_injective {a : A 1} {p : R[X]}
    (hp : aeval (of A 1 a) p = 0) {d : ℕ}
    (hd : Function.Injective fun r : R ↦ r • (of A 1 a ^ d) d) : p.coeff d = 0 := by
  have hc := aeval_of_one_apply a p d
  rw [hp, DirectSum.zero_apply] at hc
  exact hd (hc.symm.trans (zero_smul R _).symm)

end Aeval

end DirectSum
