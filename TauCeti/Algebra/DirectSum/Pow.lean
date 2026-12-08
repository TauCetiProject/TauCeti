/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Maps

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
at `a` is zero whenever `aᵈ ≠ 0` (`DirectSum.coeff_eq_zero_of_aeval_of_one_eq_zero`). If
moreover `a ^ (N + 1) = 0` and no nonzero scalar kills `aᵈ` for `d ≤ N`, the relations among the
powers of `a` are the multiples of `X ^ (N + 1)` (`DirectSum.ker_aeval_of_one_eq_span`), as for
the truncated polynomial cohomology rings of projective spaces.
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

/-- **The homogeneous components of a polynomial in an element of degree one**: the component of
degree `d` of `p(a) = ∑ i, pᵢ • aⁱ` is `p_d • aᵈ`, since `aⁱ` has degree `i`. -/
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
        rw [Finset.mem_range] at hi; omega), smul_zero]

/-- **A polynomial vanishing at an element `a` of degree one has no term of degree `d` when
`aᵈ ≠ 0`**: the component of degree `d` of `∑ i, pᵢ • aⁱ = 0` is `p_d • aᵈ = 0`. -/
theorem coeff_eq_zero_of_aeval_of_one_eq_zero [IsCancelMulZero R]
    [∀ i, Module.IsTorsionFree R (A i)] {a : A 1} {p : R[X]} (hp : aeval (of A 1 a) p = 0)
    {d : ℕ} (hd : of A 1 a ^ d ≠ 0) : p.coeff d = 0 := by
  have hc := aeval_of_one_apply a p d
  rw [hp, DirectSum.zero_apply] at hc
  exact (smul_eq_zero.1 hc.symm).resolve_right (of_one_pow_apply_ne_zero hd)

/-- **Truncated polynomial relations.** Over a commutative ring `R`, let `a` have degree one with
`a ^ (N + 1) = 0`, and suppose that for every `d ≤ N` no nonzero scalar kills the component `aᵈ`.
Then the kernel of evaluation at `a` is the ideal generated by `X ^ (N + 1)`. -/
theorem ker_aeval_of_one_eq_span {R : Type*} [CommRing R] [∀ i, Module R (A i)] [GAlgebra R A]
    {a : A 1} {N : ℕ} (htop : of A 1 a ^ (N + 1) = 0)
    (hfree : ∀ d ≤ N, ∀ c : R, c • (of A 1 a ^ d) d = 0 → c = 0) :
    RingHom.ker (aeval (R := R) (of A 1 a)) = Ideal.span {X ^ (N + 1)} := by
  have hmon : (X ^ (N + 1) : R[X]).Monic := monic_X_pow _
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hp
    rw [← modByMonic_eq_zero_iff_dvd hmon]
    -- The remainder of `p` by `X ^ (N + 1)` also vanishes at `a`, and has degree at most `N`.
    have hr : aeval (of A 1 a) (p %ₘ X ^ (N + 1)) = 0 := by
      have h := congrArg (aeval (of A 1 a)) (modByMonic_add_div p (X ^ (N + 1)))
      rwa [map_add, map_mul, aeval_X_pow, htop, zero_mul, add_zero, hp] at h
    ext d
    rw [coeff_zero]
    by_cases hd : d ≤ N
    · have hc := aeval_of_one_apply a (p %ₘ X ^ (N + 1)) d
      rw [hr, DirectSum.zero_apply] at hc
      exact hfree d hd _ hc.symm
    · nontriviality R
      have hdeg : (p %ₘ X ^ (N + 1)).natDegree < N + 1 := by
        simpa using natDegree_modByMonic_lt p hmon fun h ↦ by simpa using congrArg natDegree h
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨q, rfl⟩
    rw [map_mul, aeval_X_pow, htop, zero_mul]

end Aeval

end DirectSum
