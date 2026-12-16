/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
-- Non-public: injectivity of `L → gr₁ U(L)` and the domain property of `gr U(L)` for a free `L`
-- over a domain, used only in the proofs.
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Domain
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding

/-!
# Powers of a generator in the PBW filtration

Let `A` be a Lie algebra over a commutative ring `R` without zero divisors, free as a module, for
instance any Lie algebra over a field. For nonzero `a : A`, the power `ι a ^ n` of its image in the
universal enveloping algebra `U(A)` lies in the `n`-th step of the PBW filtration
(`TauCeti.UniversalEnvelopingAlgebra.ι_pow_mem_pbwFiltration`) but not in the step before: its PBW
degree is exactly `n`. For `n = 1` this is the injectivity of `A → gr₁ U(A)`; the general case
follows because the PBW associated graded `gr U(A)` has no zero divisors, so that PBW degrees add
under multiplication. In the same way, for nonzero `x` and `y` the product `ι y ^ m * ι x ^ n` has
PBW degree exactly `m + n`, and so does any nonzero multiple of it, so no element of lower degree
cancels it. In particular a sum `∑_{a + k = n} g k • ι y ^ a * ι z ^ k * ι x ^ a` with `g 0 ≠ 0` is
nonzero, its term `g 0 • ι y ^ n * ι x ^ n` having the largest PBW degree.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.ι_pow_notMem_pbwFiltrationPrevious`: the `n`-th power of a
  nonzero generator does not lie in the step of the PBW filtration before the `n`-th.
* `TauCeti.UniversalEnvelopingAlgebra.ι_pow_mul_ι_pow_notMem_pbwFiltrationPrevious`: for nonzero
  `x` and `y`, `ι y ^ m * ι x ^ n` does not lie in the step before the `(m + n)`-th.
* `TauCeti.UniversalEnvelopingAlgebra.ι_pow_mul_ι_pow_add_ne_zero`: for nonzero `x` and `y`, adding
  to a nonzero multiple of `ι y ^ m * ι x ^ n` an element of the step before the `(m + n)`-th gives
  a nonzero element.
* `TauCeti.UniversalEnvelopingAlgebra.sum_antidiagonal_smul_ι_pow_mul_ne_zero`: for nonzero `x`
  and `y`, any `z` and `g 0 ≠ 0`, the sum `∑_{a + k = n} g k • ι y ^ a * ι z ^ k * ι x ^ a` is
  nonzero.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Chapter V,
  §17.
-/

public section

open Finset

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v

variable {R : Type u} [CommRing R] [NoZeroDivisors R] {A : Type v} [LieRing A] [LieAlgebra R A]
  [Module.Free R A]

omit [Module.Free R A] in
/-- A nonzero element of a Lie algebra over a ring without zero divisors makes the ring a domain. -/
private theorem isDomain_of_ne_zero {a : A} (ha : a ≠ 0) : IsDomain R :=
  have : Nontrivial A := ⟨⟨a, 0, ha⟩⟩
  have : Nontrivial R := Module.nontrivial R A
  NoZeroDivisors.to_isDomain R

/-- **The `n`-th power of a nonzero generator has PBW degree exactly `n`.** For a Lie algebra `A`
free over a ring without zero divisors and nonzero `a : A`, the power `ι a ^ n` of its image in
`U(A)` does not lie in the step of the PBW filtration before the `n`-th, although it lies in the
`n`-th (`TauCeti.UniversalEnvelopingAlgebra.ι_pow_mem_pbwFiltration`). -/
theorem ι_pow_notMem_pbwFiltrationPrevious {a : A} (ha : a ≠ 0) (n : ℕ) :
    _root_.UniversalEnvelopingAlgebra.ι R a ^ n ∉ pbwFiltrationPrevious R A n := by
  have := isDomain_of_ne_zero (R := R) ha
  have h₁ : _root_.UniversalEnvelopingAlgebra.ι R a ∉ pbwFiltrationPrevious R A 1 := fun h ↦ ha <|
    pbwGradedGenerator_injective R A <| by
      rw [pbwFiltrationPrevious_def] at h
      rw [map_zero, pbwGradedGenerator_apply,
        (Algebra.wordFiltration.gradedPiece_mk_eq_zero_iff _ _).mpr h, map_zero]
  induction n with
  | zero => simp [pbwFiltrationPrevious_zero]
  | succ n ih =>
    have h₂ := ι_pow_mem_pbwFiltration R A a n
    have h₃ := ι_pow_mem_pbwFiltration R A a 1
    rw [pbwFiltration_def] at h₂ h₃
    rw [pbwFiltrationPrevious_def] at ih h₁ ⊢
    rw [pow_succ]
    exact Algebra.wordFiltration.mul_notMem_wordFiltrationPrevious _
      (fun _ _ _ _ hx hy ↦ Algebra.wordFiltration.gradedMul_ne_zero_of_noZeroDivisors _ hx hy)
      h₂ ih (by simpa using h₃) h₁

/-- **A product of powers of two nonzero generators has PBW degree exactly the sum of the
exponents**: for nonzero `x y : A`, the product `ι y ^ m * ι x ^ n` does not lie in the step of the
PBW filtration before the `(m + n)`-th. -/
theorem ι_pow_mul_ι_pow_notMem_pbwFiltrationPrevious {x y : A} (hy : y ≠ 0) (hx : x ≠ 0)
    (m n : ℕ) :
    _root_.UniversalEnvelopingAlgebra.ι R y ^ m * _root_.UniversalEnvelopingAlgebra.ι R x ^ n ∉
      pbwFiltrationPrevious R A (m + n) := by
  have := isDomain_of_ne_zero (R := R) hy
  have h₁ := ι_pow_mem_pbwFiltration R A y m
  have h₂ := ι_pow_mem_pbwFiltration R A x n
  have h₃ := ι_pow_notMem_pbwFiltrationPrevious (R := R) hy m
  have h₄ := ι_pow_notMem_pbwFiltrationPrevious (R := R) hx n
  rw [pbwFiltration_def] at h₁ h₂
  rw [pbwFiltrationPrevious_def] at h₃ h₄ ⊢
  exact Algebra.wordFiltration.mul_notMem_wordFiltrationPrevious _
    (fun _ _ _ _ hx hy ↦ Algebra.wordFiltration.gradedMul_ne_zero_of_noZeroDivisors _ hx hy)
    h₁ h₃ h₂ h₄

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- A nonzero scalar multiple of an element of exact PBW degree `k` misses the step before the
`k`-th. -/
private theorem smul_notMem_pbwFiltrationPrevious {s : R} (hs : s ≠ 0) {k : ℕ}
    {w : _root_.UniversalEnvelopingAlgebra R A} (hw : w ∈ pbwFiltration R A k)
    (hw' : w ∉ pbwFiltrationPrevious R A k) : s • w ∉ pbwFiltrationPrevious R A k := by
  -- the scalar `s` has exact degree `0`: the augmentation `U(A) → R` takes it to `s ≠ 0`
  have h₁ := algebraMap_mem_pbwFiltration R A s 0
  have h₂ : algebraMap R _ s ∉ pbwFiltrationPrevious R A 0 := by
    rw [pbwFiltrationPrevious_zero, Submodule.mem_bot]
    exact fun h ↦ hs (by
      simpa using congrArg (_root_.UniversalEnvelopingAlgebra.lift R (0 : A →ₗ⁅R⁆ R)) h)
  rw [pbwFiltration_def] at h₁ hw
  rw [pbwFiltrationPrevious_def] at h₂ hw' ⊢
  have h := Algebra.wordFiltration.mul_notMem_wordFiltrationPrevious _
    (fun _ _ _ _ hx hy ↦ Algebra.wordFiltration.gradedMul_ne_zero_of_noZeroDivisors _ hx hy)
    h₁ h₂ hw hw'
  rwa [zero_add, ← Algebra.smul_def] at h

/-- **Terms of lower PBW degree do not cancel a product of powers of two nonzero generators**: for
nonzero `x y : A`, nonzero `s : R` and `r` in the step of the PBW filtration before the
`(m + n)`-th, `s • (ι y ^ m * ι x ^ n) + r ≠ 0`. -/
theorem ι_pow_mul_ι_pow_add_ne_zero {x y : A} (hy : y ≠ 0) (hx : x ≠ 0) {m n : ℕ} {s : R}
    (hs : s ≠ 0) {r : _root_.UniversalEnvelopingAlgebra R A}
    (hr : r ∈ pbwFiltrationPrevious R A (m + n)) :
    s • (_root_.UniversalEnvelopingAlgebra.ι R y ^ m *
      _root_.UniversalEnvelopingAlgebra.ι R x ^ n) + r ≠ 0 := fun h ↦
  smul_notMem_pbwFiltrationPrevious hs
    (mul_mem_pbwFiltration R A (ι_pow_mem_pbwFiltration R A y m) (ι_pow_mem_pbwFiltration R A x n))
    (ι_pow_mul_ι_pow_notMem_pbwFiltrationPrevious hy hx m n) <| by
      rw [eq_neg_of_add_eq_zero_left h]
      exact neg_mem hr

/-- **A sum with leading term `ι y ^ n * ι x ^ n` is nonzero**: for nonzero `x y : A`, any `z : A`
and coefficients `g` with `g 0 ≠ 0`, the sum `∑_{a + k = n} g k • ι y ^ a * ι z ^ k * ι x ^ a` in
`U(A)` is nonzero. -/
theorem sum_antidiagonal_smul_ι_pow_mul_ne_zero {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) (z : A)
    {g : ℕ → R} (hg : g 0 ≠ 0) (n : ℕ) :
    ∑ p ∈ antidiagonal n, g p.2 • (_root_.UniversalEnvelopingAlgebra.ι R y ^ p.1 *
      (_root_.UniversalEnvelopingAlgebra.ι R z ^ p.2 *
        _root_.UniversalEnvelopingAlgebra.ι R x ^ p.1)) ≠ 0 := by
  cases n with
  | zero =>
    simpa using ι_pow_mul_ι_pow_add_ne_zero (R := R) hy hx (m := 0) (n := 0) hg (zero_mem _)
  | succ m =>
    rw [Nat.sum_antidiagonal_succ']
    simp only [pow_zero, one_mul]
    refine ι_pow_mul_ι_pow_add_ne_zero hy hx hg ?_
    -- the top degree `2m + 2`, written as a successor to peel off the step below it
    have hdeg : m + 1 + (m + 1) = 2 * m + 1 + 1 := by ring
    rw [hdeg, pbwFiltrationPrevious_succ]
    refine sum_mem fun p hp ↦ Submodule.smul_mem _ _ ?_
    rw [mem_antidiagonal] at hp
    -- the term `y^a z^(k+1) x^a` with `a + k = m` has degree `2a + k + 1 ≤ 2m + 1`
    have hle : p.1 + (p.2 + 1 + p.1) ≤ 2 * m + 1 := by omega
    exact pbwFiltration_mono R A hle <| mul_mem_pbwFiltration R A
      (ι_pow_mem_pbwFiltration R A y p.1) <| mul_mem_pbwFiltration R A
        (ι_pow_mem_pbwFiltration R A z (p.2 + 1)) (ι_pow_mem_pbwFiltration R A x p.1)

end TauCeti.UniversalEnvelopingAlgebra
