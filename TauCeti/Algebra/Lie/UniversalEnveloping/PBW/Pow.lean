/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
-- Non-public: injectivity of `L → gr₁ U(L)` and the domain property of `gr U(L)` for a free `L`
-- over a domain, used only in the proof.
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Domain
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding

/-!
# Powers of a generator in the PBW filtration

Let `A` be a Lie algebra over a domain `R`, free as a module, for instance any Lie algebra over a
field. For nonzero `a : A`, the power `ι a ^ n` of its image in the universal enveloping algebra
`U(A)` lies in the `n`-th step of the PBW filtration
(`TauCeti.UniversalEnvelopingAlgebra.ι_pow_mem_pbwFiltration`) but not in the step before: its PBW
degree is exactly `n`. For `n = 1` this is the injectivity of `A → gr₁ U(A)`; the general case
follows because the PBW associated graded `gr U(A)` has no zero divisors, so that PBW degrees add
under multiplication. In the same way, for nonzero `x` and `y` the product `ι y ^ m * ι x ^ n` has
PBW degree exactly `m + n`, so no element of lower degree cancels it.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.ι_pow_notMem_pbwFiltrationPrevious`: the `n`-th power of a
  nonzero generator does not lie in the step of the PBW filtration before the `n`-th.
* `TauCeti.UniversalEnvelopingAlgebra.ι_pow_mul_ι_pow_notMem_pbwFiltrationPrevious`: for nonzero
  `x` and `y`, `ι y ^ m * ι x ^ n` does not lie in the step before the `(m + n)`-th.
* `TauCeti.UniversalEnvelopingAlgebra.ι_pow_mul_ι_pow_add_ne_zero`: for nonzero `x` and `y`, adding
  to `ι y ^ m * ι x ^ n` an element of the step before the `(m + n)`-th gives a nonzero element.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Chapter V,
  §17.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v

variable {R : Type u} [CommRing R] [IsDomain R] {A : Type v} [LieRing A] [LieAlgebra R A]
  [Module.Free R A]

/-- **The `n`-th power of a nonzero generator has PBW degree exactly `n`.** For a Lie algebra `A`
free over a domain and nonzero `a : A`, the power `ι a ^ n` of its image in `U(A)` does not lie
in the step of the PBW filtration before the `n`-th, although it lies in the `n`-th
(`TauCeti.UniversalEnvelopingAlgebra.ι_pow_mem_pbwFiltration`). -/
theorem ι_pow_notMem_pbwFiltrationPrevious {a : A} (ha : a ≠ 0) (n : ℕ) :
    _root_.UniversalEnvelopingAlgebra.ι R a ^ n ∉ pbwFiltrationPrevious R A n := by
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
  have h₁ := ι_pow_mem_pbwFiltration R A y m
  have h₂ := ι_pow_mem_pbwFiltration R A x n
  have h₃ := ι_pow_notMem_pbwFiltrationPrevious (R := R) hy m
  have h₄ := ι_pow_notMem_pbwFiltrationPrevious (R := R) hx n
  rw [pbwFiltration_def] at h₁ h₂
  rw [pbwFiltrationPrevious_def] at h₃ h₄ ⊢
  exact Algebra.wordFiltration.mul_notMem_wordFiltrationPrevious _
    (fun _ _ _ _ hx hy ↦ Algebra.wordFiltration.gradedMul_ne_zero_of_noZeroDivisors _ hx hy)
    h₁ h₃ h₂ h₄

/-- **Terms of lower PBW degree do not cancel a product of powers of two nonzero generators**: for
nonzero `x y : A` and `r` in the step of the PBW filtration before the `(m + n)`-th,
`ι y ^ m * ι x ^ n + r ≠ 0`. -/
theorem ι_pow_mul_ι_pow_add_ne_zero {x y : A} (hy : y ≠ 0) (hx : x ≠ 0) {m n : ℕ}
    {r : _root_.UniversalEnvelopingAlgebra R A} (hr : r ∈ pbwFiltrationPrevious R A (m + n)) :
    _root_.UniversalEnvelopingAlgebra.ι R y ^ m * _root_.UniversalEnvelopingAlgebra.ι R x ^ n +
      r ≠ 0 := fun h ↦
  ι_pow_mul_ι_pow_notMem_pbwFiltrationPrevious hy hx m n <| by
    rw [eq_neg_of_add_eq_zero_left h]
    exact neg_mem hr

end TauCeti.UniversalEnvelopingAlgebra
