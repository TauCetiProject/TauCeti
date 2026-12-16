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
import TauCeti.Algebra.WordFiltration.Domain

/-!
# Powers of a generator in the PBW filtration

Let `A` be a Lie algebra over a domain `R`, free as a module, for instance any Lie algebra over a
field. For nonzero `a : A`, the power `ι a ^ n` of its image in the universal enveloping algebra
`U(A)` lies in the `n`-th step of the PBW filtration
(`TauCeti.UniversalEnvelopingAlgebra.ι_pow_mem_pbwFiltration`) but not in the step before: its PBW
degree is exactly `n`. For `n = 1` this is the injectivity of `A → gr₁ U(A)`; the general case
follows because the PBW associated graded `gr U(A)` has no zero divisors, so that PBW degrees add
under multiplication.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.ι_pow_notMem_pbwFiltrationPrevious`: the `n`-th power of a
  nonzero generator does not lie in the step of the PBW filtration before the `n`-th.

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

end TauCeti.UniversalEnvelopingAlgebra
