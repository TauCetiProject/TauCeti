/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Basic
import TauCeti.RingTheory.Iwasawa.ControlledLimit

/-!
# Sanity checks for closed-ideal Fitting continuity and controlled presentations

Edge-case checks for the Iwasawa tower and joint ideals at `p = 2`, the zero and rank-one free
module Fitting/determinant edge cases, and finite `ℤ_[2]`-algebras that are non-DVR (`ℤ₂[C₂]`),
nonreduced (`DualNumber ℤ_[2]`), or non-local (`ℤ_[2] × ℤ_[2]`).
-/

namespace TauCeti.Iwasawa

open IsLocalRing PowerSeries

-- `p = 2`: `J_{1,0} = (2, X) ≠ (X)`, `J_{0,3} = ⊤`, `(2, X) ≠ ⊤`, and `ω₁ = 2X + X² ≠ X²`.
example : C (2 : ℤ_[2]) ∈ jointIdeal 2 ℤ_[2] 1 0 ∧
    C (2 : ℤ_[2]) ∉ Ideal.span {(X : ℤ_[2]⟦X⟧)} ∧
    jointIdeal 2 ℤ_[2] 1 0 ≠ Ideal.span {(X : ℤ_[2]⟦X⟧)} ∧
    jointIdeal 2 ℤ_[2] 0 3 = ⊤ := by
  have hmem : C (2 : ℤ_[2]) ∈ jointIdeal 2 ℤ_[2] 1 0 :=
    jointIdeal_one_zero 2 ℤ_[2] ▸ Ideal.subset_span (by simp)
  have hnotmem : C (2 : ℤ_[2]) ∉ Ideal.span {(X : ℤ_[2]⟦X⟧)} := fun h ↦ by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp h
    exact two_ne_zero (by simpa using congrArg constantCoeff hg)
  exact ⟨hmem, hnotmem, fun h ↦ hnotmem (h ▸ hmem), jointIdeal_zero_left 2 ℤ_[2] 3⟩

example : (1 + X : ℤ_[2]⟦X⟧) ^ 2 ^ 1 - 1 = 2 * X + X ^ 2 ∧
    (1 + X : ℤ_[2]⟦X⟧) ^ 2 ^ 1 - 1 ≠ X ^ 2 := by
  have heq : (1 + X : ℤ_[2]⟦X⟧) ^ 2 ^ 1 - 1 = 2 * X + X ^ 2 := by ring
  refine ⟨heq, fun h ↦ ?_⟩
  have h1 := congrArg (coeff 1) (heq.symm.trans h)
  rw [map_add, (map_ofNat C 2).symm, coeff_C_mul, coeff_X_pow] at h1
  norm_num at h1

example : Ideal.span {C (2 : ℤ_[2]), (X : ℤ_[2]⟦X⟧)} ≠ ⊤ := fun h ↦ by
  have hle : Ideal.span {C (2 : ℤ_[2]), (X : ℤ_[2]⟦X⟧)} ≤ maximalIdeal ℤ_[2]⟦X⟧ := by
    have h2 : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by norm_num
    rw [h2, ← jointIdeal_one_zero]
    have hp : ((2 : ℕ) : ℤ_[2]) ∈ maximalIdeal ℤ_[2] :=
      PadicInt.maximalIdeal_eq_span_p (p := 2) ▸ Ideal.mem_span_singleton_self _
    simpa only [pow_one] using jointIdeal_le_maximalIdeal_pow hp (a := 1) (n := 0) le_rfl le_rfl
  exact (maximalIdeal.isMaximal ℤ_[2]⟦X⟧).ne_top ((Ideal.eq_top_iff_one _).mpr (hle (h ▸ trivial)))

-- `M = 0` (`Subsingleton`) and `M = R` (`Fin 1` free) Fitting/determinant edge cases.
example {O : Type*} [CommRing O] :
    fittingIdeal O⟦X⟧ Unit 0 = ⊤ ∧
    (TauCeti.QuadraticPresentation.ofSubsingleton (R := O⟦X⟧) (N := Unit)).rel.det = 1 ∧
    fittingIdeal O⟦X⟧ O⟦X⟧ 0 = ⊥ ∧
    (TauCeti.QuadraticPresentation.ofBasis (R := O⟦X⟧) one_pos
      (Pi.basisFun O⟦X⟧ (Fin 1))).rel.det = 0 := by
  have hsub :
      (TauCeti.QuadraticPresentation.ofSubsingleton (R := O⟦X⟧) (N := Unit)).rel.det = 1 := by
    rw [TauCeti.QuadraticPresentation.ofSubsingleton_rel]
    exact Matrix.det_one
  have hfree : (TauCeti.QuadraticPresentation.ofBasis (R := O⟦X⟧) one_pos
      (Pi.basisFun O⟦X⟧ (Fin 1))).rel.det = 0 := by
    rw [TauCeti.QuadraticPresentation.ofBasis_rel]
    exact Matrix.det_zero (n := Fin 1)
  have hfree' : (TauCeti.QuadraticPresentation.ofBasis (R := O⟦X⟧) one_pos
      (Module.Basis.singleton (Fin 1) O⟦X⟧)).rel.det = 0 := by
    rw [TauCeti.QuadraticPresentation.ofBasis_rel]
    exact Matrix.det_zero (n := Fin 1)
  refine ⟨?_, hsub, ?_, hfree⟩
  · rw [(TauCeti.QuadraticPresentation.ofSubsingleton (R := O⟦X⟧) (N := Unit)).fittingIdeal_eq,
      hsub, Ideal.span_singleton_one]
  · rw [(TauCeti.QuadraticPresentation.ofBasis (R := O⟦X⟧) one_pos
      (Module.Basis.singleton (Fin 1) O⟦X⟧)).fittingIdeal_eq, hfree', Ideal.span_singleton_zero]

-- Local non-DVR (`ℤ₂[C₂]`), nonreduced (`DualNumber ℤ_[2]`), and non-local (`ℤ_[2] × ℤ_[2]`)
-- finite `ℤ_[2]`-algebras.
example : Module.Finite ℤ_[2] (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2))) :=
  Module.Finite.of_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℤ_[2])

example : (C (DualNumber.eps : DualNumber ℤ_[2]) : (DualNumber ℤ_[2])⟦X⟧) ≠ 0 ∧
    (C (DualNumber.eps : DualNumber ℤ_[2]) : (DualNumber ℤ_[2])⟦X⟧) ∉
      nonZeroDivisors (DualNumber ℤ_[2])⟦X⟧ := by
  have hne : (DualNumber.eps : DualNumber ℤ_[2]) ≠ 0 := fun h ↦ by
    simpa using congrArg TrivSqZeroExt.snd h
  refine ⟨fun h ↦ hne (C_injective (by simpa using h)), fun hreg ↦ hne <| C_injective <| by
    simpa using (mem_nonZeroDivisors_iff.mp hreg).1 _ (by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero])⟩

example : Module.Finite ℤ_[2] (ℤ_[2] × ℤ_[2]) ∧ ¬ IsLocalRing (ℤ_[2] × ℤ_[2]) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (R := ℤ_[2] × ℤ_[2]) (1, 0) with hu | hu
  · exact not_isUnit_zero (Prod.isUnit_iff.mp hu).2
  · exact not_isUnit_zero (M₀ := ℤ_[2]) (by simpa using (Prod.isUnit_iff.mp hu).1)

end TauCeti.Iwasawa
