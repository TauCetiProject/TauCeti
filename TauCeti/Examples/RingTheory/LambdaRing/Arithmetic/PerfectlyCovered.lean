/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.RingTheory.LambdaRing.Arithmetic.PerfectlyCovered

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.RingHom.Pure

/-!
# Checks for perfectly covered `Λ`-rings

The `Λ`-ring `ℤ` is perfect, hence perfectly covered. The toric ring `ℤ[T]` is perfectly covered,
although it is not perfect. The dual numbers `ℤ[ε]` have a `Λ`-structure with `ψ_n(ε) = n ε`. They
are torsion-free over `ℤ`, but not perfectly covered: `ψ_2(ε) = 2 ε` is divisible by `2` while `ε`
is not, whereas a faithfully flat map reflects divisibility.
-/

public section

namespace TauCeti.PerfectlyCoveredExamples

open ArithmeticLambdaStructure DualNumber

example : int.IsPerfectlyCovered := isPerfect_int.isPerfectlyCovered

example : (toric Unit).IsPerfectlyCovered := isPerfectlyCovered_toric Unit

-- A toric polynomial ring over a toric polynomial ring is perfectly covered.
example : ((toric ℕ).mvPolynomial Unit).IsPerfectlyCovered := by
  simpa using isPerfectlyCovered_toric ℕ

-- Flat algebras over `ℤ[T]` are torsion-free over `ℤ`.
example (R : Type) [CommRing R] [Algebra (MvPolynomial Unit ℤ) R]
    [Module.Flat (MvPolynomial Unit ℤ) R] : HasUniqueDiv R :=
  (isPerfectlyCovered_toric Unit).hasUniqueDiv_of_flat R

/-- The dual numbers over `ℤ` are torsion-free. -/
local instance : HasUniqueDiv ℤ[ε] where
  nsmul_right_injective n hn x y h := by
    refine TrivSqZeroExt.ext (nsmul_right_injective hn ?_) (nsmul_right_injective hn ?_)
    · simpa using congrArg TrivSqZeroExt.fst h
    · simpa using congrArg TrivSqZeroExt.snd h

/-- The `Λ`-structure on `ℤ[ε]` with `ψ_n(ε) = n ε`. -/
noncomputable def dualNumber : ArithmeticLambdaStructure ℤ[ε] :=
  ofAdams
    { toFun n := (TrivSqZeroExt.map (R' := ℤ) ((n : ℤ) • LinearMap.id)).toRingHom
      map_one' := by ext <;> simp
      map_mul' m n := by ext <;> simp [mul_assoc] }
    fun p hp a ↦ by
      obtain ⟨k, hk⟩ := Int.prime_dvd_pow_self_sub hp a.fst
      refine Ideal.mem_span_singleton.2
        ⟨TrivSqZeroExt.inl (-k) + TrivSqZeroExt.inr (a.snd - a.fst ^ ((p : ℕ) - 1) * a.snd), ?_⟩
      ext
      · simp
        lia
      · simp
        ring

@[simp]
theorem dualNumber_adams_eps (n : ℕ+) : dualNumber.adams n ε = (n : ℤ) • ε := by
  ext <;> simp [dualNumber]

/-- `ψ_2(ε) = 2 ε` lies in the ideal `(2)`, but `ε` does not, so `ψ_2` is not faithfully flat. -/
theorem not_isPerfectlyCovered_dualNumber : ¬ dualNumber.IsPerfectlyCovered := fun h ↦ by
  have hε : (ε : ℤ[ε]) ∈ Ideal.span {(2 : ℤ[ε])} := by
    rw [← (h.faithfullyFlat 2).isPure.comap_map_eq_self (Ideal.span {2}), Ideal.mem_comap,
      dualNumber_adams_eps, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact ⟨ε, by rw [map_ofNat, zsmul_eq_mul]; norm_num⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hε
  rw [two_mul] at hc
  have := congrArg TrivSqZeroExt.snd hc
  simp only [DualNumber.snd_eps, TrivSqZeroExt.snd_add] at this
  lia

end TauCeti.PerfectlyCoveredExamples
