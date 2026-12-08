/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Integer denominators of finite adeles of a number field

For a number field `K` with finite adeles `𝔸_f` and integral finite adeles `Ô`, every finite adele
`a` has a common denominator `b ∈ 𝓞_K`, a nonzero element with `a b ∈ Ô`. The index
`m = [𝓞_K : b 𝓞_K]` is a positive integer lying in `b 𝓞_K`, so `m a ∈ Ô` as well
(`NumberField.FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles`). Taking products, one
positive integer clears the denominators of finitely many finite adeles at once
(`NumberField.FiniteAdeleRing.exists_natCast_mul_forall_mem_integralAdeles`).
-/

public section

namespace NumberField.FiniteAdeleRing

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing

variable {K : Type*} [Field K] [NumberField K]

/-- Some positive integer multiple of a finite adele is integral. -/
theorem exists_natCast_mul_mem_integralAdeles (a : 𝔸ᶠ[K]) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : 𝔸ᶠ[K]) * a ∈ integralAdeles (𝓞 K) K := by
  obtain ⟨b, hb, hab⟩ := mul_nonZeroDivisor_mem_integralAdeles (R := 𝓞 K) a
  have hb0 : Ideal.span {b} ≠ ⊥ := by simpa using nonZeroDivisors.ne_zero hb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Submodule.natCast_cardQuot_mem (Ideal.span {b}))
  refine ⟨(Ideal.span {b}).cardQuot, (Ring.HasFiniteQuotients.cardQuot_pos _ hb0).ne', ?_⟩
  have h_eq : ((Ideal.span {b}).cardQuot : 𝔸ᶠ[K]) * a =
      algebraMap (𝓞 K) 𝔸ᶠ[K] c * (a * algebraMap (𝓞 K) 𝔸ᶠ[K] b) := by
    rw [← map_natCast (algebraMap (𝓞 K) 𝔸ᶠ[K]), ← hc, map_mul]
    ring
  rw [h_eq]
  exact mul_mem ((integralAdeles (𝓞 K) K).algebraMap_mem c) hab

/-- Some positive integer multiple of each of finitely many finite adeles is integral, with one
integer for all of them. -/
theorem exists_natCast_mul_forall_mem_integralAdeles {κ : Type*} [Finite κ] (a : κ → 𝔸ᶠ[K]) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ k, (m : 𝔸ᶠ[K]) * a k ∈ integralAdeles (𝓞 K) K := by
  classical
  cases nonempty_fintype κ
  choose m hm hma using fun k ↦ exists_natCast_mul_mem_integralAdeles (a k)
  refine ⟨∏ k, m k, Finset.prod_ne_zero_iff.2 fun k _ ↦ hm k, fun k ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ k)
  rw [hc, Nat.cast_mul, mul_comm (m k : 𝔸ᶠ[K]), mul_assoc]
  exact mul_mem ((integralAdeles (𝓞 K) K).natCast_mem c) (hma k)

end NumberField.FiniteAdeleRing
