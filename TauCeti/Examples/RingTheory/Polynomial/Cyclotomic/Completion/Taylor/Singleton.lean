/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Singleton
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Image

/-!
# Checks for the completion at a single order as a power series ring

Over `ℚ`, the Taylor expansion at a primitive `n`-th root of unity `ζ_n` identifies the completion
`ℚ[q]^{n}` at the single order `n` with `ℚ(ζ_n)⟦X⟧`, `X = q - ζ_n`. At the order one the
expansion at `1` identifies `ℚ[q]^{1}` with `ℚ⟦X⟧`, so `2 - q`, whose expansion `1 - X` is a unit,
is a unit of `ℚ[q]^{1}`. Over `ℤ` the same holds at the order one: `Φ_1 = q - 1` has derivative
`1`, and the expansion at `1` identifies `ℤ[q]^{1}` with `ℤ⟦X⟧`. The expansion at `1` of the
completion `ℚ[q]^{1, 2}` at the orders one and two is surjective but not injective. So is the
expansion at `1` of the completion `ℤ[q]^{1, 6}` at the orders one and six, as `Φ_1` and `Φ_6` are
coprime over `ℤ`.
-/

public section

open Polynomial

open scoped PowerSeries

namespace TauCeti.Examples

open CycloCompletion

/-- **The rational singleton completion**: in the `n`-th cyclotomic field `K = ℚ(ζ_n)`, the Taylor
expansion at the primitive `n`-th root of unity `ζ_n` identifies the completion `ℚ[q]^{n}` with
`K⟦X⟧`, `X = q - ζ_n`. -/
noncomputable example {n : ℕ} [NeZero n] {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {n} ℚ K] : CycloCompletion ℚ {n} ≃ₐ[ℚ] K⟦X⟧ :=
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ K
  AlgEquiv.ofBijective _ (taylorAt_singleton_bijective_rat
    (by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact hζ.isRoot_cyclotomic (NeZero.pos n))
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ))

/-- Over `ℤ`, the Taylor expansion at `1` identifies the completion `ℤ[q]^{1}` with `ℤ⟦X⟧`,
`X = q - 1`: `Φ_1 = q - 1` divides every polynomial vanishing at `1`, and its derivative is `1`. -/
example :
    Function.Bijective (taylorAt (R := ℤ) (S := {1}) (Set.mem_singleton 1) (1 : ℤ) (by simp)) := by
  have hd : IsUnit (aeval (1 : ℤ) (derivative (cyclotomic 1 ℤ))) := by simp
  refine ⟨taylorAt_singleton_injective _ (fun p hp ↦ ?_) hd.mem_nonZeroDivisors,
    taylorAt_singleton_surjective _ hd (eq_top_iff.2 fun x _ ↦ Subalgebra.algebraMap_mem _ x)⟩
  rw [cyclotomic_one, ← C_1, dvd_iff_isRoot]
  simpa using hp

/-- Over `ℚ`, the Taylor expansion at `1` identifies `ℚ[q]^{1}` with `ℚ⟦X⟧`, so `2 - q`, whose
expansion `1 - X` is a unit, is a unit of `ℚ[q]^{1}`. -/
example : IsUnit (fromPoly ℚ {1} (2 - X)) := by
  rw [isUnit_iff_isUnit_evalRoot_of_bijective (taylorAt_singleton_bijective_rat (B := ℚ)
    (ζ := 1) (by simp) (eq_top_iff.2 fun x _ ↦ Subalgebra.algebraMap_mem _ x)),
    evalRoot_fromPoly]
  norm_num

/-- Over `ℚ`, the Taylor expansion at `1` of the completion `ℚ[q]^{1, 2}` at the orders one and two
is surjective but not injective. -/
example :
    Function.Surjective (taylorAt (R := ℚ) (S := {1, 2}) (n := 1) (by simp) (1 : ℚ) (by simp)) ∧
      ¬Function.Injective
        (taylorAt (R := ℚ) (S := {1, 2}) (n := 1) (by simp) (1 : ℚ) (by simp)) :=
  ⟨taylorAt_surjective_of_algebraRat _ _ (eq_top_iff.2 fun x _ ↦ Subalgebra.algebraMap_mem _ x),
    taylorAt_not_injective_of_algebraRat _ (m := 2) (by simp) (by norm_num) Nat.two_pos _⟩

/-- Over `ℤ`, the Taylor expansion at `1` of the completion `ℤ[q]^{1, 6}` at the orders one and six
is surjective but not injective: `Φ_1` and `Φ_6` are coprime over `ℤ`, and `Φ_1′ = 1`. -/
example :
    Function.Surjective (taylorAt (R := ℤ) (S := {1, 6}) (n := 1) (by simp) (1 : ℤ) (by simp)) ∧
      ¬Function.Injective
        (taylorAt (R := ℤ) (S := {1, 6}) (n := 1) (by simp) (1 : ℤ) (by simp)) := by
  -- `Φ_1` and `Φ_6` are coprime: the ratio `6` of the orders is not a prime power.
  have h16 : IsCoprime (cyclotomic 1 ℤ) (cyclotomic 6 ℤ) := by
    refine isCoprime_cyclotomic_of_cycloAdjIndex_eq_one (cycloAdjIndex_eq_one_iff.2 ⟨by decide,
      fun p a hp ha ↦ ⟨by have := Nat.one_le_pow a p hp.pos; omega, fun h ↦ ?_⟩⟩)
    have : IsPrimePow 6 := by
      rw [h, one_mul]
      exact hp.isPrimePow.pow ha.ne'
    exact absurd this (by decide)
  refine ⟨taylorAt_surjective _ _ (fun m hm ↦ ?_) (by simp)
      (eq_top_iff.2 fun x _ ↦ Subalgebra.algebraMap_mem _ x),
    taylorAt_not_injective _ (m := 6) (by simp) (by norm_num) (by norm_num) (fun b hb ↦ ?_) _⟩
  · obtain rfl : m = 6 := by
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      omega
    exact h16
  · obtain rfl : b = 1 := by
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      omega
    exact h16.symm

end TauCeti.Examples
