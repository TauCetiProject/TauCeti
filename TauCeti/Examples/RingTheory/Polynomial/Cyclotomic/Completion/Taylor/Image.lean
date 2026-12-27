/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Image
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Checks for the proper image of the Taylor maps of the full completion

At a primitive `n`-th root of unity `ζ` in a field of characteristic zero, the Taylor expansion of
the Habiro ring into `ℤ[ζ]⟦X⟧` is not surjective. At the integer roots `1` and `-1` the expansions
into `ℤ⟦X⟧` are injective but not surjective. At `1`, the series `∑ X ^ k`, the inverse of the
expansion `1 - X` of `2 - q`, is not an expansion: `2 - q` is not a unit, as its value at `-1` is
three. Over the Gaussian integers the positive orders are also connected, and the expansions of the
full completion at roots in `ℤ[i]` are not surjective either.
-/
public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- At a primitive `n`-th root of unity `ζ` in a field of characteristic zero, the Taylor expansion
of the Habiro ring into `ℤ[ζ]⟦X⟧` is not surjective. -/
example {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) :
    ¬Function.Surjective (taylorAt (R := ℤ) (S := {m | 0 < m}) hn
      (⟨ζ, Algebra.subset_adjoin (Set.mem_singleton ζ)⟩ : Algebra.adjoin ℤ {ζ})
      (Subtype.val_injective (by
        rw [aeval_subalgebra_coe, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
        exact hζ.isRoot_cyclotomic hn))) :=
  taylorAt_pos_not_surjective isCycloAdjConnected_int_pos hn _

/-- The Taylor expansion of the Habiro ring at `1` into `ℤ⟦X⟧` is injective but not surjective. -/
example :
    Function.Injective (taylorAt (R := ℤ) (S := {m | 0 < m}) Nat.one_pos (1 : ℤ) (by simp)) ∧
      ¬Function.Surjective (taylorAt (R := ℤ) (S := {m | 0 < m}) Nat.one_pos (1 : ℤ) (by simp)) :=
  ⟨taylorAt_pos_injective isCycloAdjConnected_int_pos _ _,
    taylorAt_pos_not_surjective isCycloAdjConnected_int_pos _ _⟩

/-- The Taylor expansion of the Habiro ring at `-1` into `ℤ⟦X⟧` is injective but not surjective. -/
example :
    Function.Injective (taylorAt (R := ℤ) (S := {m | 0 < m}) Nat.two_pos (-1 : ℤ) (by simp)) ∧
      ¬Function.Surjective (taylorAt (R := ℤ) (S := {m | 0 < m}) Nat.two_pos (-1 : ℤ) (by simp)) :=
  ⟨taylorAt_pos_injective isCycloAdjConnected_int_pos _ _,
    taylorAt_pos_not_surjective isCycloAdjConnected_int_pos _ _⟩

/-- The expansion of `2 - q` at `1` is `1 - X`. -/
theorem taylorAt_two_sub_X {S : Set ℕ} (h1 : 1 ∈ S) :
    taylorAt h1 (1 : ℤ) (by simp) (fromPoly ℤ S (2 - X)) = 1 - PowerSeries.X := by
  have h : taylor (1 : ℤ) (2 - X) = 1 - X := by
    simp only [taylor_apply, sub_comp, X_comp, ofNat_comp, C_1]
    ring
  rw [taylorAt_fromPoly, Algebra.algebraMap_self, Polynomial.map_id, h]
  simp

/-- At `1`, the series `∑ X ^ k`, the inverse of the expansion `1 - X` of `2 - q`, is not the
Taylor expansion of an element of the Habiro ring. -/
example : PowerSeries.mk 1 ∉
    Set.range (taylorAt (R := ℤ) (S := {m | 0 < m}) Nat.one_pos (1 : ℤ) (by simp)) := by
  rintro ⟨x, hx⟩
  have hinj := taylorAt_pos_injective isCycloAdjConnected_int_pos Nat.one_pos (ζ := (1 : ℤ))
    (by simp)
  have hu := IsUnit.of_mul_eq_one x (hinj (a₁ := fromPoly ℤ _ (2 - X) * x) (a₂ := 1) (by
    simp only [map_mul, map_one, hx, taylorAt_two_sub_X]
    rw [mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ))
  have h3 := hu.map (evalRoot (R := ℤ) (S := {m | 0 < m}) Nat.two_pos (-1 : ℤ) (by simp))
  norm_num [evalRoot_fromPoly, Int.isUnit_iff] at h3

/-- Over the Gaussian integers, where no prime number is a unit and so the positive orders are
connected, the Taylor expansions of the full completion at roots in `ℤ[i]` are not surjective. -/
example {n : ℕ} (hn : 0 < n) {ζ : GaussianInt} (hζ : aeval ζ (cyclotomic n GaussianInt) = 0) :
    ¬Function.Surjective (taylorAt (S := {m | 0 < m}) hn ζ hζ) :=
  taylorAt_pos_not_surjective (isCycloAdjConnected_pos_iff.2 fun p hp ↦
    isHausdorff_span_singleton_iff_not_isUnit.2 fun hu ↦ by
      have h := Zsqrtd.norm_eq_one_iff.2 hu
      rw [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h
      exact hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h)) hn hζ

end TauCeti.Examples
