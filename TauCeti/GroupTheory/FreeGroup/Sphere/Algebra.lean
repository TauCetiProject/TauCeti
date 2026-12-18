/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.GroupTheory.FreeGroup.Sphere.Basic

/-!
# The sphere sums of a free group and their generating series

Let `F` be the free group on a finite alphabet `α`, let `R` be a semiring and let
`A_m = TauCeti.sphereSum R α m` be the sum of the elements of norm `m` in the group algebra
`MonoidAlgebra R F`, so `A₀ = 1` and `A = A₁` is the sum of the letters. Left multiplication by a
letter lengthens a reduced word unless it cancels its first letter; with `d = 2 |α|` and `b = d - 1`
this gives `A · A₁ = A₂ + d` and `A · A_m = A_(m+1) + b A_(m-1)` for `m ≥ 2`. Over a ring `R`, in
the power series ring `(MonoidAlgebra R F)⟦z⟧`, with `z` central and `S = Σ_m A_m z^m`, the
recursion is the single identity `(1 + b z² - A z) S = 1 - z²` (`TauCeti.mul_mk_sphereSum`), and
since `u = 1 + b z² - A z` has constant coefficient `1`, `S = u⁻¹ (1 - z²)`.

## Main definitions

* `TauCeti.sphereSum R α m`: the sum `A_m` of the elements of norm `m` in the group algebra.

## Main results

* `TauCeti.sphereSum_zero`, `TauCeti.sphereSum_one`: `A₀ = 1` and `A₁` is the sum of the letters.
* `TauCeti.coeff_sphereSum_one_mul`: the coefficients of `A · A_m` count letters.
* `TauCeti.sphereSum_one_mul_sphereSum_one`, `TauCeti.sphereSum_one_mul_sphereSum`: the
  recursion for the sphere sums over a semiring;
  `TauCeti.sphereSum_one_mul_sphereSum_eq_add_sub_one_smul` is its form over a ring.
* `TauCeti.mul_mk_sphereSum`, `TauCeti.mk_sphereSum_eq_invOfUnit_mul`: the generating series of
  the sphere sums.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3, formulas (6.21) and (6.22) and their derivation, pp. 188–189.
-/

public section

open Finset FreeGroup MonoidAlgebra PowerSeries

namespace TauCeti

variable (R : Type*) (α : Type*) [DecidableEq α] [Fintype α]

section Semiring

variable [Semiring R]

/-- The sum of the elements of norm `m` in the group algebra of the free group over a semiring
`R`. -/
noncomputable def sphereSum (m : ℕ) : MonoidAlgebra R (FreeGroup α) :=
  ∑ x ∈ FreeGroup.sphere m, single x 1

/-- Unfolds `TauCeti.sphereSum`. -/
theorem sphereSum_def (m : ℕ) :
    sphereSum R α m = ∑ x ∈ FreeGroup.sphere m, single x 1 := (rfl)

variable {R α}

/-- The coefficient of `A_m` at `x` is `1` if `x` has norm `m`, and `0` otherwise. -/
@[simp]
theorem coeff_sphereSum (m : ℕ) (x : FreeGroup α) :
    (sphereSum R α m).coeff x = if norm x = m then 1 else 0 := by
  simp [sphereSum, Finsupp.single_apply, FreeGroup.mem_sphere]

/-- `A₀ = 1`: the only element of norm `0` is the identity. -/
@[simp]
theorem sphereSum_zero : sphereSum R α 0 = 1 := by
  ext x
  simp [MonoidAlgebra.one_def, Finsupp.single_apply]

/-- The sum of the `2 |α|` letters. -/
theorem sphereSum_one : sphereSum R α 1 = ∑ σ : α × Bool, single (mk [σ]) 1 := by
  ext x
  simp only [coeff_sphereSum, coeff_sum, coeff_single, sum_apply, Finsupp.single_apply]
  rw [sum_boole]
  by_cases hx : norm x = 1
  · obtain ⟨τ, hτ⟩ : ∃ τ, x.toWord = [τ] := List.length_eq_one_iff.1 hx
    have hxτ : x = mk [τ] := by rw [← mk_toWord (x := x), hτ]
    have hcard : #{σ : α × Bool | x = mk [σ]} = 1 := card_eq_one.2 ⟨τ, ext fun σ ↦ by
      simp only [mem_filter, mem_univ, true_and, mem_singleton, hxτ]
      exact ⟨fun h ↦ by simpa using congrArg toWord h.symm, fun h ↦ h ▸ rfl⟩⟩
    rw [ite_eq_left hx, hcard, Nat.cast_one]
  · have hcard : #{σ : α × Bool | x = mk [σ]} = 0 := card_eq_zero.2 <|
      filter_eq_empty_iff.2 fun σ _ h ↦ hx (h.symm ▸ norm_mk_singleton σ)
    rw [ite_eq_right hx, hcard, Nat.cast_zero]

/-- The coefficient of `A · A_m` at `x` counts the letters `σ` with `σ x` of norm `m`. -/
theorem coeff_sphereSum_one_mul (m : ℕ) (x : FreeGroup α) :
    (sphereSum R α 1 * sphereSum R α m).coeff x = #{σ : α × Bool | norm (mk [σ] * x) = m} := by
  rw [sphereSum_one, sum_mul, coeff_sum, sum_apply]
  simp only [coeff_single_mul_apply, one_mul, coeff_sphereSum, inv_mk, invRev]
  rw [sum_boole]
  congr 1
  have hinv : Function.Involutive fun σ : α × Bool ↦ (σ.1, !σ.2) := fun σ ↦ by simp
  refine card_equiv (hinv.toPerm _) fun σ ↦ ?_
  simp only [mem_filter, mem_univ, true_and, List.map_cons, List.map_nil, List.reverse_singleton,
    Function.Involutive.coe_toPerm]

/-- The first step of the recursion: `A · A = A₂ + 2 |α|`. -/
theorem sphereSum_one_mul_sphereSum_one :
    sphereSum R α 1 * sphereSum R α 1 = sphereSum R α 2 + (2 * Fintype.card α : R) • 1 := by
  ext x
  rw [coeff_sphereSum_one_mul, coeff_add, add_apply, coeff_sphereSum, coeff_smul_apply,
    ← sphereSum_zero, coeff_sphereSum]
  by_cases hx : x = 1
  · subst hx
    simp only [mul_one, card_filter_norm_mk_singleton]
    simp
  · rw [card_filter_norm_mk_singleton_mul hx]
    have := mt FreeGroup.norm_eq_zero.1 hx
    split_ifs <;> first | omega | simp

/-- The recursion `A · A_m = A_(m + 1) + (2 |α| - 1) A_(m - 1)` for `m ≥ 2`: left multiplication
by a letter lengthens a reduced word unless it cancels its first letter. The factor `2 |α| - 1` is
a natural number, `0` for the empty alphabet, where `A_(m - 1) = 0`. -/
theorem sphereSum_one_mul_sphereSum {m : ℕ} (hm : 2 ≤ m) :
    sphereSum R α 1 * sphereSum R α m =
      sphereSum R α (m + 1) + (2 * Fintype.card α - 1) • sphereSum R α (m - 1) := by
  ext x
  rw [coeff_sphereSum_one_mul, coeff_add, add_apply, coeff_sphereSum, coeff_smul_apply,
    coeff_sphereSum]
  by_cases hx : x = 1
  · subst hx
    simp only [mul_one, card_filter_norm_mk_singleton]
    simp [show m ≠ 1 by omega, show 0 ≠ m - 1 by omega]
  · rw [card_filter_norm_mk_singleton_mul hx]
    have := mt FreeGroup.norm_eq_zero.1 hx
    split_ifs <;> first | omega | simp

end Semiring

section Ring

variable {R α} [Ring R]

/-- The recursion `A · A_m = A_(m + 1) + (2 |α| - 1) A_(m - 1)` for `m ≥ 2` over a ring, with the
factor `2 |α| - 1` computed in `R`. -/
theorem sphereSum_one_mul_sphereSum_eq_add_sub_one_smul {m : ℕ} (hm : 2 ≤ m) :
    sphereSum R α 1 * sphereSum R α m =
      sphereSum R α (m + 1) + (2 * Fintype.card α - 1 : R) • sphereSum R α (m - 1) := by
  rw [sphereSum_one_mul_sphereSum hm]
  congr 1
  cases isEmpty_or_nonempty α
  · -- over the empty alphabet `A_(m - 1) = 0`, since the only element has norm `0`
    have h : sphereSum R α (m - 1) = 0 := by
      rw [sphereSum_def]
      refine sum_eq_zero fun x hx ↦ ?_
      rw [FreeGroup.mem_sphere, Subsingleton.elim x 1, norm_one] at hx
      omega
    rw [h, smul_zero, smul_zero]
  · have hα : 1 ≤ 2 * Fintype.card α := by have := Fintype.card_pos (α := α); omega
    rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_sub hα, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- **The generating series of the spheres.** With `A = A₁` the sum of the letters,
`b = 2 |α| - 1` and `S = Σ_m A_m z^m`, the recursion reads `(1 + b z² - A z) S = 1 - z²` in the
power series over the noncommutative group algebra, the variable `z` being central. -/
theorem mul_mk_sphereSum :
    (1 + (2 * Fintype.card α - 1 : R) • X ^ 2 - C (sphereSum R α 1) * X) *
      PowerSeries.mk (sphereSum R α) = 1 - X ^ 2 := by
  -- `R` need not be commutative, so write `b z²` as `C (b • 1) * z²` to read off coefficients.
  have hb : ((2 * Fintype.card α - 1 : R) • X ^ 2 : PowerSeries (MonoidAlgebra R (FreeGroup α))) =
      C ((2 * Fintype.card α - 1 : R) • 1) * X ^ 2 := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_C_mul, PowerSeries.coeff_smul, smul_one_mul]
  refine PowerSeries.ext fun n ↦ ?_
  simp only [hb, sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_one, coeff_X_pow]
  rcases n with _ | _ | _ | n
  · simp
  all_goals simp only [coeff_succ_X_mul, coeff_mk]
  · simp
  · simp only [sphereSum_one_mul_sphereSum_one]
    simp [← sub_smul]
  · rw [sphereSum_one_mul_sphereSum_eq_add_sub_one_smul (by omega)]
    simp

/-- The sphere sums are recovered from the inverse `v` of the series `u = 1 + b z² - A z`,
whose constant coefficient is `1`: `S = v (1 - z²)`. -/
theorem mk_sphereSum_eq_invOfUnit_mul :
    PowerSeries.mk (sphereSum R α) =
      invOfUnit (1 + (2 * Fintype.card α - 1 : R) • X ^ 2 - C (sphereSum R α 1) * X) 1 *
        (1 - X ^ 2) := by
  rw [← mul_mk_sphereSum, ← mul_assoc, invOfUnit_mul _ _ (by simp), one_mul]

end Ring

end TauCeti
