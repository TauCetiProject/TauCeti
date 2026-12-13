/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.GroupTheory.FreeGroup.Sphere
public import TauCeti.Probability.RandomWalk.Group.Basic

/-!
# The simple random walk on a free group: spheres and their generating series

The simple random walk on the free group `F_k` of rank `k` has step `freeGroupStep k`, mass
`1/(2k)` on each of the `2k` letters, an element of the group algebra `R = MonoidAlgebra ℝ F_k`.
Writing `A` for the sum of the letters, `freeGroupStep k = (2k)⁻¹ A`, so that the return
probability after `n` steps is `(2k)⁻ⁿ` times the coefficient at `1` of `Aⁿ`
(`TauCeti.returnProb_freeGroupStep`), the number of words of length `n` in the letters that reduce
to `1`.

Over any finite alphabet `α`, let `A_m = TauCeti.sphereSum α m` be the sum of the elements of
norm `m`, so `A₀ = 1` and `A₁ = A`. Left multiplication by a letter lengthens a reduced word unless
it cancels its first letter; with `d = 2 |α|` and `b = d - 1` this gives the recursion
`A · A₁ = A₂ + d` and `A · A_m = A_(m+1) + b A_(m-1)` for `m ≥ 2`. In the power series ring
`R⟦z⟧`, with `z` central and `S = Σ_m A_m z^m`, the recursion is the single identity
`(1 + b z² - A z) S = 1 - z²` (`TauCeti.sphereSeries_mul`), and since `u = 1 + b z² - A z` has
constant coefficient `1`, `S = u⁻¹ (1 - z²)`.

## Main definitions

* `TauCeti.freeGroupStep k`: the step distribution of the simple random walk on `F_k`.
* `TauCeti.sphereSum α m`: the sum `A_m` of the elements of norm `m` in the group algebra.

## Main results

* `TauCeti.freeGroupStep_eq_smul_sphereSum`: `freeGroupStep k = (2k)⁻¹ A₁`.
* `TauCeti.returnProb_freeGroupStep`: the return probabilities through powers of `A₁`.
* `TauCeti.sphereSum_one_mul_sphereSum_one`, `TauCeti.sphereSum_one_mul_sphereSum`: the
  recursion for the sphere sums.
* `TauCeti.sphereSeries_mul`, `TauCeti.mk_sphereSum_eq_invOfUnit_mul`: the generating series of
  the sphere sums.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3, formulas (6.21) and (6.22) and their derivation, pp. 188–189.
-/

public section

open Finset FreeGroup MonoidAlgebra PowerSeries

namespace TauCeti

section Sphere

variable (α : Type*) [DecidableEq α] [Fintype α]

/-- The sum of the elements of norm `m` in the group algebra of the free group. -/
noncomputable def sphereSum (m : ℕ) : MonoidAlgebra ℝ (FreeGroup α) :=
  ∑ x ∈ FreeGroup.sphere m, single x 1

theorem sphereSum_def (m : ℕ) :
    sphereSum α m = ∑ x ∈ FreeGroup.sphere m, single x 1 := (rfl)

variable {α}

@[simp]
theorem coeff_sphereSum (m : ℕ) (x : FreeGroup α) :
    (sphereSum α m).coeff x = if norm x = m then 1 else 0 := by
  simp [sphereSum, Finsupp.single_apply, FreeGroup.mem_sphere]

theorem sphereSum_zero : sphereSum α 0 = 1 := by
  ext x
  simp [MonoidAlgebra.one_def, Finsupp.single_apply, eq_comm]

/-- The sum of the `2 |α|` letters. -/
theorem sphereSum_one : sphereSum α 1 = ∑ σ : α × Bool, single (mk [σ]) 1 := by
  ext x
  simp only [coeff_sphereSum, coeff_sum, coeff_single, Finset.sum_apply', Finsupp.single_apply]
  rw [sum_boole]
  by_cases hx : norm x = 1
  · obtain ⟨τ, hτ⟩ : ∃ τ, x.toWord = [τ] := List.length_eq_one_iff.1 hx
    have hxτ : x = mk [τ] := by rw [← mk_toWord (x := x), hτ]
    rw [ite_eq_left hx, eq_comm, Nat.cast_eq_one, card_eq_one]
    refine ⟨τ, ext fun σ ↦ ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hxτ]
    exact ⟨fun h ↦ by simpa using congrArg toWord h, fun h ↦ h ▸ rfl⟩
  · rw [ite_eq_right hx, eq_comm, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro σ - rfl
    exact hx (by simp [FreeGroup.norm, toWord_mk])

/-- The coefficient of `A · A_m` at `x` counts the letters `σ` with `σ x` of norm `m`. -/
theorem coeff_sphereSum_one_mul (m : ℕ) (x : FreeGroup α) :
    (sphereSum α 1 * sphereSum α m).coeff x = #{σ : α × Bool | norm (mk [σ] * x) = m} := by
  rw [sphereSum_one, sum_mul, coeff_sum, Finset.sum_apply']
  simp only [coeff_single_mul_apply, one_mul, coeff_sphereSum, inv_mk, invRev]
  rw [sum_boole]
  congr 1
  refine card_equiv (Function.Involutive.toPerm (fun σ : α × Bool ↦ (σ.1, !σ.2))
    fun σ ↦ by simp) fun σ ↦ ?_
  simp only [mem_filter, mem_univ, true_and, List.map_cons, List.map_nil, List.reverse_singleton]
  rfl

/-- The first step of the recursion: `A · A = A₂ + 2 |α|`. -/
theorem sphereSum_one_mul_sphereSum_one :
    sphereSum α 1 * sphereSum α 1 = sphereSum α 2 + (2 * Fintype.card α : ℝ) • 1 := by
  ext x
  rw [coeff_sphereSum_one_mul, coeff_add, Finsupp.add_apply, coeff_sphereSum, coeff_smul_apply,
    ← sphereSum_zero, coeff_sphereSum]
  by_cases hx : x = 1
  · subst hx
    simp [card_filter_norm_mk_singleton]
  · rw [card_filter_norm_mk_singleton_mul hx]
    have := mt FreeGroup.norm_eq_zero.1 hx
    split_ifs <;> first | omega | simp

/-- The recursion `A · A_m = A_(m + 1) + (2 |α| - 1) A_(m - 1)` for `m ≥ 2`: left multiplication
by a letter lengthens a reduced word unless it cancels its first letter. -/
theorem sphereSum_one_mul_sphereSum {m : ℕ} (hm : 2 ≤ m) :
    sphereSum α 1 * sphereSum α m =
      sphereSum α (m + 1) + (2 * Fintype.card α - 1 : ℝ) • sphereSum α (m - 1) := by
  ext x
  rw [coeff_sphereSum_one_mul, coeff_add, Finsupp.add_apply, coeff_sphereSum, coeff_smul_apply,
    coeff_sphereSum]
  by_cases hx : x = 1
  · subst hx
    simp [card_filter_norm_mk_singleton, show m ≠ 1 by omega, show 0 ≠ m - 1 by omega]
  · rw [card_filter_norm_mk_singleton_mul hx]
    have := mt FreeGroup.norm_eq_zero.1 hx
    -- `x ≠ 1` has a first letter, so `α` is nonempty
    have hα : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2
      ⟨((x.toWord.head? ).get (by simpa [Option.isSome_iff_ne_none, toWord_eq_nil_iff]
        using hx)).1⟩
    split_ifs <;> first | omega | simp [Nat.cast_sub (by omega : 1 ≤ 2 * Fintype.card α)]

/-- **The generating series of the spheres.** With `A = A₁` the sum of the letters,
`b = 2 |α| - 1` and `S = Σ_m A_m z^m`, the recursion reads `(1 + b z² - A z) S = 1 - z²` in the
power series over the noncommutative group algebra, the variable `z` being central. -/
theorem sphereSeries_mul :
    (1 + (2 * Fintype.card α - 1 : ℝ) • X ^ 2 - C (sphereSum α 1) * X) *
      PowerSeries.mk (sphereSum α) = 1 - X ^ 2 := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [sub_mul, add_mul, one_mul, mul_assoc, smul_mul_assoc, map_sub, map_add, coeff_C_mul,
    PowerSeries.coeff_smul, coeff_X_pow_mul', coeff_mk, coeff_one, coeff_X_pow]
  rcases n with _ | _ | _ | n
  · simp [sphereSum_zero]
  all_goals simp only [coeff_succ_X_mul, coeff_mk]
  · simp [sphereSum_zero]
  · simp only [sphereSum_one_mul_sphereSum_one]
    simp [sphereSum_zero, ← sub_smul]
  · rw [sphereSum_one_mul_sphereSum (by omega)]
    simp

/-- The sphere sums are recovered from the inverse `v` of the series `u = 1 + b z² - A z`,
whose constant coefficient is `1`: `S = v (1 - z²)`. -/
theorem mk_sphereSum_eq_invOfUnit_mul :
    PowerSeries.mk (sphereSum α) =
      invOfUnit (1 + (2 * Fintype.card α - 1 : ℝ) • X ^ 2 - C (sphereSum α 1) * X) 1 *
        (1 - X ^ 2) := by
  rw [← sphereSeries_mul, ← mul_assoc, invOfUnit_mul _ _ (by simp), one_mul]

end Sphere

/-- The simple random walk on the free group of rank `k`: mass `1/(2k)` on each of the `2k`
generators and their inverses, a finitely supported element of the group algebra. -/
noncomputable def freeGroupStep (k : ℕ) : MonoidAlgebra ℝ (FreeGroup (Fin k)) :=
  ∑ i : Fin k, (MonoidAlgebra.single (FreeGroup.of i) ((2 * k : ℝ)⁻¹) +
    MonoidAlgebra.single (FreeGroup.of i)⁻¹ ((2 * k : ℝ)⁻¹))

theorem freeGroupStep_def (k : ℕ) :
    freeGroupStep k = ∑ i : Fin k, (MonoidAlgebra.single (FreeGroup.of i) ((2 * k : ℝ)⁻¹) +
      MonoidAlgebra.single (FreeGroup.of i)⁻¹ ((2 * k : ℝ)⁻¹)) :=
  (rfl)

/-- The step of the simple random walk is `(2k)⁻¹` times the sum `A₁` of the letters. -/
theorem freeGroupStep_eq_smul_sphereSum (k : ℕ) :
    freeGroupStep k = (2 * k : ℝ)⁻¹ • sphereSum (Fin k) 1 := by
  rw [sphereSum_one, freeGroupStep, Finset.smul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [smul_single, add_comm, FreeGroup.of, inv_mk, invRev]

/-- The return probability of the simple random walk after `n` steps is `(2k)⁻ⁿ` times the
coefficient at `1` of `A₁ⁿ`, the number of words of length `n` in the letters that reduce to
`1`. -/
theorem returnProb_freeGroupStep (k n : ℕ) :
    returnProb ⇑(freeGroupStep k).coeff n =
      (2 * k : ℝ)⁻¹ ^ n * (sphereSum (Fin k) 1 ^ n).coeff 1 := by
  rw [MonoidAlgebra.returnProb_coeff, freeGroupStep_eq_smul_sphereSum, smul_pow,
    coeff_smul_apply, smul_eq_mul]


end TauCeti
