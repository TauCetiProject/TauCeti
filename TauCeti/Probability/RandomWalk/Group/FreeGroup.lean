/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.FreeGroup
public import TauCeti.Probability.RandomWalk.Group.Basic

/-!
# The simple random walk on a free group

For a finite type `α`, the simple random walk on the free group `FreeGroup α` moves at each step
to a uniformly chosen neighbour in the Cayley tree, the `d`-regular tree with `d = 2 |α|`: its
step law `TauCeti.freeGroupStep α` puts mass `1 / d` on each free generator `of a` and on its
inverse. It is an element of the group algebra `ℝ[FreeGroup α]`, equal to `A₁ / d` for the sphere
sum `A₁ = FreeGroup.sphereSum ℝ 1` of radius one, so its convolution powers are the ring powers
`A₁ⁿ / dⁿ` (`MonoidAlgebra.convPow_coeff`). Hence its return probability `p_n` is `c_n / dⁿ`,
where `c_n`, the coefficient of `A₁ⁿ` at `1`, counts the closed walks of length `n` from `1` in
the tree (`TauCeti.returnProb_freeGroupStep`). The sphere recursion and the generating series of
the sphere sums (`FreeGroup.sphereSum_one_mul_sphereSum_add_two`,
`FreeGroup.mul_powerSeriesMk_sphereSum_eq_one_sub_X_sq`) relate these coefficients to those of the
sphere sums, whose coefficient at `1` vanishes off radius zero.

## Main definitions

* `TauCeti.freeGroupStep α`: the step law of the simple random walk on `FreeGroup α`.

## Main results

* `TauCeti.freeGroupStep_eq_smul_sphereSum_one`: `freeGroupStep α = d⁻¹ A₁`.
* `TauCeti.coeff_freeGroupStep`: the step law is `1 / d` on the elements of word length one.
* `TauCeti.isSymmetricStep_freeGroupStep`: for nonempty `α` it is a symmetric step measure.
* `TauCeti.returnProb_freeGroupStep`: `p_n = (A₁ⁿ)(1) / dⁿ`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3 (simple random walk on the regular tree).
-/

public section

open Finset FreeGroup MonoidAlgebra

namespace TauCeti

variable (α : Type*) [Fintype α]

/-- The step law of the simple random walk on the free group `FreeGroup α` on a finite type:
mass `1 / (2 |α|)` on each free generator `of a` and on its inverse. For `α = Fin k` this is the
simple random walk on the free group of rank `k`. Over an empty `α` it is `0`. -/
noncomputable def freeGroupStep : MonoidAlgebra ℝ (FreeGroup α) :=
  ∑ a : α, (single (of a) (2 * Fintype.card α : ℝ)⁻¹ + single (of a)⁻¹ (2 * Fintype.card α : ℝ)⁻¹)

/-- The walk on an empty alphabet has no available steps. -/
@[simp]
theorem freeGroupStep_of_isEmpty [IsEmpty α] : freeGroupStep α = 0 := by
  simp [freeGroupStep]

variable {α} [DecidableEq α]

/-- The step law of the simple random walk is the sphere sum of radius one divided by the degree
`2 |α|` of the Cayley tree. -/
theorem freeGroupStep_eq_smul_sphereSum_one :
    freeGroupStep α = (2 * Fintype.card α : ℝ)⁻¹ • sphereSum ℝ 1 := by
  simp [freeGroupStep, sphereSum_one_eq_sum_of, Finset.smul_sum]

/-- The step law of the simple random walk is `1 / (2 |α|)` on the elements of word length one,
the free generators and their inverses, and `0` elsewhere. -/
@[simp]
theorem coeff_freeGroupStep (g : FreeGroup α) :
    (freeGroupStep α).coeff g = if norm g = 1 then (2 * Fintype.card α : ℝ)⁻¹ else 0 := by
  rw [freeGroupStep_eq_smul_sphereSum_one, coeff_smul_apply, coeff_sphereSum]
  split_ifs <;> simp

omit [DecidableEq α] in
/-- **The simple random walk is symmetric.** For nonempty `α`, the coefficient function of
`freeGroupStep α` is a symmetric step measure: nonnegative, of total mass one, and invariant
under `g ↦ g⁻¹`. -/
theorem isSymmetricStep_freeGroupStep [Nonempty α] :
    IsSymmetricStep ⇑(freeGroupStep α).coeff := by
  classical
  refine ⟨fun g ↦ ?_, ?_, fun g ↦ by simp⟩
  · rw [coeff_freeGroupStep]
    split_ifs <;> positivity
  · have hd : (2 * Fintype.card α : ℝ) ≠ 0 := by
      have := Fintype.card_pos (α := α)
      positivity
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (f := ⇑(freeGroupStep α).coeff)
      (s := sphere 1)
      fun g hg ↦ by simp [mt mem_sphere.2 hg]
    have hc : ∀ g ∈ sphere 1, (freeGroupStep α).coeff g = (2 * Fintype.card α : ℝ)⁻¹ :=
      fun g hg ↦ by simp [mem_sphere.1 hg]
    rwa [sum_congr rfl hc, sum_const, card_sphere_one, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat, mul_inv_cancel₀ hd] at h

/-- **Return probabilities of the simple random walk.** `p_n = (A₁ⁿ)(1) / (2 |α|)ⁿ`, where the
coefficient of `A₁ⁿ` at `1` counts the closed walks of length `n` from `1` in the Cayley tree. -/
theorem returnProb_freeGroupStep (n : ℕ) :
    returnProb ⇑(freeGroupStep α).coeff n =
      (sphereSum (α := α) ℝ 1 ^ n).coeff 1 / (2 * Fintype.card α : ℝ) ^ n := by
  rw [MonoidAlgebra.returnProb_coeff, freeGroupStep_eq_smul_sphereSum_one, smul_pow,
    coeff_smul_apply, smul_eq_mul, inv_pow, inv_mul_eq_div]

end TauCeti
