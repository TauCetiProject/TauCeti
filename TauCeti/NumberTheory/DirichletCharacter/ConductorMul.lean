/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Conductors of products of Dirichlet characters of different levels

For Dirichlet characters `χ` modulo `n` and `ψ` modulo `m`, Mathlib's `DirichletCharacter.mul`
is their product `χψ` at the common modulus `lcm(n, m)`, and
`DirichletCharacter.conductor_mul_dvd_lcm_conductor` bounds the conductor of a product at one
level. Since `χ` is `χψ · ψ⁻¹` at the common modulus, the conductor of `χ` divides the lcm of the
conductors of `χψ` and `ψ`. So at a level `L` divisible by `m²`, the conditions `m · cond(χ) ∣ L`
and `m · cond(χψ) ∣ L` agree: the two forms in which the level of the twist of a modular form of
nebentypus `χ` by `ψ` can be written (Atkin–Li).

## Main results

* `DirichletCharacter.conductor_dvd_lcm_conductor_mul`: `cond(χ) ∣ lcm(cond(χψ), cond(ψ))`.
* `DirichletCharacter.mul_conductor_dvd_iff_mul_conductor_mul_dvd`: for `m² ∣ L`,
  `m · cond(χ) ∣ L` if and only if `m · cond(χψ) ∣ L`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978), Theorem 3.1.
-/

public section

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {n m : ℕ}

/-- **The conductor of a factor of a product.** The conductor of `χ` divides the lcm of the
conductors of the product `χψ` at the common modulus (`DirichletCharacter.mul`) and of `ψ`, since
there `χ = χψ · ψ⁻¹`. -/
theorem conductor_dvd_lcm_conductor_mul (χ : DirichletCharacter R n)
    (ψ : DirichletCharacter R m) : χ.conductor ∣ (χ.mul ψ).conductor.lcm ψ.conductor := by
  obtain rfl | _ := eq_zero_or_neZero n
  · simp [conductor_eq_zero_iff_level_eq_zero.mpr]
  obtain rfl | _ := eq_zero_or_neZero m
  · simp [conductor_eq_zero_iff_level_eq_zero.mpr]
  have : NeZero (n.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne n) (NeZero.ne m)⟩
  have h := conductor_mul_dvd_lcm_conductor (χ.mul ψ) (changeLevel (n.dvd_lcm_right m) ψ)⁻¹
  rwa [DirichletCharacter.mul, mul_inv_cancel_right, conductor_changeLevel, conductor_inv,
    conductor_changeLevel] at h

/-- **The two forms of the level of Atkin–Li agree.** At a level `L` divisible by `m²`,
`m · cond(χ) ∣ L` if and only if `m · cond(χψ) ∣ L`, with `χψ` the product at the common modulus:
`χ` and `χψ` differ by `ψ`, whose conductor divides `m`. -/
theorem mul_conductor_dvd_iff_mul_conductor_mul_dvd (χ : DirichletCharacter R n)
    (ψ : DirichletCharacter R m) {L : ℕ} (hL : m * m ∣ L) :
    m * χ.conductor ∣ L ↔ m * (χ.mul ψ).conductor ∣ L := by
  obtain rfl | _ := eq_zero_or_neZero n
  · simp [conductor_eq_zero_iff_level_eq_zero.mpr]
  obtain rfl | _ := eq_zero_or_neZero m
  · simp
  -- `a ∣ lcm(b, cond(ψ))` and `m b ∣ L` give `m a ∣ lcm(m b, m²) ∣ L`, as `cond(ψ) ∣ m`
  have key {a b : ℕ} (h : a ∣ b.lcm ψ.conductor) (hb : m * b ∣ L) : m * a ∣ L := by
    refine (mul_dvd_mul_left m (h.trans (Nat.lcm_dvd (Nat.dvd_lcm_left b m)
      (ψ.conductor_dvd_level.trans (Nat.dvd_lcm_right b m))))).trans ?_
    rw [← Nat.lcm_mul_left]
    exact Nat.lcm_dvd hb hL
  have : NeZero (n.lcm m) := ⟨Nat.lcm_ne_zero (NeZero.ne n) (NeZero.ne m)⟩
  refine ⟨key ?_, key (conductor_dvd_lcm_conductor_mul χ ψ)⟩
  have h := conductor_mul_dvd_lcm_conductor (changeLevel (n.dvd_lcm_left m) χ)
    (changeLevel (n.dvd_lcm_right m) ψ)
  rwa [conductor_changeLevel, conductor_changeLevel] at h

end DirichletCharacter
