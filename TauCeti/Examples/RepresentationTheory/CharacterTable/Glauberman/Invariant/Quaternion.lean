/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.CharacterTable.Automorphism

/-!
# `C₃` permutes the nontrivial linear characters of `Q₈` cyclically

Let `S = C₃` act on `Q₈ = QuaternionGroup 2` through the automorphism `quaternionCycle`,
`i ↦ j ↦ k ↦ i`, as in `SL(2, 3)`. The checks of
`Examples/RepresentationTheory/CharacterTable/Glauberman/Invariant.lean` count the invariant
irreducible characters through Brauer's permutation lemma; here the action on the linear
characters is computed directly.

* `quaternionSign` is the linear character with kernel `⟨i⟩`, `1` on `a _` and `-1` on `xa _`.
* `quaternionLinearChar t = quaternionSign ∘ σ^t` for `t = 0, 1, 2` are three distinct nontrivial
  linear characters, and `χ ↦ χ ∘ σ` sends `quaternionLinearChar t` to
  `quaternionLinearChar (t + 1)`: `S` permutes them cyclically.
* Every linear character `Q₈ →* ℂˣ` is trivial or one of these three, so `S` fixes no nontrivial
  linear character, and fixes the trivial one.
-/

public section

open QuaternionGroup

namespace TauCeti.Examples.RepresentationTheory.InvariantQuaternionLinear

open Automorphism

/-- Every element of `Q₈` is `i^m j^n` with `m < 4` and `n < 2`, for `i = a 1` and `j = xa 0`. -/
theorem exists_eq_a_one_pow_mul_xa_zero_pow (g : QuaternionGroup 2) :
    ∃ m : Fin 4, ∃ n : Fin 2, g = a 1 ^ (m : ℕ) * xa 0 ^ (n : ℕ) := by
  revert g
  decide

/-- Two monoid homomorphisms from `Q₈` agreeing at `i = a 1` and `j = xa 0` are equal. -/
theorem monoidHom_ext {M : Type*} [Monoid M] {f g : QuaternionGroup 2 →* M}
    (h₁ : f (a 1) = g (a 1)) (h₂ : f (xa 0) = g (xa 0)) : f = g := by
  ext x
  obtain ⟨m, n, rfl⟩ := exists_eq_a_one_pow_mul_xa_zero_pow x
  rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, h₁, h₂]

/-- The **sign character of `Q₈` with kernel `⟨i⟩`**: `1` on `a _` and `-1` on `xa _`. -/
@[expose] def quaternionSign : QuaternionGroup 2 →* ℤˣ where
  toFun
    | a _ => 1
    | xa _ => -1
  map_one' := rfl
  map_mul' := by decide

/-- The three nontrivial linear characters of `Q₈`: `quaternionSign ∘ σ^t` for the automorphism
`σ = quaternionCycle`. -/
@[expose] def quaternionLinearChar (t : ZMod 3) : QuaternionGroup 2 →* ℤˣ :=
  quaternionSign.comp (quaternionCycle ^ t.val).toMonoidHom

/-- `quaternionLinearChar t` is `quaternionSign ∘ σ^t`. -/
theorem quaternionLinearChar_apply (t : ZMod 3) (g : QuaternionGroup 2) :
    quaternionLinearChar t g = quaternionSign ((quaternionCycle ^ t.val) g) :=
  rfl

/-- **`S = ⟨σ⟩` permutes the nontrivial linear characters cyclically**: `χ ↦ χ ∘ σ` sends
`quaternionLinearChar t` to `quaternionLinearChar (t + 1)`. -/
theorem quaternionLinearChar_comp_quaternionCycle (t : ZMod 3) :
    (quaternionLinearChar t).comp quaternionCycle.toMonoidHom = quaternionLinearChar (t + 1) := by
  refine monoidHom_ext ?_ ?_ <;>
  · revert t
    decide

/-- The three linear characters `quaternionLinearChar t` are pairwise distinct. -/
theorem quaternionLinearChar_injective : Function.Injective quaternionLinearChar := by
  have key : ∀ s t : ZMod 3, quaternionLinearChar s (a 1) = quaternionLinearChar t (a 1) →
      quaternionLinearChar s (xa 0) = quaternionLinearChar t (xa 0) → s = t := by
    decide
  exact fun s t h ↦ key s t (DFunLike.congr_fun h (a 1)) (DFunLike.congr_fun h (xa 0))

/-- The linear characters `quaternionLinearChar t` are nontrivial. -/
theorem quaternionLinearChar_ne_one (t : ZMod 3) : quaternionLinearChar t ≠ 1 := by
  have key : ∀ t : ZMod 3,
      quaternionLinearChar t (a 1) ≠ 1 ∨ quaternionLinearChar t (xa 0) ≠ 1 := by
    decide
  intro h
  rcases key t with h' | h'
  · exact h' (by rw [h, MonoidHom.one_apply])
  · exact h' (by rw [h, MonoidHom.one_apply])

/-- The complex linear character attached to a `ℤˣ`-valued one. -/
abbrev toComplex (χ : QuaternionGroup 2 →* ℤˣ) : QuaternionGroup 2 →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp χ

/-- **Every linear character of `Q₈` over `ℂ` is trivial or one of `quaternionLinearChar t`.** Its
values `x = χ(i)` and `y = χ(j)` satisfy `x² = y² = χ(-1) = 1`, as `-1` is the commutator of `i`
and `j`, and each of the four sign patterns is realised. -/
theorem eq_one_or_exists_eq_quaternionLinearChar (χ : QuaternionGroup 2 →* ℂˣ) :
    χ = 1 ∨ ∃ t, χ = toComplex (quaternionLinearChar t) := by
  have hsq (g : QuaternionGroup 2) (hg : g ^ 2 = a 2) : χ g = 1 ∨ χ g = -1 := by
    have h2 : χ (a 2) = 1 := by
      rw [show (a 2 : QuaternionGroup 2) = a 1 * xa 0 * (a 1)⁻¹ * (xa 0)⁻¹ by decide]
      simp only [map_mul, map_inv]
      rw [mul_comm (χ (a 1)), mul_assoc, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
    have h' : (χ g : ℂ) * χ g = 1 := by rw [← Units.val_mul, ← map_mul, ← sq, hg, h2, Units.val_one]
    rcases mul_self_eq_one_iff.1 h' with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext (by rw [h, Units.val_neg, Units.val_one]))
  have hval (g : QuaternionGroup 2) (t : ZMod 3) (h : quaternionLinearChar t g = 1) :
      toComplex (quaternionLinearChar t) g = 1 := by
    simp [toComplex, h]
  have hval' (g : QuaternionGroup 2) (t : ZMod 3) (h : quaternionLinearChar t g = -1) :
      toComplex (quaternionLinearChar t) g = -1 := by
    ext
    simp [toComplex, h]
  rcases hsq (a 1) (by decide) with hx | hx <;> rcases hsq (xa 0) (by decide) with hy | hy
  · exact Or.inl (monoidHom_ext (by rw [hx, MonoidHom.one_apply]) (by rw [hy, MonoidHom.one_apply]))
  · exact Or.inr ⟨0, monoidHom_ext (hx.trans (hval _ _ (by decide)).symm)
      (hy.trans (hval' _ _ (by decide)).symm)⟩
  · exact Or.inr ⟨2, monoidHom_ext (hx.trans (hval' _ _ (by decide)).symm)
      (hy.trans (hval _ _ (by decide)).symm)⟩
  · exact Or.inr ⟨1, monoidHom_ext (hx.trans (hval' _ _ (by decide)).symm)
      (hy.trans (hval' _ _ (by decide)).symm)⟩

/-- **`S` fixes no nontrivial linear character of `Q₈`**, and fixes the trivial one. -/
example (χ : QuaternionGroup 2 →* ℂˣ) : χ.comp quaternionCycle.toMonoidHom = χ ↔ χ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases eq_one_or_exists_eq_quaternionLinearChar χ with h1 | ⟨t, rfl⟩
  · exact h1
  · have : toComplex (quaternionLinearChar (t + 1)) = toComplex (quaternionLinearChar t) := by
      rw [← quaternionLinearChar_comp_quaternionCycle, ← h, MonoidHom.comp_assoc]
    have hinj : quaternionLinearChar (t + 1) = quaternionLinearChar t := by
      ext g
      have := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (DFunLike.congr_fun this g)
      simpa [toComplex] using this
    have key : ∀ t : ZMod 3, t + 1 ≠ t := by decide
    exact absurd (quaternionLinearChar_injective hinj) (key t)

end TauCeti.Examples.RepresentationTheory.InvariantQuaternionLinear
