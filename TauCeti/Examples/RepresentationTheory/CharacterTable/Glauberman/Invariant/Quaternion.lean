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

/-- Two monoid homomorphisms from `Q₈` agreeing at `i = a 1` and `j = xa 0` are equal. -/
private theorem monoidHom_ext {M : Type*} [Monoid M] {f g : QuaternionGroup 2 →* M}
    (h₁ : f (a 1) = g (a 1)) (h₂ : f (xa 0) = g (xa 0)) : f = g := by
  ext x
  -- Every element of `Q₈` is `i^m j^n` with `m < 4` and `n < 2`.
  obtain ⟨m, n, rfl⟩ : ∃ m : Fin 4, ∃ n : Fin 2, x = a 1 ^ (m : ℕ) * xa 0 ^ (n : ℕ) := by
    revert x
    decide
  simp only [map_mul, map_pow, h₁, h₂]

/-- The **sign character of `Q₈` with kernel `⟨i⟩`**: `1` on `a _` and `-1` on `xa _`, the
homomorphism `TauCeti.quaternionHom` for `r = 1` and `s = -1` in `ℤˣ`. -/
def quaternionSign : QuaternionGroup 2 →* ℤˣ :=
  quaternionHom (n := 2) (r := (1 : ℤˣ)) (s := -1) (by decide) (by decide)

/-- `quaternionSign` is `1` on the rotations `a i`. -/
@[simp]
theorem quaternionSign_a (i : ZMod (2 * 2)) : quaternionSign (a i) = 1 := by
  simp [quaternionSign]

/-- `quaternionSign` is `-1` on the elements `xa i`. -/
@[simp]
theorem quaternionSign_xa (i : ZMod (2 * 2)) : quaternionSign (xa i) = -1 := by
  simp [quaternionSign]

/-- `quaternionSign` as a decidable case split, for the finite checks below. -/
private theorem quaternionSign_eq_ite (g : QuaternionGroup 2) :
    quaternionSign g = if ∃ i, g = a i then 1 else -1 := by
  cases g <;> simp

/-- The three nontrivial linear characters of `Q₈`: `quaternionSign ∘ σ^t` for the automorphism
`σ = quaternionCycle`. -/
def quaternionLinearChar (t : ZMod 3) : QuaternionGroup 2 →* ℤˣ :=
  quaternionSign.comp (quaternionCycle ^ t.val).toMonoidHom

/-- `quaternionLinearChar t` is `quaternionSign ∘ σ^t`. -/
theorem quaternionLinearChar_apply (t : ZMod 3) (g : QuaternionGroup 2) :
    quaternionLinearChar t g = quaternionSign ((quaternionCycle ^ t.val) g) :=
  (rfl)

/-- `quaternionLinearChar t` takes the value `1` at `i = a 1` exactly when `t = 0`. -/
theorem quaternionLinearChar_apply_a_one (t : ZMod 3) :
    quaternionLinearChar t (a 1) = if t = 0 then 1 else -1 := by
  revert t
  simp only [quaternionLinearChar_apply, quaternionSign_eq_ite]
  decide

/-- `quaternionLinearChar t` takes the value `1` at `j = xa 0` exactly when `t = 2`. -/
theorem quaternionLinearChar_apply_xa_zero (t : ZMod 3) :
    quaternionLinearChar t (xa 0) = if t = 2 then 1 else -1 := by
  revert t
  simp only [quaternionLinearChar_apply, quaternionSign_eq_ite]
  decide

/-- **`S = ⟨σ⟩` permutes the nontrivial linear characters cyclically**: `χ ↦ χ ∘ σ` sends
`quaternionLinearChar t` to `quaternionLinearChar (t + 1)`. -/
theorem quaternionLinearChar_comp_quaternionCycle (t : ZMod 3) :
    (quaternionLinearChar t).comp quaternionCycle.toMonoidHom = quaternionLinearChar (t + 1) := by
  refine monoidHom_ext ?_ ?_ <;>
  · revert t
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, quaternionLinearChar_apply,
      quaternionSign_eq_ite]
    decide

/-- The three linear characters `quaternionLinearChar t` are pairwise distinct. -/
theorem quaternionLinearChar_injective : Function.Injective quaternionLinearChar := by
  have key : ∀ s t : ZMod 3, quaternionLinearChar s (a 1) = quaternionLinearChar t (a 1) →
      quaternionLinearChar s (xa 0) = quaternionLinearChar t (xa 0) → s = t := by
    simp only [quaternionLinearChar_apply_a_one, quaternionLinearChar_apply_xa_zero]
    decide
  exact fun s t h ↦ key s t (DFunLike.congr_fun h (a 1)) (DFunLike.congr_fun h (xa 0))

/-- The linear characters `quaternionLinearChar t` are nontrivial. -/
theorem quaternionLinearChar_ne_one (t : ZMod 3) : quaternionLinearChar t ≠ 1 := by
  have key : ∀ t : ZMod 3,
      quaternionLinearChar t (a 1) ≠ 1 ∨ quaternionLinearChar t (xa 0) ≠ 1 := by
    simp only [quaternionLinearChar_apply_a_one, quaternionLinearChar_apply_xa_zero]
    decide
  intro h
  rcases key t with h' | h' <;> exact h' (by rw [h, MonoidHom.one_apply])

/-- The complex linear character attached to a `ℤˣ`-valued one. -/
def toComplex (χ : QuaternionGroup 2 →* ℤˣ) : QuaternionGroup 2 →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp χ

/-- The values of `toComplex χ` are the integer values of `χ`, cast to `ℂ`. -/
@[simp]
theorem toComplex_apply (χ : QuaternionGroup 2 →* ℤˣ) (g : QuaternionGroup 2) :
    (toComplex χ g : ℂ) = ((χ g : ℤ) : ℂ) :=
  (rfl)

/-- `toComplex` commutes with precomposition. -/
theorem toComplex_comp (χ : QuaternionGroup 2 →* ℤˣ) (f : QuaternionGroup 2 →* QuaternionGroup 2) :
    toComplex (χ.comp f) = (toComplex χ).comp f :=
  (rfl)

/-- Distinct `ℤˣ`-valued characters give distinct complex characters. -/
theorem toComplex_injective : Function.Injective toComplex := fun _ _ h ↦
  (MonoidHom.cancel_left (Units.map_injective (Int.cast_injective (α := ℂ)))).1 h

/-- **Every linear character of `Q₈` over `ℂ` is trivial or one of `quaternionLinearChar t`**.
Together with `quaternionLinearChar_injective`, `quaternionLinearChar_ne_one` and
`toComplex_injective`, `Q₈` has exactly four linear characters over `ℂ`. -/
theorem eq_one_or_exists_eq_quaternionLinearChar (χ : QuaternionGroup 2 →* ℂˣ) :
    χ = 1 ∨ ∃ t, χ = toComplex (quaternionLinearChar t) := by
  -- The values `x = χ(i)` and `y = χ(j)` satisfy `x² = y² = χ(-1) = 1`, as `-1` is the
  -- commutator of `i` and `j`; each of the four sign patterns is realised.
  have hsq (g : QuaternionGroup 2) (hg : g ^ 2 = a 2) : χ g = 1 ∨ χ g = -1 := by
    have h2 : χ (a 2) = 1 := by
      rw [show (a 2 : QuaternionGroup 2) = a 1 * xa 0 * (a 1)⁻¹ * (xa 0)⁻¹ by decide]
      simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    have h' : χ g ^ 2 = 1 := by rw [← map_pow, hg, h2]
    rcases mul_self_eq_one_iff.1 (by simpa [sq, Units.ext_iff] using h') with h | h <;>
      [left; right] <;> simpa using h
  have hext (t : ZMod 3) (h₁ : χ (a 1) = if t = 0 then 1 else -1)
      (h₂ : χ (xa 0) = if t = 2 then 1 else -1) : χ = toComplex (quaternionLinearChar t) :=
    monoidHom_ext (Units.ext <| by
        rw [h₁, toComplex_apply, quaternionLinearChar_apply_a_one]; split_ifs <;> simp)
      (Units.ext <| by
        rw [h₂, toComplex_apply, quaternionLinearChar_apply_xa_zero]; split_ifs <;> simp)
  rcases hsq (a 1) (by decide) with hx | hx <;> rcases hsq (xa 0) (by decide) with hy | hy
  · exact Or.inl (monoidHom_ext (by rw [hx, MonoidHom.one_apply]) (by rw [hy, MonoidHom.one_apply]))
  · exact Or.inr ⟨0, hext 0 (by simp [hx]) (by simp +decide [hy])⟩
  · exact Or.inr ⟨2, hext 2 (by simp +decide [hx]) (by simp [hy])⟩
  · exact Or.inr ⟨1, hext 1 (by simp +decide [hx]) (by simp +decide [hy])⟩

/-- **`S` fixes no nontrivial linear character of `Q₈`**, and fixes the trivial one. -/
example (χ : QuaternionGroup 2 →* ℂˣ) : χ.comp quaternionCycle.toMonoidHom = χ ↔ χ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases eq_one_or_exists_eq_quaternionLinearChar χ with h1 | ⟨t, rfl⟩
  · exact h1
  · have : toComplex (quaternionLinearChar (t + 1)) = toComplex (quaternionLinearChar t) := by
      rw [← quaternionLinearChar_comp_quaternionCycle, toComplex_comp, h]
    have key : ∀ t : ZMod 3, t + 1 ≠ t := by decide
    exact absurd (quaternionLinearChar_injective (toComplex_injective this)) (key t)

end TauCeti.Examples.RepresentationTheory.InvariantQuaternionLinear
