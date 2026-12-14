/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Affine.CycleType
import Mathlib.Algebra.CharP.CharAndCard
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import Mathlib.Tactic.Ring

/-!
# Separating affine monodromies by a power of a translation

Over a field of prime order, consider two pairs of translations `(x, a)` and `(y, b)`.
Write their displacements as `X, A, Y, B`. If `A ≠ 0` and `X B ≠ Y A`, there is an
exponent `m` between zero and the field order minus one such that `x * a ^ m` is the
identity and `y * b ^ m` acts by a single full cycle. The exponent represents `-X / A`.

This is the affine calculation in Lawrence and Venkatesh, Lemma 8.8. For two distinct
linear parts there is a strictly positive exponent that works for every pair of translations
with the second one nontrivial. The exponent depends only on the first linear part and
the step of the twist. In particular either sign of the twist is allowed.
-/

public section

open SemidirectProduct Multiplicative

namespace TauCeti.AffineGroup

section Ring

variable {F : Type*} [Ring F] {x a : AffineGroup F}

/-- An integral power of a translation multiplies its displacement by the exponent. -/
theorem zpow_translation (ha : a.right = 1) (s : ℤ) :
    a ^ s = inl (ofAdd ((s : F) * a.left.toAdd)) := by
  have he : inl a.left = a := by
    simpa only [ha, map_one, mul_one] using inl_left_mul_inr_right a
  rw [← zsmul_eq_mul, ← toAdd_zpow, ofAdd_toAdd, map_zpow, he]

/-- Composing a translation with a power of another adds the corresponding multiple
of its displacement. -/
theorem mul_pow_translation (hx : x.right = 1) (ha : a.right = 1) (m : ℕ) :
    x * a ^ m = inl (ofAdd (x.left.toAdd + (m : F) * a.left.toAdd)) := by
  rw [← zpow_natCast, zpow_translation ha, Int.cast_natCast]
  ext <;> simp [hx]

/-- Conjugating a translation and composing with a power of its `s`-th power multiplies
its displacement by the sum of the linear part and `m * s`. -/
theorem conj_mul_pow_translation (g : AffineGroup F) (ha : a.right = 1) (s : ℤ) (m : ℕ) :
    g * a * g⁻¹ * (a ^ s) ^ m =
      inl (ofAdd (((g.right : F) + (m : F) * (s : F)) * a.left.toAdd)) := by
  have hc : g * a * g⁻¹ = inl (ofAdd ((g.right : F) * a.left.toAdd)) := by
    rw [mul_inv_eq_iff_eq_mul]
    ext
    · apply toAdd.injective
      simp [add_comm]
    · simp [ha]
  rw [hc, mul_pow_translation (right_inl _) (by rw [zpow_translation ha, right_inl]),
    zpow_translation ha, left_inl, left_inl, toAdd_ofAdd, toAdd_ofAdd, add_mul, mul_assoc]

end Ring

section Field

variable {F : Type*} [Field F] [Fintype F]

private theorem exists_lt_add_mul_eq_zero (hp : (Fintype.card F).Prime) (x : F)
    {a : F} (ha : a ≠ 0) : ∃ m < Fintype.card F, x + (m : F) * a = 0 := by
  let : Fact (Fintype.card F).Prime := ⟨hp⟩
  let : CharP F (Fintype.card F) := charP_of_card_eq_prime rfl
  obtain ⟨m, hlt, hm⟩ := FiniteField.exists_natCast_eq_of_pow_eq_self hp.ne_zero
    (_root_.FiniteField.pow_card (-x / a))
  exact ⟨m, hlt, by rw [hm, div_mul_cancel₀ _ ha, add_neg_cancel]⟩

/-- One positive exponent subtracts the prescribed unit `c` from the coefficient
of the translation, simultaneously for every affine map and every translation. -/
theorem exists_conj_mul_pow_eq_inl_sub (hp : (Fintype.card F).Prime) (c : Fˣ)
    {s : ℤ} (hs : (s : F) ≠ 0) :
    ∃ m ∈ Set.Ioo 0 (Fintype.card F), ∀ g a : AffineGroup F, a.right = 1 →
      g * a * g⁻¹ * (a ^ s) ^ m = inl (ofAdd (((g.right : F) - (c : F)) * a.left.toAdd)) := by
  obtain ⟨m, hlt, hm⟩ := exists_lt_add_mul_eq_zero hp (c : F) hs
  have hpos : 0 < m := Nat.pos_of_ne_zero fun he ↦ by simp [he] at hm
  refine ⟨m, ⟨hpos, hlt⟩, fun g a ha ↦ ?_⟩
  rw [conj_mul_pow_translation g ha, eq_neg_of_add_eq_zero_right hm, sub_eq_add_neg]

variable [DecidableEq F]

/-- Two pairs of translations with nonproportional displacement vectors are separated
by a bounded power. The second twisting translation may be the identity. -/
theorem exists_mul_pow_eq_one_and_fullCycleType (hp : (Fintype.card F).Prime)
    {x a y b : AffineGroup F} (hx : x.right = 1) (ha : a.right = 1)
    (hy : y.right = 1) (hb : b.right = 1) (ha₀ : a.left.toAdd ≠ 0)
    (hne : x.left.toAdd * b.left.toAdd ≠ y.left.toAdd * a.left.toAdd) :
    ∃ m < Fintype.card F, x * a ^ m = 1 ∧
      (MulAction.toPerm (y * b ^ m) : Equiv.Perm F).fullCycleType = {Fintype.card F} := by
  obtain ⟨m, hlt, hzero⟩ := exists_lt_add_mul_eq_zero hp x.left.toAdd ha₀
  have hnonzero : y.left.toAdd + (m : F) * b.left.toAdd ≠ 0 := by
    intro he
    apply hne
    rw [eq_neg_of_add_eq_zero_left hzero, eq_neg_of_add_eq_zero_left he]
    ring
  refine ⟨m, hlt, ?_, ?_⟩
  · rw [mul_pow_translation hx ha, hzero, ofAdd_zero, map_one]
  · rw [mul_pow_translation hy hb]
    apply fullCycleType_translation _ hp (right_inl _)
    rwa [left_inl, Ne, ← toAdd_eq_zero, toAdd_ofAdd]

/-- Distinct linear parts are detected by the conjugate of a translation followed by
a bounded positive power of that translation. The first translation may be trivial, and
any step `s` nonzero in the field works, including both choices of sign. -/
theorem exists_conj_mul_pow_eq_one_and_fullCycleType (hp : (Fintype.card F).Prime)
    {g h a b : AffineGroup F} (hne : g.right ≠ h.right)
    (ha : a.right = 1) (hb : b.right = 1) (hb₀ : b.left.toAdd ≠ 0)
    {s : ℤ} (hs : (s : F) ≠ 0) :
    ∃ m ∈ Set.Ioo 0 (Fintype.card F), g * a * g⁻¹ * (a ^ s) ^ m = 1 ∧
      (MulAction.toPerm (h * b * h⁻¹ * (b ^ s) ^ m) : Equiv.Perm F).fullCycleType =
        {Fintype.card F} := by
  obtain ⟨m, hm, he⟩ := exists_conj_mul_pow_eq_inl_sub hp g.right hs
  refine ⟨m, hm, ?_, ?_⟩
  · rw [he g a ha, sub_self, zero_mul, ofAdd_zero, map_one]
  · rw [he h b hb]
    apply fullCycleType_translation _ hp (right_inl _)
    rw [left_inl, Ne, ← toAdd_eq_zero, toAdd_ofAdd]
    exact mul_ne_zero (sub_ne_zero.mpr (fun hh ↦ hne (Units.ext hh.symm))) hb₀

/-- The same exponent separates both monodromy homomorphisms on every conjugate of
the word. Thus the calculation is independent of the chosen base path of a free loop.
This is the affine part of Lawrence and Venkatesh, Lemma 8.8, case 3. -/
theorem exists_isConj_eq_one_and_fullCycleType_of_right_ne {Γ : Type*} [Group Γ]
    (hp : (Fintype.card F).Prime) (φ ψ : Γ →* AffineGroup F) {g d : Γ}
    (hne : (φ g).right ≠ (ψ g).right) (hφ : (φ d).right = 1)
    (hψ : (ψ d).right = 1) (hψ₀ : (ψ d).left.toAdd ≠ 0) {s : ℤ} (hs : (s : F) ≠ 0) :
    ∃ m ∈ Set.Ioo 0 (Fintype.card F), ∀ x, IsConj (g * d * g⁻¹ * (d ^ s) ^ m) x →
      φ x = 1 ∧ (MulAction.toPerm (ψ x) : Equiv.Perm F).fullCycleType = {Fintype.card F} := by
  obtain ⟨m, hm, he, hc⟩ :=
    exists_conj_mul_pow_eq_one_and_fullCycleType hp hne hφ hψ hψ₀ hs
  refine ⟨m, hm, fun x hx ↦ ?_⟩
  have h₁ := φ.map_isConj hx
  have h₂ := ψ.map_isConj hx
  simp only [map_mul, map_inv, map_pow, map_zpow, he, isConj_one_right] at h₁ h₂
  have ht := Equiv.Perm.fullCycleType_eq_of_isConj
    ((MulAction.toPermHom (AffineGroup F) F).map_isConj h₂)
  rw [MulAction.toPermHom_apply, MulAction.toPermHom_apply, hc] at ht
  exact ⟨h₁, ht.symm⟩

end Field

end TauCeti.AffineGroup
