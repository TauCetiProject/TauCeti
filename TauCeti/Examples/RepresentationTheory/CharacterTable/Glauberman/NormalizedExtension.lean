/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.NormalizedExtension

/-!
# Checks for Gallagher's normalized extension

These examples check the uniqueness of Gallagher's normalized extension,
`Representation.semidirectProduct_extension_det_eq_one_unique`, in two degenerate cases.

* `Γ = 1`, `V = F = ℚ`, `A = C₂ = Multiplicative (ZMod 2)`: the normalized extension of the
  trivial representation is trivial on `A`. The sign of `A`, `signRep`, also extends it, but has
  determinant `-1` at the generator, so it is not the normalized extension.
* `A = 1`: every extension of `ρ`, in particular the normalized one, is `x ↦ ρ x.left`.
-/

public section

open Module SemidirectProduct

namespace TauCeti.Examples.RepresentationTheory.NormalizedExtension

/-! ### `Γ = 1` and `A = C₂` over `ℚ` -/

/-- The sign character of `C₂ = Multiplicative (ZMod 2)`, as a representation on `ℚ`: the
generator acts by `-1`. -/
private def signHom : Multiplicative (ZMod 2) →* Module.End ℚ ℚ where
  toFun a := if a = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have key : a * b = 1 ↔ (a = 1 ↔ b = 1) := by revert a b; decide
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb, key]

/-- The sign of `A = C₂` as a representation of `1 ⋊ C₂` on `ℚ`. -/
def signRep (φ : Multiplicative (ZMod 2) →* MulAut Unit) :
    Representation ℚ (Unit ⋊[φ] Multiplicative (ZMod 2)) ℚ :=
  signHom.comp (rightHom)

/-- The sign representation extends the trivial representation of `Γ = 1`. -/
example (φ : Multiplicative (ZMod 2) →* MulAut Unit) (g : Unit) :
    signRep φ (inl g) = 1 := by
  simp [signRep, signHom]

/-- The sign representation has determinant `-1` at the generator of `C₂`. -/
example (φ : Multiplicative (ZMod 2) →* MulAut Unit) :
    (signRep φ (inr (Multiplicative.ofAdd 1))).det = -1 := by
  have h : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp [signRep, signHom, h]

/-- **The normalized extension over `Γ = 1` is trivial on `A = C₂`**: a representation of
`1 ⋊ C₂` on `ℚ` acting with determinant `1` on `C₂` is trivial, since `|C₂| = 2` is coprime to
`dim ℚ = 1` and the trivial representation is such an extension. -/
example (φ : Multiplicative (ZMod 2) →* MulAut Unit)
    (ρ' : Representation ℚ (Unit ⋊[φ] Multiplicative (ZMod 2)) ℚ)
    (hd : ∀ a, (ρ' (inr a)).det = 1) (a : Multiplicative (ZMod 2)) : ρ' (inr a) = 1 := by
  have hscalar : ∀ f : Module.End ℚ ℚ, (∀ g : Unit, Commute f ((1 : Representation ℚ Unit ℚ) g)) →
      ∃ c : ℚ, f = algebraMap ℚ (Module.End ℚ ℚ) c :=
    fun f _ ↦ ⟨f 1, LinearMap.ext_ring (by
      rw [Module.algebraMap_end_apply, smul_eq_mul, mul_one])⟩
  have hcop : (Nat.card (Multiplicative (ZMod 2))).Coprime (finrank ℚ ℚ) := by
    simp
  have := Representation.semidirectProduct_extension_det_eq_one_unique hscalar hcop
    (ρ₁ := ρ') (ρ₂ := 1)
    (fun g ↦ by rw [Subsingleton.elim g 1, map_one, map_one, MonoidHom.one_apply])
    (fun _ ↦ by simp) hd (fun _ ↦ by simp)
  simp [this]

/-! ### `A = 1` -/

/-- **For `A = 1` every extension is `x ↦ ρ x.left`**: `x = inl x.left * inr x.right` with
`inr x.right = 1`. -/
example {F Γ V : Type*} [Field F] [Group Γ] [AddCommGroup V] [Module F V]
    {φ : Unit →* MulAut Γ} (ρ : Representation F Γ V) (ρ' : Representation F (Γ ⋊[φ] Unit) V)
    (h : ∀ g, ρ' (inl g) = ρ g) (x : Γ ⋊[φ] Unit) : ρ' x = ρ x.left := by
  conv_lhs => rw [← inl_left_mul_inr_right x]
  rw [map_mul, Subsingleton.elim x.right 1, map_one, map_one, mul_one, h]

end TauCeti.Examples.RepresentationTheory.NormalizedExtension
