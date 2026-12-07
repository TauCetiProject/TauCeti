/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.AffineRoot
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic

/-!
# Reflections in affine root walls

In displacement coordinates, `AffineRoot.reflection` for a valued affine root `α`
is `P.affineCoreflection α.gradient (-α.constant)`, using `RootPairing.affineCoreflection`.
Its linear part is the gradient's `RootPairing.coreflection` by `AffineRoot.reflection_linear`.
`AffineRoot.reflection_apply` gives its translation formula.
`AffineRoot.eval_reflection` gives negation of the root value, and
`AffineRoot.reflection_involutive` and `AffineRoot.reflection_ne_one` show that the reflection
is a nonidentity involution; `AffineRoot.reflection_reflection` and
`AffineRoot.reflection_symm` give pointwise and inverse simplification rules.
`AffineRoot.reflection_mul_self` and `AffineRoot.inv_reflection` express the same laws
in the affine automorphism group. `AffineRoot.reflection_eq_self_iff` identifies the fixed wall.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972),
  6.2.10(ii).
-/

public section

namespace TauCeti.BruhatTits.AffineRoot

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {G : Type*} [Group G] {P : RootPairing ι ℝ M N} {D : RootDatum P G} {φ : Valuation D}

/-- Reflection in the wall of a valued affine root, obtained by transporting
`RootPairing.affineCoreflection` from displacement coordinates to the apartment.
See Bruhat–Tits I, 6.2.10(ii). -/
noncomputable def reflection (α : AffineRoot φ) : Apartment φ ≃ᵃ[ℝ] Apartment φ :=
  let e := AffineEquiv.vaddConst ℝ (Apartment.base φ)
  e.symm.trans ((P.affineCoreflection α.gradient (-α.constant)).trans e)

private theorem displacement_reflection (α : AffineRoot φ) (x : Apartment φ) :
    (α.reflection x).displacement =
      P.affineCoreflection α.gradient (-α.constant) x.displacement := by
  simp only [reflection, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
    AffineEquiv.vaddConst_symm_apply, Apartment.vsub_base, Apartment.displacement_vadd,
    Apartment.displacement_base, add_zero]

/-- The reflection translates `x` by the gradient coroot scaled by `-α.eval x`. -/
@[simp]
theorem reflection_apply (α : AffineRoot φ) (x : Apartment φ) :
    α.reflection x = (-α.eval x • P.coroot α.gradient) +ᵥ x := by
  apply Apartment.ext
  simp only [displacement_reflection, Apartment.displacement_vadd,
    RootPairing.affineCoreflection_apply_eq_sub, eval_def, sub_eq_add_neg, neg_neg, neg_smul]
  abel

/-- The linear part of the wall reflection is the coreflection of the gradient. -/
@[simp]
theorem reflection_linear (α : AffineRoot φ) : α.reflection.linear = P.coreflection α.gradient := by
  apply LinearEquiv.ext
  intro v
  have h := α.reflection.toAffineMap.linear_apply_vsub (v +ᵥ Apartment.base φ) (Apartment.base φ)
  have h' := (P.affineCoreflection α.gradient (-α.constant)).toAffineMap.linear_apply_vsub v 0
  simp only [AffineEquiv.linear_toAffineMap, LinearEquiv.coe_toLinearMap, vadd_vsub,
    AffineEquiv.coe_toAffineMap, Apartment.vsub_def, displacement_reflection,
    Apartment.displacement_vadd, Apartment.displacement_base, add_zero] at h
  simp only [AffineEquiv.linear_toAffineMap, LinearEquiv.coe_toLinearMap, vsub_eq_sub, sub_zero,
    AffineEquiv.coe_toAffineMap, RootPairing.linear_affineCoreflection] at h'
  exact h.trans h'.symm

-- These pointwise laws take precedence over expanding `reflection_apply`.
/-- Evaluating `α` at a reflected point negates its value. -/
@[simp↓]
theorem eval_reflection (α : AffineRoot φ) (x : Apartment φ) :
    α.eval (α.reflection x) = -α.eval x := by
  simp only [eval_def, displacement_reflection, RootPairing.root'_affineCoreflection_self]
  ring

/-- Reflecting twice in the same affine root wall gives back `x`. -/
@[simp↓]
theorem reflection_reflection (α : AffineRoot φ) (x : Apartment φ) :
    α.reflection (α.reflection x) = x := by
  apply Apartment.ext
  simp only [displacement_reflection, RootPairing.affineCoreflection_affineCoreflection]

/-- As a function on the apartment, `α.reflection` is involutive. -/
theorem reflection_involutive (α : AffineRoot φ) : Function.Involutive α.reflection :=
  α.reflection_reflection

/-- Reflection in an affine root wall is not the identity affine automorphism. -/
theorem reflection_ne_one (α : AffineRoot φ) : α.reflection ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := α.eval_surjective 1
  have hneg := α.eval_reflection x
  rw [h, AffineEquiv.coe_one, id_eq, hx] at hneg
  norm_num at hneg

/-- The inverse of `α.reflection` is the same reflection. -/
@[simp]
theorem reflection_symm (α : AffineRoot φ) : α.reflection.symm = α.reflection := by
  exact AffineEquiv.ext fun x => by rw [AffineEquiv.symm_apply_eq, reflection_reflection]

/-- The square of the wall reflection is the identity affine automorphism. -/
@[simp]
theorem reflection_mul_self (α : AffineRoot φ) : α.reflection * α.reflection = 1 := by
  ext x
  simp only [AffineEquiv.coe_mul, Function.comp_apply, reflection_reflection,
    AffineEquiv.coe_one, id_eq]

/-- The inverse in the affine automorphism group is the same wall reflection. -/
@[simp]
theorem inv_reflection (α : AffineRoot φ) : α.reflection⁻¹ = α.reflection :=
  inv_eq_of_mul_eq_one_right α.reflection_mul_self

/-- The reflection fixes `x` exactly when `x` belongs to `α.wall`. -/
@[simp↓]
theorem reflection_eq_self_iff (α : AffineRoot φ) (x : Apartment φ) :
    α.reflection x = x ↔ x ∈ α.wall := by
  simp only [Apartment.ext_iff, displacement_reflection,
    RootPairing.affineCoreflection_apply_eq_self_iff, mem_wall_iff, eval_def,
    eq_neg_iff_add_eq_zero]

end TauCeti.BruhatTits.AffineRoot
