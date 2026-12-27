/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Algebra.Star.StarProjection
import TauCeti.Algebra.Group.Idempotent

/-!
# Restricting star multiplicative equivalences to projections

A star multiplicative equivalence induces a bijection of star projections. This restriction
respects identity, inverse, and composition.
A star anti-isomorphism induces the same transport by using the multiplicative opposite.
-/

public section

namespace TauCeti

variable {A B C : Type*} [Mul A] [Star A] [Mul B] [Star B] [Mul C] [Star C]

section EquivLike

variable {F : Type*} [EquivLike F A B] [MulEquivClass F A B] [StarHomClass F A B]

/-- Restrict a star multiplicative equivalence to the star projections. -/
def starProjectionCongr (e : F) :
    {p : A // IsStarProjection p} ≃ {q : B // IsStarProjection q} :=
  (e : A ≃ B).subtypeEquiv fun p ↦ by
    simp only [EquivLike.coe_coe, isStarProjection_iff,
      IsIdempotentElem.map_iff (f := e) (EquivLike.injective e), isSelfAdjoint_iff,
      ← map_star e, (EquivLike.injective e).eq_iff]

/-- The restriction acts by the original equivalence on the underlying elements. -/
@[simp]
theorem starProjectionCongr_apply (e : F) (p : {p : A // IsStarProjection p}) :
    (starProjectionCongr e p).val = e p.val := by
  simp [starProjectionCongr]

end EquivLike

/-- Restricting the identity gives the identity on projections. -/
@[simp]
theorem starProjectionCongr_refl : starProjectionCongr (StarMulEquiv.refl A) = .refl _ :=
  Equiv.ext fun p ↦ Subtype.ext (by
    simp only [starProjectionCongr_apply, StarMulEquiv.coe_refl, Equiv.refl_apply, id_eq])

/-- Restriction commutes with composition of star multiplicative equivalences. -/
@[simp]
theorem starProjectionCongr_trans (e : A ≃⋆* B) (f : B ≃⋆* C) :
    starProjectionCongr (e.trans f) = (starProjectionCongr e).trans (starProjectionCongr f) :=
  Equiv.ext fun p ↦ Subtype.ext (by
    simp only [starProjectionCongr_apply, StarMulEquiv.trans_apply, Equiv.trans_apply])

/-- Restriction commutes with taking the inverse. -/
@[simp]
theorem starProjectionCongr_symm (e : A ≃⋆* B) :
    (starProjectionCongr e).symm = starProjectionCongr e.symm := by
  apply Equiv.ext
  intro p
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  simp only [starProjectionCongr_apply, StarMulEquiv.apply_symm_apply]

end TauCeti

namespace StarMulEquiv

variable {A B : Type*} [Mul A] [Star A] [Mul B] [Star B]

/-- A star multiplicative equivalence into the opposite induces a bijection of star projections
in the underlying types. Multiplication reversal leaves the idempotent condition unchanged. -/
def starProjectionCongrUnop (e : A ≃⋆* Bᵐᵒᵖ) :
    {p : A // IsStarProjection p} ≃ {q : B // IsStarProjection q} :=
  (TauCeti.starProjectionCongr e).trans <| MulOpposite.opEquiv.symm.subtypeEquiv fun q ↦ by
    simp only [isStarProjection_iff, isIdempotentElem_iff, isSelfAdjoint_iff]
    exact and_congr MulOpposite.unop_inj.symm MulOpposite.unop_inj.symm

/-- The restricted anti-isomorphism acts by applying the equivalence and removing the opposite. -/
@[simp]
theorem starProjectionCongrUnop_apply (e : A ≃⋆* Bᵐᵒᵖ) (p : {p : A // IsStarProjection p}) :
    (e.starProjectionCongrUnop p).val = (e p.val).unop := by
  simp [starProjectionCongrUnop, TauCeti.starProjectionCongr_apply]

/-- The inverse sends a projection to its opposite and then applies the inverse equivalence. -/
@[simp]
theorem starProjectionCongrUnop_symm_apply (e : A ≃⋆* Bᵐᵒᵖ) (q : {q : B // IsStarProjection q}) :
    (e.starProjectionCongrUnop.symm q).val = e.symm (MulOpposite.op q.val) := by
  apply EquivLike.injective e
  apply MulOpposite.unop_injective
  simp only [← starProjectionCongrUnop_apply, Equiv.apply_symm_apply, apply_symm_apply,
    MulOpposite.unop_op]

end StarMulEquiv
