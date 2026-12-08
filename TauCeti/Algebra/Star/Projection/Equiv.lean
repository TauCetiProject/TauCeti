/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Algebra.Star.Orthogonal
import TauCeti.Algebra.Group.Idempotent
import TauCeti.Algebra.Star.Orthogonal

/-!
# Restricting star multiplicative equivalences to projections

A star multiplicative equivalence induces a bijection of star projections. This restriction
respects identity, inverse, and composition, and preserves and reflects star orthogonality.
A star anti-isomorphism induces the same transport by using the multiplicative opposite.
-/

public section

namespace TauCeti

variable {F A B : Type*} [Mul A] [Star A] [Mul B] [Star B]
  [EquivLike F A B] [MulEquivClass F A B] [StarHomClass F A B]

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

end TauCeti

open TauCeti

namespace StarMulEquiv

variable {A B C : Type*} [Mul A] [Star A] [Mul B] [Star B] [Mul C] [Star C]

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

/-- A star multiplicative equivalence into the opposite induces a bijection of star projections
in the underlying types. Multiplication reversal leaves the idempotent condition unchanged. -/
def starProjectionCongrUnop (e : A ≃⋆* Bᵐᵒᵖ) :
    {p : A // IsStarProjection p} ≃ {q : B // IsStarProjection q} :=
  (starProjectionCongr e).trans <| MulOpposite.opEquiv.symm.subtypeEquiv fun q ↦ by
    simp only [isStarProjection_iff, isIdempotentElem_iff, isSelfAdjoint_iff]
    exact and_congr MulOpposite.unop_inj.symm MulOpposite.unop_inj.symm

/-- The restricted anti-isomorphism acts by applying the equivalence and removing the opposite. -/
@[simp]
theorem starProjectionCongrUnop_apply (e : A ≃⋆* Bᵐᵒᵖ) (p : {p : A // IsStarProjection p}) :
    (e.starProjectionCongrUnop p).val = (e p.val).unop := by
  simp [starProjectionCongrUnop, starProjectionCongr_apply]

end StarMulEquiv

/-- The restriction of a star multiplicative equivalence preserves and reflects orthogonality
of projections. -/
@[simp↓]
theorem TauCeti.isStarOrtho_starProjectionCongr_iff {F A B : Type*}
    [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]
    [EquivLike F A B] [MulEquivClass F A B] [StarHomClass F A B]
    (e : F) (p q : {x : A // IsStarProjection x}) :
    IsStarOrtho (starProjectionCongr e p).val (starProjectionCongr e q).val ↔
      IsStarOrtho p.val q.val := by
  simpa only [starProjectionCongr_apply] using isStarOrtho_map_iff e p.val q.val

/-- Restricting a star anti-isomorphism to projections preserves and reflects orthogonality. -/
@[simp↓]
theorem StarMulEquiv.isStarOrtho_starProjectionCongrUnop_iff {A B : Type*}
    [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]
    (e : A ≃⋆* Bᵐᵒᵖ) (p q : {x : A // IsStarProjection x}) :
    IsStarOrtho (e.starProjectionCongrUnop p).val (e.starProjectionCongrUnop q).val ↔
      IsStarOrtho p.val q.val := by
  rw [starProjectionCongrUnop_apply, starProjectionCongrUnop_apply, IsStarOrtho.unop_iff,
    isStarOrtho_map_iff]
