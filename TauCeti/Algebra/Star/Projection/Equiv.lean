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

namespace StarMulEquiv

variable {A B C : Type*} [Mul A] [Star A] [Mul B] [Star B] [Mul C] [Star C]

/-- Restrict a star multiplicative equivalence to the star projections. -/
def starProjectionCongr (e : A ≃⋆* B) :
    {p : A // IsStarProjection p} ≃ {q : B // IsStarProjection q} :=
  (e : A ≃ B).subtypeEquiv fun p ↦ by
    simp only [EquivLike.coe_coe, isStarProjection_iff,
      IsIdempotentElem.map_iff (f := e) (EquivLike.injective e), isSelfAdjoint_iff,
      ← map_star e, (EquivLike.injective e).eq_iff]

/-- The restriction acts by the original equivalence on the underlying elements. -/
@[simp]
theorem starProjectionCongr_apply (e : A ≃⋆* B) (p : {p : A // IsStarProjection p}) :
    (e.starProjectionCongr p).val = e p.val := by
  simp [starProjectionCongr]

/-- Restricting the identity gives the identity on projections. -/
@[simp]
theorem starProjectionCongr_refl : (StarMulEquiv.refl A).starProjectionCongr = .refl _ := by
  exact Equiv.subtypeEquiv_refl _

/-- Restriction commutes with composition of star multiplicative equivalences. -/
@[simp]
theorem starProjectionCongr_trans (e : A ≃⋆* B) (f : B ≃⋆* C) :
    (e.trans f).starProjectionCongr = e.starProjectionCongr.trans f.starProjectionCongr := by
  exact (Equiv.subtypeEquiv_trans (e : A ≃ B) (f : B ≃ C) _ _).symm

/-- Restriction commutes with taking the inverse. -/
@[simp]
theorem starProjectionCongr_symm (e : A ≃⋆* B) :
    e.starProjectionCongr.symm = e.symm.starProjectionCongr := by
  exact Equiv.subtypeEquiv_symm (e : A ≃ B) _

/-- A star multiplicative equivalence into the opposite induces a bijection of star projections
in the underlying types. Multiplication reversal leaves the idempotent condition unchanged. -/
def starProjectionCongrUnop (e : A ≃⋆* Bᵐᵒᵖ) :
    {p : A // IsStarProjection p} ≃ {q : B // IsStarProjection q} :=
  e.starProjectionCongr.trans <| MulOpposite.opEquiv.symm.subtypeEquiv fun q ↦ by
    simp only [isStarProjection_iff, isIdempotentElem_iff, isSelfAdjoint_iff]
    exact and_congr MulOpposite.unop_inj.symm MulOpposite.unop_inj.symm

/-- The restricted anti-isomorphism acts by applying the equivalence and removing the opposite. -/
@[simp]
theorem starProjectionCongrUnop_apply (e : A ≃⋆* Bᵐᵒᵖ) (p : {p : A // IsStarProjection p}) :
    (e.starProjectionCongrUnop p).val = (e p.val).unop :=
  (rfl)

end StarMulEquiv

/-- The restriction of a star multiplicative equivalence preserves and reflects orthogonality
of projections. -/
@[simp↓]
theorem StarMulEquiv.isStarOrtho_starProjectionCongr_iff {A B : Type*}
    [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]
    (e : A ≃⋆* B) (p q : {x : A // IsStarProjection x}) :
    IsStarOrtho (e.starProjectionCongr p).val (e.starProjectionCongr q).val ↔
      IsStarOrtho p.val q.val := by
  simpa only [StarMulEquiv.starProjectionCongr_apply] using e.isStarOrtho_map_iff p.val q.val

/-- Restricting a star anti-isomorphism to projections preserves and reflects orthogonality. -/
@[simp↓]
theorem StarMulEquiv.isStarOrtho_starProjectionCongrUnop_iff {A B : Type*}
    [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]
    (e : A ≃⋆* Bᵐᵒᵖ) (p q : {x : A // IsStarProjection x}) :
    IsStarOrtho (e.starProjectionCongrUnop p).val (e.starProjectionCongrUnop q).val ↔
      IsStarOrtho p.val q.val := by
  rw [starProjectionCongrUnop_apply, starProjectionCongrUnop_apply, IsStarOrtho.unop_iff,
    e.isStarOrtho_map_iff]
