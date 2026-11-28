/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Algebra.Star.Orthogonal
import Mathlib.Algebra.GroupWithZero.Equiv

/-!
# Restricting star multiplicative equivalences to projections

A star multiplicative equivalence induces a bijection of star projections. This restriction
respects identity, inverse, and composition, and preserves and reflects star orthogonality.
-/

public section

namespace StarMulEquiv

variable {A B C : Type*} [Mul A] [Star A] [Mul B] [Star B] [Mul C] [Star C]

/-- Restrict a star multiplicative equivalence to the star projections. -/
def starProjectionCongr (e : A ≃⋆* B) :
    {p : A // IsStarProjection p} ≃ {q : B // IsStarProjection q} :=
  (e : A ≃ B).subtypeEquiv fun p ↦ by
    rw [EquivLike.coe_coe]
    exact ⟨fun hp ↦ hp.map e, fun hp ↦ by simpa using hp.map e.symm⟩

/-- The restriction acts by the original equivalence on the underlying elements. -/
@[simp]
theorem starProjectionCongr_apply (e : A ≃⋆* B) (p : {p : A // IsStarProjection p}) :
    (e.starProjectionCongr p).val = e p.val := by
  simp [starProjectionCongr]

/-- Restricting the identity gives the identity on projections. -/
@[simp]
theorem starProjectionCongr_refl : (StarMulEquiv.refl A).starProjectionCongr = .refl _ := by
  apply Equiv.ext
  intro p
  exact Subtype.ext (by simp)

/-- Restriction commutes with composition of star multiplicative equivalences. -/
@[simp]
theorem starProjectionCongr_trans (e : A ≃⋆* B) (f : B ≃⋆* C) :
    (e.trans f).starProjectionCongr = e.starProjectionCongr.trans f.starProjectionCongr := by
  apply Equiv.ext
  intro p
  exact Subtype.ext (by simp)

/-- Restriction commutes with taking the inverse. -/
@[simp]
theorem starProjectionCongr_symm (e : A ≃⋆* B) :
    e.starProjectionCongr.symm = e.symm.starProjectionCongr := by
  apply Equiv.ext
  intro p
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (by simp)

end StarMulEquiv

/-- The restriction of a star multiplicative equivalence preserves and reflects orthogonality
of projections. -/
theorem StarMulEquiv.starProjectionCongr_isStarOrtho_iff {A B : Type*}
    [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]
    (e : A ≃⋆* B) (p q : {x : A // IsStarProjection x}) :
    IsStarOrtho (e.starProjectionCongr p).val (e.starProjectionCongr q).val ↔
      IsStarOrtho p.val q.val := by
  simp only [StarMulEquiv.starProjectionCongr_apply, isStarOrtho_iff, ← map_star, ← map_mul,
    map_eq_zero_iff e e.injective]
