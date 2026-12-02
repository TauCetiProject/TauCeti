/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Basic.Complex.Basic
import TauCeti.Algebra.Star.Prod
import TauCeti.Algebra.Star.Projection.Equiv
import TauCeti.Algebra.Star.Projection.Prod
import TauCeti.LinearAlgebra.Matrix.StarProjection.Transpose

/-!
# Finite examples of projection orthogonality symmetries

Transposition on finite complex matrices and coordinate exchange on `ℂ × ℂ` preserve
star projections and their orthogonality. In `ℂ × ℂ` the only projections are zero, one,
and the two coordinate projections. The swap interchanges the coordinate projections and
extends to a complex-linear star algebra automorphism.

These are concrete projection orthoisomorphisms in the sense of Hamhalter,
*Dye’s theorem and Gleason’s theorem for AW*-algebras* (2015), §4.
-/

open scoped Matrix
open TauCeti

example {n : Type*} [Fintype n] :
    ∃ e : Equiv.Perm {p : Matrix n n ℂ // IsStarProjection p},
      (∀ p, (e p).val = p.valᵀ) ∧
        (∀ p q, IsStarOrtho (e p).val (e q).val ↔ IsStarOrtho p.val q.val) ∧
          e.trans e = .refl _ := by
  let e := matrixTransposeStarProjectionPerm n ℂ
  refine ⟨e, matrixTransposeStarProjectionPerm_apply,
    isStarOrtho_matrixTransposeStarProjectionPerm_iff, ?_⟩
  apply Equiv.ext
  intro p
  apply Subtype.ext
  simp only [e, Equiv.trans_apply, matrixTransposeStarProjectionPerm_apply,
    Matrix.transpose_transpose, Equiv.refl_apply]

example (x : ℂ × ℂ) :
    IsStarProjection x ↔ x = 0 ∨ x = 1 ∨ x = (1, 0) ∨ x = (0, 1) :=
  x.isStarProjection_iff_eq_zero_or_one_or_coordinate

example :
    ∃ (e : Equiv.Perm {p : ℂ × ℂ // IsStarProjection p})
      (φ : ℂ × ℂ ≃⋆ₐ[ℂ] ℂ × ℂ),
      (∀ x, φ x = (RingEquiv.prodComm : ℂ × ℂ ≃+* ℂ × ℂ) x) ∧
        (∀ p, (e p).val = φ p.val) ∧
          ∀ p q, IsStarOrtho (e p).val (e q).val ↔ IsStarOrtho p.val q.val := by
  let φ : ℂ × ℂ ≃⋆ₐ[ℂ] ℂ × ℂ := starAlgEquivProdComm ℂ
  let f : ℂ × ℂ ≃⋆* ℂ × ℂ := StarMulEquiv.ofClass φ
  refine ⟨f.starProjectionCongr, φ, ?_, ?_, fun p q ↦ by simp⟩
  · intro x
    simp only [φ, starAlgEquivProdComm_apply, RingEquiv.coe_prodComm]
  · intro p
    simp only [StarMulEquiv.starProjectionCongr_apply, f, StarMulEquiv.ofClass_apply]
