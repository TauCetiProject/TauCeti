/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
public import TauCeti.Algebra.Algebra.Unitization

/-!
# Tensoring with a projection in the minimal tensor product

For a projection `p` of a C*-algebra, `a ↦ a ⊗ p` and `b ↦ p ⊗ b` are star homomorphisms into the
minimal tensor product `A ⊗min B`, with `‖a ⊗ p‖ = ‖a‖ ‖p‖` and `‖p ⊗ b‖ = ‖p‖ ‖b‖`, so they are
injective for `p ≠ 0`. Neither factor needs to be unital; for unital factors and `p = 1` these are
the maps `TauCeti.CStarTensorProduct.includeLeft` and `TauCeti.CStarTensorProduct.includeRight`.

## Main declarations

* `TauCeti.MinTensorProduct.tmulProjection`, `TauCeti.MinTensorProduct.projectionTmul`: for a
  projection `p`, the star homomorphisms `a ↦ a ⊗ p` and `b ↦ p ⊗ b`, injective for `p ≠ 0`
  (`TauCeti.MinTensorProduct.tmulProjection_injective`,
  `TauCeti.MinTensorProduct.projectionTmul_injective`).
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- For a projection `p ∈ B`, the star homomorphism `A → A ⊗min B`, `a ↦ a ⊗ p`. -/
def tmulProjection {p : B} (hp : IsStarProjection p) : A →⋆ₙₐ[ℂ] MinTensorProduct A B where
  toFun a := of (minCStarTensorNorm A B) (a ⊗ₜ p)
  map_smul' c a := by simp only [← smul_tmul', map_smul, MonoidHom.id_apply]
  map_zero' := by simp
  map_add' a a' := by simp [add_tmul]
  map_mul' a a' := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hp.isIdempotentElem.eq]
  map_star' a := by
    rw [← map_star, star_tmul, hp.isSelfAdjoint.star_eq]

@[simp]
theorem tmulProjection_apply {p : B} (hp : IsStarProjection p) (a : A) :
    tmulProjection hp a = of (minCStarTensorNorm A B) (a ⊗ₜ p) :=
  (rfl)

/-- `‖a ⊗ p‖ = ‖a‖ ‖p‖`. -/
theorem norm_tmulProjection {p : B} (hp : IsStarProjection p) (a : A) :
    ‖tmulProjection hp a‖ = ‖a‖ * ‖p‖ := by
  rw [tmulProjection_apply, norm_of_tmul]

/-- For a nonzero projection `p`, `a ↦ a ⊗ p` is injective. -/
theorem tmulProjection_injective {p : B} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    Function.Injective (tmulProjection (A := A) hp) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  have h := norm_tmulProjection hp a
  rw [ha, norm_zero, eq_comm, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h
  exact h.resolve_right hp0

/-- On a tensor supported in the corner of `p`, conjugating by the unitized map of
`a ↦ a ⊗ p` acts by conjugation on the first factor. -/
theorem conjStar_starMap_tmulProjection {p : B} (hp : IsStarProjection p)
    (u : Unitization ℂ A) (a : A) {b : B} (hl : p * b = b) (hr : b * p = b) :
    (Unitization.starMap (tmulProjection hp) u).conjStar (of _ (a ⊗ₜ b)) =
      of (minCStarTensorNorm A B) (u.conjStar a ⊗ₜ b) := by
  have hu := Unitization.inr_conjStar u a
  rw [Unitization.mul_inr, Unitization.inr_mul_eq_inr] at hu
  apply Unitization.inr_injective (R := ℂ)
  rw [Unitization.inr_conjStar, Unitization.inr_injective hu, Unitization.mul_inr,
    Unitization.inr_mul_eq_inr, ← map_star]
  simp only [Unitization.fst_starMap, Unitization.snd_starMap, tmulProjection_apply,
    ← map_add, ← map_smul, ← map_mul, ← add_tmul, smul_tmul',
    Algebra.TensorProduct.tmul_mul_tmul, hl, hr]

/-- For a projection `p ∈ A`, the star homomorphism `B → A ⊗min B`, `b ↦ p ⊗ b`. -/
def projectionTmul {p : A} (hp : IsStarProjection p) : B →⋆ₙₐ[ℂ] MinTensorProduct A B where
  toFun b := of (minCStarTensorNorm A B) (p ⊗ₜ b)
  map_smul' c b := by simp
  map_zero' := by simp
  map_add' b b' := by simp [tmul_add]
  map_mul' b b' := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hp.isIdempotentElem.eq]
  map_star' b := by
    rw [← map_star, star_tmul, hp.isSelfAdjoint.star_eq]

@[simp]
theorem projectionTmul_apply {p : A} (hp : IsStarProjection p) (b : B) :
    projectionTmul hp b = of (minCStarTensorNorm A B) (p ⊗ₜ b) :=
  (rfl)

/-- `‖p ⊗ b‖ = ‖p‖ ‖b‖`. -/
theorem norm_projectionTmul {p : A} (hp : IsStarProjection p) (b : B) :
    ‖projectionTmul hp b‖ = ‖p‖ * ‖b‖ := by
  rw [projectionTmul_apply, norm_of_tmul]

/-- For a nonzero projection `p`, `b ↦ p ⊗ b` is injective. -/
theorem projectionTmul_injective {p : A} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    Function.Injective (projectionTmul (B := B) hp) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb ↦ ?_
  have h := norm_projectionTmul hp b
  rw [hb, norm_zero, eq_comm, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h
  exact h.resolve_left hp0

end MinTensorProduct

end TauCeti
