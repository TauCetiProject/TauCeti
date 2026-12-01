/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Subalgebra
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Tensor

/-!
# Exactness of a tensor factor and of the matrix coefficients

If `A ⊗min B` is exact and `B` has a nonzero projection `p`, then `A` is exact
(`TauCeti.CStarAlgebra.IsExact.of_minTensorProduct_left`): `a ↦ a ⊗ p` is an injective star
homomorphism `A → A ⊗min B` (`TauCeti.MinTensorProduct.tmulProjection`), along which exactness
passes (`TauCeti.CStarAlgebra.IsExact.of_injective`). In particular this holds for nonzero unital
`B`, with `p = 1`, and symmetrically for the right factor. Since `M_n(A) ≅ M_n(ℂ) ⊗min A`, a
C*-algebra `A` is exact as soon as some `M_n(A)` with `n` nonempty is exact
(`TauCeti.CStarAlgebra.IsExact.of_cstarMatrix`); together with main's
`TauCeti.CStarAlgebra.IsExact.cstarMatrix` this is the matrix variant
`TauCeti.CStarAlgebra.isExact_cstarMatrix_iff` of exactness.

## Main declarations

* `TauCeti.MinTensorProduct.tmulProjection`, `TauCeti.MinTensorProduct.projectionTmul`: for a
  projection `p`, the star homomorphisms `a ↦ a ⊗ p` and `b ↦ p ⊗ b`, of norm `‖a‖ ‖p‖` and
  `‖p‖ ‖b‖`, injective for `p ≠ 0`.

## Main statements

* `TauCeti.CStarAlgebra.IsExact.of_minTensorProduct_left`,
  `TauCeti.CStarAlgebra.IsExact.of_minTensorProduct_right`: a tensor factor of an exact minimal
  tensor product is exact when the other factor has a nonzero projection;
  `TauCeti.CStarAlgebra.IsExact.of_minTensorProduct_left_of_unital`,
  `TauCeti.CStarAlgebra.IsExact.of_minTensorProduct_right_of_unital`: the case of a nonzero unital
  other factor.
* `TauCeti.CStarAlgebra.IsExact.of_cstarMatrix`, `TauCeti.CStarAlgebra.isExact_cstarMatrix_iff`:
  `A` is exact iff `M_n(A)` is exact, for nonempty `n`.
-/

public section

noncomputable section

open TensorProduct
open scoped CStarAlgebra ComplexOrder

universe w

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

namespace CStarAlgebra

open MinTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **A left tensor factor of an exact C*-algebra is exact**, when the right factor has a nonzero
projection: `A` embeds in `A ⊗min B` by `a ↦ a ⊗ p`. -/
theorem IsExact.of_minTensorProduct_left [IsExact.{w} (MinTensorProduct A B)] {p : B}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) : IsExact.{w} A :=
  .of_injective (tmulProjection hp) (tmulProjection_injective hp hp0)

/-- **A right tensor factor of an exact C*-algebra is exact**, when the left factor has a
nonzero projection: `B` embeds in `A ⊗min B` by `b ↦ p ⊗ b`. -/
theorem IsExact.of_minTensorProduct_right [IsExact.{w} (MinTensorProduct A B)] {p : A}
    (hp : IsStarProjection p) (hp0 : p ≠ 0) : IsExact.{w} B :=
  .of_injective (projectionTmul hp) (projectionTmul_injective hp hp0)

/-- If `A ⊗min B` is exact and `B` is unital and nonzero, then `A` is exact. -/
theorem IsExact.of_minTensorProduct_left_of_unital {B : Type*} [CStarAlgebra B] [Nontrivial B]
    [IsExact.{w} (MinTensorProduct A B)] : IsExact.{w} A :=
  .of_minTensorProduct_left (.one B) one_ne_zero

/-- If `A ⊗min B` is exact and `A` is unital and nonzero, then `B` is exact. -/
theorem IsExact.of_minTensorProduct_right_of_unital {A : Type*} [CStarAlgebra A] [Nontrivial A]
    [IsExact.{w} (MinTensorProduct A B)] : IsExact.{w} B :=
  .of_minTensorProduct_right (.one A) one_ne_zero

/-- **The matrix variant**: if `M_n(A)` is exact for some nonempty `n`, then `A` is exact, since
`M_n(A) ≅ M_n(ℂ) ⊗min A` and `M_n(ℂ)` is unital and nonzero. -/
theorem IsExact.of_cstarMatrix (n : Type*) [Fintype n] [Nonempty n] [PartialOrder A]
    [StarOrderedRing A] [IsExact.{w} (CStarMatrix n n A)] : IsExact.{w} A := by
  classical
  have := IsExact.of_starAlgEquiv (cstarMatrixEquiv n A).symm
  exact .of_minTensorProduct_right_of_unital (A := CStarMatrix n n ℂ)

/-- **Exactness of matrix algebras**: for nonempty `n`, `M_n(A)` is exact iff `A` is. -/
theorem isExact_cstarMatrix_iff (n : Type*) [Fintype n] [Nonempty n] [PartialOrder A]
    [StarOrderedRing A] : IsExact.{w} (CStarMatrix n n A) ↔ IsExact.{w} A :=
  ⟨fun _ ↦ .of_cstarMatrix n, fun _ ↦ inferInstance⟩

end CStarAlgebra

end TauCeti
