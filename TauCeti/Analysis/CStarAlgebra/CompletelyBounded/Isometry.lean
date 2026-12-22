/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyBounded.Maps
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Concrete
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular

/-!
# Complete contractions, complete isometries and `CB(ℂ, B) ≃ B`

A C⋆-algebra is an operator space for the C⋆-norms of `CStarMatrix`
(`TauCeti.OperatorSpace.instCStarAlgebra`), so a linear map `φ : A → B` between C⋆-algebras is a
**complete contraction** (`LinearMap.IsCompleteContraction`) when every matrix amplification
`φₙ : M_n(A) → M_n(B)` is contractive, and a **complete isometry** when every amplification is
isometric. A complete contraction is the same as a completely bounded map of cb norm at most `1`.

A star homomorphism of C⋆-algebras is a complete contraction, and an injective one is a complete
isometry: its amplifications are star homomorphisms, injective when it is.

For `E = ℂ`, the map `b ↦ (z ↦ z • b)` is an isometric isomorphism `B ≃ₗᵢ CB(ℂ, B)` for every
C⋆-algebra `B`, with inverse evaluation at `1`. The amplification of `z ↦ z • b` sends a scalar
matrix `x` to `[xᵢⱼ • b]`, the product of `x` and the diagonal matrix `diag(b, …, b)`, so its norm
is at most `‖x‖ ‖b‖` (`CStarMatrix.norm_map_toSpanSingleton_le`).

## Main declarations

* `LinearMap.isCompleteContraction_iff`: complete contractions between C⋆-algebras are the
  completely bounded maps of cb norm at most `1`.
* `LinearMap.IsCompleteIsometry.isCompletelyBounded`: a complete isometry is completely bounded.
* `NonUnitalStarAlgHom.isCompleteContraction`, `NonUnitalStarAlgHom.isCompleteIsometry`: a star
  homomorphism is a complete contraction, and an injective one is a complete isometry.
* `LinearMap.cbNorm_toSpanSingleton`: `‖z ↦ z • b‖_cb = ‖b‖`.
* `LinearMap.completelyBounded.toSpanSingletonLIE`: `B ≃ₗᵢ[ℂ] CB(ℂ, B)`, `b ↦ (z ↦ z • b)`.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Chapter 3.
* G. Pisier, *Introduction to Operator Space Theory*, §1.2.
-/

public section

open scoped ComplexOrder

namespace LinearMap

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A complete contraction between C⋆-algebras is a completely bounded map of cb norm at
most `1`. -/
theorem isCompleteContraction_iff {φ : A →ₗ[ℂ] B} :
    IsCompleteContraction φ ↔ IsCompletelyBounded φ ∧ cbNorm φ ≤ 1 := by
  rw [isCompleteContraction_iff_norm_map_le]
  refine ⟨fun h ↦ ⟨isCompletelyBounded_def.2 ⟨1, zero_le_one, fun n x ↦ by simpa using h n x⟩,
    cbNorm_le_of_bound zero_le_one fun n x ↦ by simpa using h n x⟩, fun ⟨hφ, h⟩ n x ↦ ?_⟩
  simpa using (cbNorm_le_iff hφ zero_le_one).1 h n x

/-- A complete isometry between C⋆-algebras is completely bounded. -/
@[grind →]
theorem IsCompleteIsometry.isCompletelyBounded {φ : A →ₗ[ℂ] B} (hφ : IsCompleteIsometry φ) :
    IsCompletelyBounded φ :=
  (isCompleteContraction_iff.1 hφ.isCompleteContraction).1

end LinearMap

namespace NonUnitalStarAlgHom

variable {F A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- A star homomorphism of C⋆-algebras is a complete contraction. -/
@[grind .]
theorem isCompleteContraction (π : F) : (π : A →ₗ[ℂ] B).IsCompleteContraction :=
  LinearMap.isCompleteContraction_iff_norm_map_le.2 fun _ x ↦ by
    simpa using CStarMatrix.norm_map_le π x

/-- An injective star homomorphism of C⋆-algebras is a complete isometry: its matrix
amplifications are injective star homomorphisms, hence isometric. -/
theorem isCompleteIsometry (π : F) (hπ : Function.Injective π) :
    (π : A →ₗ[ℂ] B).IsCompleteIsometry :=
  LinearMap.isCompleteIsometry_iff_norm_map.2 fun _ x ↦ by
    simpa using CStarMatrix.norm_map_of_injective π hπ x

end NonUnitalStarAlgHom

section toSpanSingleton

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

namespace LinearMap

/-- The map `z ↦ z • b` from `ℂ` to a C⋆-algebra is completely bounded. -/
@[simp, grind .]
theorem isCompletelyBounded_toSpanSingleton (b : B) :
    (toSpanSingleton ℂ B b).IsCompletelyBounded :=
  isCompletelyBounded_def.2
    ⟨‖b‖, norm_nonneg b, fun _ x ↦
      (CStarMatrix.norm_map_toSpanSingleton_le b x).trans_eq (mul_comm _ _)⟩

/-- The map `z ↦ z • b` from `ℂ` to a C⋆-algebra has cb norm `‖b‖`. -/
@[simp, grind =]
theorem cbNorm_toSpanSingleton (b : B) : (toSpanSingleton ℂ B b).cbNorm = ‖b‖ :=
  le_antisymm
    (cbNorm_le_of_bound (norm_nonneg b) fun _ x ↦
      (CStarMatrix.norm_map_toSpanSingleton_le b x).trans_eq (mul_comm _ _)) <| by
    simpa using norm_apply_le_cbNorm_mul (isCompletelyBounded_toSpanSingleton b) 1

namespace completelyBounded

/-- **`CB(ℂ, B) ≃ B`.** The map `b ↦ (z ↦ z • b)` is an isometric isomorphism from the
C⋆-algebra `B` onto the completely bounded maps `ℂ → B`, with inverse evaluation at `1`. This is
the completely bounded analogue of `ContinuousLinearMap.toSpanSingletonLIE`. -/
noncomputable def toSpanSingletonLIE : B ≃ₗᵢ[ℂ] completelyBounded ℂ B where
  toFun b :=
    ⟨toSpanSingleton ℂ B b, mem_completelyBounded.2 (isCompletelyBounded_toSpanSingleton b)⟩
  invFun u := (u : ℂ →ₗ[ℂ] B) 1
  map_add' _ _ := Subtype.ext (ext_ring (by simp))
  map_smul' _ _ := Subtype.ext (ext_ring (by simp))
  left_inv b := by simp
  right_inv u := Subtype.ext (ext_ring (by simp))
  norm_map' b := (norm_def _).trans (cbNorm_toSpanSingleton b)

@[simp]
theorem coe_toSpanSingletonLIE_apply (b : B) :
    (toSpanSingletonLIE b : ℂ →ₗ[ℂ] B) = toSpanSingleton ℂ B b :=
  (rfl)

@[simp]
theorem toSpanSingletonLIE_symm_apply (u : completelyBounded ℂ B) :
    toSpanSingletonLIE.symm u = (u : ℂ →ₗ[ℂ] B) 1 :=
  (rfl)

end completelyBounded

end LinearMap

end toSpanSingleton
