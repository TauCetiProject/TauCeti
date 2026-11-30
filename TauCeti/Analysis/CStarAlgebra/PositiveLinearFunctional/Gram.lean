/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Gram matrices of positive functionals

The Gram matrix `[f (aᵢ⋆ aⱼ)]` of a positive linear functional `f` on a C⋆-algebra is positive
semidefinite (`TauCeti.posSemidef_map_star_mul`).
-/

public section

open scoped ComplexOrder Matrix

namespace TauCeti

variable {A F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FunLike F A ℂ] [LinearMapClass F ℂ A ℂ] [OrderHomClass F A ℂ]

/-- **The Gram matrix of a positive functional is positive semidefinite**:
`[f (aᵢ⋆ aⱼ)]ᵢⱼ ≥ 0`. -/
theorem posSemidef_map_star_mul {ι : Type*} [Finite ι] (f : F) (a : ι → A) :
    (Matrix.of fun i j ↦ f (star (a i) * a j)).PosSemidef := by
  have := Fintype.ofFinite ι
  refine .of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, ← map_star f]
  · have h : star x ⬝ᵥ (Matrix.of (fun i j ↦ f (star (a i) * a j)) *ᵥ x) =
        f (star (∑ i, x i • a i) * ∑ j, x j • a j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_sum, star_smul,
        Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul,
        Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h]
    exact map_nonneg f (star_mul_self_nonneg _)

end TauCeti
