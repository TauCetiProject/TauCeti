/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.Instances.Matrix

/-!
# Matrices of continuous functions

A matrix of continuous functions on a space `X` with values in a C⋆-algebra `A` is a continuous
function on `X` with values in the C⋆-algebra of matrices over `A`. This is an isomorphism
`M_n(C(X, A)) ≃ C(X, M_n(A))` of star algebras, and an isometry when `X` is compact.

## Main declarations

* `CStarMatrix.continuousMapStarAlgEquiv`: the star algebra isomorphism
  `CStarMatrix n n C(X, A) ≃⋆ₐ[ℂ] C(X, CStarMatrix n n A)`.
* `CStarMatrix.norm_continuousMapStarAlgEquiv`: it preserves the norm when `X` is compact.
-/

public section

namespace CStarMatrix

variable {X n A : Type*} [TopologicalSpace X] [Fintype n] [NonUnitalCStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]

/-- A matrix of continuous functions is a continuous matrix-valued function:
`M_n(C(X, A)) ≃ C(X, M_n(A))`, as a star algebra isomorphism. -/
def continuousMapStarAlgEquiv : CStarMatrix n n C(X, A) ≃⋆ₐ[ℂ] C(X, CStarMatrix n n A) where
  toFun x := ⟨fun t ↦ x.map fun f ↦ f t, continuous_matrix fun i j ↦ (x i j).continuous⟩
  invFun f := ofMatrix (Matrix.of fun i j ↦
    ⟨fun t ↦ f t i j, Continuous.matrix_elem f.continuous i j⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_smul' _ _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := ContinuousMap.ext fun t ↦ CStarMatrix.ext fun i j ↦ by
    -- Unfold the evaluation of the continuous map built in `toFun` at `t`, and `CStarMatrix.map`.
    change (x * y) i j t = ((x.map fun f ↦ f t) * y.map fun f ↦ f t) i j
    simp [CStarMatrix.mul_apply]
  map_star' _ := rfl

@[simp]
theorem continuousMapStarAlgEquiv_apply (x : CStarMatrix n n C(X, A)) (t : X) :
    continuousMapStarAlgEquiv x t = x.map fun f ↦ f t :=
  (rfl)

@[simp]
theorem continuousMapStarAlgEquiv_symm_apply_apply (f : C(X, CStarMatrix n n A)) (i j : n)
    (t : X) : continuousMapStarAlgEquiv.symm f i j t = f t i j :=
  (rfl)

/-- For compact `X`, the isomorphism `M_n(C(X, A)) ≃ C(X, M_n(A))` is isometric. -/
@[simp]
theorem norm_continuousMapStarAlgEquiv [CompactSpace X] [StarOrderedRing C(X, A)]
    (x : CStarMatrix n n C(X, A)) : ‖continuousMapStarAlgEquiv x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map continuousMapStarAlgEquiv continuousMapStarAlgEquiv.injective x

end CStarMatrix
