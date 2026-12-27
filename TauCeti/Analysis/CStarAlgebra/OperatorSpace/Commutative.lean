/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.MinMax
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Unitization
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM

/-!
# The operator space of a commutative C⋆-algebra

For a compact space `X`, the operator space structure of the C⋆-algebra `C(X, ℂ)` is
`M_{m,n}(C(X)) = C(X, M_{m,n})`: the norm of a matrix of functions is the supremum over `X` of the
operator norms of its values. Since evaluation at a point is a functional of norm at most `1`, this
is the minimal operator space structure. By Gelfand duality every commutative C⋆-algebra, with or
without a unit, is a minimal operator space.

## Main declarations

* `TauCeti.OperatorSpace.matrixNorm_continuousMap_le_iff`: `M_{m,n}(C(X)) = C(X, M_{m,n})`.
* `TauCeti.OperatorSpace.minimal_eq_instCStarAlgebra`: a commutative C⋆-algebra is a minimal
  operator space.

## References

* D. P. Blecher and V. I. Paulsen, *Tensor products of operator spaces*, J. Funct. Anal. 99 (1991),
  262–292.
* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003.
-/

public section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti

namespace OperatorSpace

section ContinuousMap

variable {X m n : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype m] [Fintype n]

/-- Evaluation of a matrix of continuous functions at the points of `X`, as an injective star
homomorphism `M_n(C(X)) → C(X, M_n)`. -/
private def evalHom :
    CStarMatrix n n C(X, ℂ) →⋆ₙₐ[ℂ] C(X, CStarMatrix n n ℂ) where
  toFun x := ⟨fun t ↦ x.map fun f ↦ f t, continuous_matrix fun i j ↦ (x i j).continuous⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := ContinuousMap.ext fun t ↦ CStarMatrix.ext fun i j ↦ by
    -- Unfold the evaluation of the continuous map built in `toFun` at `t`, and `CStarMatrix.map`.
    change (x * y) i j t = ((x.map fun f ↦ f t) * y.map fun f ↦ f t) i j
    simp [CStarMatrix.mul_apply]
  map_star' _ := rfl

omit [CompactSpace X] in
private theorem evalHom_apply (x : CStarMatrix n n C(X, ℂ)) (t : X) :
    evalHom x t = x.map fun f ↦ f t :=
  (rfl)

omit [CompactSpace X] in
private theorem evalHom_injective : Function.Injective (evalHom (X := X) (n := n)) :=
  fun x y h ↦ by
    ext i j t
    exact congr($h t i j)

/-- The square case of `matrixNorm_continuousMap_le_iff`. -/
private theorem matrixNorm_continuousMap_le_iff_square (x : Matrix n n C(X, ℂ)) {c : ℝ}
    (hc : 0 ≤ c) : matrixNorm x ≤ c ↔ ∀ t, ‖ofMatrix (x.map fun f ↦ f t)‖ ≤ c := by
  rw [matrixNorm_eq_norm_ofMatrix,
    ← NonUnitalStarAlgHom.norm_map (evalHom (X := X) (n := n)) evalHom_injective,
    ContinuousMap.norm_le _ hc]
  simp only [evalHom_apply, ofMatrix_map]

private theorem minimal_continuousMap : minimal C(X, ℂ) = instCStarAlgebra := by
  refine ext_of_square fun k x ↦ (matrixNorm_minimal_le x).antisymm ?_
  have h0 : 0 ≤ (minimal C(X, ℂ)).matrixNorm x := @matrixNorm_nonneg _ _ _ (minimal _) _ _ _ _ x
  refine (matrixNorm_continuousMap_le_iff_square x h0).2 fun t ↦ ?_
  refine matrixNorm_minimal_le_iff.1 le_rfl (ContinuousMap.evalCLM ℂ t) ?_
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using f.norm_coe_le_norm t

/-- `M_{m,n}(C(X)) = C(X, M_{m,n})`: a matrix of continuous functions on a compact space has norm
at most `c` exactly when all of its values, which are scalar matrices, have norm at most `c`. -/
theorem matrixNorm_continuousMap_le_iff (x : Matrix m n C(X, ℂ)) {c : ℝ} (hc : 0 ≤ c) :
    matrixNorm x ≤ c ↔ ∀ t, ‖ofMatrix (x.map fun f ↦ f t)‖ ≤ c := by
  have h := matrixNorm_minimal_le_iff_forall_norm_sum_le (x := x) hc
  rw [minimal_continuousMap] at h
  simp only [h, norm_ofMatrix_le_iff_forall_norm_sum_le hc]
  refine ⟨fun H t w v ↦ ?_, fun H w v ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_⟩
  · simpa using (ContinuousMap.norm_coe_le_norm _ t).trans (H w v)
  · simpa using H t w v

end ContinuousMap

/-- **A commutative C⋆-algebra is a minimal operator space**: the structure `MIN(A)` of its
underlying Banach space is the operator space structure of the C⋆-algebra `A`. The algebra need not
have a unit. -/
theorem minimal_eq_instCStarAlgebra (A : Type*) [NonUnitalCommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : minimal A = instCStarAlgebra := by
  -- Embed `A` in `C(X)` for the character space `X` of its unitization.
  let π : A →⋆ₙₐ[ℂ] C(WeakDual.characterSpace ℂ (Unitization ℂ A), ℂ) :=
    (NonUnitalStarAlgHom.ofClass (gelfandStarTransform (Unitization ℂ A))).comp
      (Unitization.inrNonUnitalStarAlgHom ℂ A)
  have hπ : Function.Injective π :=
    (EquivLike.injective (gelfandStarTransform (Unitization ℂ A))).comp Unitization.inr_injective
  let u : A →ₗᵢ[ℂ] C(WeakDual.characterSpace ℂ (Unitization ℂ A), ℂ) :=
    ⟨π, NonUnitalStarAlgHom.norm_map π hπ⟩
  refine ext_of_square fun k x ↦ ?_
  have h := induced_minimal u
  rw [minimal_continuousMap] at h
  have hu : x.map u.toLinearMap = x.map π := by
    -- `u` is `π` as a linear isometry, by definition.
    rfl
  rw [← h, matrixNorm_induced]
  exact (congrArg matrixNorm hu).trans
    ((NonUnitalStarAlgHom.isCompleteIsometry π hπ).matrixNorm_map x)

end OperatorSpace

end TauCeti
