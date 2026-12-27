/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Perturbation of Gram operators

For bounded maps `A, B : E →L[𝕜] F` between real or complex Hilbert spaces, the source Gram
operators `A† A` and `B† B` satisfy

`‖A† A - B† B‖ ≤ (‖A‖ + ‖B‖) * ‖A - B‖`.

The same bound holds for the target Gram operators `A A†` and `B B†`. These estimates transfer
control of a rectangular operator perturbation to its positive Gram operators, whose spectra
determine the squared singular values. They apply in arbitrary dimension, including trivial
source or target spaces. In finite dimension, pointwise bounds on algebraic linear maps give
corresponding pointwise Gram perturbation estimates. The target-Gram version
assumes a nontrivial source to infer nonnegativity of the pointwise bounds.

For an endomorphism near the identity they bound the distance of its Gram operator from the
identity (`ContinuousLinearMap.norm_adjoint_comp_self_sub_one_le`).

The identities expose the two terms linear in the perturbation `A - B`. The target-space
statements follow from the source-space statements by taking adjoints. The proofs use Mathlib's
isometric adjoint equivalence and the submultiplicativity of the operator norm.

## Provenance

The pointwise source-Gram perturbation estimate for finite-dimensional linear maps is adapted
from `ForTauCeti/Analysis/InnerProductSpace/Singular/Subspace.lean` in the AIQ-Kitware DKPS
formalization (Kitware, Inc.; Apache-2.0), by Jon Crall and Claude Opus 4.8.

The pointwise target-Gram estimate is extracted from the left singular-vector bound adapted
from `YuWangSamworth2015/YuWangSamworth2015/Rectangular/Theorem4.lean` in the same Kitware
formalization (Jon Crall and GPT 5.6 High; Apache-2.0).

## References

* G. W. Stewart and J.-G. Sun, *Matrix Perturbation Theory*, Academic Press (1990), Chapter I
  (norm estimates for matrix products).
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The difference of the source Gram operators is the sum of two products with the
perturbation `A - B`. -/
theorem adjoint_comp_self_sub_adjoint_comp_self (A B : E →L[𝕜] F) :
    A.adjoint ∘L A - B.adjoint ∘L B =
      A.adjoint ∘L (A - B) + (A - B).adjoint ∘L B := by
  simp only [map_sub, comp_sub, sub_comp]
  abel

/-- The difference of the target Gram operators is the sum of two products with the
perturbation `A - B`. -/
theorem self_comp_adjoint_sub_self_comp_adjoint (A B : E →L[𝕜] F) :
    A ∘L A.adjoint - B ∘L B.adjoint =
      A ∘L (A - B).adjoint + (A - B) ∘L B.adjoint := by
  simpa only [adjoint_adjoint, map_sub] using
    adjoint_comp_self_sub_adjoint_comp_self A.adjoint B.adjoint

/-- Perturbing an operator changes its source Gram operator by at most the norm of the
perturbation times the sum of the two operator norms. -/
theorem norm_adjoint_comp_self_sub_adjoint_comp_self_le (A B : E →L[𝕜] F) :
    ‖A.adjoint ∘L A - B.adjoint ∘L B‖ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
  rw [adjoint_comp_self_sub_adjoint_comp_self]
  calc
    ‖A.adjoint ∘L (A - B) + (A - B).adjoint ∘L B‖ ≤
        ‖A.adjoint ∘L (A - B)‖ + ‖(A - B).adjoint ∘L B‖ := norm_add_le _ _
    _ ≤ ‖A.adjoint‖ * ‖A - B‖ + ‖(A - B).adjoint‖ * ‖B‖ :=
      add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ = (‖A‖ + ‖B‖) * ‖A - B‖ := by
      rw [adjoint.norm_map, adjoint.norm_map]
      ring

/-- The source Gram operator of an endomorphism `S` is within `(2 + ‖S - 1‖) ‖S - 1‖` of the
identity. -/
theorem norm_adjoint_comp_self_sub_one_le (S : E →L[𝕜] E) :
    ‖S.adjoint ∘L S - 1‖ ≤ (2 + ‖S - 1‖) * ‖S - 1‖ := by
  have h := norm_adjoint_comp_self_sub_adjoint_comp_self_le S 1
  rw [adjoint_one, ← mul_def 1 1, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := norm_id_le
  linarith [norm_le_norm_add_norm_sub' S 1]

/-- Perturbing an operator changes its target Gram operator by at most the norm of the
perturbation times the sum of the two operator norms. -/
theorem norm_self_comp_adjoint_sub_self_comp_adjoint_le (A B : E →L[𝕜] F) :
    ‖A ∘L A.adjoint - B ∘L B.adjoint‖ ≤ (‖A‖ + ‖B‖) * ‖A - B‖ := by
  simpa only [adjoint_adjoint, ← adjoint.map_sub, adjoint.norm_map] using
    norm_adjoint_comp_self_sub_adjoint_comp_self_le A.adjoint B.adjoint

end ContinuousLinearMap

namespace LinearMap

/-- Pointwise bounds on two linear maps out of a nontrivial space, and on their difference,
bound the factor `(‖A‖ + ‖B‖) * ‖A - B‖` of the operator-norm Gram perturbation estimates. -/
private theorem norm_add_norm_mul_norm_sub_toContinuousLinearMap_le {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (A B : E →ₗ[𝕜] F) {a b ε : ℝ}
    (hA : ∀ x, ‖A x‖ ≤ a * ‖x‖) (hB : ∀ x, ‖B x‖ ≤ b * ‖x‖)
    (hAB : ∀ x, ‖(A - B) x‖ ≤ ε * ‖x‖) :
    (‖A.toContinuousLinearMap‖ + ‖B.toContinuousLinearMap‖) *
      ‖A.toContinuousLinearMap - B.toContinuousLinearMap‖ ≤ (a + b) * ε := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hc {f : E →ₗ[𝕜] F} {c : ℝ} (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf y)) (norm_pos_iff.mpr hy)
  rw [← map_sub]
  exact mul_le_mul
    (add_le_add (ContinuousLinearMap.opNorm_le_bound _ (hc hA) hA)
      (ContinuousLinearMap.opNorm_le_bound _ (hc hB) hB))
    (ContinuousLinearMap.opNorm_le_bound _ (hc hAB) hAB) (norm_nonneg _)
    (add_nonneg (hc hA) (hc hB))

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Pointwise source-Gram perturbation bound.** Bounds on two rectangular linear maps and
on their difference imply
`‖(A† A - B† B) x‖ ≤ (a + b) ε ‖x‖` for each `x` in the source. -/
theorem norm_adjoint_comp_self_sub_adjoint_comp_self_apply_le (A B : E →ₗ[𝕜] F)
    {a b ε : ℝ}
    (hA : ∀ x, ‖A x‖ ≤ a * ‖x‖) (hB : ∀ x, ‖B x‖ ≤ b * ‖x‖)
    (hAB : ∀ x, ‖(A - B) x‖ ≤ ε * ‖x‖) (x : E) :
    ‖((adjoint A ∘ₗ A) - (adjoint B ∘ₗ B)) x‖ ≤ (a + b) * ε * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have := nontrivial_of_ne x 0 hx
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  have hGram := (ContinuousLinearMap.norm_adjoint_comp_self_sub_adjoint_comp_self_le _ _).trans
    (norm_add_norm_mul_norm_sub_toContinuousLinearMap_le A B hA hB hAB)
  simpa only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
    ← adjoint_toContinuousLinearMap, coe_toContinuousLinearMap',
    LinearMap.sub_apply, LinearMap.comp_apply] using
    (ContinuousLinearMap.le_of_opNorm_le _ hGram x)

/-- **Pointwise target-Gram perturbation bound.** Bounds on two rectangular linear maps and
on their difference imply `‖(A A† - B B†) x‖ ≤ (a + b) ε ‖x‖` for each target vector.
The nontrivial source ensures that the three pointwise bounds have nonnegative constants. -/
theorem norm_self_comp_adjoint_sub_self_comp_adjoint_apply_le [Nontrivial E]
    (A B : E →ₗ[𝕜] F) {a b ε : ℝ}
    (hA : ∀ x, ‖A x‖ ≤ a * ‖x‖) (hB : ∀ x, ‖B x‖ ≤ b * ‖x‖)
    (hAB : ∀ x, ‖(A - B) x‖ ≤ ε * ‖x‖) (x : F) :
    ‖((A ∘ₗ A.adjoint) - (B ∘ₗ B.adjoint)) x‖ ≤ (a + b) * ε * ‖x‖ := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  have hGram := (ContinuousLinearMap.norm_self_comp_adjoint_sub_self_comp_adjoint_le _ _).trans
    (norm_add_norm_mul_norm_sub_toContinuousLinearMap_le A B hA hB hAB)
  simpa only [LinearMap.sub_apply, LinearMap.comp_apply,
    _root_.sub_apply, ContinuousLinearMap.comp_apply,
    ← adjoint_toContinuousLinearMap, coe_toContinuousLinearMap'] using
    (ContinuousLinearMap.le_of_opNorm_le _ hGram x)

end LinearMap
