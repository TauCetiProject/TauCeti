/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Map

/-!
# Real powers read through a non-isometric isomorphism

Let `T : H ≃L[ℂ] K` be an isomorphism of complex Hilbert spaces that need not preserve the inner
products, such as the reading of a fibre of a Hermitian vector bundle in a frame that is not
orthonormal. For a positive operator `a` on `H`, the operator `T a T⁻¹` on `K` is in general not
self-adjoint, so the real powers of `a` cannot be read off by applying the continuous functional
calculus of `K` to `T a T⁻¹`. They can be read off through the Gram operator
`G = (T⁻¹)† T⁻¹ : K → K` of the inner product of `H` transported to `K`, which is strictly positive
(`ContinuousLinearEquiv.isStrictlyPositive_adjoint_symm_comp_symm`):

`T a ^ z T⁻¹ = G ^ (-1/2) (G ^ (1/2) (T a T⁻¹) G ^ (-1/2)) ^ z G ^ (1/2)`

for every operator `a` on `H` and every real `z` (`ContinuousLinearEquiv.comp_rpow_comp_symm`).
Indeed `U = G ^ (1/2) T : H → K` is unitary, and `G ^ (1/2) (T a T⁻¹) G ^ (-1/2) = U a U⁻¹` is `a`
read through `U`, which commutes with real powers (`StarAlgEquiv.map_rpow`). In particular the
operator inside the power is strictly positive when `a` is
(`ContinuousLinearEquiv.isStrictlyPositive_rpow_mul_comp_mul_rpow`). When `T` depends smoothly
on a parameter, so do `G` and its powers, and this expresses the smooth dependence of the powers of
a smooth family of positive operators read in a smooth family of frames.
-/

public section

open scoped NNReal

namespace ContinuousLinearEquiv

open ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The Gram operator `(T⁻¹)† T⁻¹` of the inverse of an isomorphism of Hilbert spaces is strictly
positive. -/
theorem isStrictlyPositive_adjoint_symm_comp_symm (T : H ≃L[ℂ] K) :
    IsStrictlyPositive (adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) := by
  have hl : adjoint (T.symm : K →L[ℂ] H) ∘L adjoint (T : H →L[ℂ] K) = .id ℂ K := by
    rw [← adjoint_comp, ← adjoint_id]; congr 1; ext; simp
  have hr : adjoint (T : H →L[ℂ] K) ∘L adjoint (T.symm : K →L[ℂ] H) = .id ℂ H := by
    rw [← adjoint_comp, ← adjoint_id]; congr 1; ext; simp
  have hb : Function.Bijective (adjoint (T.symm : K →L[ℂ] H)) :=
    Function.bijective_iff_has_inverse.mpr ⟨adjoint (T : H →L[ℂ] K),
      fun x ↦ congr($hr x), fun x ↦ congr($hl x)⟩
  refine IsStrictlyPositive.iff_of_unital.mpr ⟨nonneg_iff_isPositive.mpr
    (isPositive_adjoint_comp_self _), ?_⟩
  exact isUnit_iff_bijective.mpr (hb.comp T.symm.bijective)

variable (T : H ≃L[ℂ] K)

/-- The map `G ^ (1 / 2) T` preserves inner products, where `G = (T⁻¹)† T⁻¹`. -/
private theorem inner_gram_rpow_half (u w : H) :
    inner ℂ (((adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (1 / 2 : ℝ)) (T u))
      (((adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (1 / 2 : ℝ)) (T w)) =
      inner ℂ u w := by
  set g := adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)
  have hg := T.isStrictlyPositive_adjoint_symm_comp_symm
  have hsa : IsSelfAdjoint (g ^ (1 / 2 : ℝ)) := CFC.rpow_nonneg.isSelfAdjoint
  have hsq : g ^ (1 / 2 : ℝ) * g ^ (1 / 2 : ℝ) = g := by
    rw [← CFC.rpow_add hg.isUnit, add_halves, CFC.rpow_one g hg.nonneg]
  have h2 : ∀ y, (g ^ (1 / 2 : ℝ)) ((g ^ (1 / 2 : ℝ)) y) = g y := fun y ↦ congr($hsq y)
  have h := adjoint_inner_left (g ^ (1 / 2 : ℝ)) ((g ^ (1 / 2 : ℝ)) (T w)) (T u)
  rw [hsa.adjoint_eq] at h
  rw [h, h2]
  simp [g, adjoint_inner_right]

/-- The unitary `G ^ (1 / 2) T : H ≃ₗᵢ[ℂ] K`, where `G = (T⁻¹)† T⁻¹`. -/
private noncomputable def gramIsometry : H ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofSurjective
    ((((adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (1 / 2 : ℝ)) ∘L
      (T : H →L[ℂ] K)).toLinearMap.isometryOfInner (inner_gram_rpow_half T))
    ((isUnit_iff_bijective.mp ((T.isStrictlyPositive_adjoint_symm_comp_symm).rpow _
      (1 / 2 : ℝ)).isUnit).2.comp T.surjective)

private theorem gramIsometry_apply (u : H) : gramIsometry T u =
    ((adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (1 / 2 : ℝ)) (T u) := rfl

private theorem gramIsometry_symm_apply (w : K) : (gramIsometry T).symm w =
    T.symm (((adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (-(1 / 2) : ℝ)) w) := by
  have hg := T.isStrictlyPositive_adjoint_symm_comp_symm
  rw [LinearIsometryEquiv.symm_apply_eq, gramIsometry_apply, apply_symm_apply]
  have h := congr($(CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hg) w)
  exact h.symm

/-- Reading an operator in the orthonormal frame `G ^ (1/2) T` is conjugating its reading through
`T` by `G ^ (1/2)`. -/
private theorem gramIsometry_conjStarAlgEquiv (b : H →L[ℂ] H) :
    (gramIsometry T).conjStarAlgEquiv b =
      (adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (1 / 2 : ℝ) *
        ((T : H →L[ℂ] K) ∘L b ∘L (T.symm : K →L[ℂ] H)) *
        (adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (-(1 / 2) : ℝ) := by
  ext w
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, gramIsometry_apply,
    gramIsometry_symm_apply]

/-- **Real powers read through an isomorphism.** For an isomorphism `T : H ≃L[ℂ] K` of Hilbert
spaces with Gram operator `G = (T⁻¹)† T⁻¹`, the real powers of every operator `a` on `H` read
through `T` are `T a ^ z T⁻¹ = G ^ (-1/2) (G ^ (1/2) (T a T⁻¹) G ^ (-1/2)) ^ z G ^ (1/2)`. -/
theorem comp_rpow_comp_symm (a : H →L[ℂ] H) (z : ℝ) :
    (T : H →L[ℂ] K) ∘L (a ^ z) ∘L (T.symm : K →L[ℂ] H) =
      (adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (-(1 / 2) : ℝ) *
        ((adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (1 / 2 : ℝ) *
          ((T : H →L[ℂ] K) ∘L a ∘L (T.symm : K →L[ℂ] H)) *
          (adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (-(1 / 2) : ℝ)) ^ z *
        (adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (1 / 2 : ℝ) := by
  have hg := T.isStrictlyPositive_adjoint_symm_comp_symm
  rw [← gramIsometry_conjStarAlgEquiv, ← StarAlgEquiv.map_rpow, gramIsometry_conjStarAlgEquiv,
    ← mul_assoc, ← mul_assoc,
    CFC.rpow_neg_mul_rpow _ hg, one_mul, mul_assoc, CFC.rpow_neg_mul_rpow _ hg, mul_one]

/-- For a strictly positive operator `a` on `H` and an isomorphism `T : H ≃L[ℂ] K` with Gram
operator `G = (T⁻¹)† T⁻¹`, the operator `G ^ (1/2) (T a T⁻¹) G ^ (-1/2)` on `K` is strictly
positive: it is `a` read in the orthonormal frame `G ^ (1/2) T`. -/
theorem isStrictlyPositive_rpow_mul_comp_mul_rpow {a : H →L[ℂ] H} (ha : IsStrictlyPositive a) :
    IsStrictlyPositive
      ((adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (1 / 2 : ℝ) *
          ((T : H →L[ℂ] K) ∘L a ∘L (T.symm : K →L[ℂ] H)) *
          (adjoint (T.symm : K →L[ℂ] H) ∘L (T.symm : K →L[ℂ] H)) ^ (-(1 / 2) : ℝ)) := by
  rw [← gramIsometry_conjStarAlgEquiv]
  exact ((gramIsometry T).conjStarAlgEquiv.isStrictlyPositive_map_iff).mpr ha

end ContinuousLinearEquiv
