/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Map

/-!
# Real powers read through a non-isometric isomorphism

Let `T : H ≃L[ℂ] K` be an isomorphism of complex Hilbert spaces that need not preserve the inner
products, such as the reading of a fibre of a Hermitian vector bundle in a frame that is not
orthonormal. For a positive operator `a` on `H`, the operator `T a T⁻¹` on `K` is in general not
self-adjoint, so the real powers of `a` cannot be read off by applying the continuous functional
calculus of `K` to `T a T⁻¹`. They can be read off through the Gram operator
`G = (T⁻¹)† T⁻¹ : K → K` of the inverse, which represents the inner product of `H` transported to
`K` and is strictly positive (`ContinuousLinearEquiv.gram`,
`ContinuousLinearEquiv.isStrictlyPositive_gram`):

`T a ^ z T⁻¹ = G ^ (-1/2) (G ^ (1/2) (T a T⁻¹) G ^ (-1/2)) ^ z G ^ (1/2)`

for every operator `a` on `H` and every real `z` (`ContinuousLinearEquiv.comp_rpow_comp_symm`).
Indeed `U = G ^ (1/2) T : H → K` is unitary (`ContinuousLinearEquiv.gramIsometry`), since
`G ^ (1/2)` is the modulus `|T⁻¹|` of the inverse, and `G ^ (1/2) (T a T⁻¹) G ^ (-1/2) = U a U⁻¹`
is `a` read through `U`, which commutes with real powers (`StarAlgHomClass.map_rpow`). In
particular the operator inside the power is strictly positive when `a` is
(`ContinuousLinearEquiv.isStrictlyPositive_rpow_mul_comp_mul_rpow`). When `T` depends smoothly
on a parameter, so do `G` and its powers, and this expresses the smooth dependence of the powers of
a smooth family of positive operators read in a smooth family of frames.
-/

public section

open scoped NNReal

namespace ContinuousLinearEquiv

open ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (T : H ≃L[ℂ] K)

/-- The **Gram operator** `T† T` of an isomorphism `T : H ≃L[ℂ] K` of Hilbert spaces: the
operator on `H` representing the inner product of `K` pulled back by `T`,
`⟪u, T† T u'⟫ = ⟪T u, T u'⟫` (`ContinuousLinearEquiv.inner_gram_apply`). The Gram operator
`T.symm.gram = (T⁻¹)† T⁻¹` of the inverse represents the inner product of `H` transported to `K`. -/
noncomputable def gram : H →L[ℂ] H :=
  adjoint (T : H →L[ℂ] K) ∘L (T : H →L[ℂ] K)

/-- The Gram operator is `T† T`. -/
theorem gram_def : T.gram = adjoint (T : H →L[ℂ] K) ∘L (T : H →L[ℂ] K) := by
  rfl

/-- The Gram operator represents the inner product of `K` pulled back to `H` by `T`. -/
theorem inner_gram_apply (u u' : H) : inner ℂ u (T.gram u') = inner ℂ (T u) (T u') := by
  rw [gram_def, comp_apply, adjoint_inner_right, coe_coe]

/-- The Gram operator of an isomorphism of Hilbert spaces is strictly positive. -/
theorem isStrictlyPositive_gram : IsStrictlyPositive T.gram :=
  isStrictlyPositive_adjoint_comp_self_of_isInvertible isInvertible_equiv

/-- The square root `G ^ (1 / 2)` of the Gram operator is the modulus `|T|`. -/
theorem gram_rpow_half : T.gram ^ (1 / 2 : ℝ) = (T : H →L[ℂ] K).modulus := by
  rw [modulus_eq_sqrt, CFC.sqrt_eq_rpow, gram_def]

/-- The unitary `G ^ (1 / 2) T : H ≃ₗᵢ[ℂ] K`, where `G = (T⁻¹)† T⁻¹` is the Gram operator of the
inverse: it preserves norms since `G ^ (1 / 2) = |T⁻¹|` and `‖|T⁻¹| (T u)‖ = ‖T⁻¹ (T u)‖ = ‖u‖`. -/
noncomputable def gramIsometry : H ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := ((T.symm.gram ^ (1 / 2 : ℝ)) ∘L (T : H →L[ℂ] K)).toLinearMap
      norm_map' := fun u ↦ by
        rw [ContinuousLinearMap.coe_coe, comp_apply, gram_rpow_half, norm_modulus_apply, coe_coe,
          coe_coe, symm_apply_apply] }
    ((isUnit_iff_bijective.mp (T.symm.isStrictlyPositive_gram.rpow _ (1 / 2 : ℝ)).isUnit).2.comp
      T.surjective)

/-- The unitary `G ^ (1 / 2) T` applied to a vector. -/
@[simp]
theorem gramIsometry_apply (u : H) : T.gramIsometry u = (T.symm.gram ^ (1 / 2 : ℝ)) (T u) := by
  rfl

/-- The inverse of the unitary `G ^ (1 / 2) T` is `T⁻¹ G ^ (-1 / 2)`. -/
@[simp]
theorem gramIsometry_symm_apply (w : K) :
    T.gramIsometry.symm w = T.symm ((T.symm.gram ^ (-(1 / 2) : ℝ)) w) := by
  rw [LinearIsometryEquiv.symm_apply_eq, gramIsometry_apply, apply_symm_apply]
  exact congr($(CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) T.symm.isStrictlyPositive_gram) w).symm

/-- Reading an operator in the orthonormal frame `G ^ (1/2) T` is conjugating its reading through
`T` by `G ^ (1/2)`, where `G = (T⁻¹)† T⁻¹` is the Gram operator of the inverse. -/
theorem gramIsometry_conjStarAlgEquiv_apply (b : H →L[ℂ] H) :
    T.gramIsometry.conjStarAlgEquiv b =
      T.symm.gram ^ (1 / 2 : ℝ) * ((T : H →L[ℂ] K) ∘L b ∘L (T.symm : K →L[ℂ] H)) *
        T.symm.gram ^ (-(1 / 2) : ℝ) := by
  ext w
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

/-- **Real powers read through an isomorphism.** For an isomorphism `T : H ≃L[ℂ] K` of Hilbert
spaces, with `G = (T⁻¹)† T⁻¹` the Gram operator of the inverse, the real powers of every operator
`a` on `H` read through `T` are
`T a ^ z T⁻¹ = G ^ (-1/2) (G ^ (1/2) (T a T⁻¹) G ^ (-1/2)) ^ z G ^ (1/2)`. -/
theorem comp_rpow_comp_symm (a : H →L[ℂ] H) (z : ℝ) :
    (T : H →L[ℂ] K) ∘L (a ^ z) ∘L (T.symm : K →L[ℂ] H) =
      T.symm.gram ^ (-(1 / 2) : ℝ) *
        (T.symm.gram ^ (1 / 2 : ℝ) * ((T : H →L[ℂ] K) ∘L a ∘L (T.symm : K →L[ℂ] H)) *
          T.symm.gram ^ (-(1 / 2) : ℝ)) ^ z * T.symm.gram ^ (1 / 2 : ℝ) := by
  have hg := T.symm.isStrictlyPositive_gram
  rw [← gramIsometry_conjStarAlgEquiv_apply,
    ← StarAlgHomClass.map_rpow T.gramIsometry.conjStarAlgEquiv
      T.gramIsometry.conjStarAlgEquiv.injective,
    gramIsometry_conjStarAlgEquiv_apply, ← mul_assoc, ← mul_assoc, CFC.rpow_neg_mul_rpow _ hg,
    one_mul, mul_assoc, CFC.rpow_neg_mul_rpow _ hg, mul_one]

/-- For a strictly positive operator `a` on `H` and an isomorphism `T : H ≃L[ℂ] K`, with
`G = (T⁻¹)† T⁻¹` the Gram operator of the inverse, the operator `G ^ (1/2) (T a T⁻¹) G ^ (-1/2)`
on `K` is strictly positive: it is `a` read in the orthonormal frame `G ^ (1/2) T`. -/
theorem isStrictlyPositive_rpow_mul_comp_mul_rpow {a : H →L[ℂ] H} (ha : IsStrictlyPositive a) :
    IsStrictlyPositive (T.symm.gram ^ (1 / 2 : ℝ) *
      ((T : H →L[ℂ] K) ∘L a ∘L (T.symm : K →L[ℂ] H)) * T.symm.gram ^ (-(1 / 2) : ℝ)) := by
  rw [← gramIsometry_conjStarAlgEquiv_apply]
  exact (StarAlgHomClass.isStrictlyPositive_map_iff T.gramIsometry.conjStarAlgEquiv
    T.gramIsometry.conjStarAlgEquiv.injective).mpr ha

end ContinuousLinearEquiv
