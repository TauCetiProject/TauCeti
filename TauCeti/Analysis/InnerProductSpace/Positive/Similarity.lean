/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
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
Indeed `U = G ^ (1/2) T : H → K` is unitary: `G ^ (1/2)` is the modulus `|T⁻¹|` of the inverse,
so `U` is the adjoint of the polar factor of `T⁻¹`
(`ContinuousLinearEquiv.adjoint_polarFactor_symm`), the inverse of its polar isometry
(`ContinuousLinearMap.polarIsometry`). Then `G ^ (1/2) (T a T⁻¹) G ^ (-1/2) = U a U⁻¹` is `a`
read through `U` (`ContinuousLinearEquiv.exists_linearIsometryEquiv_conjStarAlgEquiv_apply`),
which commutes with real powers (`StarAlgHomClass.map_rpow`). In particular the operator inside
the power is strictly positive when `a` is
(`ContinuousLinearEquiv.isStrictlyPositive_rpow_mul_comp_mul_rpow`). When `T` depends smoothly
on a parameter, so do `G` and its powers, and this expresses the smooth dependence of the powers of
a smooth family of positive operators read in a smooth family of frames.

The same orthonormal frames `G ^ (1/2) T`
(`ContinuousLinearEquiv.exists_linearIsometryEquiv_apply_eq`) read the polar factor `pol(a)` of an
operator `a : H → H'` between two such Hilbert spaces through isomorphisms `T : H ≃L[ℂ] K` and
`T' : H' ≃L[ℂ] K'`, with `G' = (T'⁻¹)† T'⁻¹`:

`T' pol(a) T⁻¹ = G' ^ (-1/2) pol(G' ^ (1/2) (T' a T⁻¹) G ^ (-1/2)) G ^ (1/2)`

(`ContinuousLinearEquiv.comp_polarFactor_comp_symm`), since the polar factor commutes with
unitaries.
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

/-- The adjoint of the polar factor of `T⁻¹` is `G ^ (1 / 2) T`, where `G = (T⁻¹)† T⁻¹` is the Gram
operator of the inverse: `G ^ (1 / 2)` is the modulus `|T⁻¹|`, which is `V† T⁻¹` for the polar
factor `V` of `T⁻¹`. -/
theorem adjoint_polarFactor_symm :
    adjoint (T.symm : K →L[ℂ] H).polarFactor =
      (T.symm.gram ^ (1 / 2 : ℝ)) ∘L (T : H →L[ℂ] K) := by
  rw [gram_def, ← CFC.sqrt_eq_rpow, ← modulus_eq_sqrt, ← adjoint_polarFactor_comp, comp_assoc]
  ext u
  simp

/-- **`G ^ (1 / 2) T` is unitary.** For an isomorphism `T : H ≃L[ℂ] K` of Hilbert spaces, with
`G = (T⁻¹)† T⁻¹` the Gram operator of the inverse, there is a unitary `U : H ≃ₗᵢ[ℂ] K` with
`U u = G ^ (1 / 2) (T u)` and `U⁻¹ w = T⁻¹ (G ^ (-1 / 2) w)`: the inverse of the polar isometry of
`T⁻¹`, which is `G ^ (1 / 2) T` by `ContinuousLinearEquiv.adjoint_polarFactor_symm`. It is the
orthonormal frame obtained from the frame `T`. -/
theorem exists_linearIsometryEquiv_apply_eq :
    ∃ U : H ≃ₗᵢ[ℂ] K, (∀ u, U u = (T.symm.gram ^ (1 / 2 : ℝ)) (T u)) ∧
      ∀ w, U.symm w = T.symm ((T.symm.gram ^ (-(1 / 2) : ℝ)) w) := by
  -- The polar factor `V` of `T⁻¹` is a coisometry, `V V† = 1`, so it is a unitary `W : K ≃ H`.
  have hV : ∀ u, (T.symm : K →L[ℂ] H).polarIsometry T.symm.injective
      (adjoint (T.symm : K →L[ℂ] H).polarFactor u) = u := fun u ↦
    (congrFun (coe_polarIsometry _ T.symm.injective) _).trans
      congr($(polarFactor_comp_adjoint_polarFactor_of_denseRange T.symm.surjective.denseRange) u)
  set W := LinearIsometryEquiv.ofSurjective
    ((T.symm : K →L[ℂ] H).polarIsometry T.symm.injective) fun u ↦ ⟨_, hV u⟩
  have hW : ∀ u, W.symm u = (T.symm.gram ^ (1 / 2 : ℝ)) (T u) := fun u ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq, ← coe_coe T, ← comp_apply, ← adjoint_polarFactor_symm]
    exact (hV u).symm
  refine ⟨W.symm, hW, fun w ↦ ?_⟩
  rw [LinearIsometryEquiv.symm_symm, ← W.eq_symm_apply, hW, apply_symm_apply]
  exact congr($(CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) T.symm.isStrictlyPositive_gram) w).symm

/-- **Operators read through the orthonormal frame.** For an isomorphism `T : H ≃L[ℂ] K` of
Hilbert spaces, with `G = (T⁻¹)† T⁻¹` the Gram operator of the inverse, there is a unitary
`U : H ≃ₗᵢ[ℂ] K` such that reading an operator `b` on `H` through `U` is conjugating its reading
through `T` by `G ^ (1 / 2)`: `U b U⁻¹ = G ^ (1 / 2) (T b T⁻¹) G ^ (-1 / 2)`. -/
theorem exists_linearIsometryEquiv_conjStarAlgEquiv_apply :
    ∃ U : H ≃ₗᵢ[ℂ] K, ∀ b : H →L[ℂ] H, U.conjStarAlgEquiv b =
      T.symm.gram ^ (1 / 2 : ℝ) * ((T : H →L[ℂ] K) ∘L b ∘L (T.symm : K →L[ℂ] H)) *
        T.symm.gram ^ (-(1 / 2) : ℝ) := by
  obtain ⟨U, hU, hUs⟩ := T.exists_linearIsometryEquiv_apply_eq
  refine ⟨U, fun b ↦ ?_⟩
  ext w
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hU, hUs]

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
  obtain ⟨U, hU⟩ := T.exists_linearIsometryEquiv_conjStarAlgEquiv_apply
  rw [← hU, ← StarAlgHomClass.map_rpow U.conjStarAlgEquiv U.conjStarAlgEquiv.injective, hU,
    ← mul_assoc, ← mul_assoc, CFC.rpow_neg_mul_rpow _ hg, one_mul, mul_assoc,
    CFC.rpow_neg_mul_rpow _ hg, mul_one]

/-- For a strictly positive operator `a` on `H` and an isomorphism `T : H ≃L[ℂ] K`, with
`G = (T⁻¹)† T⁻¹` the Gram operator of the inverse, the operator `G ^ (1/2) (T a T⁻¹) G ^ (-1/2)`
on `K` is strictly positive: it is `a` read in the orthonormal frame `G ^ (1/2) T`. -/
theorem isStrictlyPositive_rpow_mul_comp_mul_rpow {a : H →L[ℂ] H} (ha : IsStrictlyPositive a) :
    IsStrictlyPositive (T.symm.gram ^ (1 / 2 : ℝ) *
      ((T : H →L[ℂ] K) ∘L a ∘L (T.symm : K →L[ℂ] H)) * T.symm.gram ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨U, hU⟩ := T.exists_linearIsometryEquiv_conjStarAlgEquiv_apply
  rw [← hU]
  exact (StarAlgHomClass.isStrictlyPositive_map_iff U.conjStarAlgEquiv
    U.conjStarAlgEquiv.injective).mpr ha

/-- **The polar factor read through isomorphisms.** For isomorphisms `T : H ≃L[ℂ] K` and
`T' : H' ≃L[ℂ] K'` of Hilbert spaces, with `G = (T⁻¹)† T⁻¹` and `G' = (T'⁻¹)† T'⁻¹` the Gram
operators of the inverses, the polar factor of every operator `a : H → H'` read through `T` and
`T'` is
`T' U(a) T⁻¹ = G' ^ (-1/2) U(G' ^ (1/2) (T' a T⁻¹) G ^ (-1/2)) G ^ (1/2)`,
where `U(b)` is the polar factor of `b`: the operator inside is `a` read in the orthonormal frames
`G ^ (1/2) T` and `G' ^ (1/2) T'`, and the polar factor commutes with unitaries
(`ContinuousLinearMap.polarFactor_conj`). -/
theorem comp_polarFactor_comp_symm {H' K' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] (T' : H' ≃L[ℂ] K') (a : H →L[ℂ] H') :
    (T' : H' →L[ℂ] K') ∘L a.polarFactor ∘L (T.symm : K →L[ℂ] H) =
      (T'.symm.gram ^ (-(1 / 2) : ℝ)) ∘L
        ((T'.symm.gram ^ (1 / 2 : ℝ)) ∘L ((T' : H' →L[ℂ] K') ∘L a ∘L (T.symm : K →L[ℂ] H)) ∘L
          (T.symm.gram ^ (-(1 / 2) : ℝ))).polarFactor ∘L (T.symm.gram ^ (1 / 2 : ℝ)) := by
  obtain ⟨U, -, hUs⟩ := T.exists_linearIsometryEquiv_apply_eq
  obtain ⟨U', hU', -⟩ := T'.exists_linearIsometryEquiv_apply_eq
  -- The operator inside the polar factor is `a` read through the unitaries `U` and `U'`.
  have hconj : (T'.symm.gram ^ (1 / 2 : ℝ)) ∘L ((T' : H' →L[ℂ] K') ∘L a ∘L
      (T.symm : K →L[ℂ] H)) ∘L (T.symm.gram ^ (-(1 / 2) : ℝ)) =
      (U' : H' →L[ℂ] K') ∘L a ∘L (U.symm : K →L[ℂ] H) := by
    ext w
    simp [hU', hUs]
  rw [hconj, polarFactor_conj]
  -- The powers `G ^ (-1/2)` and `G ^ (1/2)` of the strictly positive Gram operators cancel.
  have hK : ∀ y, (T.symm.gram ^ (-(1 / 2) : ℝ)) ((T.symm.gram ^ (1 / 2 : ℝ)) y) = y := fun y ↦
    by simpa using congr($(CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) T.symm.isStrictlyPositive_gram) y)
  have hK' : ∀ y, (T'.symm.gram ^ (-(1 / 2) : ℝ)) ((T'.symm.gram ^ (1 / 2 : ℝ)) y) = y := fun y ↦
    by simpa using congr($(CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) T'.symm.isStrictlyPositive_gram) y)
  ext w
  simp only [comp_apply, LinearIsometryEquiv.coe_coe'', hU', hUs, hK, hK']
  simp

end ContinuousLinearEquiv
