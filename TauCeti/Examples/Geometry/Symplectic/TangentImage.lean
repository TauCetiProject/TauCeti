/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Isotropic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.SymplecticTangent
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Examples: symplectic, Lagrangian, isotropic and coisotropic submanifolds of `ℝ⁴`

Write `ℝ⁴` as `(ℝ × ℝ) × (ℝ × ℝ)` with coordinates `((q₁, p₁), (q₂, p₂))` and the constant
symplectic form `ω = dq₁ ∧ dp₁ + dq₂ ∧ dp₂`, the product of two copies of the area form `dq ∧ dp`
of the plane (`TauCeti.stdSymplecticForm`). These examples exercise the four tangent-image
predicates of a map into a symplectic manifold on embedded coordinate subspaces, and separate
them from one another. Unqualified names below are in `TauCeti.Examples.SymplecticTangentImage`.

* **A symplectic plane.** The plane `{q₂ = p₂ = 0}`, embedded by `(q₁, p₁) ↦ ((q₁, p₁), (0, 0))`,
  is a symplectic submanifold (`isSymplecticSubmanifoldEmbedding_inl`), and it is not isotropic
  (`not_isIsotropicMap_inl`), since `ω(∂_{q₁}, ∂_{p₁}) = 1`.
* **A Lagrangian plane.** The plane `{p₁ = p₂ = 0}`, embedded by
  `(q₁, q₂) ↦ ((q₁, 0), (q₂, 0))`, is a Lagrangian embedding
  (`isLagrangianEmbedding_prodMap_inl`), and it has no symplectic tangent images
  (`not_hasSymplecticTangentImages_prodMap_inl`).
* **Lines are isotropic.** Every line `t ↦ t a` through a nonzero vector `a` is an isotropic
  embedding (`isIsotropicEmbedding_toSpanSingleton`) and is not coisotropic
  (`not_isCoisotropicMap_toSpanSingleton`), since the coisotropic count `4 ≤ 2 · 1` fails.
* **Hypersurfaces are coisotropic.** Every immersion of a three-dimensional manifold into `ℝ⁴` is
  coisotropic, its tangent images having codimension one
  (`TauCeti.SmoothTwoForm.IsNondegenerate.isCoisotropicMap_of_finrank_le_finrank_add_one`). For
  instance the hyperplane `{p₂ = 0}`, embedded by `((q₁, p₁), q₂) ↦ ((q₁, p₁), (q₂, 0))`, is a
  coisotropic embedding (`isCoisotropicEmbedding_prodMap_id_inl`); it is not isotropic
  (`not_isIsotropicMap_prodMap_id_inl`), since the isotropic count `2 · 3 ≤ 4` fails.
* **A point in the plane.** In the plane `ℝ × ℝ` with `dq ∧ dp`, the origin, embedded as the
  image of the zero-dimensional space `Fin 0 → ℝ`, is an isotropic embedding
  (`isIsotropicEmbedding_zero`), since its source has dimension `0 ≤ 1` and so every tangent
  image is isotropic. It is not coisotropic (`not_isCoisotropicMap_zero`), since the coisotropic
  count `2 ≤ 2 · 0` fails.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.3 (symplectic, isotropic, coisotropic and Lagrangian subspaces).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 2.1.
-/

public section

noncomputable section

open Module Manifold ContinuousLinearMap
open scoped Manifold ContDiff

namespace TauCeti.Examples.SymplecticTangentImage

open SmoothTwoForm.IsNondegenerate

/-! ### The symplectic plane `{q₂ = p₂ = 0}` -/

/-- **The plane `{q₂ = p₂ = 0}` is symplectic.** The embedding
`(q₁, p₁) ↦ ((q₁, p₁), (0, 0))` of the plane into `ℝ⁴` is a symplectic submanifold embedding for
`dq₁ ∧ dp₁ + dq₂ ∧ dp₂`. -/
theorem isSymplecticSubmanifoldEmbedding_inl :
    (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsSymplecticSubmanifoldEmbedding
      𝓘(ℝ, ℝ × ℝ) (inl ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
  (isSymplecticSubmanifoldEmbedding_iff_of_isSmoothEmbedding
    (isSmoothEmbedding_of_injective fun _ _ h ↦ congrArg Prod.fst h)).2
    (SymplecticForm.hasSymplecticTangentImages_inl _ _)

/-- **The plane `{q₂ = p₂ = 0}` is not isotropic**: `ω(∂_{q₁}, ∂_{p₁}) = 1`. -/
theorem not_isIsotropicMap_inl :
    ¬ (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsIsotropicMap
      𝓘(ℝ, ℝ × ℝ) (inl ℝ (ℝ × ℝ) (ℝ × ℝ)) := fun h ↦ by
  have h₀ := isIsotropicMap_iff.1 h 0 ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  rw [SymplecticForm.eval₂_constSmooth_mfderiv_continuousLinearMap _ (inl ℝ (ℝ × ℝ) (ℝ × ℝ)) 0
    ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))] at h₀
  simp at h₀

/-! ### The Lagrangian plane `{p₁ = p₂ = 0}` -/

/-- The embedding `(q₁, q₂) ↦ ((q₁, 0), (q₂, 0))` of the plane `{p₁ = p₂ = 0}` is isotropic: the
form `dq₁ ∧ dp₁ + dq₂ ∧ dp₂` vanishes on pairs of vectors with zero momentum components. -/
private theorem isIsotropicMap_prodMap_inl :
    (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsIsotropicMap
      𝓘(ℝ, ℝ × ℝ) ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ)) := by
  have key : ∀ v w : ℝ × ℝ, (stdSymplecticForm (V := ℝ)).prod stdSymplecticForm
      ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ) v) ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ) w) = 0 := by
    rintro ⟨v₁, v₂⟩ ⟨w₁, w₂⟩
    simp
  exact isIsotropicMap_iff.2 fun x v w ↦
    (SymplecticForm.eval₂_constSmooth_mfderiv_continuousLinearMap _ _ x v w).trans (key v w)

/-- **The plane `{p₁ = p₂ = 0}` is Lagrangian.** The embedding `(q₁, q₂) ↦ ((q₁, 0), (q₂, 0))`
of the plane into `ℝ⁴` is a Lagrangian embedding for `dq₁ ∧ dp₁ + dq₂ ∧ dp₂`. -/
theorem isLagrangianEmbedding_prodMap_inl :
    (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsLagrangianEmbedding
      𝓘(ℝ, ℝ × ℝ) ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ)) := by
  have hf : IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞
      ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ)) :=
    isSmoothEmbedding_of_injective fun _ _ h ↦ by simp_all [Prod.ext_iff]
  refine (isLagrangianEmbedding_iff_of_isSmoothEmbedding hf).2
    (isIsotropicMap_prodMap_inl.isLagrangianMap_of_finrank
      (hf.isImmersion.mfderiv_injective (by simp)) ?_)
  simp

/-- **The plane `{p₁ = p₂ = 0}` is not symplectic.** A nonzero Lagrangian subspace carries the zero
restriction of `ω`, so the Lagrangian plane has no symplectic tangent images. -/
theorem not_hasSymplecticTangentImages_prodMap_inl :
    ¬ (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).HasSymplecticTangentImages
      𝓘(ℝ, ℝ × ℝ) ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ)) := fun h ↦ by
  have hiso := (SymplecticForm.isLagrangianMap_continuousLinearMap_iff _ _).1
    isLagrangianEmbedding_prodMap_inl.isLagrangianMap
  have hbot := hiso.isIsotropic.eq_bot_of_isSymplectic
    ((SymplecticForm.hasSymplecticTangentImages_continuousLinearMap_iff _ _).1 h)
  have hmem : (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) ∈
      LinearMap.range ((inl ℝ ℝ ℝ).prodMap (inl ℝ ℝ ℝ)).toLinearMap :=
    ⟨((1 : ℝ), (0 : ℝ)), by simp⟩
  rw [hbot, Submodule.mem_bot] at hmem
  simp at hmem

/-! ### Lines -/

/-- **Lines in `ℝ⁴` are isotropic.** For a nonzero vector `a`, the line `t ↦ t a` is an isotropic
embedding for `dq₁ ∧ dp₁ + dq₂ ∧ dp₂`, like every map from a one-dimensional manifold. -/
theorem isIsotropicEmbedding_toSpanSingleton {a : (ℝ × ℝ) × (ℝ × ℝ)} (ha : a ≠ 0) :
    (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsIsotropicEmbedding
      𝓘(ℝ, ℝ) (toSpanSingleton ℝ a) :=
  (isIsotropicEmbedding_iff_of_isSmoothEmbedding
    (isSmoothEmbedding_of_injective (smul_left_injective ℝ ha))).2
    (isIsotropicMap_of_finrank_le_one (by simp))

/-- **Lines in `ℝ⁴` are not coisotropic**: a coisotropic map comes from a manifold of at least
half the dimension, and `4 ≤ 2 · 1` fails. -/
theorem not_isCoisotropicMap_toSpanSingleton (a : (ℝ × ℝ) × (ℝ × ℝ)) :
    ¬ (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsCoisotropicMap
      𝓘(ℝ, ℝ) (toSpanSingleton ℝ a) := fun h ↦ by
  have := h.finrank_le_two_mul_finrank 0
  simp at this

/-! ### Hypersurfaces -/

/-- **The hyperplane `{p₂ = 0}` is coisotropic.** The embedding
`((q₁, p₁), q₂) ↦ ((q₁, p₁), (q₂, 0))` of the hyperplane into `ℝ⁴` is a coisotropic embedding
for `dq₁ ∧ dp₁ + dq₂ ∧ dp₂`, like every immersed hypersurface: its tangent images have
codimension one. -/
theorem isCoisotropicEmbedding_prodMap_id_inl :
    (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsCoisotropicEmbedding
      𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (inl ℝ ℝ ℝ)) := by
  have hf : IsSmoothEmbedding 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (inl ℝ ℝ ℝ)) :=
    isSmoothEmbedding_of_injective fun _ _ h ↦ by simp_all [Prod.ext_iff]
  exact (isCoisotropicEmbedding_iff_of_isSmoothEmbedding hf).2
    (isCoisotropicMap_of_finrank_le_finrank_add_one (by simp)
      (hf.isImmersion.mfderiv_injective (by simp)))

/-- **The hyperplane `{p₂ = 0}` is not isotropic**: an isotropic immersion comes from a manifold
of at most half the dimension, and `2 · 3 ≤ 4` fails. -/
theorem not_isIsotropicMap_prodMap_id_inl :
    ¬ (SymplecticForm.isNondegenerate_constSmooth
        ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm)).IsIsotropicMap
      𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap (inl ℝ ℝ ℝ)) := fun h ↦ by
  have := h.two_mul_finrank_le
    (isCoisotropicEmbedding_prodMap_id_inl.isImmersion.mfderiv_injective (by simp) 0)
  simp at this

/-! ### A point in the plane -/

/-- **A point of the plane is isotropic.** The origin of `ℝ × ℝ`, the image of the
zero-dimensional space `Fin 0 → ℝ` under the zero map, is an isotropic embedding for `dq ∧ dp`:
its source has dimension `0 ≤ 1`, so every tangent image is isotropic. -/
theorem isIsotropicEmbedding_zero :
    (SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := ℝ))).IsIsotropicEmbedding
      𝓘(ℝ, Fin 0 → ℝ) (0 : (Fin 0 → ℝ) →L[ℝ] ℝ × ℝ) :=
  (isIsotropicEmbedding_iff_of_isSmoothEmbedding
    (isSmoothEmbedding_of_injective (Function.injective_of_subsingleton _))).2
    (isIsotropicMap_of_finrank_le_one (by simp))

/-- **A point of the plane is not coisotropic**: the coisotropic count `2 ≤ 2 · 0` fails. -/
theorem not_isCoisotropicMap_zero :
    ¬ (SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := ℝ))).IsCoisotropicMap
      𝓘(ℝ, Fin 0 → ℝ) (0 : (Fin 0 → ℝ) →L[ℝ] ℝ × ℝ) := fun h ↦ by
  have := h.finrank_le_two_mul_finrank 0
  simp at this

end TauCeti.Examples.SymplecticTangentImage
