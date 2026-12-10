/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
import TauCeti.Geometry.Manifold.Diffeomorph.VectorField

/-!
# Pulling smooth vector fields back along a diffeomorphism

A smooth diffeomorphism `h : M → N` pulls a vector field `X` on `N` back to the vector field
`h^* X = (dh)⁻¹ ∘ X ∘ h` on `M` (`VectorField.mpullback`). The pullback of a smooth vector field is
smooth, and pullback commutes with the Lie bracket of vector fields
(`VectorField.mpullback_mlieBracket`). This file packages pullback as an isomorphism of Lie
algebras between the smooth vector fields of `N` and of `M`, the sections of the tangent Lie
algebroids (`Diffeomorph.vectorFieldPullbackLieEquiv`), with inverse the pullback along `h⁻¹`.
Pullback along the identity is the identity, and pullback along a composite is the composite of
the pullbacks in the opposite order.

This is the naturality of the Lie algebra of vector fields under diffeomorphisms, through which
Lie subalgebras of vector fields defined by geometric structures, such as the vector fields
preserving a distribution, are transported along maps of those structures.

## Main definitions

* `Diffeomorph.vectorFieldPullbackLieEquiv`: the pullback `X ↦ h^* X` of smooth vector fields along
  a smooth diffeomorphism, as an isomorphism of Lie algebras.

## Main results

* `Diffeomorph.vectorFieldPullbackLieEquiv_symm`: its inverse is the pullback along `h⁻¹`.
* `Diffeomorph.vectorFieldPullbackLieEquiv_refl`,
  `Diffeomorph.vectorFieldPullbackLieEquiv_trans`: functoriality.
-/

public section

noncomputable section

open Bundle Manifold VectorField
open scoped ContDiff

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- **Pullback of smooth vector fields along a diffeomorphism**, `X ↦ h^* X = (dh)⁻¹ ∘ X ∘ h`,
as an isomorphism of Lie algebras from the smooth vector fields of `N` to those of `M`. Its inverse
is the pullback along `h⁻¹` (`Diffeomorph.vectorFieldPullbackLieEquiv_symm`). -/
def vectorFieldPullbackLieEquiv (h : M ≃ₘ⟮I, J⟯ N) :
    (TauCeti.LieAlgebroid.tangent J N).Sections ≃ₗ⁅ℝ⁆
      (TauCeti.LieAlgebroid.tangent I M).Sections where
  toFun X := (TauCeti.LieAlgebroid.tangent I M).sectionsEquiv.symm
    ⟨mpullback I J h ((TauCeti.LieAlgebroid.tangent J N).sectionsEquiv X),
      ((TauCeti.LieAlgebroid.tangent J N).sectionsEquiv X).contMDiff.mpullback_vectorField
        h.contMDiff (fun _ ↦ h.isInvertible_mfderiv (by simp)) (by simp)⟩
  invFun X := (TauCeti.LieAlgebroid.tangent J N).sectionsEquiv.symm
    ⟨mpullback J I h.symm ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv X),
      ((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv X).contMDiff.mpullback_vectorField
        h.symm.contMDiff (fun _ ↦ h.symm.isInvertible_mfderiv (by simp)) (by simp)⟩
  map_add' X Y := (TauCeti.LieAlgebroid.tangent I M).sectionsEquiv.injective <|
    ContMDiffSection.ext fun x ↦ by simp [mpullback_add]
  map_smul' c X := (TauCeti.LieAlgebroid.tangent I M).sectionsEquiv.injective <|
    ContMDiffSection.ext fun x ↦ by
      simp only [LinearEquiv.apply_symm_apply, ContMDiffSection.coeFn_mk]
      rw [LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower,
        LinearEquiv.apply_symm_apply, ContMDiffSection.coe_smul, ContMDiffSection.coe_smul,
        mpullback_const_smul]
      simp only [Pi.smul_apply, ContMDiffSection.coeFn_mk, RingHom.id_apply]
  map_lie' {X Y} := (TauCeti.LieAlgebroid.tangent I M).sectionsEquiv.injective <|
    ContMDiffSection.ext fun x ↦ by
      have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
      have : IsManifold J (minSmoothness ℝ 2) N := .of_le (n := ∞) (by simp)
      simp only [LinearEquiv.apply_symm_apply, ContMDiffSection.coeFn_mk,
        TauCeti.LieAlgebroid.coe_tangent_sectionsEquiv_lie]
      exact mpullback_mlieBracket
        (((TauCeti.LieAlgebroid.tangent J N).sectionsEquiv X).mdifferentiable (h x))
        (((TauCeti.LieAlgebroid.tangent J N).sectionsEquiv Y).mdifferentiable (h x))
        h.contMDiff.contMDiffAt (by simp)
  left_inv X := (TauCeti.LieAlgebroid.tangent J N).sectionsEquiv.injective <|
    ContMDiffSection.ext fun y ↦ by simp [mpullback_symm_mpullback]
  right_inv X := (TauCeti.LieAlgebroid.tangent I M).sectionsEquiv.injective <|
    ContMDiffSection.ext fun x ↦ by simp [mpullback_mpullback_symm]

/-- The pullback of a smooth vector field `X` along `h` is `h^* X`. -/
@[simp]
theorem coe_sectionsEquiv_vectorFieldPullbackLieEquiv (h : M ≃ₘ⟮I, J⟯ N)
    (X : (TauCeti.LieAlgebroid.tangent J N).Sections) :
    ⇑((TauCeti.LieAlgebroid.tangent I M).sectionsEquiv (h.vectorFieldPullbackLieEquiv X)) =
      mpullback I J h ((TauCeti.LieAlgebroid.tangent J N).sectionsEquiv X) := by
  simp [vectorFieldPullbackLieEquiv]

/-- The pullback of a smooth vector field `X` along `h` is `h^* X`, pointwise. -/
theorem sectionsEquiv_vectorFieldPullbackLieEquiv_apply (h : M ≃ₘ⟮I, J⟯ N)
    (X : (TauCeti.LieAlgebroid.tangent J N).Sections) (x : M) :
    (TauCeti.LieAlgebroid.tangent I M).sectionsEquiv (h.vectorFieldPullbackLieEquiv X) x =
      mpullback I J h ((TauCeti.LieAlgebroid.tangent J N).sectionsEquiv X) x := by
  rw [coe_sectionsEquiv_vectorFieldPullbackLieEquiv]

/-- The inverse of the pullback along `h` is the pullback along `h⁻¹`. -/
@[simp]
theorem vectorFieldPullbackLieEquiv_symm (h : M ≃ₘ⟮I, J⟯ N) :
    h.vectorFieldPullbackLieEquiv.symm = h.symm.vectorFieldPullbackLieEquiv :=
  LieEquiv.ext fun X ↦ (TauCeti.LieAlgebroid.tangent J N).sectionsEquiv.injective <|
    ContMDiffSection.ext fun y ↦ by
      rw [sectionsEquiv_vectorFieldPullbackLieEquiv_apply]
      simp [vectorFieldPullbackLieEquiv]

/-- Pulling a smooth vector field back along `h⁻¹` and then along `h` returns it. -/
@[simp]
theorem vectorFieldPullbackLieEquiv_symm_vectorFieldPullbackLieEquiv (h : M ≃ₘ⟮I, J⟯ N)
    (X : (TauCeti.LieAlgebroid.tangent I M).Sections) :
    h.vectorFieldPullbackLieEquiv (h.symm.vectorFieldPullbackLieEquiv X) = X := by
  rw [← vectorFieldPullbackLieEquiv_symm, LieEquiv.apply_symm_apply]

/-- Pulling a smooth vector field back along `h` and then along `h⁻¹` returns it. -/
@[simp]
theorem symm_vectorFieldPullbackLieEquiv_vectorFieldPullbackLieEquiv (h : M ≃ₘ⟮I, J⟯ N)
    (X : (TauCeti.LieAlgebroid.tangent J N).Sections) :
    h.symm.vectorFieldPullbackLieEquiv (h.vectorFieldPullbackLieEquiv X) = X := by
  rw [← vectorFieldPullbackLieEquiv_symm, LieEquiv.symm_apply_apply]

/-- Pulling smooth vector fields back along the identity is the identity. -/
@[simp]
theorem vectorFieldPullbackLieEquiv_refl :
    (Diffeomorph.refl I M ∞).vectorFieldPullbackLieEquiv = LieEquiv.refl :=
  LieEquiv.ext fun X ↦ (TauCeti.LieAlgebroid.tangent I M).sectionsEquiv.injective <|
    ContMDiffSection.ext fun x ↦ by
      rw [sectionsEquiv_vectorFieldPullbackLieEquiv_apply, coe_refl, mpullback_id,
        LieEquiv.refl_apply]

/-- Pulling smooth vector fields back along a composite of diffeomorphisms is pulling back along
the second and then along the first. -/
theorem vectorFieldPullbackLieEquiv_trans {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] [CompleteSpace E''] [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
    (h : M ≃ₘ⟮I, J⟯ N) (h' : N ≃ₘ⟮J, K⟯ P) :
    (h.trans h').vectorFieldPullbackLieEquiv =
      h'.vectorFieldPullbackLieEquiv.trans h.vectorFieldPullbackLieEquiv :=
  LieEquiv.ext fun X ↦ (TauCeti.LieAlgebroid.tangent I M).sectionsEquiv.injective <|
    ContMDiffSection.ext fun x ↦ by
      rw [LieEquiv.trans_apply, sectionsEquiv_vectorFieldPullbackLieEquiv_apply,
        sectionsEquiv_vectorFieldPullbackLieEquiv_apply, mpullback_trans _ _ (by simp)]
      congr 1
      ext y
      exact (sectionsEquiv_vectorFieldPullbackLieEquiv_apply h' X y).symm

end Diffeomorph
