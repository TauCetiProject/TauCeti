/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Pulling Sobolev one-forms back along a diffeomorphism

Let `M` and `N` be smooth Hausdorff manifolds without boundary modelled on a finite-dimensional
real inner product space `E`, carrying finite bundle atlases (so they are compact), let
`φ : M → N` be a smooth diffeomorphism and `F` a finite-dimensional real normed space. An
`F`-valued one-form `θ` on `N` pulls back to the one-form

`φ^* θ : x ↦ θ (φ x) ∘ dφ_x`

on `M`. This file shows that the pullback is a continuous linear map between the Sobolev spaces
of one-forms

`W^{k,p}(N; T^*N ⊗ F) → W^{k,p}(M; T^*M ⊗ F)`,  `[θ] ↦ [φ^* θ]`,

for every order `k` and every `1 ≤ p ≤ ∞`, and for any finite bundle atlases on either side
(`TauCeti.SobolevSection.compDiffeomorphOneFormL`). It is functorial
(`TauCeti.SobolevSection.compDiffeomorphOneFormL_refl`,
`TauCeti.SobolevSection.compDiffeomorphOneFormL_trans`), hence an isomorphism of Banach spaces with
inverse the pullback along `φ⁻¹` (`TauCeti.SobolevSection.compDiffeomorphOneFormEquiv`), and an
involutive diffeomorphism gives a continuous involution of the Sobolev one-forms
(`TauCeti.SobolevSection.compDiffeomorphOneFormL_comp_self`). Together with the pullback of
sections of trivial bundles (`TauCeti.SobolevSection.compDiffeomorphL`), this is how the deck
translation of a double cover of a torus `ℂ ⧸ Λ'` acts on the Sobolev functions `W^{1,p}` and on
the `Lᵖ` one-forms `SobolevSection A.tangentHom μ p 0`, which contain the target of the realization
of a Cauchy–Riemann operator on the cover.

**Construction.** The pullback `θ ↦ φ^* θ` is a smooth map of sections covering `φ`
(`TauCeti.IsSmoothSectionMap`), from `Hom(TN, N × F)` to `Hom(TM, M × F)`, so it acts on Sobolev
sections (`TauCeti.SobolevSection.sectionMapL`). For one-forms with values in an arbitrary vector
bundle `V → N`, the pullback lands in `Hom(TM, φ^* V)` instead
(`TauCeti.SobolevSection.formPullbackEquivL`).

## Main definitions

* `TauCeti.SobolevSection.compDiffeomorphOneFormL`: the pullback of Sobolev one-forms.
* `TauCeti.SobolevSection.compDiffeomorphOneFormEquiv`: the pullback as an isomorphism.

## Main results

* `TauCeti.SobolevSection.Represents.compDiffeomorphOneFormL`: the pullback of the class of `θ`
  is the class of `φ^* θ`.
* `TauCeti.SobolevSection.compDiffeomorphOneFormL_refl`,
  `TauCeti.SobolevSection.compDiffeomorphOneFormL_trans`: functoriality.
* `TauCeti.SobolevSection.compDiffeomorphOneFormL_comp_self`: the pullback along an involution is
  an involution.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), §2.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

/-! ### Pullback of one-forms along a diffeomorphism -/

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (A : FiniteBundleAtlas E M F (Trivial M F)) (B : FiniteBundleAtlas E N F (Trivial N F))
  (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- The pullback `θ ↦ (x ↦ θ (φ x) ∘ dφ_x)` of one-forms with values in a trivial bundle, as a
linear map of sections. -/
private def oneFormPullback :
    (∀ y : N, TangentSpace 𝓘(ℝ, E) y →L[ℝ] Trivial N F y) →ₗ[ℝ]
      ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] Trivial M F x where
  toFun θ x := (θ (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [T2Space N] [FiniteDimensional ℝ F] in
/-- The pullback of one-forms with values in a trivial bundle is a smooth map of sections. -/
private theorem isSmoothSectionMap_oneFormPullback :
    IsSmoothSectionMap E (E →L[ℝ] F) (E →L[ℝ] F) φ (oneFormPullback φ (F := F)) where
  map_smul_fun _ _ := rfl
  contMDiff_apply θ := by
    -- The pullback is smooth as a section of `Hom(TM, φ^* (N × F))`, and `φ^* (N × F) = M × F`.
    have h := ((Bundle.Pullback.contMDiff_iff φ φ.contMDiff).1 ((contMDiff_hom_bundle_iff _).1
      ((φ.contMDiff_formPullback_iff (V := Trivial N F) (by simp) θ).2 θ.contMDiff))).2
    exact (contMDiff_hom_bundle_iff _).2 (Bundle.Trivial.contMDiff_mk_iff.2
      ⟨contMDiff_proj _, (Bundle.Trivial.contMDiff_snd.comp h).congr fun p ↦ by
        simp only [Function.comp_apply, Pullback.lift_mk, formPullback_apply]
        rfl⟩)

/-- **Pullback of Sobolev one-forms along a diffeomorphism.** For a smooth diffeomorphism
`φ : M → N` of compact Hausdorff manifolds, the continuous linear map
`W^{k,p}(N; T^*N ⊗ F) → W^{k,p}(M; T^*M ⊗ F)` sending the class of a one-form `θ` to the class of
`x ↦ θ (φ x) ∘ dφ_x` (`TauCeti.SobolevSection.Represents.compDiffeomorphOneFormL`), for the Sobolev
spaces of one-forms built from any finite bundle atlases `B` of `N × F` and `A` of `M × F`. -/
def compDiffeomorphOneFormL :
    SobolevSection B.tangentHom μ p k →L[ℝ] SobolevSection A.tangentHom μ p k :=
  sectionMapL A.tangentHom B.tangentHom (isSmoothSectionMap_oneFormPullback φ) μ p k

variable {A B φ μ p k}

/-- **The pullback of a Sobolev one-form is represented by the pulled-back one-form**: if `θ`
represents `w`, then `x ↦ θ (φ x) ∘ dφ_x` represents `compDiffeomorphOneFormL A B φ μ p k w`. -/
theorem Represents.compDiffeomorphOneFormL {w : SobolevSection B.tangentHom μ p k}
    {θ : ∀ y : N, TangentSpace 𝓘(ℝ, E) y →L[ℝ] Trivial N F y} (hθ : w.Represents θ) :
    (compDiffeomorphOneFormL A B φ μ p k w).Represents
      fun x : M ↦ (θ (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) :=
  Represents.sectionMapL (hT := isSmoothSectionMap_oneFormPullback φ) hθ

/-- The pullback of `w` is the Sobolev one-form represented by the pullback of any one-form
representing `w`. -/
theorem compDiffeomorphOneFormL_apply_eq_iff {w : SobolevSection B.tangentHom μ p k}
    {θ : ∀ y : N, TangentSpace 𝓘(ℝ, E) y →L[ℝ] Trivial N F y} (hθ : w.Represents θ)
    {w' : SobolevSection A.tangentHom μ p k} :
    compDiffeomorphOneFormL A B φ μ p k w = w' ↔
      w'.Represents fun x : M ↦ (θ (φ x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) :=
  ⟨fun h ↦ h ▸ Represents.compDiffeomorphOneFormL hθ,
    fun h ↦ eq_of_ae_eq_coord (Represents.compDiffeomorphOneFormL hθ) h⟩

/-- Pullback along the identity, from the Sobolev one-forms for one atlas of `M` to those for
another, is the change of atlas. -/
theorem compDiffeomorphOneFormL_refl_eq_changeAtlas {A' : FiniteBundleAtlas E M F (Trivial M F)}
    (h : TransfersTo A'.tangentHom A.tangentHom μ p k) :
    compDiffeomorphOneFormL A A' (Diffeomorph.refl 𝓘(ℝ, E) M ∞) μ p k = changeAtlas h := by
  ext1 w
  obtain ⟨θ, hθ⟩ := exists_ae_eq_coord w
  refine (compDiffeomorphOneFormL_apply_eq_iff hθ).2 ?_
  simp only [Diffeomorph.coe_refl, id_eq, mfderiv_id]
  exact chartValueL_changeAtlas_ae h hθ

/-- Changing the atlas of `M` after the pullback along `φ` is the pullback along `φ` into the
Sobolev one-forms for the new atlas. -/
@[simp]
theorem changeAtlas_comp_compDiffeomorphOneFormL {A' : FiniteBundleAtlas E M F (Trivial M F)}
    (h : TransfersTo A.tangentHom A'.tangentHom μ p k) :
    (changeAtlas h).comp (compDiffeomorphOneFormL A B φ μ p k) =
      compDiffeomorphOneFormL A' B φ μ p k := by
  ext1 w
  obtain ⟨θ, hθ⟩ := exists_ae_eq_coord w
  rw [ContinuousLinearMap.comp_apply, eq_comm, compDiffeomorphOneFormL_apply_eq_iff hθ]
  exact chartValueL_changeAtlas_ae h (Represents.compDiffeomorphOneFormL hθ)

/-- The pullback along `φ` after changing the atlas of `N` is the pullback along `φ` from the
Sobolev one-forms for the old atlas. -/
@[simp]
theorem compDiffeomorphOneFormL_comp_changeAtlas {B' : FiniteBundleAtlas E N F (Trivial N F)}
    (h : TransfersTo B'.tangentHom B.tangentHom μ p k) :
    (compDiffeomorphOneFormL A B φ μ p k).comp (changeAtlas h) =
      compDiffeomorphOneFormL A B' φ μ p k := by
  ext1 w
  obtain ⟨θ, hθ⟩ := exists_ae_eq_coord w
  rw [ContinuousLinearMap.comp_apply,
    compDiffeomorphOneFormL_apply_eq_iff (chartValueL_changeAtlas_ae h hθ)]
  exact Represents.compDiffeomorphOneFormL hθ

/-- Pullback along the identity is the identity. -/
@[simp]
theorem compDiffeomorphOneFormL_refl :
    compDiffeomorphOneFormL A A (Diffeomorph.refl 𝓘(ℝ, E) M ∞) μ p k =
      ContinuousLinearMap.id ℝ _ := by
  rw [compDiffeomorphOneFormL_refl_eq_changeAtlas transfersTo_refl, changeAtlas_refl]

/-- **Functoriality.** Pullback along `ψ ∘ φ` is pullback along `ψ` followed by pullback along
`φ`. -/
theorem compDiffeomorphOneFormL_trans {P : Type*} [TopologicalSpace P] [ChartedSpace E P]
    [IsManifold 𝓘(ℝ, E) ∞ P] [T2Space P]
    (C : FiniteBundleAtlas E P F (Trivial P F)) (ψ : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ P) :
    compDiffeomorphOneFormL A C (φ.trans ψ) μ p k =
      (compDiffeomorphOneFormL A B φ μ p k).comp (compDiffeomorphOneFormL B C ψ μ p k) := by
  ext1 w
  obtain ⟨θ, hθ⟩ := exists_ae_eq_coord w
  refine (compDiffeomorphOneFormL_apply_eq_iff hθ).2 ?_
  have h := Represents.compDiffeomorphOneFormL (A := A) (φ := φ)
    (Represents.compDiffeomorphOneFormL (A := B) (φ := ψ) hθ)
  rw [ContinuousLinearMap.comp_apply]
  convert h using 2 with x
  rw [Diffeomorph.coe_trans, Function.comp_apply, ContinuousLinearMap.comp_assoc,
    mfderiv_comp x (ψ.mdifferentiable (by simp) (φ x)) (φ.mdifferentiable (by simp) x)]

/-- **Involutions.** Pullback along an involutive diffeomorphism, such as the deck transformation
of a double cover, is an involution of the Sobolev one-forms. -/
theorem compDiffeomorphOneFormL_comp_self {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ : ∀ x, φ (φ x) = x) :
    (compDiffeomorphOneFormL A A φ μ p k).comp (compDiffeomorphOneFormL A A φ μ p k) =
      ContinuousLinearMap.id ℝ _ := by
  have hφφ : φ.trans φ = Diffeomorph.refl 𝓘(ℝ, E) M ∞ := Diffeomorph.ext hφ
  rw [← compDiffeomorphOneFormL_trans, hφφ, compDiffeomorphOneFormL_refl]

variable (A B φ μ p k) in
/-- **Pullback of one-forms along a diffeomorphism as an isomorphism** of the Sobolev spaces of
`F`-valued one-forms on `N` and on `M`, with inverse the pullback along `φ⁻¹`. -/
def compDiffeomorphOneFormEquiv :
    SobolevSection B.tangentHom μ p k ≃L[ℝ] SobolevSection A.tangentHom μ p k :=
  .ofContinuousLinearMap (compDiffeomorphOneFormL A B φ μ p k)
    (compDiffeomorphOneFormL B A φ.symm μ p k)
    (by rw [← compDiffeomorphOneFormL_trans, φ.self_trans_symm, compDiffeomorphOneFormL_refl])
    (by rw [← compDiffeomorphOneFormL_trans, φ.symm_trans_self, compDiffeomorphOneFormL_refl])

@[simp]
theorem coe_compDiffeomorphOneFormEquiv :
    ⇑(compDiffeomorphOneFormEquiv A B φ μ p k) = compDiffeomorphOneFormL A B φ μ p k :=
  ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _

@[simp]
theorem compDiffeomorphOneFormEquiv_symm :
    (compDiffeomorphOneFormEquiv A B φ μ p k).symm = compDiffeomorphOneFormEquiv B A φ.symm μ p k :=
  ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

end SobolevSection

end TauCeti
