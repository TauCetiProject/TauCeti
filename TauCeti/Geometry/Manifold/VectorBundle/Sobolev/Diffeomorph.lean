/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LocalDiffeomorph

/-!
# Pulling Sobolev sections back along a diffeomorphism

Let `M` and `N` be smooth Hausdorff manifolds without boundary modelled on a finite-dimensional
real inner product space `E`, carrying finite bundle atlases (so they are compact), and let
`φ : M → N` be a smooth diffeomorphism. For a finite-dimensional real normed space `F`, a
function `s : N → F` is a section of the trivial bundle `N × F`, and `s ∘ φ` is a section of
`M × F`. This file shows that precomposition with `φ` is a continuous linear map

`W^{k,p}(N × F) → W^{k,p}(M × F)`,  `[s] ↦ [s ∘ φ]`,

for every order `k` and every `1 ≤ p ≤ ∞`, and for any finite bundle atlases on either side
(`TauCeti.SobolevSection.compDiffeomorphL`). It is functorial
(`TauCeti.SobolevSection.compDiffeomorphL_refl`, `TauCeti.SobolevSection.compDiffeomorphL_trans`),
hence an isomorphism of Banach spaces with inverse the pullback along `φ⁻¹`
(`TauCeti.SobolevSection.compDiffeomorphEquiv`). An involutive diffeomorphism, such as the deck
translation of a double cover of a torus `ℂ ⧸ Λ'`, gives a continuous involution of the Sobolev
space (`TauCeti.SobolevSection.compDiffeomorphL_comp_self`). In this way the deck group of a
covering surface acts on its Sobolev spaces of functions. For the trivial bundles with a complex
fibre `F` over manifolds modelled on `ℂ`, the pullback along any diffeomorphism is complex linear
(`TauCeti.SobolevSection.compDiffeomorphL_almostComplexStructure`).

## Construction

A diffeomorphism is a surjective local diffeomorphism, and `compDiffeomorphL` is the pullback
`TauCeti.SobolevSection.compLocalDiffeomorphL` along it, built chartwise from the image of an
atlas and the coordinate expressions of `φ`. What the diffeomorphism adds is the inverse: the
pullback along `φ⁻¹` inverts it.

## Main definitions

* `TauCeti.SobolevSection.compDiffeomorphL`: precomposition with a diffeomorphism on Sobolev
  sections of trivial bundles.
* `TauCeti.SobolevSection.compDiffeomorphEquiv`: the same, as an isomorphism.

## Main results

* `TauCeti.SobolevSection.Represents.compDiffeomorphL`: if `s` represents `w`, then `s ∘ φ`
  represents the pullback of `w`.
* `TauCeti.SobolevSection.compDiffeomorphL_refl`, `TauCeti.SobolevSection.compDiffeomorphL_trans`:
  functoriality.
* `TauCeti.SobolevSection.compDiffeomorphL_comp_self`: the pullback along an involution is an
  involution.
* `TauCeti.SobolevSection.compDiffeomorphL_comp_compLocalDiffeomorphL_of_comp_eq`: sections
  pulled back along a covering map are invariant under its deck transformations.
* `TauCeti.SobolevSection.compDiffeomorphL_almostComplexStructure`: the pullback commutes with
  multiplication by `i`.
* `TauCeti.SobolevSection.compDiffeomorphL_refl_eq_changeAtlas`,
  `TauCeti.SobolevSection.changeAtlas_comp_compDiffeomorphL`,
  `TauCeti.SobolevSection.compDiffeomorphL_comp_changeAtlas`: compatibility with changes of atlas.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), §2.2.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  {F : Type*} [NormedAddCommGroup F]

/-! ### Precomposition with a diffeomorphism -/

namespace SobolevSection

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N]
  (A : FiniteBundleAtlas E M F (Trivial M F)) (B : FiniteBundleAtlas E N F (Trivial N F))
  (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Precomposition with a diffeomorphism on Sobolev sections.** For a smooth diffeomorphism
`φ : M → N` of compact Hausdorff manifolds, the continuous linear map
`W^{k,p}(N × F) → W^{k,p}(M × F)` sending the class of `s : N → F` to the class of `s ∘ φ`
(`TauCeti.SobolevSection.Represents.compDiffeomorphL`), for the Sobolev spaces built from any
finite bundle atlases `B` of `N × F` and `A` of `M × F`. -/
def compDiffeomorphL : SobolevSection B μ p k →L[ℝ] SobolevSection A μ p k :=
  compLocalDiffeomorphL A B φ φ.isLocalDiffeomorph φ.surjective μ p k

/-- Precomposition with a diffeomorphism is precomposition with it as a surjective local
diffeomorphism. -/
theorem compDiffeomorphL_eq_compLocalDiffeomorphL :
    compDiffeomorphL A B φ μ p k =
      compLocalDiffeomorphL A B φ φ.isLocalDiffeomorph φ.surjective μ p k :=
  (rfl)

variable {A B φ μ p k}

/-- **The pullback of a Sobolev section is represented by the pulled-back section**: if `s`
represents `w`, then `s ∘ φ` represents `compDiffeomorphL A B φ μ p k w`. -/
theorem Represents.compDiffeomorphL {w : SobolevSection B μ p k} {s : N → F}
    (hs : w.Represents s) : (compDiffeomorphL A B φ μ p k w).Represents (s ∘ φ) := by
  rw [compDiffeomorphL_eq_compLocalDiffeomorphL]
  exact Represents.compLocalDiffeomorphL hs

/-- The pullback of `w` is the Sobolev section represented by the pullback of any section
representing `w`. -/
theorem compDiffeomorphL_apply_eq_iff {w : SobolevSection B μ p k} {s : N → F}
    (hs : w.Represents s) {w' : SobolevSection A μ p k} :
    compDiffeomorphL A B φ μ p k w = w' ↔ w'.Represents (s ∘ φ) := by
  rw [compDiffeomorphL_eq_compLocalDiffeomorphL]
  exact compLocalDiffeomorphL_apply_eq_iff hs

/-- Precomposition with the identity, from the Sobolev space for one atlas of `M` to that for
another, is the change of atlas. -/
theorem compDiffeomorphL_refl_eq_changeAtlas {A' : FiniteBundleAtlas E M F (Trivial M F)}
    (h : TransfersTo A' A μ p k) :
    compDiffeomorphL A A' (Diffeomorph.refl 𝓘(ℝ, E) M ∞) μ p k = changeAtlas h := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  refine (compDiffeomorphL_apply_eq_iff hs).2 ?_
  rw [Diffeomorph.coe_refl, Function.comp_id]
  exact chartValueL_changeAtlas_ae h hs

/-- Changing the atlas of `M` after precomposition with `φ` is precomposition with `φ` into the
Sobolev space for the new atlas. -/
@[simp]
theorem changeAtlas_comp_compDiffeomorphL {A' : FiniteBundleAtlas E M F (Trivial M F)}
    (h : TransfersTo A A' μ p k) :
    (changeAtlas h).comp (compDiffeomorphL A B φ μ p k) = compDiffeomorphL A' B φ μ p k := by
  simp only [compDiffeomorphL_eq_compLocalDiffeomorphL]
  exact changeAtlas_comp_compLocalDiffeomorphL h

/-- Precomposition with `φ` after changing the atlas of `N` is precomposition with `φ` from the
Sobolev space for the old atlas. -/
@[simp]
theorem compDiffeomorphL_comp_changeAtlas {B' : FiniteBundleAtlas E N F (Trivial N F)}
    (h : TransfersTo B' B μ p k) :
    (compDiffeomorphL A B φ μ p k).comp (changeAtlas h) = compDiffeomorphL A B' φ μ p k := by
  simp only [compDiffeomorphL_eq_compLocalDiffeomorphL]
  exact compLocalDiffeomorphL_comp_changeAtlas h

/-- Precomposition with the identity is the identity. -/
@[simp]
theorem compDiffeomorphL_refl :
    compDiffeomorphL A A (Diffeomorph.refl 𝓘(ℝ, E) M ∞) μ p k = ContinuousLinearMap.id ℝ _ := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  refine (compDiffeomorphL_apply_eq_iff hs).2 ?_
  rwa [Diffeomorph.coe_refl, Function.comp_id]

/-- **Functoriality.** Precomposition with `ψ ∘ φ` is precomposition with `ψ` followed by
precomposition with `φ`. -/
theorem compDiffeomorphL_trans {P : Type*} [TopologicalSpace P] [ChartedSpace E P]
    [IsManifold 𝓘(ℝ, E) ∞ P] [T2Space P]
    (C : FiniteBundleAtlas E P F (Trivial P F)) (ψ : N ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ P) :
    compDiffeomorphL A C (φ.trans ψ) μ p k =
      (compDiffeomorphL A B φ μ p k).comp (compDiffeomorphL B C ψ μ p k) := by
  simp only [compDiffeomorphL_eq_compLocalDiffeomorphL, compLocalDiffeomorphL_comp,
    Diffeomorph.coe_trans]

/-- **Involutions.** Precomposition with an involutive diffeomorphism, such as the deck
transformation of a double cover, is an involution of the Sobolev space. -/
theorem compDiffeomorphL_comp_self {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (hφ : ∀ x, φ (φ x) = x) :
    (compDiffeomorphL A A φ μ p k).comp (compDiffeomorphL A A φ μ p k) =
      ContinuousLinearMap.id ℝ _ := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  have hs' := Represents.compDiffeomorphL (A := A) (φ := φ)
    (Represents.compDiffeomorphL (A := A) (φ := φ) hs)
  rw [show (s ∘ φ) ∘ φ = s from funext fun x ↦ congrArg s (hφ x)] at hs'
  exact eq_of_ae_eq_coord hs' hs

/-- **Invariance under deck transformations.** If a diffeomorphism `φ` of `M` satisfies
`f ∘ φ = f`, as a deck transformation of a covering map `f` does, then precomposing with `φ` a
section pulled back along `f` returns it. -/
theorem compDiffeomorphL_comp_compLocalDiffeomorphL_of_comp_eq {f : M → N}
    {hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f} {hfs : Function.Surjective f}
    {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (hφ : ∀ x, f (φ x) = f x) :
    (compDiffeomorphL A A φ μ p k).comp (compLocalDiffeomorphL A B f hf hfs μ p k) =
      compLocalDiffeomorphL A B f hf hfs μ p k := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [ContinuousLinearMap.comp_apply, eq_comm, compLocalDiffeomorphL_apply_eq_iff hs]
  have h := Represents.compDiffeomorphL (A := A) (φ := φ) (Represents.compLocalDiffeomorphL
    (A := A) (f := f) (hf := hf) (hfs := hfs) hs)
  rwa [show (s ∘ f) ∘ φ = s ∘ f from funext fun x ↦ congrArg s (hφ x)] at h

variable (A B φ μ p k) in
/-- **Precomposition with a diffeomorphism as an isomorphism** of the Sobolev spaces of sections
of the trivial bundles `N × F` and `M × F`, with inverse the precomposition with `φ⁻¹`. -/
def compDiffeomorphEquiv : SobolevSection B μ p k ≃L[ℝ] SobolevSection A μ p k :=
  .ofContinuousLinearMap (compDiffeomorphL A B φ μ p k) (compDiffeomorphL B A φ.symm μ p k)
    (by rw [← compDiffeomorphL_trans, φ.self_trans_symm, compDiffeomorphL_refl])
    (by rw [← compDiffeomorphL_trans, φ.symm_trans_self, compDiffeomorphL_refl])

@[simp]
theorem coe_compDiffeomorphEquiv :
    ⇑(compDiffeomorphEquiv A B φ μ p k) = compDiffeomorphL A B φ μ p k :=
  ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _

@[simp]
theorem compDiffeomorphEquiv_symm :
    (compDiffeomorphEquiv A B φ μ p k).symm = compDiffeomorphEquiv B A φ.symm μ p k :=
  ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

end SobolevSection

/-! ### Complex structures -/

namespace SobolevSection

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ, ℂ) ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {A : FiniteBundleAtlas ℂ M F (Trivial M F)} {B : FiniteBundleAtlas ℂ N F (Trivial N F)}
  {φ : M ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ N} {μ : Measure ℂ} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {k : ℕ}

/-- **The pullback is complex linear.** For manifolds `M`, `N` modelled on `ℂ`, any diffeomorphism
`φ : M → N` (not necessarily holomorphic) and a complex vector space `F`, precomposition with `φ`
commutes with fibrewise multiplication by `i` on the Sobolev sections of the trivial bundles with
fibre `F` (`TauCeti.SobolevSection.almostComplexStructure`). -/
theorem compDiffeomorphL_almostComplexStructure (w : SobolevSection B μ p k) :
    compDiffeomorphL A B φ μ p k (almostComplexStructure B μ p k w) =
      almostComplexStructure A μ p k (compDiffeomorphL A B φ μ p k w) := by
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [almostComplexStructure_apply, almostComplexStructure_apply,
    compDiffeomorphL_apply_eq_iff fun i ↦ chartValueL_complexStructureL_ae_coord (hs i)]
  exact fun i ↦ chartValueL_complexStructureL_ae_coord (Represents.compDiffeomorphL hs i)

end SobolevSection

end TauCeti
