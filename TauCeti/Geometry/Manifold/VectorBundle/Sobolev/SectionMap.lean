/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey

/-!
# Sobolev sections under maps of sections covering a diffeomorphism

Let `φ : M → N` be a diffeomorphism of closed manifolds, and let `V → N` and `W → M` be smooth real
vector bundles of finite rank. A smooth map of sections `T` covering `φ`
(`TauCeti.IsSmoothSectionMap`) is a linear map from the sections of `V` to those of `W` that sends
smooth sections to smooth sections and satisfies `T (g • s) = (g ∘ φ) • T s` for every function `g`
on `N`, such as the pullback of sections or of one-forms along `φ`.

This file shows that such a map acts on Sobolev sections, for bundles that need not be trivial: it
induces a continuous linear map `W^{k,p}(N, V) → W^{k,p}(M, W)`, for all `1 ≤ p ≤ ∞` and all
orders `k`, sending the class of `s` to the class of `T s` (`TauCeti.SobolevSection.sectionMapL`).
When `T` is invertible and its inverse is a smooth map of sections covering `φ⁻¹`, the induced map
is an isomorphism of Banach spaces (`TauCeti.SobolevSection.sectionMapEquivL`). If the elements of
`W^{k,p}(N, V)` have continuous representatives, `T` carries the continuous representative of an
element to that of its image (`TauCeti.SobolevSection.toSection_sectionMapL`), and when `T` is
invertible the elements of `W^{k,p}(M, W)` have continuous representatives too
(`TauCeti.SobolevSection.HasContinuousRepresentatives.of_isSmoothSectionMap`).

## Construction

Precomposition with a diffeomorphism is known to act on Sobolev sections of trivial bundles
(`TauCeti.SobolevSection.compDiffeomorphL`), and the general case reduces to it. The map `T` is the
composite of a smooth bundle map into a trivial bundle, precomposition with `φ`, and a smooth bundle
map out of a trivial bundle (`TauCeti.IsSmoothSectionMap.exists_factorization`). Each of the three
acts on Sobolev sections.

## Main definitions

* `TauCeti.SobolevSection.sectionMapL`, `TauCeti.SobolevSection.sectionMapEquivL`: the induced
  continuous linear map, and isomorphism, of Sobolev spaces.

## Main results

* `TauCeti.SobolevSection.Represents.sectionMapL`: if `s` represents `w`, then `T s` represents the
  image of `w`.
* `TauCeti.SobolevSection.toSection_sectionMapL`: compatibility with continuous representatives.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)] [FiberBundle F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [FiniteDimensional ℝ F]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [VectorBundle ℝ G W]

/-! ### The action on Sobolev sections -/

namespace SobolevSection

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [FiniteDimensional ℝ G]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)] [MeasurableSpace E] [BorelSpace E]
  (A : FiniteBundleAtlas E M G W) (B : FiniteBundleAtlas E N F V)
  {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N}

section Map

variable {T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x} (hT : IsSmoothSectionMap E F G φ T)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

include hT in
private theorem exists_sectionMapL : ∃ L : SobolevSection B μ p k →L[ℝ] SobolevSection A μ p k,
    ∀ (w : SobolevSection B μ p k) (s : ∀ y, V y), w.Represents s → (L w).Represents (T s) := by
  have := B.compactSpace
  obtain ⟨m, c, r, hc, hr, hTcr⟩ := hT.exists_factorization
  have hB (i : Fin B.n) : closure (B.dom i) ⊆
      (trivializationAt (Fin m → ℝ) (Trivial N (Fin m → ℝ)) (B.center i)).baseSet :=
    fun _ _ ↦ mem_univ _
  have hA (i : Fin A.n) : closure (A.dom i) ⊆
      (trivializationAt (Fin m → ℝ) (Trivial M (Fin m → ℝ)) (A.center i)).baseSet :=
    fun _ _ ↦ mem_univ _
  refine ⟨((A.isCoeffMap_ofBaseSet_bundleMap hA hr).mapL μ p k).comp
    ((compDiffeomorphL (A.ofBaseSet hA) (B.ofBaseSet hB) φ μ p k).comp
      (bundleMapL B hB hc μ p k)), fun w s hs ↦ ?_⟩
  have h := Represents.compDiffeomorphL (A := A.ofBaseSet hA) (B := B.ofBaseSet hB) (φ := φ)
    (w := bundleMapL B hB hc μ p k w) (s := fun y ↦ c y (s y)) (chartValueL_bundleMapL_ae_coord hs)
  rw [funext (hTcr s)]
  exact fun i ↦ (A.ae_eq_sectionChartData_coord_iff μ).1
    (SectionChartData.IsCoeffMap.chartValueL_mapL_ae_coord
      (hf := A.isCoeffMap_ofBaseSet_bundleMap hA hr) (fun i ↦
        ((A.ofBaseSet hA).ae_eq_sectionChartData_coord_iff μ).2 (h i)) i)

/-- **Smooth maps of sections act on Sobolev sections.** The continuous linear map
`W^{k,p}(N, V) → W^{k,p}(M, W)` induced by a smooth map of sections `T` covering a diffeomorphism
`φ : M → N`, sending the class of a section `s` to the class of `T s`
(`TauCeti.SobolevSection.Represents.sectionMapL`), for the Sobolev spaces built from any finite
bundle atlases `B` of `V` and `A` of `W`. -/
def sectionMapL : SobolevSection B μ p k →L[ℝ] SobolevSection A μ p k :=
  (exists_sectionMapL A B hT μ p k).choose

variable {A B hT μ p k}

/-- If `s` represents `w`, then `T s` represents the image of `w` under the map induced by `T`. -/
theorem Represents.sectionMapL {w : SobolevSection B μ p k} {s : ∀ y, V y} (hs : w.Represents s) :
    (sectionMapL A B hT μ p k w).Represents (T s) :=
  (exists_sectionMapL A B hT μ p k).choose_spec w s hs

/-- **Compatibility with continuous representatives.** When the elements of `W^{k,p}(N, V)` have
continuous representatives, `T` carries the continuous representative of `w` to that of its
image. -/
theorem toSection_sectionMapL (hc : HasContinuousRepresentatives B μ p k)
    (w : SobolevSection B μ p k) :
    toSection (sectionMapL A B hT μ p k w) = T (toSection w) :=
  have := B.compactSpace
  (eq_toSection (hT.continuous_apply (continuous_toSection hc w))
    (Represents.sectionMapL (chartValueL_ae_eq_coord_toSection hc w))).symm

end Map

section Equiv

variable {T : (∀ y, V y) ≃ₗ[ℝ] ∀ x, W x}
  (hT : IsSmoothSectionMap E F G φ (T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x))
  (hT' : IsSmoothSectionMap E G F φ.symm (T.symm : (∀ x, W x) →ₗ[ℝ] ∀ y, V y))
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Invertible smooth maps of sections induce isomorphisms of Sobolev spaces.** When a smooth map
of sections `T` covering a diffeomorphism `φ` is invertible and its inverse is a smooth map of
sections covering `φ⁻¹`, the induced map `W^{k,p}(N, V) → W^{k,p}(M, W)`
(`TauCeti.SobolevSection.sectionMapL`) is an isomorphism of Banach spaces, with inverse the map
induced by `T⁻¹`. -/
def sectionMapEquivL : SobolevSection B μ p k ≃L[ℝ] SobolevSection A μ p k :=
  .ofContinuousLinearMap (sectionMapL A B hT μ p k) (sectionMapL B A hT' μ p k)
    (ContinuousLinearMap.ext fun w ↦ by
      obtain ⟨s, hs⟩ := exists_ae_eq_coord w
      refine eq_of_ae_eq_coord (s := s) ?_ hs
      simpa using Represents.sectionMapL (hT := hT) (A := A)
        (Represents.sectionMapL (hT := hT') (A := B) hs))
    (ContinuousLinearMap.ext fun w ↦ by
      obtain ⟨s, hs⟩ := exists_ae_eq_coord w
      refine eq_of_ae_eq_coord (s := s) ?_ hs
      simpa using Represents.sectionMapL (hT := hT') (A := B)
        (Represents.sectionMapL (hT := hT) (A := A) hs))

@[simp]
theorem coe_sectionMapEquivL :
    (sectionMapEquivL A B hT hT' μ p k : SobolevSection B μ p k →L[ℝ] SobolevSection A μ p k) =
      sectionMapL A B hT μ p k :=
  (rfl)

@[simp]
theorem coe_sectionMapEquivL_symm :
    ((sectionMapEquivL A B hT hT' μ p k).symm :
      SobolevSection A μ p k →L[ℝ] SobolevSection B μ p k) = sectionMapL B A hT' μ p k :=
  (rfl)

@[simp]
theorem sectionMapEquivL_apply (w : SobolevSection B μ p k) :
    sectionMapEquivL A B hT hT' μ p k w = sectionMapL A B hT μ p k w :=
  (rfl)

@[simp]
theorem sectionMapEquivL_symm_apply (w : SobolevSection A μ p k) :
    (sectionMapEquivL A B hT hT' μ p k).symm w = sectionMapL B A hT' μ p k w :=
  (rfl)

variable {A B μ p k} in
include hT hT' in
/-- **Invertible smooth maps of sections transport continuous representatives.** If `T` is
invertible, its inverse is a smooth map of sections covering `φ⁻¹`, and the elements of
`W^{k,p}(N, V)` have continuous representatives, then so do those of `W^{k,p}(M, W)`. -/
theorem HasContinuousRepresentatives.of_isSmoothSectionMap
    (hc : HasContinuousRepresentatives B μ p k) : HasContinuousRepresentatives A μ p k := by
  have := B.compactSpace
  refine hasContinuousRepresentatives_iff.2 fun w ↦ ?_
  -- The image under `T` of the continuous representative of the preimage of `w` represents `w`.
  set v := (sectionMapEquivL A B hT hT' μ p k).symm w with hv
  refine ⟨T (toSection v), hT.continuous_apply (continuous_toSection hc v), ?_⟩
  have h := Represents.sectionMapL (A := A) (hT := hT) (chartValueL_ae_eq_coord_toSection hc v)
  rwa [← sectionMapEquivL_apply A B hT hT', hv, ContinuousLinearEquiv.apply_symm_apply] at h

end Equiv

end SobolevSection

end TauCeti
