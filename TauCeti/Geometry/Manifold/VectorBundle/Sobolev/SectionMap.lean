/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey

/-!
# Sobolev sections under maps of sections covering a local diffeomorphism

Let `φ : M → N` be a surjective local diffeomorphism of closed manifolds, such as a diffeomorphism
or a finite covering map, and let `V → N` and `W → M` be smooth real vector bundles of finite rank.
A smooth map of sections `T` covering `φ` (`TauCeti.IsSmoothSectionMap`) is a linear map from the
sections of `V` to those of `W` that sends smooth sections to smooth sections and satisfies
`T (g • s) = (g ∘ φ) • T s` for every function `g` on `N`, such as the pullback of sections or of
one-forms along `φ`.

This file shows that such a map acts on Sobolev sections, for bundles that need not be trivial: it
induces a continuous linear map `W^{k,p}(N, V) → W^{k,p}(M, W)`, for all `1 ≤ p ≤ ∞` and all
orders `k`, sending the class of `s` to the class of `T s` (`TauCeti.SobolevSection.sectionMapL`).
The induced map is determined by this property, so it is compatible with changes of atlas,
identities and composites. When `φ` is a diffeomorphism and `T` is invertible, the induced map is an
isomorphism of Banach spaces (`TauCeti.SobolevSection.sectionMapEquivL`). If the elements of
`W^{k,p}(N, V)` have continuous representatives, `T` carries the continuous representative of an
element to that of its image (`TauCeti.SobolevSection.toSection_sectionMapL`), and when `T` is
invertible the elements of `W^{k,p}(M, W)` have continuous representatives too
(`TauCeti.SobolevSection.HasContinuousRepresentatives.of_isSmoothSectionMap`).

## Construction

Precomposition with a surjective local diffeomorphism is known to act on Sobolev sections of trivial
bundles (`TauCeti.SobolevSection.compLocalDiffeomorphL`), and the general case reduces to it. The
map `T` is the composite of a smooth bundle map into a trivial bundle, precomposition with `φ`, and
a smooth bundle map out of a trivial bundle (`TauCeti.IsSmoothSectionMap.exists_factorization`).
Each of the three acts on Sobolev sections.

## Main definitions

* `TauCeti.SobolevSection.sectionMapL`, `TauCeti.SobolevSection.sectionMapEquivL`: the induced
  continuous linear map, and isomorphism, of Sobolev spaces.

## Main results

* `TauCeti.SobolevSection.Represents.sectionMapL`,
  `TauCeti.SobolevSection.sectionMapL_apply_eq_iff`: if `s` represents `w`, then `T s` represents
  the image of `w`, and this determines the image.
* `TauCeti.SobolevSection.changeAtlas_comp_sectionMapL`,
  `TauCeti.SobolevSection.sectionMapL_comp_changeAtlas`: compatibility with changes of atlas.
* `TauCeti.SobolevSection.sectionMapL_id`, `TauCeti.SobolevSection.sectionMapL_comp_sectionMapL`:
  functoriality.
* `TauCeti.SobolevSection.sectionMapL_ofExponentLEL`: compatibility with lowering the exponent `p`.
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

section Map

variable {φ : M → N} (hφ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ) (hφs : Function.Surjective φ)
  {T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x} (hT : IsSmoothSectionMap E F G φ T)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

include hφ hφs hT in
private theorem exists_sectionMapL : ∃ L : SobolevSection B μ p k →L[ℝ] SobolevSection A μ p k,
    ∀ (w : SobolevSection B μ p k) (s : ∀ y, V y), w.Represents s → (L w).Represents (T s) := by
  have := B.compactSpace
  obtain ⟨m, c, r, hc, hr, hTcr⟩ := hT.exists_factorization
  have hB := B.closure_dom_subset_baseSet_trivial (Fin m → ℝ)
  have hA := A.closure_dom_subset_baseSet_trivial (Fin m → ℝ)
  refine ⟨((A.isCoeffMap_ofBaseSet_bundleMap hA hr).mapL μ p k).comp
    ((compLocalDiffeomorphL (A.ofBaseSet hA) (B.ofBaseSet hB) φ hφ hφs μ p k).comp
      (bundleMapL B hB hc μ p k)), fun w s hs ↦ ?_⟩
  have h := Represents.compLocalDiffeomorphL (A := A.ofBaseSet hA) (B := B.ofBaseSet hB)
    (hf := hφ) (hfs := hφs) (w := bundleMapL B hB hc μ p k w) (s := fun y ↦ c y (s y))
    (chartValueL_bundleMapL_ae_coord hs)
  rw [funext (hTcr s)]
  exact fun i ↦ (A.ae_eq_sectionChartData_coord_iff μ).1
    (SectionChartData.IsCoeffMap.chartValueL_mapL_ae_coord
      (hf := A.isCoeffMap_ofBaseSet_bundleMap hA hr) (fun i ↦
        ((A.ofBaseSet hA).ae_eq_sectionChartData_coord_iff μ).2 (h i)) i)

/-- **Smooth maps of sections act on Sobolev sections.** The continuous linear map
`W^{k,p}(N, V) → W^{k,p}(M, W)` induced by a smooth map of sections `T` covering a surjective local
diffeomorphism `φ : M → N`, such as a diffeomorphism or a finite covering map, sending the class of
a section `s` to the class of `T s` (`TauCeti.SobolevSection.Represents.sectionMapL`), for the
Sobolev spaces built from any finite bundle atlases `B` of `V` and `A` of `W`. -/
def sectionMapL : SobolevSection B μ p k →L[ℝ] SobolevSection A μ p k :=
  (exists_sectionMapL A B hφ hφs hT μ p k).choose

variable {A B hφ hφs hT μ p k}

/-- If `s` represents `w`, then `T s` represents the image of `w` under the map induced by `T`. -/
theorem Represents.sectionMapL {w : SobolevSection B μ p k} {s : ∀ y, V y} (hs : w.Represents s) :
    (sectionMapL A B hφ hφs hT μ p k w).Represents (T s) :=
  (exists_sectionMapL A B hφ hφs hT μ p k).choose_spec w s hs

/-- **Uniqueness of the induced map.** If `s` represents `w`, then the image of `w` is the only
element represented by `T s`. -/
theorem sectionMapL_apply_eq_iff {w : SobolevSection B μ p k} {s : ∀ y, V y} (hs : w.Represents s)
    {w' : SobolevSection A μ p k} : sectionMapL A B hφ hφs hT μ p k w = w' ↔ w'.Represents (T s) :=
  ⟨fun h ↦ h ▸ Represents.sectionMapL hs, eq_of_ae_eq_coord (Represents.sectionMapL hs)⟩

/-- **Compatibility with continuous representatives.** When the elements of `W^{k,p}(N, V)` have
continuous representatives, `T` carries the continuous representative of `w` to that of its
image. -/
@[simp]
theorem toSection_sectionMapL (hc : HasContinuousRepresentatives B μ p k)
    (w : SobolevSection B μ p k) :
    toSection (sectionMapL A B hφ hφs hT μ p k w) = T (toSection w) :=
  have := B.compactSpace
  (eq_toSection (hT.continuous_apply hφ.contMDiff.continuous (continuous_toSection hc w))
    (Represents.sectionMapL (chartValueL_ae_eq_coord_toSection hc w))).symm

/-- **Compatibility with lowering the exponent.** For `p ≤ q`, the maps induced by `T` on `W^{k,p}`
and `W^{k,q}` commute with the inclusions of `W^{k,q}` in `W^{k,p}`. -/
theorem sectionMapL_ofExponentLEL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (w : SobolevSection B μ q k) :
    sectionMapL A B hφ hφs hT μ p k (B.sectionChartData.ofExponentLEL μ k hpq w) =
      A.sectionChartData.ofExponentLEL μ k hpq (sectionMapL A B hφ hφs hT μ q k w) := by
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  refine (sectionMapL_apply_eq_iff fun i ↦ (chartValueL_ofExponentLEL_ae_eq hpq w i).trans (hs i)).2
    fun i ↦ (chartValueL_ofExponentLEL_ae_eq hpq _ i).trans (Represents.sectionMapL hs i)

/-- Changing the atlas of `W` after the map induced by `T` is the map induced by `T` into the
Sobolev space for the new atlas. -/
@[simp]
theorem changeAtlas_comp_sectionMapL {A' : FiniteBundleAtlas E M G W}
    (h : TransfersTo A A' μ p k) :
    (changeAtlas h).comp (sectionMapL A B hφ hφs hT μ p k) = sectionMapL A' B hφ hφs hT μ p k := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [ContinuousLinearMap.comp_apply, eq_comm, sectionMapL_apply_eq_iff hs]
  exact chartValueL_changeAtlas_ae h (Represents.sectionMapL hs)

/-- The map induced by `T` after changing the atlas of `V` is the map induced by `T` from the
Sobolev space for the old atlas. -/
@[simp]
theorem sectionMapL_comp_changeAtlas {B' : FiniteBundleAtlas E N F V}
    (h : TransfersTo B' B μ p k) :
    (sectionMapL A B hφ hφs hT μ p k).comp (changeAtlas h) = sectionMapL A B' hφ hφs hT μ p k := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [ContinuousLinearMap.comp_apply, sectionMapL_apply_eq_iff (chartValueL_changeAtlas_ae h hs)]
  exact Represents.sectionMapL hs

/-- **Functoriality.** The map induced by a composite of smooth maps of sections is the composite
of the induced maps. -/
@[simp]
theorem sectionMapL_comp_sectionMapL {L : Type*} [TopologicalSpace L] [ChartedSpace E L]
    [IsManifold 𝓘(ℝ, E) ∞ L] [T2Space L] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {U : L → Type*} [TopologicalSpace (TotalSpace H U)]
    [∀ z, AddCommGroup (U z)] [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)]
    [∀ z, IsTopologicalAddGroup (U z)] [∀ z, ContinuousSMul ℝ (U z)] [FiberBundle H U]
    [VectorBundle ℝ H U] [ContMDiffVectorBundle ∞ H U 𝓘(ℝ, E)] {C : FiniteBundleAtlas E L H U}
    {ψ : L → M} (hψ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ) (hψs : Function.Surjective ψ)
    {S : (∀ x, W x) →ₗ[ℝ] ∀ z, U z} (hS : IsSmoothSectionMap E G H ψ S) :
    (sectionMapL C A hψ hψs hS μ p k).comp (sectionMapL A B hφ hφs hT μ p k) =
      sectionMapL C B (fun z ↦ (hψ z).comp 𝓘(ℝ, E) N (hφ (ψ z))) (hφs.comp hψs) (hS.comp hT)
        μ p k := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  rw [ContinuousLinearMap.comp_apply, eq_comm]
  exact (sectionMapL_apply_eq_iff (hT := hS.comp hT) hs).2
    (Represents.sectionMapL (Represents.sectionMapL hs))

end Map

/-- The map induced by the identity of sections, from the Sobolev space for one atlas of `V` to that
for another, is the change of atlas. -/
theorem sectionMapL_id_eq_changeAtlas (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (k : ℕ) {B' : FiniteBundleAtlas E N F V} (h : TransfersTo B B' μ p k) :
    sectionMapL B' B (Diffeomorph.refl 𝓘(ℝ, E) N ∞).isLocalDiffeomorph Function.surjective_id
      (IsSmoothSectionMap.id E F) μ p k =
      changeAtlas h := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  exact (sectionMapL_apply_eq_iff hs).2 (chartValueL_changeAtlas_ae h hs)

/-- The map induced by the identity of sections is the identity. -/
@[simp]
theorem sectionMapL_id (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    sectionMapL B B (Diffeomorph.refl 𝓘(ℝ, E) N ∞).isLocalDiffeomorph Function.surjective_id
      (IsSmoothSectionMap.id E F) μ p k =
      ContinuousLinearMap.id ℝ _ := by
  rw [sectionMapL_id_eq_changeAtlas B μ p k transfersTo_refl, changeAtlas_refl]

section Equiv

variable {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N} {T : (∀ y, V y) ≃ₗ[ℝ] ∀ x, W x}
  (hT : IsSmoothSectionMap E F G φ (T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x))
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Invertible smooth maps of sections induce isomorphisms of Sobolev spaces.** When a smooth map
of sections `T` covering a diffeomorphism `φ` is invertible, the induced map
`W^{k,p}(N, V) → W^{k,p}(M, W)` (`TauCeti.SobolevSection.sectionMapL`) is an isomorphism of Banach
spaces, with inverse the map induced by `T⁻¹` (`TauCeti.IsSmoothSectionMap.symm`). -/
def sectionMapEquivL : SobolevSection B μ p k ≃L[ℝ] SobolevSection A μ p k :=
  have := B.compactSpace
  .ofContinuousLinearMap (sectionMapL A B φ.isLocalDiffeomorph φ.surjective hT μ p k)
    (sectionMapL B A φ.symm.isLocalDiffeomorph φ.symm.surjective hT.symm μ p k)
    (ContinuousLinearMap.ext fun w ↦ by
      obtain ⟨s, hs⟩ := exists_ae_eq_coord w
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        sectionMapL_apply_eq_iff (Represents.sectionMapL (hT := hT.symm) hs)]
      simpa using hs)
    (ContinuousLinearMap.ext fun w ↦ by
      obtain ⟨s, hs⟩ := exists_ae_eq_coord w
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        sectionMapL_apply_eq_iff (Represents.sectionMapL (hT := hT) hs)]
      simpa using hs)

@[simp]
theorem coe_sectionMapEquivL :
    (sectionMapEquivL A B hT μ p k : SobolevSection B μ p k →L[ℝ] SobolevSection A μ p k) =
      sectionMapL A B φ.isLocalDiffeomorph φ.surjective hT μ p k :=
  (rfl)

@[simp]
theorem sectionMapEquivL_apply (w : SobolevSection B μ p k) :
    sectionMapEquivL A B hT μ p k w =
      sectionMapL A B φ.isLocalDiffeomorph φ.surjective hT μ p k w :=
  (rfl)

variable {A B μ p k}

variable {hT} in
/-- If `t` represents `w`, then `T⁻¹ t` represents the image of `w` under the inverse of the
isomorphism induced by `T`. -/
theorem Represents.sectionMapEquivL_symm {w : SobolevSection A μ p k} {t : ∀ x, W x}
    (ht : w.Represents t) : ((sectionMapEquivL A B hT μ p k).symm w).Represents (T.symm t) :=
  have := B.compactSpace
  Represents.sectionMapL (hT := hT.symm) ht

variable {hT} in
/-- **Compatibility with continuous representatives.** When the elements of `W^{k,p}(M, W)` have
continuous representatives, the inverse of the isomorphism induced by `T` carries the continuous
representative of `w` to `T⁻¹` applied to it. -/
@[simp]
theorem toSection_sectionMapEquivL_symm (hc : HasContinuousRepresentatives A μ p k)
    (w : SobolevSection A μ p k) :
    toSection ((sectionMapEquivL A B hT μ p k).symm w) = T.symm (toSection w) :=
  have := B.compactSpace
  toSection_sectionMapL (hT := hT.symm) hc w

include hT in
/-- **Invertible smooth maps of sections transport continuous representatives.** If `T` is
invertible and the elements of `W^{k,p}(N, V)` have continuous representatives, then so do those of
`W^{k,p}(M, W)`. -/
theorem HasContinuousRepresentatives.of_isSmoothSectionMap
    (hc : HasContinuousRepresentatives B μ p k) : HasContinuousRepresentatives A μ p k := by
  have := B.compactSpace
  refine hasContinuousRepresentatives_iff.2 fun w ↦ ?_
  -- The image under `T` of the continuous representative of the preimage of `w` represents `w`.
  set v := (sectionMapEquivL A B hT μ p k).symm w with hv
  refine ⟨T (toSection v), hT.continuous_apply φ.continuous (continuous_toSection hc v), ?_⟩
  have h := Represents.sectionMapL (A := A) (hφ := φ.isLocalDiffeomorph) (hφs := φ.surjective)
    (hT := hT) (chartValueL_ae_eq_coord_toSection hc v)
  rwa [← sectionMapEquivL_apply A B hT, hv, ContinuousLinearEquiv.apply_symm_apply] at h

end Equiv

end SobolevSection

end TauCeti
