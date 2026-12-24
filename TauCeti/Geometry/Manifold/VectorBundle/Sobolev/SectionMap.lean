/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Morrey
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteSpan
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Sobolev sections under maps of sections covering a diffeomorphism

Let `φ : M → N` be a diffeomorphism of closed manifolds, and let `V → N` and `W → M` be smooth real
vector bundles of finite rank. A linear map `T` from the sections of `V` to those of `W` is a
*smooth map of sections covering `φ`* (`TauCeti.IsSmoothSectionMap`) when it sends smooth sections
to smooth sections and `T (g • s) = (g ∘ φ) • T s` for every function `g` on `N`. Then the value of
`T s` at `x` depends linearly on `s (φ x)` alone, so `T` is a smooth bundle map `φ^* V → W` acting
on sections. The two examples that motivate the definition are the pullback of sections
`s ↦ s ∘ φ`, from `V` to `φ^* V`, and the pullback of one-forms `θ ↦ θ ∘ dφ`, from
`Hom(TN, V)` to `Hom(TM, φ^* V)`.

This file shows that such a map acts on Sobolev sections, for bundles that need not be trivial: it
induces a continuous linear map `W^{k,p}(N, V) → W^{k,p}(M, W)`, for all `1 ≤ p ≤ ∞` and all
orders `k`, sending the class of `s` to the class of `T s` (`TauCeti.SobolevSection.sectionMapL`).
When `T` is invertible and its inverse is a smooth map of sections covering `φ⁻¹`, the induced map
is an isomorphism of Banach spaces (`TauCeti.SobolevSection.sectionMapEquivL`). If the elements of
`W^{k,p}(N, V)` have continuous representatives, `T` carries the continuous representative of an
element to that of its image (`TauCeti.SobolevSection.toSection_sectionMapL`).

## Construction

Precomposition with a diffeomorphism is known to act on Sobolev sections of trivial bundles
(`TauCeti.SobolevSection.compDiffeomorphL`), and the general case reduces to it. Finitely many
smooth sections `e j` of `V` span every fibre, and the bundle map `N × ℝᵐ → V` they define has a
smooth right inverse `c`, so that `s = ∑ j, cⱼ(s) • e j` for every section `s`. Applying `T` gives
`T s = ∑ j, (cⱼ(s) ∘ φ) • T (e j)`: the map `T` is the composite of the smooth bundle map `c` into
a trivial bundle, precomposition with `φ`, and the smooth bundle map out of a trivial bundle given
by the sections `T (e j)`. Each of the three acts on Sobolev sections.

## Main definitions

* `TauCeti.IsSmoothSectionMap φ T`: `T` is a smooth map of sections covering `φ`.
* `TauCeti.SobolevSection.sectionMapL`, `TauCeti.SobolevSection.sectionMapEquivL`: the induced
  continuous linear map, and isomorphism, of Sobolev spaces.

## Main results

* `TauCeti.isSmoothSectionMap_sectionPullbackLinearEquiv`,
  `TauCeti.isSmoothSectionMap_formPullbackEquiv`: the pullbacks of sections and of one-forms along a
  diffeomorphism are smooth maps of sections. So are their inverses.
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

variable (E F G) in
/-- **Smooth maps of sections covering a map of the bases.** A linear map `T` from the sections of
a vector bundle `V` over `N` to those of a vector bundle `W` over `M` is a smooth map of sections
covering `φ : M → N` when `T (g • s) = (g ∘ φ) • T s` for every function `g` on `N`, smooth or not,
and `T` sends smooth sections to smooth sections. The first condition makes `T s x` depend on the
value `s (φ x)` only, so `T` is given by a smooth bundle map from the pullback of `V` along `φ`
to `W`. -/
structure IsSmoothSectionMap (φ : M → N) (T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x) : Prop where
  /-- `T` is linear over functions, read on `M` through `φ`. -/
  map_smul_fun (g : N → ℝ) (s : ∀ y, V y) : T (g • s) = (g ∘ φ) • T s
  /-- `T` sends smooth sections to smooth sections. -/
  contMDiff_apply (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞ fun x ↦ TotalSpace.mk' G x (T s x)

/-! ### Pullback of sections and of one-forms -/

section Pullback

variable (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N)

/-- The pullback of sections `s ↦ s ∘ φ`, from `V` to `φ^* V`, is a smooth map of sections. -/
theorem isSmoothSectionMap_sectionPullbackLinearEquiv :
    IsSmoothSectionMap (V := V) (W := (φ : M → N) *ᵖ V) E F F φ
      (φ.toEquiv.sectionPullbackLinearEquiv (V := V) ℝ) where
  map_smul_fun g s := by
    funext x
    simp only [LinearEquiv.coe_toLinearMap, Equiv.sectionPullbackLinearEquiv_apply,
      Equiv.sectionPullbackEquiv_apply, Pi.smul_apply']
    -- Both sides are the value `g (φ x) • s (φ x)` in the fibre `V (φ x)`.
    rfl
  contMDiff_apply s := by
    have h := (φ.contMDiffOn_sectionPullbackEquiv_iff le_rfl s (s := univ)).2
      s.contMDiff.contMDiffOn
    simpa only [preimage_univ, contMDiffOn_univ, LinearEquiv.coe_toLinearMap,
      Equiv.sectionPullbackLinearEquiv_apply] using h

/-- The inverse of the pullback of sections is a smooth map of sections covering `φ⁻¹`. -/
theorem isSmoothSectionMap_sectionPullbackLinearEquiv_symm :
    IsSmoothSectionMap (V := (φ : M → N) *ᵖ V) (W := V) E F F φ.symm
      (φ.toEquiv.sectionPullbackLinearEquiv (V := V) ℝ).symm where
  map_smul_fun g s := by
    simp only [LinearEquiv.coe_toLinearMap, Equiv.sectionPullbackLinearEquiv_symm_apply]
    exact φ.toEquiv.sectionPullbackEquiv_symm_smul g s
  contMDiff_apply s := by
    have h := (φ.contMDiffOn_sectionPullbackEquiv_iff le_rfl
      (φ.toEquiv.sectionPullbackEquiv.symm s) (s := univ)).1
      (by simpa only [Equiv.apply_symm_apply] using s.contMDiff.contMDiffOn)
    simpa only [contMDiffOn_univ, LinearEquiv.coe_toLinearMap,
      Equiv.sectionPullbackLinearEquiv_symm_apply] using h

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] [VectorBundle ℝ F V]

/-- The pullback of one-forms `θ ↦ θ ∘ dφ`, from `Hom(TN, V)` to `Hom(TM, φ^* V)`, is a smooth map
of sections. -/
theorem isSmoothSectionMap_formPullbackEquiv :
    IsSmoothSectionMap (V := fun y ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] V y)
      (W := fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ((φ : M → N) *ᵖ V) x) E (E →L[ℝ] F) (E →L[ℝ] F) φ
      (φ.formPullbackEquiv (V := V)) where
  map_smul_fun g θ := by
    funext x
    ext v
    simp only [LinearEquiv.coe_toLinearMap, Diffeomorph.formPullbackEquiv_apply,
      formPullback_apply, Pi.smul_apply', _root_.smul_apply]
    -- Both sides are `g (φ x) • θ (φ x) (dφ v)` in the fibre `V (φ x)`.
    rfl
  contMDiff_apply θ := by
    simpa using (φ.contMDiff_formPullback_iff (by simp) θ).2 θ.contMDiff

/-- The inverse of the pullback of one-forms is a smooth map of sections covering `φ⁻¹`. -/
theorem isSmoothSectionMap_formPullbackEquiv_symm :
    IsSmoothSectionMap (V := fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ((φ : M → N) *ᵖ V) x)
      (W := fun y ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] V y) E (E →L[ℝ] F) (E →L[ℝ] F) φ.symm
      (φ.formPullbackEquiv (V := V)).symm where
  map_smul_fun g θ := by
    refine (φ.formPullbackEquiv (V := V)).symm_apply_eq.2 ?_
    have h := (isSmoothSectionMap_formPullbackEquiv (F := F) (V := V) φ).map_smul_fun
      (g ∘ φ.symm) ((φ.formPullbackEquiv (V := V)).symm θ)
    have hg : (g ∘ φ.symm) ∘ φ = g := funext fun x ↦ congrArg g (φ.symm_apply_apply x)
    rw [hg] at h
    simpa using h.symm
  contMDiff_apply θ := (φ.contMDiff_formPullback_iff (by simp) _).1 (by
    simpa only [← φ.formPullbackEquiv_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using θ.contMDiff)

end Pullback

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [FiniteDimensional ℝ F]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [VectorBundle ℝ G W]

/-! ### Factorization through a trivial bundle -/

section Factorization

omit [FiniteDimensional ℝ E] in
/-- Smooth sections `t j` of `W` define a smooth bundle map `(x, c) ↦ ∑ j, c j • t j x` from the
trivial bundle. -/
private theorem contMDiff_hom_sum_smulRight {m : ℕ} {t : Fin m → ∀ x, W x}
    (ht : ∀ j, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞ fun x ↦ TotalSpace.mk' G x (t j x)) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, (Fin m → ℝ) →L[ℝ] G)) ∞ fun x ↦
      TotalSpace.mk' ((Fin m → ℝ) →L[ℝ] G) (E := fun x ↦ Trivial M (Fin m → ℝ) x →L[ℝ] W x) x
        (∑ j,
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).smulRight (t j x)) := by
  refine ContMDiff.sum_section
    (V := fun x ↦ Trivial M (Fin m → ℝ) x →L[ℝ] W x) fun j _ ↦ (contMDiff_hom_bundle_iff _).2 ?_
  have hj : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin m → ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : TotalSpace (Fin m → ℝ) (Trivial M (Fin m → ℝ)) ↦ p.snd j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contMDiff.comp
      Bundle.Trivial.contMDiff_snd
  exact ContMDiff.smul_totalSpace hj ((ht j).comp (contMDiff_proj _))

variable {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N} {T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x}

/-- **Factorization of a smooth map of sections.** A smooth map of sections covering `φ` is a smooth
bundle map `c` from `V` to a trivial bundle, followed by precomposition with `φ` and by a smooth
bundle map `r` from a trivial bundle to `W`. -/
private theorem IsSmoothSectionMap.exists_factorization [CompactSpace N]
    (hT : IsSmoothSectionMap E F G φ T) :
    ∃ (m : ℕ) (c : ∀ y, V y →L[ℝ] Trivial N (Fin m → ℝ) y)
      (r : ∀ x, Trivial M (Fin m → ℝ) x →L[ℝ] W x),
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] (Fin m → ℝ))) ∞ (fun y ↦
        TotalSpace.mk' (F →L[ℝ] (Fin m → ℝ))
          (E := fun y ↦ V y →L[ℝ] Trivial N (Fin m → ℝ) y) y (c y)) ∧
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, (Fin m → ℝ) →L[ℝ] G)) ∞ (fun x ↦
        TotalSpace.mk' ((Fin m → ℝ) →L[ℝ] G)
          (E := fun x ↦ Trivial M (Fin m → ℝ) x →L[ℝ] W x) x (r x)) ∧
      ∀ s x, T s x = r x (c (φ x) (s (φ x))) := by
  obtain ⟨m, e, he⟩ :=
    exists_fin_spanning_contMDiffSection (I := 𝓘(ℝ, E)) (n := ∞) (F := F) (V := V)
  have hT2 (y : N) : T2Space (V y) := ((trivializationAt F V y).continuousLinearEquivAt ℝ y
    (mem_baseSet_trivializationAt F V y)).toHomeomorph.symm.t2Space
  have := VectorBundle.finiteDimensional ℝ F V
  obtain ⟨c, hc, hcπ⟩ := ContMDiff.exists_contMDiff_clm_bundle_rightInverse (n := ⊤)
    (contMDiff_hom_sum_smulRight fun j ↦ (e j).contMDiff)
    fun y ↦ .of_surjective_of_finiteDimensional fun v ↦ by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
        ((he y).ge (Submodule.mem_top (x := v)))
      exact ⟨a, by simpa using ha⟩
  refine ⟨m, c, _, hc, contMDiff_hom_sum_smulRight fun j ↦ hT.contMDiff_apply (e j), fun s x ↦ ?_⟩
  -- Expand `s` in the spanning sections, with the coefficients given by `c`, and apply `T`.
  have hs : s = ∑ j, (fun y ↦ c y (s y) j) • ⇑(e j) := by
    funext y
    simpa using (DFunLike.congr_fun (hcπ y) (s y)).symm
  conv_lhs => rw [hs, map_sum]
  simp [hT.map_smul_fun]

/-- A smooth map of sections sends continuous sections to continuous sections. -/
theorem IsSmoothSectionMap.continuous_apply [CompactSpace N] (hT : IsSmoothSectionMap E F G φ T)
    {s : ∀ y, V y} (hs : Continuous fun y ↦ TotalSpace.mk' F y (s y)) :
    Continuous fun x ↦ TotalSpace.mk' G x (T s x) := by
  obtain ⟨m, c, r, hc, hr, hTcr⟩ := hT.exists_factorization
  have hcs : Continuous fun y ↦ c y (s y) :=
    (Bundle.Trivial.homeomorphProd N (Fin m → ℝ)).continuous.snd.comp
      (hc.continuous.clm_bundle_apply hs)
  have hcφ : Continuous fun x ↦
      TotalSpace.mk' (Fin m → ℝ) (E := Trivial M (Fin m → ℝ)) x (c (φ x) (s (φ x))) :=
    (Bundle.Trivial.homeomorphProd M (Fin m → ℝ)).symm.continuous.comp
      (continuous_id.prodMk (hcs.comp φ.continuous))
  simp only [hTcr]
  exact hr.continuous.clm_bundle_apply hcφ

end Factorization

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

end Equiv

end SobolevSection

end TauCeti
