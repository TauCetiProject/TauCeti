/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Diffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteSpan
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Smooth maps of sections covering a diffeomorphism

Let `φ : M → N` be a smooth map, and let `V → N` and `W → M` be real vector bundles. A linear map
`T` from the sections of `V` to those of `W` is a *smooth map of sections covering `φ`*
(`TauCeti.IsSmoothSectionMap`) when it sends smooth sections to smooth sections and
`T (g • s) = (g ∘ φ) • T s` for every function `g` on `N`. Then the value of `T s` at `x` depends
only on `s (φ x)` (`TauCeti.IsSmoothSectionMap.apply_congr`), so `T` is a bundle map `φ^* V → W`
acting on sections. The two examples that motivate the definition are the pullback of sections
`s ↦ s ∘ φ`, from `V` to `φ^* V`, and the pullback of one-forms `θ ↦ θ ∘ dφ`, from `Hom(TN, V)`
to `Hom(TM, φ^* V)`, along a diffeomorphism.

When `φ` is a diffeomorphism, `N` is compact and `V` is a smooth bundle of finite rank, finitely
many smooth sections `e j` of `V` span every fibre, and the bundle map `N × ℝᵐ → V` they define has
a smooth right inverse `c`, so that `s = ∑ j, cⱼ(s) • e j` for every section `s`. Applying `T`
gives `T s = ∑ j, (cⱼ(s) ∘ φ) • T (e j)`: the map `T` is the composite of the smooth bundle map
`c` into a trivial bundle, precomposition with `φ`, and the smooth bundle map out of a trivial
bundle given by the sections `T (e j)` (`TauCeti.IsSmoothSectionMap.exists_factorization`). In
particular `T` sends continuous sections to continuous sections
(`TauCeti.IsSmoothSectionMap.continuous_apply`). This factorization is how such maps act on Sobolev
sections (`TauCeti.SobolevSection.sectionMapL`).

## Main definitions

* `TauCeti.IsSmoothSectionMap φ T`: `T` is a smooth map of sections covering `φ`.

## Main results

* `TauCeti.isSmoothSectionMap_sectionPullbackLinearEquiv`,
  `TauCeti.isSmoothSectionMap_formPullbackEquiv`: the pullbacks of sections and of one-forms along a
  diffeomorphism are smooth maps of sections. So are their inverses.
* `TauCeti.IsSmoothSectionMap.apply_congr`: `T s x` depends only on `s (φ x)`.
* `TauCeti.IsSmoothSectionMap.exists_factorization`: the factorization through a trivial bundle.

## References

* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
value `s (φ x)` only (`TauCeti.IsSmoothSectionMap.apply_congr`), so `T` is given by a smooth
bundle map from the pullback of `V` along `φ` to `W`. -/
structure IsSmoothSectionMap (φ : M → N) (T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x) : Prop where
  /-- `T` is linear over functions, read on `M` through `φ`. -/
  map_smul_fun (g : N → ℝ) (s : ∀ y, V y) : T (g • s) = (g ∘ φ) • T s
  /-- `T` sends smooth sections to smooth sections. -/
  contMDiff_apply (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) ∞ fun x ↦ TotalSpace.mk' G x (T s x)

/-- **A smooth map of sections is local over `φ`**: the value of `T s` at `x` depends only on the
value of `s` at `φ x`. -/
theorem IsSmoothSectionMap.apply_congr {φ : M → N} {T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x}
    (hT : IsSmoothSectionMap E F G φ T) {s s' : ∀ y, V y} {x : M} (h : s (φ x) = s' (φ x)) :
    T s x = T s' x := by
  classical
  -- Multiplying by the indicator function of `{φ x}` does not change `T s x`.
  let g : N → ℝ := fun y ↦ if y = φ x then 1 else 0
  have hg : g • s = g • s' := by
    funext y
    by_cases hy : y = φ x
    · subst hy
      simp [g, h]
    · simp [g, hy]
  have key (t : ∀ y, V y) : T (g • t) x = T t x := by
    simp [hT.map_smul_fun, g]
  rw [← key s, hg, key s']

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
    simpa only [LinearEquiv.coe_toLinearMap, Equiv.sectionPullbackLinearEquiv_apply] using
      (φ.contMDiff_sectionPullbackEquiv_iff le_rfl s).2 s.contMDiff

/-- The inverse of the pullback of sections is a smooth map of sections covering `φ⁻¹`. -/
theorem isSmoothSectionMap_sectionPullbackLinearEquiv_symm :
    IsSmoothSectionMap (V := (φ : M → N) *ᵖ V) (W := V) E F F φ.symm
      (φ.toEquiv.sectionPullbackLinearEquiv (V := V) ℝ).symm where
  map_smul_fun g s := by
    simp only [LinearEquiv.coe_toLinearMap, Equiv.sectionPullbackLinearEquiv_symm_apply]
    exact φ.toEquiv.sectionPullbackEquiv_symm_smul g s
  contMDiff_apply s := by
    simpa only [LinearEquiv.coe_toLinearMap, Equiv.sectionPullbackLinearEquiv_symm_apply] using
      (φ.contMDiff_sectionPullbackEquiv_iff le_rfl (φ.toEquiv.sectionPullbackEquiv.symm s)).1
        (by simpa only [Equiv.apply_symm_apply] using s.contMDiff)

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

variable {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N} {T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x}

/-- **Factorization of a smooth map of sections.** A smooth map of sections covering `φ` is a smooth
bundle map `c` from `V` to a trivial bundle, followed by precomposition with `φ` and by a smooth
bundle map `r` from a trivial bundle to `W`. -/
theorem IsSmoothSectionMap.exists_factorization [CompactSpace N]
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

end TauCeti
