/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Diffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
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

When `N` is compact and `V` is a smooth bundle of finite rank, finitely many smooth sections `e j`
of `V` span every fibre, and the bundle map `N × ℝᵐ → V` they define has a smooth right inverse `c`,
so that `s = ∑ j, cⱼ(s) • e j` for every section `s`. Applying `T` gives
`T s = ∑ j, (cⱼ(s) ∘ φ) • T (e j)`: the map `T` is the composite of the smooth bundle map `c` into a
trivial bundle, precomposition with `φ`, and the smooth bundle map out of a trivial bundle given by
the sections `T (e j)` (`TauCeti.IsSmoothSectionMap.exists_factorization`). In particular, if `φ` is
continuous, `T` sends continuous sections to continuous sections
(`TauCeti.IsSmoothSectionMap.continuous_apply`). This factorization is how such maps act on Sobolev
sections (`TauCeti.SobolevSection.sectionMapL`). When `φ` is a diffeomorphism and `T` is invertible,
the sections `T (e j)` span every fibre of `W`, and the same argument shows that `T⁻¹` is a smooth
map of sections covering `φ⁻¹` (`TauCeti.IsSmoothSectionMap.symm`).

## Main definitions

* `TauCeti.IsSmoothSectionMap φ T`: `T` is a smooth map of sections covering `φ`.

## Main results

* `TauCeti.isSmoothSectionMap_sectionPullbackLinearEquiv`,
  `TauCeti.isSmoothSectionMap_formPullbackEquiv`: the pullbacks of sections and of one-forms along a
  diffeomorphism are smooth maps of sections.
* `TauCeti.isSmoothSectionMap_piCongrRight`, `TauCeti.isSmoothSectionMap_piCongrRight_comp`: so are
  the actions of a smooth bundle isomorphism on sections and on one-forms.
* `TauCeti.IsSmoothSectionMap.apply_congr`: `T s x` depends only on `s (φ x)`.
* `TauCeti.IsSmoothSectionMap.id`, `TauCeti.IsSmoothSectionMap.comp`,
  `TauCeti.IsSmoothSectionMap.symm`: identities, composites and inverses of smooth maps of sections
  are smooth maps of sections.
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

variable (E F) in
/-- The identity of sections is a smooth map of sections covering the identity of the base. -/
protected theorem IsSmoothSectionMap.id :
    IsSmoothSectionMap E F F (id : N → N) (LinearMap.id : (∀ y, V y) →ₗ[ℝ] ∀ y, V y) where
  map_smul_fun _ _ := by rw [Function.comp_id, LinearMap.id_apply, LinearMap.id_apply]
  contMDiff_apply s := s.contMDiff

/-- The composite of smooth maps of sections covering `φ` and `ψ` is a smooth map of sections
covering `φ ∘ ψ`. -/
theorem IsSmoothSectionMap.comp {L : Type*} [TopologicalSpace L] [ChartedSpace E L]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : L → Type*} [TopologicalSpace (TotalSpace H U)] [∀ z, AddCommGroup (U z)]
    [∀ z, Module ℝ (U z)] [∀ z, TopologicalSpace (U z)] [FiberBundle H U]
    {ψ : L → M} {S : (∀ x, W x) →ₗ[ℝ] ∀ z, U z} {φ : M → N} {T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x}
    (hS : IsSmoothSectionMap E G H ψ S) (hT : IsSmoothSectionMap E F G φ T) :
    IsSmoothSectionMap E F H (φ ∘ ψ) (S ∘ₗ T) where
  map_smul_fun g s := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hT.map_smul_fun, hS.map_smul_fun,
      Function.comp_assoc]
  contMDiff_apply s := hS.contMDiff_apply ⟨T s, hT.contMDiff_apply s⟩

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

end Pullback

/-! ### Smooth bundle isomorphisms -/

section BundleIso

variable {V' : M → Type*} [TopologicalSpace (TotalSpace F V')] [∀ x, AddCommGroup (V' x)]
  [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)] [FiberBundle F V']
  [VectorBundle ℝ F V']
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [VectorBundle ℝ G W]
  {Φ : ∀ x, V' x ≃L[ℝ] W x}
  (hΦ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] G)) ∞ fun x ↦
    TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V' x →L[ℝ] W x) x (Φ x : V' x →L[ℝ] W x))

include hΦ in
/-- The action `s ↦ (x ↦ Φ x (s x))` of a smooth bundle isomorphism `Φ` on sections is a smooth map
of sections covering the identity. -/
theorem isSmoothSectionMap_piCongrRight :
    IsSmoothSectionMap E F G (Diffeomorph.refl 𝓘(ℝ, E) M ∞)
      (LinearEquiv.piCongrRight fun x ↦ (Φ x).toLinearEquiv : (∀ x, V' x) →ₗ[ℝ] ∀ x, W x) where
  map_smul_fun g s := by
    funext x
    simp
  contMDiff_apply s := by
    simpa using hΦ.clm_bundle_apply s.contMDiff

variable [IsManifold 𝓘(ℝ, E) 1 M]
  [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]

include hΦ in
/-- The action `θ ↦ (x ↦ Φ x ∘ θ x)` of a smooth bundle isomorphism `Φ` on one-forms is a smooth map
of sections covering the identity. -/
theorem isSmoothSectionMap_piCongrRight_comp :
    IsSmoothSectionMap (V := fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V' x)
      (W := fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] W x) E (E →L[ℝ] F) (E →L[ℝ] G)
      (Diffeomorph.refl 𝓘(ℝ, E) M ∞)
      (LinearEquiv.piCongrRight fun x ↦ ((ContinuousLinearEquiv.refl ℝ
        (TangentSpace 𝓘(ℝ, E) x)).arrowCongr (Φ x)).toLinearEquiv :
        (∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V' x) →ₗ[ℝ]
          ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] W x) where
  map_smul_fun g θ := by
    funext x
    ext v
    simp
  contMDiff_apply θ := by
    refine (hΦ.clm_bundle_comp (V₁ := TangentSpace 𝓘(ℝ, E)) θ.contMDiff).congr fun x ↦
      congrArg (TotalSpace.mk x) (ContinuousLinearMap.ext fun v ↦ ?_)
    simp

end BundleIso

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [FiniteDimensional ℝ F]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [VectorBundle ℝ G W]

/-! ### Factorization through a trivial bundle -/

section Factorization

variable {φ : M → N} {T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x}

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
  obtain ⟨c, hc, hcπ⟩ := exists_contMDiff_coeff_of_span (k := ⊤) (t := fun j ↦ e j)
    (fun j ↦ (e j).contMDiff) fun y v ↦
      (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((he y).ge (Submodule.mem_top (x := v)))
  refine ⟨m, c, _, hc, contMDiff_hom_sum_smulRight fun j ↦ hT.contMDiff_apply (e j), fun s x ↦ ?_⟩
  -- Expand `s` in the spanning sections, with the coefficients given by `c`, and apply `T`.
  have hs : s = ∑ j, (fun y ↦ c y (s y) j) • ⇑(e j) := by
    funext y
    simpa using (hcπ y (s y)).symm
  conv_lhs => rw [hs, map_sum]
  simp [hT.map_smul_fun]

/-- A smooth map of sections covering a continuous map sends continuous sections to continuous
sections. -/
theorem IsSmoothSectionMap.continuous_apply [CompactSpace N] (hT : IsSmoothSectionMap E F G φ T)
    (hφ : Continuous φ) {s : ∀ y, V y} (hs : Continuous fun y ↦ TotalSpace.mk' F y (s y)) :
    Continuous fun x ↦ TotalSpace.mk' G x (T s x) := by
  obtain ⟨m, c, r, hc, hr, hTcr⟩ := hT.exists_factorization
  have hcs : Continuous fun y ↦ c y (s y) :=
    (Bundle.Trivial.homeomorphProd N (Fin m → ℝ)).continuous.snd.comp
      (hc.continuous.clm_bundle_apply hs)
  have hcφ : Continuous fun x ↦
      TotalSpace.mk' (Fin m → ℝ) (E := Trivial M (Fin m → ℝ)) x (c (φ x) (s (φ x))) :=
    (Bundle.Trivial.homeomorphProd M (Fin m → ℝ)).symm.continuous.comp
      (continuous_id.prodMk (hcs.comp hφ))
  simp only [hTcr]
  exact hr.continuous.clm_bundle_apply hcφ

end Factorization

/-! ### Inverses -/

section Inverse

variable [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ G]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)] {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N}

omit [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- **The inverse of an invertible smooth map of sections is smooth.** If a smooth map of sections
`T` covering a diffeomorphism `φ` of compact manifolds is a linear equivalence, then its inverse is
a smooth map of sections covering `φ⁻¹`.

Finitely many smooth sections `e j` span every fibre of `V`, so their images `T (e j)` span every
fibre of `W`, and the bundle map `c ↦ ∑ j, c j • T (e j)` has a smooth right inverse `d`. Then
`T⁻¹ t = ∑ j, (d t)ⱼ ∘ φ⁻¹ • e j`, which is smooth when `t` is. -/
theorem IsSmoothSectionMap.symm [CompactSpace N] {T : (∀ y, V y) ≃ₗ[ℝ] ∀ x, W x}
    (hT : IsSmoothSectionMap E F G φ (T : (∀ y, V y) →ₗ[ℝ] ∀ x, W x)) :
    IsSmoothSectionMap E G F φ.symm (T.symm : (∀ x, W x) →ₗ[ℝ] ∀ y, V y) where
  map_smul_fun g t := by
    refine T.symm_apply_eq.2 ?_
    have h := hT.map_smul_fun (g ∘ φ.symm) (T.symm t)
    have hg : (g ∘ φ.symm) ∘ φ = g := funext fun x ↦ congrArg g (φ.symm_apply_apply x)
    rw [hg] at h
    simpa using h.symm
  contMDiff_apply t := by
    classical
    have : CompactSpace M := φ.toHomeomorph.symm.compactSpace
    have : T2Space M := φ.toHomeomorph.isEmbedding.t2Space
    obtain ⟨m, e, he⟩ :=
      exists_fin_spanning_contMDiffSection (I := 𝓘(ℝ, E)) (n := ∞) (F := F) (V := V)
    -- `T` applied to an expansion in the sections `e j`.
    have hTsum (a : Fin m → N → ℝ) (x : M) :
        T (∑ j, a j • ⇑(e j)) x = ∑ j, a j (φ x) • T (e j) x := by
      have hsmul (g : N → ℝ) (s : ∀ y, V y) : T (g • s) = (g ∘ φ) • T s := hT.map_smul_fun g s
      simp [hsmul]
    -- The bundle map `c ↦ ∑ j, c j • T (e j)` is surjective on every fibre: every `w` is the value
    -- of `T s` for some `s`, and `s` is a combination of the `e j`.
    have hsurj (x : M) (w : W x) : ∃ c : Fin m → ℝ, ∑ j, c j • T (e j) x = w := by
      have hs (y : N) : ∃ a : Fin m → ℝ, ∑ j, a j • e j y = T.symm (Pi.single x w) y :=
        (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((he y).ge Submodule.mem_top)
      choose a ha using hs
      refine ⟨a (φ x), ?_⟩
      have hexp : T.symm (Pi.single x w) = ∑ j, (fun y ↦ a y j) • ⇑(e j) :=
        funext fun y ↦ by simpa using (ha y).symm
      have hw := congrFun (congrArg (⇑T) hexp) x
      rw [LinearEquiv.apply_symm_apply, hTsum, Pi.single_eq_same] at hw
      exact hw.symm
    obtain ⟨d, hd, hdR⟩ := exists_contMDiff_coeff_of_span (k := ⊤) (t := fun j ↦ T (e j))
      (fun j ↦ hT.contMDiff_apply (e j)) hsurj
    -- Expand `t` through `d`, and apply `T⁻¹` termwise.
    have hexp : T.symm t = ∑ j, (fun y ↦ d (φ.symm y) (t (φ.symm y)) j) • ⇑(e j) := by
      refine T.symm_apply_eq.2 (funext fun x ↦ ?_)
      rw [hTsum]
      have hx := φ.symm_apply_apply x
      generalize φ.symm (φ x) = x' at hx ⊢
      subst hx
      simpa using (hdR x' (t x')).symm
    simp only [LinearEquiv.coe_toLinearMap, hexp, Finset.sum_apply]
    refine ContMDiff.sum_section fun j _ ↦ ContMDiff.smul_section ?_ (e j).contMDiff
    -- The coefficients are smooth functions on `N`.
    have hdt : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) ∞ fun x ↦ d x (t x) :=
      Bundle.Trivial.contMDiff_snd.comp (hd.clm_bundle_apply t.contMDiff)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contMDiff.comp
      (hdt.comp φ.symm.contMDiff)

end Inverse

end TauCeti
