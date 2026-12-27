/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Rank
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Range
import TauCeti.Geometry.Manifold.ConstantRank.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Images of maps of bounded rank

Let `f : M → N` be a `C^n` map, `1 ≤ n`, between boundaryless manifolds over `ℝ` or `ℂ`, with a
finite-dimensional source, whose rank on an open set `U` is at most the dimension of a normed
space `G`. Let `g : G → M` be `C^n` at `y`, with `g y ∈ U`, such that the derivative of `f ∘ g` at
`y` is injective (so `G` is finite-dimensional). Then near `g y`, `f` takes only values that `f ∘ g`
takes near `y`: for every neighbourhood `W` of `y`, all points near `g y` are sent by `f` into
`f (g W)` (`ContMDiffOn.eventually_apply_mem_image_comp`). So near `g y` the image of `f` is that
of the slice `f ∘ g`.

The rank of `f` at `g y` is then exactly `dim G`, its maximum on `U`, so by the constant rank
theorem `ContMDiffOn.exists_openPartialHomeomorph_comp_eq_mfderiv_comp` the map `f` reads as its
derivative `T` at `g y` in suitable coordinates. In these coordinates `f ∘ g` takes values in the
`dim G`-dimensional image of `T`, with an invertible derivative at `y`, so by the inverse function
theorem it maps `W` onto a neighbourhood of `T (φ (g y))` in that image
(`HasStrictFDerivAt.eventually_apply_mem_image_comp`, in
`TauCeti.Analysis.Calculus.InverseFunctionTheorem.Range`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Theorem 4.12 (the rank theorem).
-/

public section

open Function Set Filter Module
open scoped Manifold Topology ContDiff

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H H' M N : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {J : ModelWithCorners 𝕜 F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- **The image of a map of bounded rank near a slice.** Let `f : M → N` be `C^n`, `1 ≤ n`, on an
open set `U`, with rank at most `dim G` on `U`, and let `g : G → M` be `C^n` at `y`, with
`g y ∈ U`, such that `f ∘ g` has an injective derivative at `y`. Then for every neighbourhood `W`
of `y`, every point near `g y` is sent by `f` into `f (g W)`. -/
theorem ContMDiffOn.eventually_apply_mem_image_comp {f : M → N} {U : Set M}
    (hf : ContMDiffOn I J n f U) (hU : IsOpen U) (hn : 1 ≤ n) {g : G → M} {y : G}
    (hg : ContMDiffAt 𝓘(𝕜, G) I n g y) (hgy : g y ∈ U)
    (hrank : ∀ x ∈ U, TauCeti.mfderivRank I J f x ≤ finrank 𝕜 G)
    (hinj : Injective (mfderiv 𝓘(𝕜, G) J (f ∘ g) y)) {W : Set G} (hW : W ∈ 𝓝 y) :
    ∀ᶠ x in 𝓝 (g y), f x ∈ (f ∘ g) '' W := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hfd : MDifferentiableAt I J f (g y) :=
    (hf.contMDiffAt (hU.mem_nhds hgy)).mdifferentiableAt hn0
  have hgd := hg.mdifferentiableAt hn0
  -- The rank of `f` at `g y` is at least `dim G`, hence the maximum of the rank on `U`.
  have hle : finrank 𝕜 G ≤ TauCeti.mfderivRank I J f (g y) := by
    -- The tangent space of `G` at `y` is `G` itself.
    have hdim : finrank 𝕜 (LinearMap.range (mfderiv 𝓘(𝕜, G) J (f ∘ g) y).toLinearMap) =
        finrank 𝕜 G := LinearMap.finrank_range_of_inj hinj
    rw [TauCeti.mfderivRank_def, ← hdim, mfderiv_comp y hfd hgd,
      ContinuousLinearMap.toLinearMap_comp]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  obtain ⟨φ, ψ, hxφ, -, -, hφ, -, -, hψ, hψi, hmaps, hlin⟩ :=
    hf.exists_openPartialHomeomorph_comp_eq_mfderiv_comp hU hgy hn
      fun x hx ↦ (hrank x hx).trans hle
  -- In the coordinates `φ` and `ψ`, `f` is the continuous linear map `T`.
  let T : E →L[𝕜] F := (tangentSpaceCastModel J (f (g y))).toContinuousLinearMap.comp
    ((mfderiv I J f (g y)).comp (tangentSpaceCastModel I (g y)).symm.toContinuousLinearMap)
  have hT (x : M) (hx : x ∈ φ.source) : ψ (f x) = T (φ x) := hlin x hx
  -- The casts between the model spaces and the tangent spaces do not change the rank.
  have hTrank : finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) ≤ finrank 𝕜 G := by
    have h := LinearMap.finrank_range_comp_comp
      ((tangentSpaceCastModel J (f (g y)) : TangentSpace J (f (g y)) →L[𝕜] F) :
        TangentSpace J (f (g y)) →ₗ[𝕜] F)
      (mfderiv I J f (g y)).toLinearMap
      (((tangentSpaceCastModel I (g y)).symm : E →L[𝕜] TangentSpace I (g y)) :
        E →ₗ[𝕜] TangentSpace I (g y))
      (tangentSpaceCastModel J (f (g y))).injective
      (tangentSpaceCastModel I (g y)).symm.surjective
    simp only [T, ContinuousLinearMap.toLinearMap_comp]
    -- `h` is about the same composite, with the tangent spaces at `g y` and `f (g y)` written as
    -- the model spaces `E` and `F` that they are.
    exact h.le.trans ((TauCeti.mfderivRank_def I J f (g y)).symm.le.trans (hrank _ hgy))
  -- In these coordinates, `f ∘ g` is `T ∘ σ` with `σ = φ ∘ g`, which is `C^n` at `y`.
  have hgφ : ∀ᶠ z in 𝓝 y, g z ∈ φ.source := hg.continuousAt (φ.open_source.mem_nhds hxφ)
  have hσ : ContDiffAt 𝕜 n (φ ∘ g) y := contMDiffAt_iff_contDiffAt.1
    ((hφ.contMDiffAt (φ.open_source.mem_nhds hxφ)).comp y hg)
  have hσd : HasFDerivAt (φ ∘ g) (fderiv 𝕜 (φ ∘ g) y) y :=
    (hσ.differentiableAt hn0).hasFDerivAt
  -- `T ∘ σ'` is the derivative of `ψ ∘ (f ∘ g)` at `y`, which is injective.
  have hDinj : Injective (T.comp (fderiv 𝕜 (φ ∘ g) y)) := by
    have : IsManifold J 1 N := .of_le hn
    have he : ψ.MDifferentiable J 𝓘(𝕜, F) :=
      ⟨hψ.mdifferentiableOn hn0, hψi.mdifferentiableOn hn0⟩
    have h : Injective (mfderiv 𝓘(𝕜, G) 𝓘(𝕜, F) (ψ ∘ (f ∘ g)) y) := by
      rw [mfderiv_comp y (he.mdifferentiableAt (hmaps hxφ)) (hfd.comp y hgd)]
      exact (he.mfderiv_injective (hmaps hxφ)).comp hinj
    have hEq : ψ ∘ (f ∘ g) =ᶠ[𝓝 y] T ∘ (φ ∘ g) := hgφ.mono fun z hz ↦ hT (g z) hz
    rw [hEq.mfderiv_eq, (T.hasFDerivAt.comp y hσd).hasMFDerivAt.mfderiv] at h
    -- The cast between the tangent spaces of `F` at two points is the identity of `F`.
    exact fun z₁ z₂ hz ↦ h (congrArg (tangentSpaceCast 𝓘(𝕜, F) ((T ∘ (φ ∘ g)) y)
      ((ψ ∘ (f ∘ g)) y)) hz)
  have himage := (hσ.hasStrictFDerivAt hσd hn0).eventually_apply_mem_image_comp hTrank hDinj
    (inter_mem hW hgφ)
  filter_upwards [φ.open_source.mem_nhds hxφ, (φ.continuousAt hxφ).eventually himage]
    with x hx ⟨z, ⟨hzW, hzφ⟩, hz⟩
  exact ⟨z, hzW, ψ.injOn (hmaps hzφ) (hmaps hx) (by rw [hT _ hzφ, hT _ hx]; exact hz)⟩
