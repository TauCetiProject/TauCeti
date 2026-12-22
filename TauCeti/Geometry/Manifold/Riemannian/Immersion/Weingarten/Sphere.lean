/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.TangentBundle
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Gauss
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic

/-!
# The Weingarten equation for maps into the unit sphere, in ambient coordinates

Let `f : M → S` be a map into the unit sphere of a Euclidean space `F`, and let `N : M → F` be a
vector-valued function orthogonal to `f` and to the image of `df`: a normal field of `f` in the
sphere, read in `F`. The Levi-Civita connection of the sphere is the tangential part of the
derivative of `F`, so the Weingarten equation becomes an identity between ordinary derivatives of
`F`-valued functions,

`⟪B(v, w), N⟫ = -⟪dN(v), df(w)⟫`,

where `B` is the second fundamental form of `f` in the sphere. It computes `B` of an explicit
hypersurface of the sphere from an explicit unit normal, without the connection of the sphere.

## Main results

* `TauCeti.inner_mvfderiv_immersionSecondFundamentalFormAt_sphere`: the Weingarten equation in
  ambient coordinates.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 8.
-/

public section

open Bundle CovariantDerivative Filter Metric Module
open scoped ContDiff Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n : ℕ} [Fact (finrank ℝ F = n + 1)] {f : M → sphere (0 : F) 1}

local notation "incl" => (((↑) : sphere (0 : F) 1 → F))

/-- **The Weingarten equation for a map into the unit sphere, in ambient coordinates.** If the
`F`-valued function `N` is differentiable at `x` and, near `x`, orthogonal to `f` and to the image
of the differential of `f`, then `⟪B(v, w), N⟫ = -⟪dN(v), df(w)⟫` at `x` for the second fundamental
form `B` of `f` in the sphere, all vectors being read in `F`. -/
theorem inner_mvfderiv_immersionSecondFundamentalFormAt_sphere {x : M}
    (hf : ContMDiffAt I (𝓡 n) 2 f x) {N : M → F} (hN : MDifferentiableAt I 𝓘(ℝ, F) N x)
    (hfN : ∀ᶠ y in 𝓝 x, inner ℝ (f y : F) (N y) = 0)
    (hNn : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y, inner ℝ (mvfderiv I (incl ∘ f) y v) (N y) = 0)
    (v w : TangentSpace I x) :
    inner ℝ (mvfderiv (𝓡 n) incl (f x) (immersionSecondFundamentalFormAt (I := I)
        (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f x v w)) (N x) =
      -inner ℝ (mvfderiv I N x v) (mvfderiv I (incl ∘ f) x w) := by
  have hi : ContMDiff (𝓡 n) 𝓘(ℝ, F) 2 incl := contMDiff_coe_sphere
  have hfx : MDifferentiableAt I (𝓡 n) f x := hf.mdifferentiableAt two_ne_zero
  have hcomp : ∀ᶠ y in 𝓝 x, ∀ u : TangentSpace I y, mvfderiv I (incl ∘ f) y u =
      mvfderiv (𝓡 n) incl (f y) (mfderiv I (𝓡 n) f y u) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf] with y hy u
    rw [mvfderiv_comp y (hi.mdifferentiable two_ne_zero _) (hy.mdifferentiableAt two_ne_zero),
      ContinuousLinearMap.comp_apply]
  -- `N`, read as a field `S` along `f` tangent to the sphere.
  let S : Π y : M, TangentSpace (𝓡 n) (f y) := fun y ↦ sphereTangentProj (f y) (N y)
  have hS : ∀ᶠ y in 𝓝 x, mvfderiv (𝓡 n) incl (f y) (S y) = N y := by
    filter_upwards [hfN] with y hy
    rw [mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv, sphereTangentEquiv_sphereTangentProj,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hy
  have hT : ContMDiff ((𝓡 n).prod 𝓘(ℝ, F)) (𝓡 n).tangent 1 fun p : sphere (0 : F) 1 × F ↦
      (⟨p.1, sphereTangentProj p.1 p.2⟩ : TangentBundle (𝓡 n) (sphere (0 : F) 1)) :=
    contMDiff_sphereTangentProj contMDiff_fst contMDiff_snd
  have hSd : MDifferentiableAt I (𝓡 n).tangent
      (fun y ↦ (⟨f y, S y⟩ : TangentBundle (𝓡 n) (sphere (0 : F) 1))) x :=
    (hT.mdifferentiable one_ne_zero (f x, N x)).comp x (hfx.prodMk hN)
  have hSn : ∀ᶠ y in 𝓝 x, S y ∈ orthogonalNormalSpace I (𝓡 n) f y := by
    filter_upwards [hcomp, hS, hNn] with y hy hSy hNy
    refine mem_orthogonalNormalSpace_iff.2 fun u ↦ ?_
    rw [inner_tangentSpace_sphere, hSy, ← hy, hNy]
  have hW := inner_alongMap_mfderiv_of_eventually_mem
    (isLeviCivitaConnection_leviCivitaConnection (𝓡 n)).isMetricCompatible hf
    (mdifferentiableAt_sectionCoord f S hSd
      (FiberBundle.mem_baseSet_trivializationAt _ (TangentSpace (𝓡 n)) (f x)))
    hSn v w
  rw [(isLeviCivitaConnection_leviCivitaConnection (𝓡 n)).inner_alongMap_eq_inner_mvfderiv
    hi.contMDiffAt inner_tangentSpace_sphere hfx hSd, inner_tangentSpace_sphere,
    EventuallyEq.mvfderiv_eq hS, hS.self_of_nhds, ← hcomp.self_of_nhds] at hW
  rw [hW, neg_neg]

end TauCeti
