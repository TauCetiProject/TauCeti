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
`F`-valued function `N` is orthogonal to `f` and to the image of the differential of `f`, then
`⟪B(v, w), N⟫ = -⟪dN(v), df(w)⟫` for the second fundamental form `B` of `f` in the sphere, all
vectors being read in `F`. -/
theorem inner_mvfderiv_immersionSecondFundamentalFormAt_sphere (hf : ContMDiff I (𝓡 n) 2 f)
    {N : M → F} (hN : ContMDiff I 𝓘(ℝ, F) 1 N) (hfN : ∀ y, inner ℝ (f y : F) (N y) = 0)
    (hNn : ∀ y (v : TangentSpace I y), inner ℝ (mvfderiv I (incl ∘ f) y v) (N y) = 0)
    (x : M) (v w : TangentSpace I x) :
    inner ℝ (mvfderiv (𝓡 n) incl (f x) (immersionSecondFundamentalFormAt (I := I)
        (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f x v w)) (N x) =
      -inner ℝ (mvfderiv I N x v) (mvfderiv I (incl ∘ f) x w) := by
  have hi : ContMDiff (𝓡 n) 𝓘(ℝ, F) 2 incl := contMDiff_coe_sphere
  have hcomp (y : M) (u : TangentSpace I y) : mvfderiv I (incl ∘ f) y u =
      mvfderiv (𝓡 n) incl (f y) (mfderiv I (𝓡 n) f y u) := by
    rw [mvfderiv_comp y (hi.mdifferentiable two_ne_zero _) (hf.mdifferentiable two_ne_zero y),
      ContinuousLinearMap.comp_apply]
  -- `N`, read as a field `S` along `f` tangent to the sphere.
  let S : Π y : M, TangentSpace (𝓡 n) (f y) := fun y ↦ sphereTangentProj (f y) (N y)
  have hS (y : M) : mvfderiv (𝓡 n) incl (f y) (S y) = N y := by
    rw [mvfderiv_subtypeVal_sphere_eq_sphereTangentEquiv, sphereTangentEquiv_sphereTangentProj,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hfN y
  have hSd : MDifferentiableAt I (𝓡 n).tangent
      (fun y ↦ (⟨f y, S y⟩ : TangentBundle (𝓡 n) (sphere (0 : F) 1))) x :=
    (contMDiff_sphereTangentProj (hf.of_le one_le_two) hN).mdifferentiable one_ne_zero x
  have hSn (y : M) : S y ∈ orthogonalNormalSpace I (𝓡 n) f y := by
    refine mem_orthogonalNormalSpace_iff.2 fun u ↦ ?_
    rw [inner_tangentSpace_sphere, hS, ← hcomp, hNn]
  have hW := inner_alongMap_mfderiv_of_eventually_mem
    (isLeviCivitaConnection_leviCivitaConnection (𝓡 n)).isMetricCompatible hf.contMDiffAt
    (mdifferentiableAt_sectionCoord f S hSd
      (FiberBundle.mem_baseSet_trivializationAt _ (TangentSpace (𝓡 n)) (f x)))
    (Eventually.of_forall hSn) v w
  rw [(isLeviCivitaConnection_leviCivitaConnection (𝓡 n)).inner_alongMap_eq_inner_mvfderiv
    hi.contMDiffAt inner_tangentSpace_sphere (hf.mdifferentiable two_ne_zero x) hSd,
    inner_tangentSpace_sphere, funext hS, hS, ← hcomp] at hW
  rw [hW, neg_neg]

end TauCeti
