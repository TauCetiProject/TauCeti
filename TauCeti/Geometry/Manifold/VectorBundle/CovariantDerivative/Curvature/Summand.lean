/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Summand
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Projected
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The curvature of the connection induced on a direct summand

Let `V` be a direct summand of a vector bundle `W` with connection `∇`, given by `ι : V → W` and
`ρ : W → V` with `ρ ι = 1`, and let `∇ⱽ = ρ ∘ ∇ ∘ ι` be the induced connection
(`CovariantDerivative.summand`). With `P = ι ρ`, its curvature is

`Rⱽ(u, v) a = ρ (R(u, v) (ι a) + [∇_u P, ∇_v P] (ι a))`

(`CovariantDerivative.curvatureTensor_summand`). The map `ι` is parallel from `∇ⱽ` to the projected
connection `∇ᴾ` on `W`, so this is the Gauss equation of `∇ᴾ` on the image of `P`
(`CovariantDerivative.curvatureTensor_projected_of_apply_eq_self`), read on `V`.

## Main results

* `CovariantDerivative.curvatureTensor_summand`: the curvature of the induced connection.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience,
  1969, Chapter VII, §3 (the Gauss equation).
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]
  (cov : _root_.CovariantDerivative I G W) [ContMDiffCovariantDerivative cov ∞]
  {ι : Π x : M, V x →L[ℝ] W x} {ρ : Π x : M, W x →L[ℝ] V x}

/-- **The curvature of the connection induced on a direct summand.** For `P = ι ρ`,
`Rⱽ(u, v) a = ρ (R(u, v) (ι a) + [∇_u P, ∇_v P] (ι a))`. -/
theorem curvatureTensor_summand
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun z ↦ V z →L[ℝ] W z) y (ι y)))
    (hρ : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun z ↦ W z →L[ℝ] V z) y (ρ y)))
    (hρι : ∀ x a, ρ x (ι x a) = a) (x : M) (u v : TangentSpace I x) (a : V x) :
    haveI := ContMDiffCovariantDerivative.summand cov (n := ∞) (hι.of_le (by simp)) hρ hρι
    (cov.summand ι ρ (hι.mdifferentiable (by simp)) hρι).curvatureTensor x u v a =
      ρ x (cov.curvatureTensor x u v (ι x a) +
        (cov.hom cov (fun y ↦ (ι y).comp (ρ y)) x u
            (cov.hom cov (fun y ↦ (ι y).comp (ρ y)) x v (ι x a)) -
          cov.hom cov (fun y ↦ (ι y).comp (ρ y)) x v
            (cov.hom cov (fun y ↦ (ι y).comp (ρ y)) x u (ι x a)))) := by
  -- Norm the fibres of `W` compatibly with their topology, as the projected connection requires.
  have (x : M) : IsNormableSpace ℝ (W x) :=
    (VectorBundle.continuousLinearEquivAt ℝ G W x).isNormableSpace
  have (x : M) : T2Space (W x) := FiberBundle.t2Space G W x
  let _ (x : M) : SeminormedAddCommGroup (W x) := IsNormableSpace.toSeminormedAddCommGroup ℝ (W x)
  let _ (x : M) : NormedAddCommGroup (W x) :=
    NormedAddCommGroup.ofSeparation fun _ hv ↦ (inseparable_zero_iff_norm.2 hv).eq
  let _ (x : M) : NormedSpace ℝ (W x) := IsNormableSpace.toNormedSpace ℝ (W x)
  have hP := hι.clm_bundle_comp hρ
  have := ContMDiffCovariantDerivative.summand cov (n := ∞) (hι.of_le (by simp)) hρ hρι
  have := ContMDiffCovariantDerivative.projected cov hP
  have : ContMDiffVectorBundle 1 F V I := ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 G W I := ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have hR := curvatureTensor_clm_apply_of_hom_eq_zero
    (cov.summand ι ρ (hι.mdifferentiable (by simp)) hρι)
    (cov.projected fun y ↦ (ι y).comp (ρ y)) isOpen_univ (Set.mem_univ x) hι.contMDiffOn
    (fun y _ ↦ cov.hom_summand_projected_eq_zero (hι.mdifferentiable (by simp)) hρι
      (hP.mdifferentiable (by simp) y)) u v a
  rw [cov.curvatureTensor_projected_of_apply_eq_self hP (fun y b ↦ by simp [hρι]) x u v
    (by simp [hρι])] at hR
  rw [← hρι x ((cov.summand ι ρ (hι.mdifferentiable (by simp)) hρι).curvatureTensor x u v a),
    ← hR, map_add, map_add]
  simp [hρι]

end CovariantDerivative
