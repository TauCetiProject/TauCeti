/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The curvature tensor of an induced connection

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`, and let `G` act linearly
on `F`. The curvature operator of the covariant derivative that `A` induces on `P ×_G F` is the
infinitesimal action of the curvature `F_A` pulled back along a local section of `P`
(`TauCeti.AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk`), for vector
fields and sections near a point. This file states it for the curvature tensor, which takes tangent
vectors `a, b` and a vector of the fibre at `x`. Along the section `s` of `P` with coordinate `1` in
the preferred trivialization at `x`,

`R(a, b) [s x, v] = [s x, (s^* F_A)(a, b)_F v]`.

The Lie algebra element `(s^* F_A)(a, b)` does not depend on the representation `F`, so the formula
compares the curvatures of the bundles associated with `P` by different representations.

## Main results

* `TauCeti.AssociatedBundle.curvatureTensor_covariantDerivative_mk`: the curvature tensor of an
  induced connection.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (the curvature of induced connections).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.AssociatedBundle

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, Nonempty (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F] [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
  [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The curvature tensor of an induced connection.** Let `A` be a connection form on `P`, with
curvature `F_A` computed with the Lie bracket `β` of `𝔤`, and let `s` be the local section of `P`
with coordinate `1` in the preferred trivialization at `x`. The curvature tensor of the covariant
derivative that `A` induces on `P ×_G F` is

`R(a, b) [s x, v] = [s x, (s^* F_A)(a, b)_F v]`,

the infinitesimal action of the curvature of `A` pulled back along `s`. -/
theorem curvatureTensor_covariantDerivative_mk
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : PrincipalBundle.IsConnectionForm A)
    (x : B) (a b : TangentSpace IB x) (v : F) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
    (covariantDerivative (F := F) A).curvatureTensor x a b
        (mk G ((trivializationAt G P x).symm x 1) v) =
      mk G ((trivializationAt G P x).symm x 1) (fundamentalLinearMap IG G F
        (mpullback (F := EG) IB (IB.prod IG)
          (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, (trivializationAt G P x).symm y 1⟩)
          (gaugeCurvature β A).val x ![a, b]) v) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
  have : ContMDiffSMul IG 𝓘(ℝ, F) (minSmoothness ℝ 2) G F :=
    ContMDiffSMul.of_le (by rw [minSmoothness_of_isRCLikeNormedField])
  -- Evaluate the curvature operator on smooth fields and a smooth section through the vectors.
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq IB EB ∞ a
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq IB EB ∞ b
  obtain ⟨σ, hσ, hσx⟩ := FiberBundle.exists_contMDiff_section_eq IB F ∞
    (mk G ((trivializationAt G P x).symm x 1) v)
  rw [← hσx, CovariantDerivative.curvatureTensor_apply _ x hX hY hσ]
  -- Read `σ` in the preferred frame of `P` at `x`.
  have hs : ContMDiffAt IB (IB.prod IG) 2 (fun y ↦ ManifoldTotalSpace.homeomorph G P
      ⟨y, (trivializationAt G P x).symm y 1⟩) x :=
    PrincipalBundle.preferredSection_def (G := G) (P := P) x ▸
      PrincipalBundle.contMDiffAt_preferredSection (IB := IB) (IG := IG) x
  have hu : ContMDiffAt IB 𝓘(ℝ, F) 2
      (fun y ↦ (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2) x :=
    ((contMDiffAt_section_iff x).1 (hσ x)).of_le ENat.LEInfty.out
  have hσ' := eventually_eq_mk_symm_one_trivializationAt_snd
    (mem_baseSet_trivializationAt G P x) σ
  rw [curvatureOperator_covariantDerivative_of_eventuallyEq_mk β hβ hA hs hu
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp)) hσ',
    (mk_bijective _).injective (hσ'.self_of_nhds.symm.trans hσx)]

end TauCeti.AssociatedBundle
