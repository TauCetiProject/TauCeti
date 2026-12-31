/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Reduction.Lift
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SectionAtlas
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Smooth reductions of the orthonormal frame bundle

Let `S` be a locally trivial reduction of the orthonormal frame bundle of `E`, modelled on `ℝⁿ`, to
an embedded Lie subgroup `H` of the orthogonal group, and let `A` be a family of local sections of
`S` which are `C^k` as sections of the orthonormal frame bundle, `k ≤ ∞`, one near each point. With
the atlas determined by `A` (`TauCeti.OrthonormalFrameLift.withSectionAtlas`), the reduction
`TauCeti.OrthonormalFrameBundle.reductionLift` is a `C^k` principal `H`-bundle and its inclusion
into the orthonormal frame bundle is `C^k`. The quotients of the sections of `A` are `C^k` in the
orthogonal group, hence in `H`; and near a point the inclusion sends `σ • h` to the `C^k` section
`σ` acted on by `h`.

## Main results

* `TauCeti.OrthonormalFrameBundle.contMDiffFiberBundle_reductionLift_withSectionAtlas`: the
  reduction is a `C^k` principal bundle.
* `TauCeti.OrthonormalFrameBundle.contMDiff_fiberwiseMap_frameFiber_reductionLift_withSectionAtlas`:
  its inclusion into the orthonormal frame bundle is `C^k`.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §5 (reduction of the structure group).
-/

public section

noncomputable section

open Bundle Manifold Module MulOpposite TauCeti TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

universe w

namespace TauCeti.OrthonormalFrameBundle

variable {n : ℕ}

/-- The orthogonal group of `ℝⁿ`. -/
local notation "O(n)" => unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
/-- The model with corners of the orthogonal group of `ℝⁿ`. -/
local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

-- Instance search does not find `NormedStarGroup.to_continuousStar` for operators on
-- `EuclideanSpace`; with it the orthogonal group and its subgroups are topological groups.
local instance : ContinuousStar (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  NormedStarGroup.to_continuousStar
    (E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : X → Type w} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ F)]
  {H : Subgroup (unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
  {S : Set (OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n)))}
  [SMulMemIff H S]
  (hS : IsLocallyTrivialReduction
    (proj : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n)) → X) H S)
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {k : ℕ∞ω} [ENat.LEInfty k]
  (A : SectionAtlas H (reductionLift hS).P)
  (hA : ∀ x, ContMDiffOn IB
    (IB.prod (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) k
    (fun y ↦ ManifoldTotalSpace.homeomorph
      (unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))
      ⟨y, (A.extendSection x y).val⟩) (A.baseSet x))
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (d : Lie.EmbeddedLieSubgroupData
    (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) H E')

include hA

/-- **A reduction of the orthonormal frame bundle with `C^k` local sections is a `C^k` principal
bundle**, for the atlas determined by the sections and the smooth structure of `H` as an embedded
Lie subgroup of the orthogonal group. -/
theorem contMDiffFiberBundle_reductionLift_withSectionAtlas :
    letI := d.chartedSpace
    ContMDiffFiberBundle k H ((reductionLift hS).withSectionAtlas A).P IB 𝓘(ℝ, E') := by
  let := d.chartedSpace
  have := d.lieGroup
  exact A.contMDiffFiberBundle_of_equivariant
    (fun _ p g ↦ ReductionFiber.val_smul (op g) p) hA
    (d.isSmoothEmbedding_subtypeVal.of_le ENat.LEInfty.out).isImmersion

/-- **The inclusion of a reduction with `C^k` local sections into the orthonormal frame bundle is
`C^k`**, for the atlas determined by the sections. -/
theorem contMDiff_fiberwiseMap_frameFiber_reductionLift_withSectionAtlas :
    letI := d.chartedSpace
    ContMDiff (IB.prod 𝓘(ℝ, E')) (IB.prod IO) k
      (fiberwiseMap (F := H) (F' := O(n)) ((reductionLift hS).withSectionAtlas A).frameFiber) := by
  let := d.chartedSpace
  have := d.lieGroup
  let s := (reductionLift hS).withSectionAtlas A
  -- The frame of a point of the reduction is that point.
  have h : s.frameFiber = fun x (p : (reductionLift hS).P x) ↦ p.val :=
    funext fun x ↦ funext fun p ↦ Fiber.ext <| (OrthonormalFrameLift.frame_frameFiber _ _).trans <|
      (OrthonormalFrameLift.frameAt_withSectionAtlas _ A p).trans (frameAt_reductionLift hS p)
  rw [h]
  exact A.contMDiff_fiberwiseMap_of_equivariant
    (fun _ p g ↦ ReductionFiber.val_smul (op g) p) hA
    (d.isSmoothEmbedding_subtypeVal.of_le ENat.LEInfty.out).contMDiff

end TauCeti.OrthonormalFrameBundle
