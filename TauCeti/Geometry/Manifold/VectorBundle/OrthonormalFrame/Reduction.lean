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
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SmoothOfComp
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

open Bundle Manifold Module Set TauCeti TauCeti.PrincipalBundle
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
  have hk : k ≤ ∞ := ENat.LEInfty.out
  have := d.lieGroup
  refine A.contMDiffFiberBundle fun x x' y hy ↦ ?_
  -- Smoothness of the quotients is tested in the orthogonal group.
  have h : ContMDiffOn IB IO k
      (fun b ↦ (division H (A.extendSection x' b) (A.extendSection x b) : O(n)))
      (A.baseSet x ∩ A.baseSet x') :=
    (((hA x').mono inter_subset_right).division ((hA x).mono inter_subset_left)).congr
      fun y _ ↦ coe_division_reductionLift hS _ _
  exact ((d.isSmoothEmbedding_subtypeVal.of_le hk).contMDiffAt_iff_comp.2 (h.contMDiffAt
    (((A.isOpen_baseSet x).inter (A.isOpen_baseSet x')).mem_nhds hy))).contMDiffWithinAt

/-- **The inclusion of a reduction with `C^k` local sections into the orthonormal frame bundle is
`C^k`**, for the atlas determined by the sections. -/
theorem contMDiff_fiberwiseMap_frameFiber_reductionLift_withSectionAtlas :
    letI := d.chartedSpace
    ContMDiff (IB.prod 𝓘(ℝ, E')) (IB.prod IO) k
      (fiberwiseMap (F := H) (F' := O(n)) ((reductionLift hS).withSectionAtlas A).frameFiber) := by
  let := d.chartedSpace
  have hk : k ≤ ∞ := ENat.LEInfty.out
  have := d.lieGroup
  have hσ := A.contMDiffOn_extendSection
    (contMDiffFiberBundle_reductionLift_withSectionAtlas hS A hA d)
  have hx (x : X) := (A.isOpen_baseSet x).mem_nhds (A.mem_baseSet x)
  let s := (reductionLift hS).withSectionAtlas A
  -- The frame of a point of the reduction is that point.
  have h (x : X) (p : (reductionLift hS).P x) : s.frameFiber x p = p.val :=
    Fiber.ext <| (OrthonormalFrameLift.frame_frameFiber _ _).trans <|
      (OrthonormalFrameLift.frameAt_withSectionAtlas _ A p).trans (frameAt_reductionLift hS p)
  -- The inclusion is equivariant, and carries the local sections of `A`, which are `C^k` for the
  -- atlas they determine, to `C^k` sections.
  refine contMDiff_fiberwiseMap_of_forall_exists_section (d.contMDiff_subtypeVal.of_le hk)
    (s.frameFiber_op_smul fun g v ↦ ?_) fun x ↦ ⟨A.extendSection x, ?_, ?_⟩
  · simp [← Unitary.coe_linearIsometryEquiv_apply]
  · let := A.fiberBundle
    exact (hσ x).contMDiffAt (hx x)
  · exact ((hA x).contMDiffAt (hx x)).congr_of_eventuallyEq <| .of_forall fun b ↦
      congrArg (fun p ↦ ManifoldTotalSpace.homeomorph O(n) _ ⟨b, p⟩) (h b _)

end TauCeti.OrthonormalFrameBundle
