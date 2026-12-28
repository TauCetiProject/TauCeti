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

open Bundle Manifold Module MulOpposite Set TauCeti TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold Topology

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
      ⟨y, (A.sectionAt x y).val⟩) (A.baseSet x))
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
  have h : ContMDiffOn IB IO k (fun b ↦ (division H (A.sectionAt x' b) (A.sectionAt x b) : O(n)))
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
  have := contMDiffFiberBundle_reductionLift_withSectionAtlas hS A hA d
  let s := (reductionLift hS).withSectionAtlas A
  let Φ := ManifoldTotalSpace.homeomorph H s.P
  intro p₀
  obtain ⟨z, rfl⟩ := Φ.surjective p₀
  let t : Trivialization H (π _ s.P) := trivializationAt _ s.P z.proj
  have ht : t.baseSet = A.baseSet z.proj := A.baseSet_trivAt z.proj
  have hU : Φ.symm ⁻¹' t.source ∈ 𝓝 (Φ z) :=
    (t.open_source.preimage Φ.symm.continuous).mem_nhds <| by
      rw [mem_preimage, Φ.symm_apply_apply]
      exact FiberBundle.mem_trivializationAt_proj_source
  -- Over the base set of `t`, a point is the local section `A.sectionAt z.proj` acted on by its
  -- fibre coordinate; both are `C^k`, and the inclusion is equivariant.
  have h1 := (hA z.proj).comp
    (ManifoldTotalSpace.contMDiff_proj k H s.P IB 𝓘(ℝ, E')).contMDiffOn
    (s := Φ.symm ⁻¹' t.source) fun x hx ↦ ht ▸ t.mem_source.1 hx
  have h2 := (d.contMDiff_subtypeVal.of_le hk).comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn
    (ManifoldTotalSpace.contMDiffOn_trivialization (n := k) (IB := IB) (IF := 𝓘(ℝ, E')) t))
  refine ((ContMDiffOn.totalSpaceMk_smul h1 h2).congr fun p hp ↦ ?_).contMDiffAt hU
  obtain ⟨q, rfl⟩ := Φ.surjective p
  rw [ManifoldTotalSpace.fiberwiseMap_homeomorph]
  congr 1
  have h : s.frameFiber q.proj q.snd = (q.snd : ReductionFiber S _).val :=
    Fiber.ext ((OrthonormalFrameLift.frame_frameFiber _ _).trans
      (mk_eq_mk_iff.1 ((s.toFrame_mk q.snd).symm.trans (reductionLift_toFrame hS q))))
  rw [h]
  -- The right-hand side is indexed by `Φ.symm (Φ q)`, on which its fibre depends.
  suffices key : ∀ r, r = q → TotalSpace.mk' O(n) q.proj
      (q.snd : ReductionFiber S q.proj).val =
        ⟨r.proj, op (((t r).2 : H) : O(n)) • (A.sectionAt z.proj r.proj).val⟩ from
    key _ (Φ.symm_apply_apply q)
  rintro r rfl
  have hr : t r = _ := A.trivAt_apply z.proj r
  rw [hr]
  exact congrArg (TotalSpace.mk' _ r.proj) (congrArg Subtype.val
    (smul_division (G := H) (P := (reductionLift hS).P) (A.sectionAt z.proj r.proj) r.snd)).symm

end TauCeti.OrthonormalFrameBundle
