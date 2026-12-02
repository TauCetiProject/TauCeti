/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.FixedTangentSubspace
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
import TauCeti.Geometry.Lie.Adjoint.Basic
import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Components
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.Submanifold
import TauCeti.Geometry.Symplectic.Manifold.Invariants.FixedLocus
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.LocallyConstant.ConnectedComponents

/-!
# Torus moment images of the fixed components of a subgroup

Let a torus `G`, a compact connected commutative Lie group, act smoothly on a compact boundaryless
manifold `M` modelled on a finite-dimensional space, preserving a nondegenerate two-form `σ`, with
moment map `μ : M → 𝔤*`. Write `M^G` for the fixed-point set of `G`. Atiyah's theorem
`TauCeti.SmoothTwoForm.IsMomentMap.range_subset_convexHull_image_fixedPoints` places `μ(M)` in the
convex hull of `μ(M^G)`. This file proves the same statement for the fixed components of every
subgroup `S` of `G`: if `Z` is the connected component of the fixed set `M^S` through `x`, then

`μ(x) ∈ conv μ(Z ∩ M^G)`

(`TauCeti.SmoothTwoForm.IsMomentMap.mem_convexHull_image_connectedComponentIn_inter_fixedPoints`).
So the image of `Z` lies in the convex hull of the values of `μ` at the fixed points of `G` lying
on `Z` itself, rather than at all fixed points of `G`.

The argument is Atiyah's, run on `Z`. The group `G` preserves a smooth Riemannian metric, the Haar
average of any metric (`TauCeti.of_forall_riemannianBundle_inner_mfderiv`), so `Z` is a compact
embedded submanifold whose tangent space at `z` is the space `V_z` of tangent vectors fixed by the
differentials of `S` (`TauCeti.exists_isSmoothEmbedding_connectedComponentIn_fixedPoints`), and
`V_z` is a symplectic subspace of `(T_z M, σ_z)`
(`TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectic_fixedTangentSubspace`). For a generic `ξ`,
one whose one-parameter subgroup is dense in `G`, the component `μ^ξ` attains its maximum on `Z` at
some `z`. There `dμ^ξ_z = σ_z(ξ_M z, ·)` vanishes on `V_z` (Fermat's theorem on the manifold `Z`).
Since `G` is commutative, `ξ_M z` is fixed by the differentials of `S`
(`TauCeti.fundamentalVectorField_mem_fixedTangentSubspace`), so it lies in the symplectic
subspace `V_z` and pairs to zero with all of it, hence vanishes. So `z` is a critical point of
`μ^ξ`, which for generic `ξ` means `z ∈ M^G`
(`TauCeti.SmoothTwoForm.IsMomentMap.dense_setOf_criticalPoints_eq_fixedPoints`). Every generic
direction `ξ` is thus dominated at `x` by a value on the compact set `Z ∩ M^G`, and the
support-function criterion `IsCompact.mem_convexHull_image_of_dense` concludes.

When `S` is the closure `T_β` of the one-parameter subgroup of some `β ∈ 𝔤`, the field `β_M`
vanishes on `M^{T_β}`, so the component `μ^β` has zero differential there and is constant on `Z`
(`TauCeti.SmoothTwoForm.IsMomentMap.apply_eq_of_mem_connectedComponentIn_fixedPoints`, which needs
neither commutativity nor nondegeneracy). In that case the convex hull above lies in the affine
hyperplane `{ν | ν β = μ(x) β}`. This is the form in which the statement enters Kirwan's
description of the critical values of `‖μ‖²`.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.mem_convexHull_image_connectedComponentIn_inter_fixedPoints`:
  `μ(x) ∈ conv μ(Z ∩ M^G)` for the connected component `Z` of the fixed set of a subgroup through
  `x`.
* `TauCeti.SmoothTwoForm.IsMomentMap.apply_eq_of_mem_connectedComponentIn_fixedPoints`: `μ^β` is
  constant on each connected component of the fixed set of `T_β`.
* `TauCeti.fundamentalVectorField_mem_fixedTangentSubspace`: for a commutative group, the
  fundamental vector fields at a point fixed by a subgroup `S` are fixed by the differentials of
  `S`.

## References

* M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15,
  § 2 (the fixed components of subtori, and the convex hull over their fixed points).
* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press, 1984, § 3.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

section FundamentalVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsMulCommutative G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Fundamental vector fields of a commutative group at fixed points of a subgroup.** For a smooth
action of a commutative Lie group `G` and a point `x` fixed by a subgroup `S`, every fundamental
vector field `ξ_M` takes at `x` a value fixed by the differentials at `x` of the elements of `S`. -/
theorem fundamentalVectorField_mem_fixedTangentSubspace (S : Subgroup G) {x : M}
    (hx : x ∈ MulAction.fixedPoints S M) (ξ : GroupLieAlgebra I G) :
    fundamentalVectorField I' ξ x ∈ fixedTangentSubspace I' S x := by
  have : ContMDiffConstSMul I' ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  refine (mem_fixedTangentSubspace_iff_of_mem_fixedPoints hx).2 fun k ↦ ?_
  have hkx : (k : G) • x = x := hx k
  have := mfderiv_smul_fundamentalVectorField (I := I) (I' := I') (k : G) ξ x
  rwa [Lie.adjointContinuousLinearMap_eq_id, ContinuousLinearMap.id_apply, hkx] at this

end FundamentalVectorField

namespace SmoothTwoForm.IsMomentMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **A moment map component is constant on the fixed components of its one-parameter
subgroup.** For `β` in the Lie algebra, the component `μ^β` takes the same value at all points of a
connected component of the fixed set of the closure `T_β` of `{exp (t β) | t ∈ ℝ}`, when `G` is
compact and `M` is σ-compact. -/
theorem apply_eq_of_mem_connectedComponentIn_fixedPoints [CompactSpace G] [SigmaCompactSpace M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (β : GroupLieAlgebra I G)
    {x z : M}
    (hx : x ∈ MulAction.fixedPoints (Lie.closedOneParameterSubgroup β) M)
    (hz : z ∈ connectedComponentIn (MulAction.fixedPoints (Lie.closedOneParameterSubgroup β) M) x) :
    μ z β = μ x β := by
  have : ContMDiffConstSMul I' ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  refine of_forall_riemannianBundle_inner_mfderiv (I := I') (M := M) I G fun hG ↦ ?_
  -- At a point of `M^{T_β}` the field `β_M` vanishes, so `dμ^β = ι_{β_M} σ` does too, and `μ^β` is
  -- locally constant on `M^{T_β}`.
  have hlc := isLocallyConstant_domRestrict_fixedPoints (K := Lie.closedOneParameterSubgroup β)
    (fun k ↦ hG k) (f := fun y ↦ μ y β) fun y hy ↦ by
      have hβ : InfinitesimalAction.fundamental I G I' M β y = 0 :=
        (InfinitesimalAction.mem_isotropy_iff _ _).1
          (Lie.mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le.2 fun g hg ↦ hy ⟨g, hg⟩)
      have hc := mem_criticalPoints_iff_mfderiv_eq_zero.1 (h.mem_criticalPoints_of_eq_zero hβ)
      simpa [hc] using (h.mdifferentiableAt β y).hasMFDerivAt
  exact hlc.apply_eq_of_isPreconnected_of_subset isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hz (mem_connectedComponentIn hx)

variable [IsMulCommutative G] [CompactSpace G] [PreconnectedSpace G] [CompactSpace M]

/-- **The torus moment image of a fixed component lies in the convex hull of its fixed points.**
Let a compact connected commutative Lie group `G` act smoothly on a compact boundaryless manifold
`M` with a nondegenerate two-form `σ` and moment map `μ`. For a subgroup `S` of `G` preserving `σ`
and a point `x` fixed by `S`, let `Z` be the connected component of the fixed set `M^S` through
`x`. Then `μ(x)` lies in the convex hull of the values of `μ` at the points of `Z` fixed by `G`. -/
theorem mem_convexHull_image_connectedComponentIn_inter_fixedPoints
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (S : Subgroup G) (hσS : ∀ g ∈ S, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {x : M} (hx : x ∈ MulAction.fixedPoints S M) :
    μ x ∈ convexHull ℝ
      (μ '' (connectedComponentIn (MulAction.fixedPoints S M) x ∩ MulAction.fixedPoints G M)) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ContMDiffConstSMul I' ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  set Z := connectedComponentIn (MulAction.fixedPoints S M) x with hZ
  have hxZ : x ∈ Z := mem_connectedComponentIn hx
  -- `Z` is the image of a connected component of the closed set `M^S`, so it is compact.
  have hZc : IsCompact Z := by
    rw [hZ, connectedComponentIn_eq_image hx]
    exact ((isClosed_fixedPoints_of_continuousConstSMul (M := S)).isClosedMap_subtypeVal _
      isClosed_connectedComponent).isCompact
  refine of_forall_riemannianBundle_inner_mfderiv (I := I') (M := M) I G fun hG ↦ ?_
  -- `Z` is an embedded submanifold with tangent spaces the fixed tangent subspaces of `S`.
  let L : Submodule ℝ E' := fixedTangentSubspace I' S x
  obtain ⟨C, -, hemb, hrange⟩ :=
    exists_isSmoothEmbedding_connectedComponentIn_fixedPoints (fun k : S ↦ hG k) hx (L := L) rfl
  let := C
  refine (hZc.inter_right isClosed_fixedPoints_of_continuousConstSMul).mem_convexHull_image_of_dense
    (fun ξ ↦ (h.contMDiff ξ).continuous.continuousOn)
    (dense_setOf_criticalPoints_eq_fixedPoints G h hσ) fun ξ hξ ↦ ?_
  -- For generic `ξ`, a maximum point `z` of `μ^ξ` on `Z` is a critical point of `μ^ξ`.
  obtain ⟨z, hzZ, hz⟩ := hZc.exists_isMaxOn ⟨x, hxZ⟩ (h.contMDiff ξ).continuous.continuousOn
  refine ⟨z, ⟨hzZ, ?_⟩, hz hxZ⟩
  rw [← mem_ofPred_eq.mp hξ]
  refine h.mem_criticalPoints_of_eq_zero ?_
  rw [InfinitesimalAction.fundamental_apply]
  have hzS : z ∈ MulAction.fixedPoints S M := connectedComponentIn_subset _ _ hzZ
  -- Fermat's theorem on `Z`: the differential of `μ^ξ` at `z` vanishes on the tangent space of `Z`.
  have hcrit : ⟨z, hzZ⟩ ∈ criticalPoints 𝓘(ℝ, L) ((fun y ↦ μ y ξ) ∘ (Subtype.val : Z → M)) :=
    IsMaxOn.mem_criticalPoints (s := univ) (fun y _ ↦ hz y.property)
      BoundarylessManifold.isInteriorPoint
  rw [mem_criticalPoints_iff_mfderiv_eq_zero,
    mfderiv_comp _ (h.mdifferentiableAt ξ z) (hemb.contMDiff.mdifferentiableAt (by simp))] at hcrit
  have hzero (w : TangentSpace I' z) (hw : w ∈ fixedTangentSubspace I' S z) :
      SmoothBundleForm.eval₂ σ z (fundamentalVectorField I' ξ z) w = 0 := by
    obtain ⟨u, hu⟩ := (hrange ⟨z, hzZ⟩).ge hw
    rw [← InfinitesimalAction.fundamental_apply, h.eval₂_apply, mvfderiv_apply_eq_mfderiv_apply,
      ← hu]
    exact congrArg (· u) hcrit
  -- Since `G` is commutative, `ξ_M z` lies in the fixed tangent subspace, which is symplectic, so
  -- `ξ_M z` vanishes.
  refine Submodule.disjoint_def.1 (SymplecticForm.isSymplectic_iff_disjoint.1 <|
    hσ.isSymplectic_fixedTangentSubspace (fun k : S ↦ hG k) (fun k ↦ hσS k k.property) z) _
    (fundamentalVectorField_mem_fixedTangentSubspace S hzS ξ)
    (SymplecticForm.mem_orthogonal_iff'.2 fun w hw ↦ ?_)
  rw [IsNondegenerate.symplecticFormAt_apply]
  exact hzero w hw

end SmoothTwoForm.IsMomentMap

end TauCeti
