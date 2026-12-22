/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Invariants.FixedLocus

import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType

/-!
# Orbit-type pieces of proper symplectic actions are symplectic submanifolds

Let a finite-dimensional real Lie group `G` act smoothly and properly on a manifold `M` with a
nondegenerate two-form `σ`, for instance a symplectic form, and let `K` be a subgroup of `G`. The
points of `M` whose stabilizer is exactly `K` form the orbit-type piece
`M_K = {y | G_y = K}`. It lies in the fixed set `M^K` of `K`, and it is open there
(`ProperSMul.isOpen_preimage_setOf_stabilizer_eq`): near a point with stabilizer `K`, the
stabilizers are conjugate to subgroups of `K`, and a compact subgroup of a Lie group is not
conjugate to a proper subgroup of itself.

Suppose that `K` acts by isometries of a Riemannian metric on `M` and preserves `σ`; for a compact
`K`, such as a stabilizer of the proper action, averaging any metric gives such a metric
(`TauCeti.exists_contMDiffRiemannianMetric_inner_mfderiv`). The fixed set `M^K` is then a union of
embedded submanifolds, one for each dimension `d` of the space of fixed tangent vectors, on each of
which `σ` restricts to a nondegenerate form
(`IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_of_subset_fixedPointsOfFinrank`), and
`M_K`, being open in `M^K`, inherits this structure: its points at which the fixed tangent
subspace has dimension `d` form an embedded submanifold of `M` whose tangent spaces are the fixed
tangent subspaces and whose inclusion is a symplectic submanifold embedding, so that `σ` restricts
to a nondegenerate form on it
(`IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_setOf_stabilizer_eq`). When `σ` is
symplectic, so is the restricted form
(`IsNondegenerate.IsSymplecticSubmanifoldEmbedding.isSymplectic_mpullback`), and these are the
symplectic pieces from which, for a Hamiltonian action, the strata of the singular reduced spaces
are obtained by reduction.

## Main results

* `IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_setOf_stabilizer_eq`, in the namespace
  `TauCeti.SmoothTwoForm`: the points of a proper action with stabilizer `K` and fixed tangent
  subspace of dimension `d` form an embedded submanifold on which `σ` restricts to a nondegenerate
  form (symplectic when `σ` is, by
  `IsNondegenerate.IsSymplecticSubmanifoldEmbedding.isSymplectic_mpullback`).

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, Section 2.
-/

public section

open Bundle Manifold MulAction
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M ↦ TangentSpace I' x)]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm I' M}

variable (I) in
/-- **Orbit-type pieces of a proper symplectic action are symplectic submanifolds.** Let a
finite-dimensional real Lie group `G` act smoothly and properly on `M`, and let a subgroup `K`
act by isometries preserving a nondegenerate two-form `σ`. For a subspace `L` of the model of
dimension `d`, the points whose stabilizer is exactly `K` and at which the fixed tangent subspace
of `K` has dimension `d` form a smooth manifold modelled on `L` whose inclusion into `M` is a
symplectic submanifold embedding, with tangent image the fixed tangent subspace at every
point. So `σ` restricts to a nondegenerate form on these points, which is symplectic when `σ` is
(`IsNondegenerate.IsSymplecticSubmanifoldEmbedding.isSymplectic_mpullback`). -/
theorem IsNondegenerate.exists_isSymplecticSubmanifoldEmbedding_setOf_stabilizer_eq
    (hσ : σ.IsNondegenerate) (K : Subgroup G)
    (hK : ∀ k ∈ K, ∀ (x : M) (u w : TangentSpace I' x),
      inner ℝ (mfderiv I' I' (k • ·) x u) (mfderiv I' I' (k • ·) x w) = inner ℝ u w)
    (hσK : ∀ k ∈ K, SmoothForm.mpullback (fun y : M ↦ k • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) k) σ = σ)
    {d : ℕ} {L : Submodule ℝ E'} (hL : Module.finrank ℝ L = d) :
    ∃ C : ChartedSpace L ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d),
      letI := C
      IsManifold 𝓘(ℝ, L) ∞ ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) ∧
      hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, L)
        (Subtype.val : ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d) → M) ∧
      ∀ y : ↥({y : M | stabilizer G y = K} ∩ fixedPointsOfFinrank I' K M d),
        LinearMap.range (mfderiv 𝓘(ℝ, L) I' Subtype.val y).toLinearMap =
          fixedTangentSubspace I' K (y : M) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have : ContMDiffConstSMul I' ∞ K M :=
    ⟨fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := I) (k : G)⟩
  have hK' (k : K) (x : M) (u w : TangentSpace I' x) :
      inner ℝ (mfderiv I' I' (k • ·) x u) (mfderiv I' I' (k • ·) x w) = inner ℝ u w :=
    hK k k.property x u w
  have hσK' (k : K) : SmoothForm.mpullback (fun y : M ↦ k • y) (contMDiff_const_smul k) σ = σ :=
    hσK k k.property
  refine hσ.exists_isSymplecticSubmanifoldEmbedding_of_subset_fixedPointsOfFinrank hK' hσK' hL
    Set.inter_subset_right ?_
  rw [Set.preimage_inter]
  exact (ProperSMul.isOpen_preimage_setOf_stabilizer_eq I I' K).inter
    (isOpen_preimage_val_fixedPointsOfFinrank hK' d)

end TauCeti.SmoothTwoForm
