/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Null
import TauCeti.Analysis.Normed.Module.CompactGroupAction
import TauCeti.Geometry.Manifold.GroupAction.IdentityPrinciple
import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Generic freeness on regular levels of invariant maps

Let a compact Lie group `G` act smoothly on a connected manifold `M`, and let
`f : M → P` be a `G`-invariant map, such as the moment map of a torus action. This file studies the
action on a regular level of `f`, presented by a `G`-equivariant map `i : Z → M` whose tangent
images contain the kernels of `df`.

An effective action need not be effective on an invariant submanifold: a rotation fixes its axis.
On a regular level it is, even near every point. Let `g ∈ G` act as the identity on `i(Z)` near
`i z`. Its derivative `T` at `i z` fixes the image of `di`, hence the kernel of `df`. By invariance
of `f` it moves every tangent vector `v` by an element `w = T v - v` of this kernel, so that
`T ^ k v = v + k w`. These vectors are bounded, since the stabilizer of `i z` is compact. Hence
`w = 0` (`TauCeti.smul_eq_of_smul_sub_eq_of_isBounded`), and `T` is the identity. Then `g` acts
trivially on `M`, since an element of a compact group acting on a connected manifold is determined
by its derivative at a fixed point (`TauCeti.smul_eq_self_of_mfderiv_eq_id`); if the action is
effective, `g = 1`.

For commutative `G` it follows that `G` acts freely almost everywhere on `Z`: every nontrivial
stabilizer contains one of the countably many elements `g ≠ 1` of finite order
(`TauCeti.Lie.exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot`), and the fixed set
of `g` in `Z` has empty interior, so it is null. For `Z = M` and constant `f` this is
`TauCeti.Lie.isNullSet_setOf_stabilizer_ne_bot`; the level is itself null in `M`, so the statement
on the level does not follow from the one on `M`.

## Main results

* `TauCeti.Lie.smul_eq_self_of_eventually_smul_eq_of_ker_mfderiv_le_range`: an element acting as
  the identity near a point of a regular level acts trivially on `M`.
* `TauCeti.Lie.eq_one_of_eventually_smul_eq_of_ker_mfderiv_le_range`: for an effective action, such
  an element is `1`.
* `TauCeti.Lie.isNullSet_setOf_stabilizer_ne_bot_of_ker_mfderiv_le_range`: for commutative `G`, the
  points of a regular level with nontrivial stabilizer form a null set.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Invent. Math. 69 (1982), 259–268 (the generic stabilizer on the
  levels of the moment map).
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter IV,
  § 3 (principal orbits).
-/

public section

open Filter Function MulAction Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M] [MulAction G M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] {f : M → P}
  {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
  {i : Z → M}

include I in
variable (I) in
/-- **An element acting as the identity near a point of a regular level acts trivially.** Let a
compact Lie group `G` act smoothly on a connected manifold `M`, let `f` be a `G`-invariant map on
`M`, and let `i : Z → M` be differentiable at `z`, with the kernel of `df` at `i z` contained in the
image of `di`. If an element `g` of `G` fixes `i z'` for every `z'` near `z`, then `g` fixes every
point of `M`. -/
theorem smul_eq_self_of_eventually_smul_eq_of_ker_mfderiv_le_range [LieGroup I ∞ G]
    [ContMDiffSMul I I' ∞ G M] {g : G} (hfg : ∀ x, f (g • x) = f x) {z : Z}
    (hf : MDifferentiableAt I' IP f (i z)) (hi : MDifferentiableAt IZ I' i z)
    (hker : (mfderiv I' IP f (i z)).ker ≤ (mfderiv IZ I' i z).range)
    (hgz : ∀ᶠ z' in 𝓝 z, g • i z' = i z') (x : M) : g • x = x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hgi : g • i z = i z := hgz.self_of_nhds
  have hd (h : G) (x : M) : MDifferentiableAt I' I' (fun y : M ↦ h • y) x :=
    ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) h x
  refine smul_eq_self_of_mfderiv_eq_id I' I g hgi ?_ x
  let ρ := tangentRepresentation (x := i z) fun h _ ↦ hd h (i z)
  let g₀ : stabilizer G (i z) := ⟨g, hgi⟩
  -- The powers of the derivative `T` of `g` at the fixed point `i z` lie in a compact set.
  let T : E' →L[ℝ] E' := ρ g₀
  have hT (v : E') : Bornology.IsBounded (range fun k : ℕ ↦ (T ^ k) v) := by
    have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
    have : CompactSpace (stabilizer G (i z)) := isCompact_iff_compactSpace.1
      (isClosed_stabilizer (continuous_id.smul continuous_const)).isCompact
    refine (isCompact_range ((ContinuousLinearMap.apply ℝ E' (E' := E') v).continuous.comp
      (continuous_tangentRepresentation I fun h _ ↦ hd h (i z)))).isBounded.subset ?_
    exact range_subset_iff.2 fun k ↦ ⟨g₀ ^ k, DFunLike.congr_fun (map_pow ρ g₀ k) v⟩
  -- It fixes the tangent vectors of `Z`, since `g` acts as the identity near `z`.
  have hfix (w : TangentSpace IZ z) :
      mfderiv I' I' (fun y : M ↦ g • y) (i z) (mfderiv IZ I' i z w) = mfderiv IZ I' i z w := by
    have hgz' : (fun y : M ↦ g • y) ∘ i =ᶠ[𝓝 z] i := hgz
    exact DFunLike.congr_fun ((mfderiv_comp z (hd g (i z)) hi).symm.trans hgz'.mfderiv_eq) w
  -- It moves every tangent vector by an element of the kernel of `df`, since `f` is invariant.
  have hinv (v : TangentSpace I' (i z)) :
      mfderiv I' IP f (i z) (mfderiv I' I' (fun y : M ↦ g • y) (i z) v) =
        mfderiv I' IP f (i z) v := by
    have hfg' : f ∘ (fun y : M ↦ g • y) = f := funext hfg
    have h1 := mfderiv_comp_of_apply_eq_self hf (hd g (i z)) hgi
    rw [hfg'] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hρ (v : TangentSpace I' (i z)) :
      T v = mfderiv I' I' (fun y : M ↦ g • y) (i z) v :=
    congr($(tangentRepresentation_apply (fun h _ ↦ hd h (i z)) g₀) v)
  -- Hence `T - 1` maps into the vectors fixed by `T`, and `T` is the identity.
  have hTv (v : E') : T v = v := by
    refine (ContinuousLinearMap.smul_def T v).symm.trans
      (smul_eq_of_smul_sub_eq_of_isBounded (hT v) ?_)
    rw [ContinuousLinearMap.smul_def, ContinuousLinearMap.smul_def]
    obtain ⟨w, hw⟩ : (T v - v : E') ∈ (mfderiv IZ I' i z).range := by
      refine hker <| (map_sub (mfderiv I' IP f (i z)) _ _).trans (sub_eq_zero.2 ?_)
      exact (congrArg _ (hρ v)).trans (hinv v)
    rw [← hw]
    exact (hρ _).trans (hfix w)
  exact ContinuousLinearMap.ext fun v ↦
    (hρ v).symm.trans ((hTv v).trans (ContinuousLinearMap.id_apply v).symm)

include I in
variable (I) in
/-- **Effective actions are effective near every point of a regular level.** Let a compact Lie
group `G` act smoothly and effectively on a connected manifold `M`, let `f` be a `G`-invariant map
on `M`, and let `i : Z → M` be differentiable at `z`, with the kernel of `df` at `i z` contained in
the image of `di`. If an element `g` of `G` fixes `i z'` for every `z'` near `z`, then `g = 1`. -/
theorem eq_one_of_eventually_smul_eq_of_ker_mfderiv_le_range [LieGroup I ∞ G]
    [ContMDiffSMul I I' ∞ G M] [FaithfulSMul G M] {g : G} (hfg : ∀ x, f (g • x) = f x) {z : Z}
    (hf : MDifferentiableAt I' IP f (i z)) (hi : MDifferentiableAt IZ I' i z)
    (hker : (mfderiv I' IP f (i z)).ker ≤ (mfderiv IZ I' i z).range)
    (hgz : ∀ᶠ z' in 𝓝 z, g • i z' = i z') : g = 1 :=
  eq_of_smul_eq_smul fun x ↦ by
    rw [smul_eq_self_of_eventually_smul_eq_of_ker_mfderiv_le_range I hfg hf hi hker hgz x,
      one_smul]

attribute [local instance] ContMDiffMul.boundarylessManifold

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ EZ]
  [MeasurableSpace EZ] [BorelSpace EZ] [IZ.Boundaryless]
  [IsManifold IZ ∞ Z] [T2Space Z] [SigmaCompactSpace Z] [MulAction G Z]

include I in
variable (I) in
/-- **Effective actions are free almost everywhere on regular levels.** Let a compact commutative
Lie group `G`, such as a torus, act smoothly and effectively on a connected manifold `M`, let `f`
be a `G`-invariant map on `M`, and let `i : Z → M` be an injective `G`-equivariant map whose
tangent images contain the kernels of `df`, such as a regular level of `f`. Then the points of `Z`
with nontrivial stabilizer form a null set of `Z`. -/
theorem isNullSet_setOf_stabilizer_ne_bot_of_ker_mfderiv_le_range [IsMulCommutative G]
    [FaithfulSMul G M] [LieGroup I ∞ G] [ContMDiffSMul I I' ∞ G M] [ContMDiffSMul I IZ ∞ G Z]
    (hfg : ∀ (g : G) (x : M), f (g • x) = f x)
    (hiG : ∀ (g : G) (z : Z), i (g • z) = g • i z) (hinj : Injective i)
    (hf : ∀ z, MDifferentiableAt I' IP f (i z)) (hi : MDifferentiable IZ I' i)
    (hker : ∀ z, (mfderiv I' IP f (i z)).ker ≤ (mfderiv IZ I' i z).range) :
    IsNullSet IZ {z : Z | stabilizer G z ≠ ⊥} := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have hS : {g : G | IsOfFinOrder g ∧ g ≠ 1}.Countable :=
    (countable_setOf_isOfFinOrder I).mono fun _ hg ↦ hg.1
  refine (IsNullSet.biUnion (I := IZ) (s := fun g : G ↦ fixedBy Z g) hS fun g hg ↦ ?_).mono
    fun z hz ↦ ?_
  · -- An element fixing a neighbourhood in `Z` is `1`, so the fixed sets have empty interior.
    rw [isNullSet_fixedBy_iff_of_compactSpace I g, eq_empty_iff_forall_notMem]
    intro z hz
    refine hg.2 (eq_one_of_eventually_smul_eq_of_ker_mfderiv_le_range I (hfg g) (hf z)
      (hi z) (hker z) ?_)
    filter_upwards [mem_interior_iff_mem_nhds.1 hz] with z' hz'
    rw [← hiG, hz']
  · -- A nontrivial stabilizer contains an element of finite order other than `1`.
    obtain ⟨g, hg, hg1, hgz⟩ := exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot I (I' := I')
      ((TauCeti.MulAction.stabilizer_eq_of_injective i hinj (hiG · z)).trans_ne hz)
    exact mem_iUnion₂.2 ⟨g, ⟨hg, hg1⟩, hinj ((hiG g z).trans hgz)⟩

end Lie

end TauCeti
