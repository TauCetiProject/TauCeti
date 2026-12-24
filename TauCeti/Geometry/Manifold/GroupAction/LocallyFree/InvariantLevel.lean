/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree.Null
import TauCeti.Geometry.Manifold.GroupAction.IdentityPrinciple
import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Generic freeness on regular levels of invariant maps

Let a compact Lie group `G` act smoothly and effectively on a connected manifold `M`, and let
`f : M → P` be a `G`-invariant map, such as the moment map of a torus action. This file studies the
action on a regular level of `f`, presented by a `G`-equivariant map `i : Z → M` whose tangent
images contain the kernels of `df`.

An effective action need not be effective on an invariant submanifold: a rotation fixes its axis.
On a regular level it is, even near every point. Let `g ∈ G` act as the identity on `i(Z)` near
`i z`. Its derivative `T` at `i z` fixes the image of `di`, hence the kernel of `df`. By invariance
of `f` it moves every tangent vector `v` by an element `w = T v - v` of this kernel, so that
`T ^ k v = v + k w`. These vectors are bounded, since the stabilizer of `i z` is compact. Hence
`w = 0`, and `T` is the identity. Then `g = 1`, since an element of a compact group acting
effectively on a connected manifold is determined by its derivative at a fixed point
(`TauCeti.eq_one_of_mfderiv_eq_id`).

For commutative `G` it follows that `G` acts freely almost everywhere on `Z`: every nontrivial
stabilizer contains one of the countably many elements `g ≠ 1` of finite order, and the fixed set
of `g` in `Z` has empty interior, so it is null. For `Z = M` and constant `f` this is
`TauCeti.Lie.isNullSet_setOf_stabilizer_ne_bot`; the level is itself null in `M`, so the statement
on the level does not follow from the one on `M`.

## Main results

* `TauCeti.Lie.eq_one_of_eventually_smul_eq_of_ker_mfderiv_le_range`: an element acting as the
  identity near a point of a regular level is `1`.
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

/-- A linear map `T` with `T w = w` for `w = T v - v` fixes `v` if the vectors `T ^ k v = v + k w`
are bounded. -/
private theorem apply_eq_self_of_isBounded_range_pow {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T : V →L[ℝ] V} {v : V}
    (hT : Bornology.IsBounded (range fun k : ℕ ↦ (T ^ k) v)) (hv : T (T v - v) = T v - v) :
    T v = v := by
  have hpow (k : ℕ) : (T ^ k) v = v + k • (T v - v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      exact (congrArg T ih).trans (by rw [map_add, map_nsmul, hv, succ_nsmul]; abel)
  obtain ⟨B, hB⟩ := hT.exists_norm_le
  by_contra hne
  obtain ⟨k, hk⟩ := exists_nat_gt ((B + ‖v‖) / ‖T v - v‖)
  rw [div_lt_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))] at hk
  have h1 : ‖k • (T v - v)‖ ≤ B + ‖v‖ := by
    rw [← add_sub_cancel_left v (k • (T v - v)), ← hpow]
    exact (norm_sub_le _ _).trans (by gcongr; exact hB _ (mem_range_self k))
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at h1
  exact h1.not_gt hk

namespace Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M] [MulAction G M] [FaithfulSMul G M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] {f : M → P}
  {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
  {i : Z → M}

include I in
variable (I) in
/-- **Effective actions are effective near every point of a regular level.** Let a compact Lie
group `G` act smoothly and effectively on a connected manifold `M`, let `f` be a `G`-invariant map
on `M`, and let `i : Z → M` be differentiable at `z`, with the kernel of `df` at `i z` contained in
the image of `di`. If an element `g` of `G` fixes `i z'` for every `z'` near `z`, then `g = 1`. -/
theorem eq_one_of_eventually_smul_eq_of_ker_mfderiv_le_range [LieGroup I ∞ G]
    [ContMDiffSMul I I' ∞ G M] {g : G} (hfg : ∀ x, f (g • x) = f x) {z : Z}
    (hf : MDifferentiableAt I' IP f (i z)) (hi : MDifferentiableAt IZ I' i z)
    (hker : (mfderiv I' IP f (i z)).ker ≤ (mfderiv IZ I' i z).range)
    (hgz : ∀ᶠ z' in 𝓝 z, g • i z' = i z') : g = 1 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hgi : g • i z = i z := hgz.self_of_nhds
  have hd (h : G) (x : M) : MDifferentiableAt I' I' (fun y : M ↦ h • y) x :=
    ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) h x
  refine eq_one_of_mfderiv_eq_id I' I hgi ?_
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
  refine ContinuousLinearMap.ext fun (v : E') ↦ ?_
  rw [← tangentRepresentation_apply (fun h _ ↦ hd h (i z)) g₀]
  refine apply_eq_self_of_isBounded_range_pow (V := E') (T := T) (hT v) ?_
  obtain ⟨w, hw⟩ : (T v - v : E') ∈ (mfderiv IZ I' i z).range := by
    refine hker <| (map_sub (mfderiv I' IP f (i z)) _ _).trans (sub_eq_zero.2 ?_)
    exact (congrArg _ (hρ v)).trans (hinv v)
  rw [← hw]
  exact (hρ _).trans (hfix w)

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
    [LieGroup I ∞ G] [ContMDiffSMul I I' ∞ G M] [ContMDiffSMul I IZ ∞ G Z]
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
  · have hst (g : G) : g ∈ stabilizer G z ↔ g ∈ stabilizer G (i z) := by
      rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hiG, hinj.eq_iff]
    -- A nontrivial stabilizer contains an element of finite order other than `1`.
    by_cases hiso : (InfinitesimalAction.fundamental I G I' M).isotropy (i z) = ⊥
    · have := properSMul_of_compactSpace G M
      have : Finite (stabilizer G z) :=
        ((ProperSMul.finite_stabilizer_of_isotropy_eq_bot I hiso).subset
          fun g hg ↦ (hst g).1 hg).to_subtype
      obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hz
      exact mem_iUnion₂.2 ⟨g, ⟨(stabilizer G z).subtype.isOfFinOrder (isOfFinOrder_of_finite g),
        fun h ↦ hg (Subtype.ext h)⟩, g.property⟩
    · obtain ⟨ξ, hξ, hξ0⟩ := (Submodule.ne_bot_iff _).1
        (mt (LieSubalgebra.toSubmodule_eq_bot _).1 hiso)
      obtain ⟨g, hg, hgx, y, hgy⟩ :=
        exists_isOfFinOrder_smul_eq_exists_smul_ne_of_mem_isotropy (M := M) hξ fun h ↦ hξ0 <| by
          rwa [← InfinitesimalAction.mem_ker_toLinearMap_iff,
            InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot, Submodule.mem_bot] at h
      exact mem_iUnion₂.2 ⟨g, ⟨hg, fun h ↦ hgy (by rw [h, one_smul])⟩, (hst g).2 hgx⟩

end Lie

end TauCeti
