/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.OneParameter
public import TauCeti.Geometry.Lie.Tangent.LieEquiv

import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Effective

/-!
# Stabilizers of smooth actions and their Lie algebras

Let a finite-dimensional real Lie group `G` with Lie algebra `𝔤 = GroupLieAlgebra I G` act
smoothly on the left on a manifold `M`. The **stabilizer** `G_x = {g ∈ G | g • x = x}` of a point
`x` is Mathlib's `MulAction.stabilizer G x`, and the **isotropy algebra**
`𝔤_x = {ξ ∈ 𝔤 | ξ_M(x) = 0}` of `x` is the kernel of the evaluation `ξ ↦ ξ_M(x)` of the
fundamental vector fields at `x`
(`TauCeti.InfinitesimalAction.isotropy` of `TauCeti.InfinitesimalAction.fundamental`).

This file relates the two. On a `T₁` manifold the stabilizer is closed, hence an embedded Lie
subgroup by the closed-subgroup theorem. The one-parameter subgroup `t ↦ exp (t ξ)` fixes `x`
exactly when `ξ_M(x) = 0`. Indeed, `ξ_M(x)` is the initial velocity of the exponential orbit
`t ↦ exp (t ξ) • x`. Translating zero initial velocity gives zero velocity along the entire orbit,
so the curve is constant. This criterion also applies to actions of Banach Lie groups
(`TauCeti.mulInvariantExp_smul_smul_eq_iff`). Since the stabilizer is closed, `ξ_M(x) = 0` also
says that the closed one-parameter subgroup `T_ξ` (`TauCeti.Lie.closedOneParameterSubgroup`), the
closure of `{exp (t ξ) | t ∈ ℝ}`, fixes `x`.
Consequently **the Lie algebra of `G_x` is `𝔤_x`**. Along an orbit, the isotropy algebras are
conjugate, `𝔤_{g • x} = Ad_g 𝔤_x`, as the stabilizers are
(`TauCeti.adjointContinuousLinearMap_mem_isotropy_smul_iff`).

The action is **locally free** at `x` when `G_x` is discrete. Since `G_x` is an embedded Lie
subgroup modelled on its Lie algebra `𝔤_x`, this happens exactly when `𝔤_x = 0`, that is, when
`ξ ↦ ξ_M(x)` is injective. In particular, at any point with trivial stabilizer the isotropy
algebra vanishes (`TauCeti.Lie.isotropy_eq_bot_of_stabilizer_eq_bot`), and at any locally free (or
free) point on a finite-dimensional manifold we have `dim G ≤ dim M`
(`ModelWithCorners.finrank_le_of_totallyDisconnectedSpace_stabilizer`,
`TauCeti.Lie.finrank_le_of_stabilizer_eq_bot`). Through
`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_iff` this is what makes every point
with discrete stabilizer, at which the form is nondegenerate, a regular point of a moment map.

## Main results

* `TauCeti.Lie.mem_fixedPoints_or_isotropy_eq_bot_of_finrank_eq_one`: a connected
  one-dimensional group acts locally freely away from its fixed points.
* `TauCeti.Lie.mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le`: `ξ ∈ 𝔤_x` exactly
  when the closed one-parameter subgroup `T_ξ`, the closure of `{exp (t ξ) | t ∈ ℝ}`, fixes `x`.
* `TauCeti.Lie.isEmbeddedLieSubgroup_stabilizer`: the stabilizer of a point of a `T₁` space under a
  continuous action of a finite-dimensional real Lie group is an embedded Lie subgroup.
* `TauCeti.Lie.exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot`: for a continuous
  action of a compact Lie group on a `T₁` space, each point with nontrivial stabilizer is fixed by
  a nonidentity element of finite order.
* `TauCeti.Lie.isotropy_fundamental_eq_of_stabilizer_eq`: the isotropy algebra depends only on the
  stabilizer.
* `TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer`: **the Lie algebra of `G_x` is the isotropy
  algebra `𝔤_x`**, transported to left-invariant derivations by evaluation at the identity.
* `TauCeti.Lie.finrank_lieSubalgebraOfSubgroup_stabilizer`: in particular `dim G_x = dim 𝔤_x`.
* `TauCeti.InfinitesimalAction.mem_lieSubalgebraOfSubgroup_ker_iff_fundamental_eq_zero`: a
  left-invariant derivation lies in the Lie algebra of the kernel `⋂ₓ G_x` of the action exactly
  when the fundamental vector field of its value at the identity vanishes.
* `TauCeti.Lie.range_groupLieAlgebraMap_subtype_stabilizer`: the differential at `1` of the
  inclusion `G_x → G` maps the Lie algebra of `G_x` onto `𝔤_x`.
* `TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot`: the stabilizer is discrete
  exactly when the isotropy algebra is trivial.
* `TauCeti.Lie.isotropy_eq_bot_of_stabilizer_eq_bot`: a point with trivial stabilizer has
  trivial isotropy algebra.
* `TauCeti.Lie.injective_mfderiv_smul_const_one_of_totallyDisconnectedSpace_stabilizer`: the
  orbit differential at the identity is injective for a totally disconnected stabilizer. For
  finite-dimensional targets this yields the finrank bound `dim G ≤ dim M`
  (`ModelWithCorners.finrank_le_of_totallyDisconnectedSpace_stabilizer`,
  `TauCeti.Lie.finrank_le_of_stabilizer_eq_bot`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 20 (the closed-subgroup
  theorem and infinitesimal generators of actions).
* J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition, §9.3
  (isotropy groups and their Lie algebras).
* The identification of the Lie algebra of the stabilizer follows the formal precedent
  `TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation` for the coadjoint
  representation. Here we instead transport the initial velocity along the exponential orbit
  using the action.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [MulAction G M]

section Continuous

variable [LieGroup I ∞ G] [ContinuousSMul G M] [T1Space M]

variable [FiniteDimensional ℝ E] in
variable (I) in
/-- **The stabilizer is a Lie group.** For a continuous action of a finite-dimensional real Lie
group on a `T₁` space, the stabilizer of a point is closed, hence an embedded Lie subgroup by the
closed-subgroup theorem. -/
theorem isEmbeddedLieSubgroup_stabilizer (x : M) :
    IsEmbeddedLieSubgroup (I := I) (MulAction.stabilizer G x) :=
  isEmbeddedLieSubgroup_of_isClosed (isClosed_stabilizer (continuous_id.smul continuous_const))

include I in
variable (I) in
/-- For a continuous action of a compact Lie group on a `T₁` space, any point with nontrivial
stabilizer is fixed by a nonidentity element of finite order. -/
theorem exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot [CompactSpace G]
    {x : M} (hx : MulAction.stabilizer G x ≠ ⊥) :
    ∃ g : G, IsOfFinOrder g ∧ g ≠ 1 ∧ g • x = x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := FiniteDimensional.of_locallyCompact_manifold G I
  obtain ⟨g, hg, hfin, hne⟩ := exists_isOfFinOrder_ne_one_mem_of_isCompact I
    (isClosed_stabilizer (continuous_id.smul continuous_const)).isCompact hx
  exact ⟨g, hfin, hne, hg⟩

end Continuous

variable [ChartedSpace H' M]

/-- For a `C¹` action on a `C¹` manifold, the orbit differential at the identity is injective
when the stabilizer is totally disconnected. Indeed, if the orbit velocity vanishes, the entire
exponential line lies in the stabilizer and must be constant. -/
theorem injective_mfderiv_smul_const_one_of_totallyDisconnectedSpace_stabilizer
    [LieGroup I (minSmoothness ℝ 3) G] [CompleteSpace E] [IsManifold I' 1 M]
    [ContMDiffSMul I I' 1 G M] (x : M)
    [TotallyDisconnectedSpace (MulAction.stabilizer G x)] :
    Function.Injective (mfderiv I I' (fun g : G ↦ g • x) 1) := by
  have : T2Space G := I.t2Space_of_lieGroup (minSmoothness ℝ 3)
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := minSmoothness ℝ 3) (by simp)
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have hfix := (mulInvariantExp_smul_smul_eq_iff (I := I) (I' := I') (x := x) (ξ := ξ)).2
    (by rw [fundamentalVectorField_apply]; exact hξ)
  let c : ℝ → MulAction.stabilizer G x := fun t ↦ ⟨mulInvariantExp (t • ξ), hfix t⟩
  have hc : Continuous c := (continuous_mulInvariantExp_smul ξ).subtype_mk hfix
  exact forall_mulInvariantExp_smul_eq_one_iff.1 fun t ↦
    (congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous c hc t 0)).trans
      (by simp [c])

section Smooth

variable [LieGroup I ∞ G] [T2Space G] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M]

section Complete

variable [CompleteSpace E]

/-- Membership in the isotropy algebra of the fundamental infinitesimal action: `ξ ∈ 𝔤_x` exactly
when the one-parameter subgroup generated by `ξ` fixes `x`. -/
theorem mem_isotropy_fundamental_iff [CompleteSpace E'] {ξ : GroupLieAlgebra I G} {x : M} :
    ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ MulAction.stabilizer G x := by
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  simp only [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply,
    MulAction.mem_stabilizer_iff]
  exact mulInvariantExp_smul_smul_eq_iff.symm

/-- **The isotropy algebra depends only on the stabilizer.** Two points with the same stabilizer
have the same isotropy algebra. -/
theorem isotropy_fundamental_eq_of_stabilizer_eq [CompleteSpace E'] {x y : M}
    (hxy : MulAction.stabilizer G x = MulAction.stabilizer G y) :
    (InfinitesimalAction.fundamental I G I' M).isotropy x =
      (InfinitesimalAction.fundamental I G I' M).isotropy y := by
  ext ξ
  rw [mem_isotropy_fundamental_iff, mem_isotropy_fundamental_iff, hxy]

/-- **Isotropy and closed one-parameter subgroups.** `ξ ∈ 𝔤_x` exactly when the closed
one-parameter subgroup `T_ξ`, the closure of `{exp (t ξ) | t ∈ ℝ}`, fixes `x`: the stabilizer is
closed, so it contains `T_ξ` as soon as it contains every `exp (t ξ)`. -/
theorem mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le [CompleteSpace E']
    [IsTopologicalGroup G] {ξ : GroupLieAlgebra I G} {x : M} :
    ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔
      closedOneParameterSubgroup ξ ≤ MulAction.stabilizer G x := by
  have : T1Space M := I'.t1Space M
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  rw [closedOneParameterSubgroup_le (isClosed_stabilizer (continuous_id.smul continuous_const)),
    mem_isotropy_fundamental_iff]

omit [T2Space G] in
/-- The isotropy algebra is trivial when the stabilizer is totally disconnected. -/
theorem isotropy_eq_bot_of_totallyDisconnectedSpace_stabilizer [CompleteSpace E'] (x : M)
    [TotallyDisconnectedSpace (MulAction.stabilizer G x)] :
    (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  simp only [InfinitesimalAction.isotropy_eq_bot_iff, Function.Injective,
    InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply,
    fundamentalVectorField_apply]
  exact injective_mfderiv_smul_const_one_of_totallyDisconnectedSpace_stabilizer
    (I := I) (I' := I') (G := G) x

omit [T2Space G] in
/-- Where the stabilizer of `x` is trivial, so is the isotropy algebra `𝔤_x`. -/
theorem isotropy_eq_bot_of_stabilizer_eq_bot [CompleteSpace E'] {x : M}
    (hx : MulAction.stabilizer G x = ⊥) :
    (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  have : Subsingleton (MulAction.stabilizer G x) := by rw [hx]; infer_instance
  exact isotropy_eq_bot_of_totallyDisconnectedSpace_stabilizer x

omit [T2Space G] in
/-- A smooth action of a connected one-dimensional Lie group on a Banach manifold has trivial
isotropy algebra away from its fixed points. A nonzero isotropy algebra is the entire Lie algebra,
so every exponential fixes the point, and exponentials generate the group. -/
theorem mem_fixedPoints_or_isotropy_eq_bot_of_finrank_eq_one [PreconnectedSpace G]
    [CompleteSpace E'] (hE : Module.finrank ℝ E = 1) (x : M) :
    x ∈ MulAction.fixedPoints G M ∨ (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hdim : Module.finrank ℝ (GroupLieAlgebra I G) = 1 := by
    rw [finrank_tangentSpace]
    exact hE
  have : IsSimpleOrder (Submodule ℝ (GroupLieAlgebra I G)) :=
    is_simple_module_of_finrank_eq_one hdim
  rcases eq_bot_or_eq_top ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule
      with h | h
  · exact Or.inr ((LieSubalgebra.toSubmodule_eq_bot _).1 h)
  left
  have htop := (LieSubalgebra.toSubmodule_eq_top _).1 h
  have hle : (⊤ : Subgroup G) ≤ MulAction.stabilizer G x := by
    rw [← closure_range_lieExp_eq_top (I := I), Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    rw [lieExp_eq_mulInvariantExp]
    exact mulInvariantExp_mem_stabilizer (I' := I') ⟨_, by rw [htop]; exact LieSubalgebra.mem_top _⟩
  exact fun g ↦ hle (Subgroup.mem_top g)

end Complete

variable [FiniteDimensional ℝ E]

/-- **The Lie algebra of the stabilizer is the isotropy algebra.** Under the identification of
left-invariant derivations with `𝔤` by evaluation at the identity, the Lie algebra
`TauCeti.Lie.lieSubalgebraOfSubgroup G_x` of the stabilizer of `x` is the isotropy algebra
`𝔤_x = {ξ | ξ_M(x) = 0}` of the fundamental infinitesimal action. -/
theorem lieSubalgebraOfSubgroup_stabilizer [CompleteSpace E'] (h₁ : I.IsInteriorPoint 1) (x : M) :
    lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x) =
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).comap
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁).toLieHom := by
  have : T1Space M := I'.t1Space M
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  ext X
  rw [mem_lieSubalgebraOfSubgroup (isClosed_stabilizer (continuous_id.smul continuous_const)),
    LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply, mem_isotropy_fundamental_iff]
  simp only [lieExp_eq_mulInvariantExp, map_smul]

/-- **The Lie algebra of the kernel of an action.** For a smooth action of a Lie group `G`, a
left-invariant derivation `D`, with value `ξ` at the identity, lies in the Lie algebra of the kernel
`⋂ₓ G_x` of the action exactly when the fundamental vector field `ξ_M` vanishes. -/
theorem _root_.TauCeti.InfinitesimalAction.mem_lieSubalgebraOfSubgroup_ker_iff_fundamental_eq_zero
    [CompleteSpace E'] {D : LeftInvariantDerivation I G} :
    D ∈ lieSubalgebraOfSubgroup (I := I) (MulAction.toPermHom G M).ker ↔
      InfinitesimalAction.fundamental I G I' M (leftInvariantDerivationEquivGroupLieAlgebra
        (I := I) (G := G) BoundarylessManifold.isInteriorPoint D) = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : T1Space M := I'.t1Space M
  have hK : IsClosed ((MulAction.toPermHom G M).ker : Set G) := isClosed_ker_toPermHom G M fun x ↦
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).continuous
  rw [← InfinitesimalAction.mem_ker_toLinearMap_iff,
    InfinitesimalAction.mem_ker_toLinearMap_fundamental_iff, mem_lieSubalgebraOfSubgroup hK]
  simp [Equiv.Perm.ext_iff, lieExp_eq_mulInvariantExp]

/-- **The dimension of the stabilizer.** The Lie algebra of `G_x` has the dimension of the
isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}`. -/
theorem finrank_lieSubalgebraOfSubgroup_stabilizer [CompleteSpace E']
    (h₁ : I.IsInteriorPoint (1 : G)) (x : M) :
    Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x)) =
      Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy x) := by
  rw [lieSubalgebraOfSubgroup_stabilizer (I' := I') h₁ x]
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁
  exact (e.toLinearEquiv.ofSubmodules _ _
    (Submodule.map_comap_eq_of_surjective e.surjective _)).finrank_eq

omit [T2Space G] in
/-- **The Lie algebra of the stabilizer maps onto the isotropy algebra.** For any embedded Lie
subgroup structure on the stabilizer `G_x` with a finite-dimensional model, such as the one given
by the closed-subgroup theorem, the differential at `1` of the inclusion `G_x → G` maps the Lie
algebra of `G_x` onto `𝔤_x`. -/
theorem range_groupLieAlgebraMap_subtype_stabilizer [CompleteSpace E'] {x : M} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : EmbeddedLieSubgroupData I (MulAction.stabilizer G x) F) :
    let _ := d.chartedSpace
    ((MulAction.stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).range =
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := d.finiteDimensional
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hrange := d.range_groupLieAlgebraMap_subtype
  dsimp only at hrange ⊢
  rw [hrange, lieSubalgebraOfSubgroup_stabilizer (I' := I') BoundarylessManifold.isInteriorPoint x]
  -- Pushing forward along the Lie equivalence `e` undoes pulling back along it.
  ext ξ
  rw [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map]
  refine ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hξ ↦ ⟨e.symm ξ, ?_, ?_⟩⟩
  · rwa [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom, e.apply_symm_apply]
  · rw [LieEquiv.coe_toLieHom, e.apply_symm_apply]

/-- **Locally free points.** The stabilizer of `x` is discrete exactly when the isotropy algebra
`𝔤_x` is trivial, that is, when `ξ ↦ ξ_M(x)` is injective
(`TauCeti.InfinitesimalAction.isotropy_eq_bot_iff`). -/
theorem discreteTopology_stabilizer_iff_isotropy_eq_bot [CompleteSpace E'] {x : M} :
    DiscreteTopology (MulAction.stabilizer G x) ↔
      (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  have : T1Space M := I'.t1Space M
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  rw [discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := I)
      (isClosed_stabilizer (continuous_id.smul continuous_const)),
    lieSubalgebraOfSubgroup_stabilizer (I' := I') BoundarylessManifold.isInteriorPoint x,
    LieSubalgebra.eq_bot_iff, LieSubalgebra.eq_bot_iff]
  -- Pulling back along the Lie equivalence `e` preserves triviality.
  refine ⟨fun h ξ hξ ↦ ?_, fun h X hX ↦ ?_⟩
  · have := h (e.symm ξ) (by
      rwa [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom, e.apply_symm_apply])
    simpa using congrArg e this
  · exact (LinearEquiv.map_eq_zero_iff e.toLinearEquiv).1 (h _ hX)

end Smooth

variable [LieGroup I (minSmoothness ℝ 3) G] [CompleteSpace E] [IsManifold I' 1 M]
  [ContMDiffSMul I I' 1 G M]

include I I' in
variable (I G I') in
/-- A `C¹` action of a Banach Lie group `G` on a finite-dimensional manifold `M` with totally
disconnected stabilizer at `x` satisfies the finrank inequality `dim G ≤ dim M`. -/
theorem _root_.ModelWithCorners.finrank_le_of_totallyDisconnectedSpace_stabilizer
    [FiniteDimensional ℝ E'] (x : M) [TotallyDisconnectedSpace (MulAction.stabilizer G x)] :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
  simpa only [finrank_tangentSpace] using LinearMap.finrank_le_finrank_of_injective
    (f := (mfderiv I I' (fun g : G ↦ g • x) 1).toLinearMap)
    (injective_mfderiv_smul_const_one_of_totallyDisconnectedSpace_stabilizer x)

include I I' in
variable (I I') in
/-- At a point `x` with trivial stabilizer of a `C¹` action of a Banach Lie group `G` on a
finite-dimensional manifold `M`, the model finranks satisfy `dim G ≤ dim M`. -/
theorem finrank_le_of_stabilizer_eq_bot [FiniteDimensional ℝ E'] {x : M}
    (hx : MulAction.stabilizer G x = ⊥) :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
  have : Subsingleton (MulAction.stabilizer G x) := by
    rw [hx]
    infer_instance
  exact I.finrank_le_of_totallyDisconnectedSpace_stabilizer G I' x

end TauCeti.Lie
