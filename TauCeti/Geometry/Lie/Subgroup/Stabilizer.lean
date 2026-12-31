/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.OneParameter
public import TauCeti.Geometry.Lie.Tangent.LieEquiv

import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.Algebra.TypeTags
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Effective
import TauCeti.Topology.Algebra.ProperAction.Orbit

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
closure of `{exp (t ξ) | t ∈ ℝ}`, fixes `x`. Both tests for isotropy membership need only
`minSmoothness ℝ 3` for the group, with a smooth action and target.
For a finite-dimensional smooth Lie group, **the Lie algebra of `G_x` is `𝔤_x`**. Along an orbit,
the isotropy algebras are conjugate, `𝔤_{g • x} = Ad_g 𝔤_x`, as the stabilizers are
(`TauCeti.adjointContinuousLinearMap_mem_isotropy_smul_iff`).

The action is **locally free** at `x` when `G_x` is discrete. Since `G_x` is an embedded Lie
subgroup modelled on its Lie algebra `𝔤_x`, this happens exactly when `𝔤_x = 0`, that is, when
`ξ ↦ ξ_M(x)` is injective. In particular, at any point with trivial stabilizer the isotropy
algebra vanishes (`TauCeti.Lie.isotropy_eq_bot_of_stabilizer_eq_bot`), and at any locally free (or
free) point on a finite-dimensional manifold we have `dim G ≤ dim M`
(`ModelWithCorners.finrank_le_of_totallyDisconnectedSpace_stabilizer`,
`ModelWithCorners.finrank_le_of_stabilizer_eq_bot`). Through
`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_iff` this is what makes every point
with discrete stabilizer, at which the form is nondegenerate, a regular point of a moment map.

## Main results

* `TauCeti.Lie.mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le`: `ξ ∈ 𝔤_x` exactly
  when the closed one-parameter subgroup `T_ξ`, the closure of `{exp (t ξ) | t ∈ ℝ}`, fixes `x`.
* `TauCeti.Lie.isEmbeddedLieSubgroup_stabilizer`: the stabilizer of a point of a `T₁` space under a
  continuous action of a finite-dimensional real Lie group is an embedded Lie subgroup.
* `ModelWithCorners.exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot`: for a continuous
  action of a compact Lie group on a `T₁` space, each point with nontrivial stabilizer is fixed by
  a nonidentity element of finite order. The additive version is
  `ModelWithCorners.exists_isOfFinAddOrder_ne_zero_vadd_eq_of_stabilizer_ne_bot`.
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
* `TauCeti.Lie.exists_sq_eq_one_ne_one_smul_eq_of_isotropy_ne_bot`: for a smooth action of a
  compact Lie group, a point with nontrivial isotropy algebra is fixed by an element `g ≠ 1` with
  `g ^ 2 = 1`.
* `ProperSMul.finite_stabilizer_of_isotropy_eq_bot`: at a locally free point of a proper action,
  the stabilizer is finite.
* `ProperSMul.finite_ker_of_isotropy_eq_bot`: a proper action through a homomorphism that is
  locally free at one point has finite kernel.
* `TauCeti.Lie.isotropy_eq_bot_of_stabilizer_eq_bot`: a point with trivial stabilizer has
  trivial isotropy algebra.
* `TauCeti.Lie.injective_mfderiv_smul_const_one_of_totallyDisconnectedSpace_stabilizer`: the
  orbit differential at the identity is injective for a totally disconnected stabilizer. The
  pointwise form only requires differentiability of the orbit at the identity and of every
  translation at the given point. For finite-dimensional targets this yields `dim G ≤ dim M`
  (`ModelWithCorners.finrank_le_of_totallyDisconnectedSpace_stabilizer`,
  `ModelWithCorners.finrank_le_of_stabilizer_eq_bot`).
* `ModelWithCorners.finrank_le_of_isCancelSMul`: a free `C¹` action on a nonempty finite-dimensional
  manifold gives the same dimension bound. The additive forms are
  `ModelWithCorners.finrank_le_of_totallyDisconnectedSpace_addAction_stabilizer`,
  `ModelWithCorners.finrank_le_of_addAction_stabilizer_eq_bot` and
  `ModelWithCorners.finrank_le_of_isCancelVAdd`.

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

end Continuous

variable [ChartedSpace H' M]

section OrbitDifferential

variable [LieGroup I (minSmoothness ℝ 3) G] [CompleteSpace E] [IsManifold I' 1 M]

/-- If the stabilizer of `x` is totally disconnected, the orbit differential at the identity is
injective. It suffices that the orbit map be differentiable at the identity and each translation
at `x`. A vector in the kernel generates an exponential line in the stabilizer, hence vanishes. -/
theorem
    _root_.MDifferentiableAt.injective_mfderiv_smul_const_one_of_totallyDisconnectedSpace_stabilizer
    {x : M} (horbit : MDifferentiableAt I I' (fun g : G ↦ g • x) 1)
    (hsmul : ∀ g : G, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    [TotallyDisconnectedSpace (MulAction.stabilizer G x)] :
    Function.Injective (mfderiv I I' (fun g : G ↦ g • x) 1) := by
  have : T2Space G := I.t2Space_of_lieGroup (minSmoothness ℝ 3)
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := minSmoothness ℝ 3) (by simp)
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  rw [← fundamentalVectorField_apply] at hξ
  exact eq_zero_of_forall_mulInvariantExp_smul_mem (s := MulAction.stabilizer G x)
    ((horbit.mulInvariantExp_smul_smul_eq_iff (ξ := ξ) fun _ ↦ hsmul _).2 hξ)

/-- For a `C¹` action on a `C¹` manifold, the orbit differential at the identity is injective
when the stabilizer is totally disconnected. -/
theorem injective_mfderiv_smul_const_one_of_totallyDisconnectedSpace_stabilizer
    [ContMDiffSMul I I' 1 G M] (x : M)
    [TotallyDisconnectedSpace (MulAction.stabilizer G x)] :
    Function.Injective (mfderiv I I' (fun g : G ↦ g • x) 1) :=
  MDifferentiableAt.injective_mfderiv_smul_const_one_of_totallyDisconnectedSpace_stabilizer
    (ContMDiffSMul.mdifferentiableAt_smul_const (n := 1) one_ne_zero x 1)
    fun g ↦ (ContMDiffSMul.contMDiff_const_smul (I := I) (n := 1) g).mdifferentiableAt one_ne_zero

end OrbitDifferential

section SmoothAction

variable [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M]

section Complete

variable [LieGroup I (minSmoothness ℝ 3) G] [CompleteSpace E] [CompleteSpace E']

attribute [local instance] lieGroupOne

/-- Membership in the isotropy algebra of the fundamental infinitesimal action: `ξ ∈ 𝔤_x` exactly
when the one-parameter subgroup generated by `ξ` fixes `x`. -/
theorem mem_isotropy_fundamental_iff [T2Space G] {ξ : GroupLieAlgebra I G} {x : M} :
    ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • ξ) ∈ MulAction.stabilizer G x := by
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  simp only [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply,
    MulAction.mem_stabilizer_iff]
  exact mulInvariantExp_smul_smul_eq_iff.symm

/-- **The isotropy algebra depends only on the stabilizer.** Two points, possibly of different
manifolds, with the same stabilizer have the same isotropy algebra. -/
theorem isotropy_fundamental_eq_of_stabilizer_eq {E₂ H₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [CompleteSpace E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [MulAction G M₂]
    [ContMDiffSMul I I₂ ∞ G M₂] {x : M} {y : M₂}
    (hxy : MulAction.stabilizer G x = MulAction.stabilizer G y) :
    (InfinitesimalAction.fundamental I G I' M).isotropy x =
      (InfinitesimalAction.fundamental I G I₂ M₂).isotropy y := by
  have : T2Space G := I.t2Space_of_lieGroup (minSmoothness ℝ 3)
  ext ξ
  rw [mem_isotropy_fundamental_iff, mem_isotropy_fundamental_iff, hxy]

/-- **Isotropy and closed one-parameter subgroups.** `ξ ∈ 𝔤_x` exactly when the closed
one-parameter subgroup `T_ξ`, the closure of `{exp (t ξ) | t ∈ ℝ}`, fixes `x`: the stabilizer is
closed, so it contains `T_ξ` as soon as it contains every `exp (t ξ)`. -/
theorem mem_isotropy_fundamental_iff_closedOneParameterSubgroup_le [T2Space G]
    [IsTopologicalGroup G] {ξ : GroupLieAlgebra I G} {x : M} :
    ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔
      closedOneParameterSubgroup ξ ≤ MulAction.stabilizer G x := by
  have : T1Space M := I'.t1Space M
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  rw [closedOneParameterSubgroup_le (isClosed_stabilizer (continuous_id.smul continuous_const)),
    mem_isotropy_fundamental_iff]

/-- The isotropy algebra is trivial when the stabilizer is totally disconnected. -/
theorem isotropy_eq_bot_of_totallyDisconnectedSpace_stabilizer (x : M)
    [TotallyDisconnectedSpace (MulAction.stabilizer G x)] :
    (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ :=
  (injective_mfderiv_smul_const_iff x 1).1
    (injective_mfderiv_smul_const_one_of_totallyDisconnectedSpace_stabilizer x)

/-- Where the stabilizer of `x` is trivial, so is the isotropy algebra `𝔤_x`. -/
theorem isotropy_eq_bot_of_stabilizer_eq_bot {x : M}
    (hx : MulAction.stabilizer G x = ⊥) :
    (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  have : Subsingleton (MulAction.stabilizer G x) := by rw [hx]; infer_instance
  exact isotropy_eq_bot_of_totallyDisconnectedSpace_stabilizer x

end Complete

variable [LieGroup I (minSmoothness ℝ 3) G] [FiniteDimensional ℝ E] [CompleteSpace E'] in
/-- **Locally free points.** For a finite-dimensional group and a smooth action on a Banach
manifold, the stabilizer of `x` is discrete exactly when the isotropy algebra `𝔤_x` is trivial.
Indeed, injectivity of the orbit differential isolates the identity in the stabilizer. -/
theorem discreteTopology_stabilizer_iff_isotropy_eq_bot {x : M} :
    DiscreteTopology (MulAction.stabilizer G x) ↔
      (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  refine ⟨fun _ ↦ isotropy_eq_bot_of_totallyDisconnectedSpace_stabilizer x, fun hx ↦ ?_⟩
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I (minSmoothness ℝ 3)
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_singleton_iff_punctured_nhds,
    nhds_ne_subtype_eq_bot_iff, Filter.inf_principal_eq_bot]
  have h := eventually_ne_of_mfderiv_injective ((injective_mfderiv_smul_const_iff x 1).2 hx)
  exact h.mono fun g hg hmem ↦ hg ((MulAction.mem_stabilizer_iff.1 hmem).trans (one_smul G x).symm)

variable [LieGroup I ∞ G] [CompleteSpace E] [CompleteSpace E'] in
/-- **A point with nontrivial isotropy is fixed by an involution.** For a smooth action of a
compact Lie group, a point with nonzero isotropy algebra has a nondiscrete compact stabilizer.
Such a subgroup contains an element `g ≠ 1` with `g ^ 2 = 1`. -/
theorem exists_sq_eq_one_ne_one_smul_eq_of_isotropy_ne_bot [CompactSpace G] {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x ≠ ⊥) :
    ∃ g : G, g ^ 2 = 1 ∧ g ≠ 1 ∧ g • x = x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := FiniteDimensional.of_locallyCompact_manifold G I
  have : T1Space M := I'.t1Space M
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  obtain ⟨g, hg, hg2, hg1⟩ :=
    (MulAction.stabilizer G x).exists_mem_sq_eq_one_ne_one_of_not_discreteTopology I
      (isClosed_stabilizer (continuous_id.smul continuous_const)).isCompact
      (mt discreteTopology_stabilizer_iff_isotropy_eq_bot.1 hx)
  exact ⟨g, hg2, hg1, MulAction.mem_stabilizer_iff.1 hg⟩

section Proper

variable [LieGroup I (minSmoothness ℝ 3) G] [FiniteDimensional ℝ E]
  [CompleteSpace E'] [ProperSMul G M]

variable (I) in
/-- **Locally free points of proper actions have finite stabilizers.** If the isotropy algebra
`𝔤_x` is trivial, the stabilizer of `x` is discrete, and it is compact since the action is
proper, so it is finite. -/
theorem _root_.ProperSMul.finite_stabilizer_of_isotropy_eq_bot {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    (MulAction.stabilizer G x : Set G).Finite := by
  have : T2Space G := I.t2Space_of_lieGroup (minSmoothness ℝ 3)
  exact (ProperSMul.isCompact_stabilizer x).finite (SetLike.isDiscrete_iff_discreteTopology.2
    (discreteTopology_stabilizer_iff_isotropy_eq_bot.2 hx))

variable (I) in
/-- **Kernels of locally free proper actions through a homomorphism are finite.** If `G` acts
properly through a homomorphism `φ : G →* G'`, `g • y = φ g • y`, and the isotropy algebra `𝔤_x`
is trivial at some point `x`, then `ker φ` is finite: it lies in the stabilizer of `x`. -/
theorem _root_.ProperSMul.finite_ker_of_isotropy_eq_bot {G' : Type*} [Monoid G'] [MulAction G' M]
    (φ : G →* G') (hsmul : ∀ (g : G) (y : M), g • y = φ g • y) {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) : Finite φ.ker :=
  ((ProperSMul.finite_stabilizer_of_isotropy_eq_bot I hx).subset fun g hg ↦ by
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, hsmul, MonoidHom.mem_ker.1 hg,
      one_smul]).to_subtype

end Proper

variable [LieGroup I ∞ G] [FiniteDimensional ℝ E] [T2Space G]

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

end SmoothAction

end TauCeti.Lie

namespace ModelWithCorners

open TauCeti TauCeti.Lie

section Continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [T1Space M]

include I

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MulAction G M] [ContinuousSMul G M]

/-- For a continuous action of a compact Lie group on a `T₁` space, any point with nontrivial
stabilizer is fixed by a nonidentity element of finite order. -/
theorem exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot [CompactSpace G]
    {x : M} (hx : MulAction.stabilizer G x ≠ ⊥) :
    ∃ g : G, IsOfFinOrder g ∧ g ≠ 1 ∧ g • x = x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := FiniteDimensional.of_locallyCompact_manifold G I
  obtain ⟨g, hg, hfin, hne⟩ :=
    (MulAction.stabilizer G x).exists_mem_isOfFinOrder_ne_one_of_isCompact I
      (isClosed_stabilizer (continuous_id.smul continuous_const)).isCompact hx
  exact ⟨g, hfin, hne, MulAction.mem_stabilizer_iff.1 hg⟩

variable {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [AddGroup A] [LieAddGroup I ∞ A]
  [AddAction A M] [ContinuousVAdd A M]

/-- For a continuous action of a compact additive Lie group on a `T₁` space, any point with
nontrivial stabilizer is fixed by a nonzero element of finite additive order. -/
theorem exists_isOfFinAddOrder_ne_zero_vadd_eq_of_stabilizer_ne_bot [CompactSpace A]
    {x : M} (hx : AddAction.stabilizer A x ≠ ⊥) :
    ∃ a : A, IsOfFinAddOrder a ∧ a ≠ 0 ∧ a +ᵥ x = x := by
  have : ContinuousSMul (Multiplicative A) M := by
    constructor
    simp only [← toAdd_vadd]
    exact (continuous_toAdd.comp continuous_fst).vadd continuous_snd
  have h : MulAction.stabilizer (Multiplicative A) x ≠ ⊥ := by
    rwa [Ne, stabilizer_multiplicative, map_eq_bot_iff AddSubgroup.toSubgroup]
  obtain ⟨g, hg, hg1, hgx⟩ := I.exists_isOfFinOrder_ne_one_smul_eq_of_stabilizer_ne_bot h
  refine ⟨g.toAdd, ?_, toAdd_eq_zero.not.2 hg1, (toAdd_vadd g x).trans hgx⟩
  rwa [← isOfFinOrder_ofAdd_iff, ofAdd_toAdd]

end Continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Multiplicative

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' 1 M] [MulAction G M]
  [ContMDiffSMul I I' 1 G M]

include I I'

variable (I G I') in
/-- A `C¹` action of a Banach Lie group `G` on a finite-dimensional manifold `M` with totally
disconnected stabilizer at `x` satisfies the finrank inequality `dim G ≤ dim M`. -/
theorem finrank_le_of_totallyDisconnectedSpace_stabilizer
    (x : M) [TotallyDisconnectedSpace (MulAction.stabilizer G x)] :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
  simpa only [finrank_tangentSpace] using LinearMap.finrank_le_finrank_of_injective
    (f := (mfderiv I I' (fun g : G ↦ g • x) 1).toLinearMap)
    (injective_mfderiv_smul_const_one_of_totallyDisconnectedSpace_stabilizer x)

variable (I I') in
/-- At a point `x` with trivial stabilizer of a `C¹` action of a Banach Lie group `G` on a
finite-dimensional manifold `M`, the model finranks satisfy `dim G ≤ dim M`. -/
theorem finrank_le_of_stabilizer_eq_bot {x : M}
    (hx : MulAction.stabilizer G x = ⊥) :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
  have : Subsingleton (MulAction.stabilizer G x) := by
    rw [hx]
    infer_instance
  exact I.finrank_le_of_totallyDisconnectedSpace_stabilizer G I' x

include G M in
variable (I G I' M) in
/-- A free `C¹` action of a Banach Lie group `G` on a nonempty finite-dimensional manifold `M`
gives the finrank inequality `dim G ≤ dim M`. -/
theorem finrank_le_of_isCancelSMul [IsCancelSMul G M] [Nonempty M] :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' :=
  let ⟨x⟩ := ‹Nonempty M›
  I.finrank_le_of_stabilizer_eq_bot I' (IsCancelSMul.stabilizer_eq_bot (G := G) x)

end Multiplicative

section Additive

variable {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [AddGroup A]
  [LieAddGroup I (minSmoothness ℝ 3) A]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N] [AddAction A N]
  [ContMDiffVAdd I I' 1 A N]

include I I'

variable (I A I') in
/-- A `C¹` action of an additive Banach Lie group `A` on a finite-dimensional manifold `N` with
totally disconnected stabilizer at `x` satisfies `dim A ≤ dim N`. This includes discrete period
groups. -/
theorem finrank_le_of_totallyDisconnectedSpace_addAction_stabilizer
    (x : N) [TotallyDisconnectedSpace (AddAction.stabilizer A x)] :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
  have : TotallyDisconnectedSpace (MulAction.stabilizer (Multiplicative A) x) := by
    rw [stabilizer_multiplicative]
    -- The `Multiplicative` tag preserves the stabilizer subtype and its topology by definition.
    change TotallyDisconnectedSpace (AddAction.stabilizer A x)
    infer_instance
  exact I.finrank_le_of_totallyDisconnectedSpace_stabilizer (Multiplicative A) I' x

variable (I I') in
/-- For a `C¹` action of an additive Banach Lie group `A` on a finite-dimensional manifold `N`,
a point with trivial stabilizer gives the finrank inequality `dim A ≤ dim N`. -/
theorem finrank_le_of_addAction_stabilizer_eq_bot {x : N}
    (hx : AddAction.stabilizer A x = ⊥) :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' := by
  have : Subsingleton (AddAction.stabilizer A x) := by
    rw [hx]
    infer_instance
  exact I.finrank_le_of_totallyDisconnectedSpace_addAction_stabilizer A I' x

include A N in
variable (I A I' N) in
/-- A free `C¹` action of an additive Banach Lie group `A` on a nonempty finite-dimensional
manifold `N` gives the finrank inequality `dim A ≤ dim N`. -/
theorem finrank_le_of_isCancelVAdd [IsCancelVAdd A N] [Nonempty N] :
    Module.finrank ℝ E ≤ Module.finrank ℝ E' :=
  I.finrank_le_of_isCancelSMul (Multiplicative A) I' N

end Additive

end ModelWithCorners
