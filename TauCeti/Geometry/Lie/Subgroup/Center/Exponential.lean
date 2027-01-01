/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Algebra.Lie.BaseChange.MaxTrivSubmodule
import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# One-parameter subgroups in the centre of a Lie group

Let `G` be a real Lie group with centre `Z`. The generator `X` of a one-parameter subgroup
`t ↦ exp (t X)` contained in `Z` is fixed by the adjoint action and central in the Lie algebra, and
these exponentials fill the identity component of `Z`. The rest of a central subgroup `C` with
finitely many connected components is accounted for by compact elements: `C` is contained in
`Z° · (Z ∩ K)` for every maximal compact subgroup `K` of `G`.

So a function that is transformed by the central elements of the Lie algebra and of `K` through
scalars has a central character on all of `C`. This applies to the centre of the real points of an
algebraic group, which has finitely many connected components.

## Main statements

* `TauCeti.Lie.tangentAd_apply_eq_self_of_forall_mem_center`,
  `TauCeti.Lie.lie_eq_zero_of_forall_mem_center` and
  `TauCeti.Lie.one_tmul_lie_eq_zero_of_forall_mem_center`: the generator of a central one-parameter
  subgroup is fixed by the adjoint action, and central in the Lie algebra and its complexification.
* `TauCeti.Lie.exists_mulInvariantExp_eq_of_mem_ambientConnectedComponentOfOne_center` and
  `TauCeti.Lie.mulInvariantExp_smul_mem_ambientConnectedComponentOfOne_center`: the elements of the
  identity component of the centre are exactly the exponentials of such generators.
* `TauCeti.Lie.le_ambientConnectedComponentOfOne_center_sup_inf`: a central subgroup with finitely
  many connected components lies in `Z° · (Z ∩ K)`.
-/

public section

namespace TauCeti.Lie

open scoped ContDiff Manifold TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [FiniteDimensional ℝ E] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The adjoint action fixes the generator of a central one-parameter subgroup. -/
theorem tangentAd_apply_eq_self_of_forall_mem_center {X : GroupLieAlgebra I G}
    (hX : ∀ t : ℝ, mulInvariantExp (I := I) (t • X) ∈ Subgroup.center G) (g : G) :
    tangentAd (I := I) g X = X := by
  have := FiniteDimensional.completeSpace ℝ E
  have hg : g ∈ (adjointRepresentation ℝ I G).stabilizer X := by
    rw [stabilizer_adjointRepresentation_eq_centralizer, Subgroup.mem_centralizer_iff]
    rintro _ ⟨t, rfl⟩
    exact (Subgroup.mem_center_iff.1 (hX t) g).symm
  rw [tangentAd_apply]
  simpa only [Representation.mem_stabilizer, adjointRepresentation_apply] using hg

/-- The generator of a central one-parameter subgroup is central in the Lie algebra. -/
theorem lie_eq_zero_of_forall_mem_center {X : GroupLieAlgebra I G}
    (hX : ∀ t : ℝ, mulInvariantExp (I := I) (t • X) ∈ Subgroup.center G)
    (Y : GroupLieAlgebra I G) : ⁅X, Y⁆ = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  have h := invariants_adjointRepresentation_le_center <|
    mem_invariants_adjointRepresentation_iff.2 fun g ↦
      (tangentAd_apply g X).symm.trans (tangentAd_apply_eq_self_of_forall_mem_center hX g)
  rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ _ _ X).1 h Y, neg_zero]

/-- The generator of a central one-parameter subgroup is central in the complexified Lie
algebra. -/
theorem one_tmul_lie_eq_zero_of_forall_mem_center {X : GroupLieAlgebra I G}
    (hX : ∀ t : ℝ, mulInvariantExp (I := I) (t • X) ∈ Subgroup.center G)
    (Y : ℂ ⊗[ℝ] GroupLieAlgebra I G) : ⁅(1 : ℂ) ⊗ₜ[ℝ] X, Y⁆ = 0 := by
  have h : X ∈ LieModule.maxTrivSubmodule ℝ (GroupLieAlgebra I G) (GroupLieAlgebra I G) :=
    (LieModule.mem_maxTrivSubmodule ℝ _ _ X).2 fun Y ↦ by
      rw [← lie_skew, lie_eq_zero_of_forall_mem_center hX, neg_zero]
  have h' := LieModule.baseChange_maxTrivSubmodule_le ℝ ℂ _ _
    (Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) h)
  exact (lie_skew _ _).symm.trans (neg_eq_zero.2 ((LieModule.mem_maxTrivSubmodule ℂ _ _ _).1 h' Y))

/-- An element of the identity component of the centre is the exponential of the generator of a
central one-parameter subgroup. -/
theorem exists_mulInvariantExp_eq_of_mem_ambientConnectedComponentOfOne_center
    [IsTopologicalGroup G] {z : G}
    (hz : z ∈ (Subgroup.center G).ambientConnectedComponentOfOne) :
    ∃ X : GroupLieAlgebra I G, (∀ t : ℝ, mulInvariantExp (I := I) (t • X) ∈ Subgroup.center G) ∧
      mulInvariantExp (I := I) X = z := by
  let C := (Subgroup.center G).ambientConnectedComponentOfOne
  have hC : C ≤ Subgroup.center G := Subgroup.ambientConnectedComponentOfOne_le _
  have : IsMulCommutative C :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.1 (hC b.property) a)⟩⟩
  have hcl : IsClosed (C : Set G) :=
    Subgroup.isClosed_ambientConnectedComponentOfOne Subgroup.isClosed_center
  rw [← SetLike.mem_coe, ← image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected (I := I) hcl
    (Subgroup.isPreconnected_ambientConnectedComponentOfOne _)] at hz
  obtain ⟨X, hX, rfl⟩ := hz
  refine ⟨_, fun t ↦ ?_, (lieExp_eq_mulInvariantExp X).symm⟩
  rw [← lieExp_smul_eq_mulInvariantExp]
  exact hC ((mem_lieSubalgebraOfSubgroup hcl).1 hX t)

omit [FiniteDimensional ℝ E] in
/-- The exponentials of the generator of a central one-parameter subgroup lie in the identity
component of the centre. Conversely, see
`exists_mulInvariantExp_eq_of_mem_ambientConnectedComponentOfOne_center`. -/
theorem mulInvariantExp_smul_mem_ambientConnectedComponentOfOne_center [CompleteSpace E]
    [IsTopologicalGroup G] {X : GroupLieAlgebra I G}
    (hX : ∀ t : ℝ, mulInvariantExp (I := I) (t • X) ∈ Subgroup.center G) (t : ℝ) :
    mulInvariantExp (I := I) (t • X) ∈ (Subgroup.center G).ambientConnectedComponentOfOne :=
  Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
    X.continuous_mulInvariantExp_smul hX (x₀ := 0) (by simp) t

/-! ### Maximal compact subgroups -/

variable (I) in
include I in
omit [T2Space G] in
/-- **A central subgroup with finitely many components lies in `Z° · (Z ∩ K)`**: let `C` be a
central subgroup with finitely many connected components and `K` a maximal compact subgroup of `G`,
whose centre is `Z`. Then every element of `C` is the product of an element of the
identity component of the centre of `G` and a central element of `K`. -/
theorem le_ambientConnectedComponentOfOne_center_sup_inf [IsTopologicalGroup G] {C K : Subgroup G}
    (hC : C ≤ Subgroup.center G) [Finite (ConnectedComponents C)]
    (hK : Maximal (fun L : Subgroup G ↦ IsCompact (L : Set G)) K) :
    C ≤ (Subgroup.center G).ambientConnectedComponentOfOne ⊔ (Subgroup.center G ⊓ K) := by
  intro z hz
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- A power `z ^ n` lies in the identity component, so it is `exp X` with `exp (t X)` central.
  obtain ⟨n, hn, hzn⟩ := exists_pow_mem_connectedComponentOfOne (⟨z, hz⟩ : C)
  have hzn' : z ^ n ∈ (Subgroup.center G).ambientConnectedComponentOfOne := by
    have h : z ^ n ∈ C.ambientConnectedComponentOfOne := by
      rw [Subgroup.ambientConnectedComponentOfOne_eq_map]
      exact ⟨_, hzn, rfl⟩
    rw [← SetLike.mem_coe, Subgroup.coe_ambientConnectedComponentOfOne] at h ⊢
    exact connectedComponentIn_mono _ hC h
  obtain ⟨X, hX, hXz⟩ :=
    exists_mulInvariantExp_eq_of_mem_ambientConnectedComponentOfOne_center (I := I) hzn'
  -- So `w = z exp (-X / n)` satisfies `w ^ n = 1`.
  let y := mulInvariantExp (I := I) ((n : ℝ)⁻¹ • X)
  have hyn : y ^ n = z ^ n := by
    rw [← hXz, ← mulInvariantExp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]
  have hy : y ∈ (Subgroup.center G).ambientConnectedComponentOfOne :=
    mulInvariantExp_smul_mem_ambientConnectedComponentOfOne_center hX _
  have hyc : y ∈ Subgroup.center G := hX _
  have hwc : y⁻¹ * z ∈ Subgroup.center G := mul_mem (inv_mem hyc) (hC hz)
  have hwn : (y⁻¹ * z) ^ n = 1 := by
    rw [(show Commute y⁻¹ z from ((Subgroup.mem_center_iff.1 (hC hz) y⁻¹))).mul_pow, inv_pow, hyn,
      inv_mul_cancel]
  -- The group generated by `K` and `w` is compact, so `w` lies in `K`.
  have hwK : y⁻¹ * z ∈ K := by
    have hfin : Finite (Subgroup.zpowers (y⁻¹ * z)) :=
      finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hwn⟩)
    have := Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 hwc)
    refine hK.2 (y := K ⊔ Subgroup.zpowers (y⁻¹ * z)) ?_ le_sup_left
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
    exact Subgroup.isCompact_sup_of_le_normalizer hK.1 (Set.toFinite _).isCompact
      Subgroup.le_normalizer_of_normal
  exact mul_inv_cancel_left y z ▸ Subgroup.mul_mem_sup hy ⟨hwc, hwK⟩

end TauCeti.Lie
