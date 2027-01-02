/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Action
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise

/-!
# Gauge-invariant tensorial forms

Let `P → B` be a principal `G`-bundle. A gauge transformation `u` acts on a tensorial form `η` of
type `Ad` by `(Φ_u^* η)_x (v) = Ad(u(x)⁻¹) (η_x (v))`. This file compares the forms fixed by all
gauge transformations with the forms whose values are central in the Lie algebra `𝔤` of `G`. If `η`
is the curvature of a connection, its gauge invariance means that the equation `F_A = η` for a
connection `A` is gauge invariant.

If the values of `η` are fixed by the adjoint action of `G`, then `η` is gauge invariant, and if `η`
is gauge invariant, then its values are central. For connected `G` the three conditions are
equivalent. For `O(2)`, whose reflections act by `-1` on the abelian Lie algebra, neither
implication can be reversed. On a trivial `O(2)`-bundle a constant reflection is a gauge
transformation, so only the form `0` is gauge invariant, although all values are central. On the
`O(2)`-bundle induced from a circle bundle of nonzero degree over a closed connected oriented
surface, no gauge transformation takes values in the reflections, so all tensorial forms are gauge
invariant, although `0` is the only value fixed by the adjoint action.

## Main results

* `TauCeti.PrincipalBundle.forall_smul_eq_self_iff_forall_gaugePullback_eq_self`: invariance under
  the left action of the gauge group on forms is invariance under pullback.
* `TauCeti.PrincipalBundle.gaugePullback_eq_self_of_forall_adjointContinuousLinearMap_eq`: a form
  with values fixed by the adjoint action is gauge invariant.
* `TauCeti.PrincipalBundle.apply_mem_center_of_forall_gaugePullback_eq_self`: a gauge-invariant form
  has central values.
* `TauCeti.PrincipalBundle.forall_gaugePullback_eq_self_iff_forall_apply_mem_center`: for connected
  `G`, a form is gauge invariant if and only if its values are central.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  {k : ℕ} {η : adTensorialForms G P IB IG k}

/-- A tensorial form is fixed by the left action `u • η = (Φ_{u⁻¹})^* η` of the gauge group on forms
if and only if it is fixed by the pullbacks `Φ_u^*`. -/
theorem forall_smul_eq_self_iff_forall_gaugePullback_eq_self :
    (∀ u : gaugeGroup G P IB IG, u • η.val = η.val) ↔
      ∀ u : gaugeGroup G P IB IG, gaugePullback u η = η := by
  rw [inv_surjective.forall]
  refine forall_congr' fun u ↦ ?_
  rw [inv_smul_eq_mpullback, ← coe_gaugePullback, Subtype.coe_inj]

/-- **Forms with values fixed by the adjoint action are gauge invariant**: if the values of a
tensorial form `η` are fixed by `Ad(g)` for every `g ∈ G`, then `Φ_u^* η = η` for every gauge
transformation `u`. -/
theorem gaugePullback_eq_self_of_forall_adjointContinuousLinearMap_eq
    (hη : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g (η.val.val x v) = η.val.val x v)
    (u : gaugeGroup G P IB IG) : gaugePullback u η = η := by
  refine adTensorialForms_ext fun x v ↦ ?_
  rw [coe_gaugePullback, (mem_adTensorialForms.1 η.property).mpullback_gaugeMap_apply
    (contMDiff_of_mem_gaugeGroup u.property)]
  exact hη _ x v

variable [FiniteDimensional ℝ EB] [T2Space B] [FiniteDimensional ℝ EG] [IG.Boundaryless]

/-- **Gauge-invariant forms have central values**: if `Φ_u^* η = η` for every gauge transformation
`u`, then the values of `η` lie in the centre of the Lie algebra. The gauge transformations
`exp(t ξ)` for sections `ξ` of `ad P` with a given value `X` at a point `x` show that
`Ad(exp(-t X))` fixes `η_x (v)` for every `t`, and the derivative at `t = 0` is the bracket. -/
theorem apply_mem_center_of_forall_gaugePullback_eq_self
    (hη : ∀ u : gaugeGroup G P IB IG, gaugePullback u η = η) (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    (η.val.val x v : GroupLieAlgebra IG G) ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  let Y : GroupLieAlgebra IG G := η.val.val x v
  refine (LieModule.mem_maxTrivSubmodule ℝ _ _ Y).2 fun X ↦ ?_
  obtain ⟨ξ, -, -, hξ, -⟩ := exists_adTensorialForms_zero_apply_eq (IB := IB) (IG := IG) x X
  have hY (t : ℝ) : Lie.adjointContinuousLinearMap (I := IG) (mulInvariantExp (t • X)) Y = Y := by
    have hu := mulInvariantExp_mem_gaugeGroup ((mem_adTensorialForms.1 ξ.property).smul t)
    have h := (mem_adTensorialForms.1 η.property).mpullback_gaugeMap_apply
      (contMDiff_of_mem_gaugeGroup (inv_mem hu)) x v
    rw [← coe_gaugePullback ⟨_, inv_mem hu⟩ η, hη, Pi.inv_apply, inv_inv] at h
    rw [← hξ]
    exact h.symm
  refine (Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := IG) X Y).unique
    ((hasDerivAt_const (F := EG) (0 : ℝ) Y).congr_of_eventuallyEq (.of_forall fun t ↦ ?_))
  exact (Lie.tangentAd_apply _ _).trans (hY t)

/-- **Gauge invariance for a connected structure group**: a tensorial form is fixed by all gauge
transformations if and only if its values lie in the centre of the Lie algebra. -/
theorem forall_gaugePullback_eq_self_iff_forall_apply_mem_center [PreconnectedSpace G] :
    (∀ u : gaugeGroup G P IB IG, gaugePullback u η = η) ↔
      ∀ x v, (η.val.val x v : GroupLieAlgebra IG G) ∈
        LieAlgebra.center ℝ (GroupLieAlgebra IG G) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  exact ⟨apply_mem_center_of_forall_gaugePullback_eq_self, fun h ↦
    gaugePullback_eq_self_of_forall_adjointContinuousLinearMap_eq fun g x v ↦
      Lie.adjointContinuousLinearMap_apply_eq_self_of_mem_center g (h x v)⟩

end TauCeti.PrincipalBundle
