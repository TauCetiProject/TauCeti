/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.RepresentationTheory.Stabilizer

/-!
# The dual of the Lie algebra as a module for the coadjoint action

A real Lie group `G` modelled on `E` acts on the continuous dual `𝔤* = E →L[ℝ] ℝ` of its Lie
algebra by the coadjoint action `Ad*_g a = a ∘ Ad_{g⁻¹}`, where `Ad_g` is the adjoint action
(`TauCeti.Lie.adjointContinuousLinearMap`). This file packages that action as an instance on the
type synonym `TauCeti.Lie.CoadjointModule I G` of `E →L[ℝ] ℝ`, so that `𝔤*` can be used as a
smooth `G`-manifold, for instance as the base of the action groupoid `G ⋉ 𝔤*`. The synonym keeps
the action off `E →L[ℝ] ℝ`, which is also the cotangent fibre of the model space, on which other
groups act in other ways. It is the dual counterpart of `TauCeti.Lie.AdjointModule`.

The synonym carries the normed space structure of `E →L[ℝ] ℝ`, and the continuous linear
equivalence `TauCeti.Lie.CoadjointModule.of` identifies the two. If the model `E` is
finite-dimensional, `TauCeti.Lie.CoadjointModule.dualEquiv` identifies the synonym with the
algebraic dual of the Lie algebra `GroupLieAlgebra I G`. The action is a smooth linear action:

* `(g • a) X = a (Ad_{g⁻¹} X)` (`TauCeti.Lie.CoadjointModule.of_symm_smul_apply`);
* it is the coadjoint representation `TauCeti.Lie.coadjointRepresentation` on the algebraic dual
  (`TauCeti.Lie.CoadjointModule.coe_of_symm_smul`, `TauCeti.Lie.CoadjointModule.dualEquiv_smul`);
* it has the stabilizers of the coadjoint representation
  (`TauCeti.Lie.CoadjointModule.stabilizer_eq_stabilizer_coadjointRepresentation`);
* the action is jointly smooth (`TauCeti.Lie.CoadjointModule.instContMDiffSMul`).

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, American
  Mathematical Society, 2004, Section 1.2.
-/

public section

noncomputable section

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable (I G) in
/-- The continuous dual `E →L[ℝ] ℝ` of the Lie algebra of `G`, regarded as a `G`-module through
the coadjoint action `g • a = a ∘ Ad_{g⁻¹}` (`TauCeti.Lie.CoadjointModule.of_symm_smul_apply`).
This is a type synonym of the continuous dual of `GroupLieAlgebra I G`, which is `E →L[ℝ] ℝ` by
definition; the identification is `TauCeti.Lie.CoadjointModule.of`. -/
@[expose]
def CoadjointModule : Type _ :=
  -- The body is exposed so that importing modules can transport smooth structures through the
  -- identification `of` with `E →L[ℝ] ℝ`, for instance as a diffeomorphism.
  GroupLieAlgebra I G →L[ℝ] ℝ

namespace CoadjointModule

/-! ### The normed space structure -/

/-- The norm of the coadjoint module is the operator norm of `E →L[ℝ] ℝ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (CoadjointModule I G) :=
  inferInstanceAs (NormedAddCommGroup (E →L[ℝ] ℝ))

instance instNormedSpace : NormedSpace ℝ (CoadjointModule I G) :=
  inferInstanceAs (NormedSpace ℝ (E →L[ℝ] ℝ))

instance instFiniteDimensional [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (CoadjointModule I G) :=
  inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] ℝ))

/-- The identification of the continuous dual of the Lie algebra of `G` with its coadjoint
module. -/
def of : (E →L[ℝ] ℝ) ≃L[ℝ] CoadjointModule I G :=
  -- The coadjoint module is a type synonym of the dual, with the same linear structure.
  ContinuousLinearEquiv.refl ℝ (E →L[ℝ] ℝ)

variable (I G) in
/-- The coadjoint module as the algebraic dual of the Lie algebra of `G`, for a finite-dimensional
model. -/
def dualEquiv [FiniteDimensional ℝ E] :
    CoadjointModule I G ≃ₗ[ℝ] Module.Dual ℝ (GroupLieAlgebra I G) :=
  (of (I := I) (G := G)).symm.toLinearEquiv ≪≫ₗ
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).symm

/-- An element of the coadjoint module, read in the algebraic dual, is its underlying linear
map. -/
theorem dualEquiv_eq_coe [FiniteDimensional ℝ E] (a : CoadjointModule I G) :
    dualEquiv I G a = ((of.symm a : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) := by
  rw [dualEquiv]
  exact (LinearEquiv.trans_apply a).trans
    (congrFun LinearMap.coe_toContinuousLinearMap_symm (of.symm a))

/-- An element of the coadjoint module, read in the algebraic dual, has the same values. -/
@[simp]
theorem dualEquiv_apply [FiniteDimensional ℝ E] (a : CoadjointModule I G)
    (ξ : GroupLieAlgebra I G) : dualEquiv I G a ξ = of.symm a ξ :=
  -- The Lie algebra is the model space `E` by definition, so the values are compared on `E`.
  DFunLike.congr_fun (dualEquiv_eq_coe a) ξ

variable [LieGroup I ∞ G]

/-! ### The coadjoint action -/

/-- The adjoint action `Ad_g`, as an operator on the model space `E`, which is the Lie algebra
`GroupLieAlgebra I G` by definition. Composing with it keeps every map between normed spaces,
which `GroupLieAlgebra I G` is not as a type. -/
private def adjointModel (g : G) : E →L[ℝ] E :=
  adjointContinuousLinearMap (I := I) g

/-- The coadjoint action of `G` on the dual of its Lie algebra, `g • a = a ∘ Ad_{g⁻¹}`. -/
instance instSMul : SMul G (CoadjointModule I G) where
  smul g a := of (of.symm a ∘L adjointContinuousLinearMap (I := I) g⁻¹)

private theorem smul_of (g : G) (a : E →L[ℝ] ℝ) :
    g • (of a : CoadjointModule I G) = of (a ∘L adjointModel (I := I) g⁻¹) := by
  -- Unfold the action, which is defined by transporting `a ↦ a ∘ Ad_{g⁻¹}` through `of`.
  change of (of.symm (of a) ∘L adjointModel (I := I) g⁻¹) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- **The coadjoint action.** The translate `g • a` takes the value `a (Ad_{g⁻¹} X)` at `X`. -/
@[simp]
theorem of_symm_smul_apply (g : G) (a : CoadjointModule I G) (X : E) :
    of.symm (g • a) X = of.symm a (adjointContinuousLinearMap (I := I) g⁻¹ X) :=
  (rfl)

/-- The action on the coadjoint module is the coadjoint representation of `G` on the algebraic
dual of its Lie algebra. -/
theorem coe_of_symm_smul (g : G) (a : CoadjointModule I G) :
    ((of.symm (g • a) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) =
      coadjointRepresentation ℝ I G g ((of.symm a : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) := by
  ext X
  exact (of_symm_smul_apply g a X).trans (coadjointRepresentation_apply g _ X).symm

/-- The identification of the coadjoint module with the algebraic dual carries the action to the
coadjoint representation. -/
theorem dualEquiv_smul [FiniteDimensional ℝ E] (g : G) (a : CoadjointModule I G) :
    dualEquiv I G (g • a) = coadjointRepresentation ℝ I G g (dualEquiv I G a) := by
  rw [dualEquiv_eq_coe, dualEquiv_eq_coe, coe_of_symm_smul]

/-- The coadjoint action is a linear action of `G` on the dual of its Lie algebra. -/
instance instDistribMulAction : DistribMulAction G (CoadjointModule I G) where
  one_smul a := by
    obtain ⟨a, rfl⟩ := of.surjective a
    have h₁ : adjointModel (I := I) (1 : G) = ContinuousLinearMap.id ℝ E :=
      adjointContinuousLinearMap_one
    rw [smul_of, inv_one, h₁, ContinuousLinearMap.comp_id]
  mul_smul g h a := by
    obtain ⟨a, rfl⟩ := of.surjective a
    have hmul : adjointModel (I := I) (h⁻¹ * g⁻¹) =
        (adjointModel (I := I) h⁻¹).comp (adjointModel (I := I) g⁻¹) :=
      adjointContinuousLinearMap_mul h⁻¹ g⁻¹
    rw [smul_of, smul_of, smul_of, mul_inv_rev, hmul, ContinuousLinearMap.comp_assoc]
  smul_zero g := by
    rw [← map_zero (of (I := I) (G := G)), smul_of, ContinuousLinearMap.zero_comp]
  smul_add g a b := by
    obtain ⟨a, rfl⟩ := of.surjective a
    obtain ⟨b, rfl⟩ := of.surjective b
    rw [← map_add, smul_of, smul_of, smul_of, ContinuousLinearMap.add_comp, map_add]

instance instSMulCommClass : SMulCommClass G ℝ (CoadjointModule I G) where
  smul_comm g c a := by
    obtain ⟨a, rfl⟩ := of.surjective a
    rw [← map_smul, smul_of, smul_of, ContinuousLinearMap.smul_comp, map_smul]

/-- The coadjoint action is jointly smooth. -/
instance instContMDiffSMul :
    ContMDiffSMul I 𝓘(ℝ, CoadjointModule I G) ∞ G (CoadjointModule I G) where
  contMDiff_smul := by
    -- In the model space, the action composes with the smoothly varying operator `Ad_{g⁻¹}`.
    have hAd : ContMDiff I 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun g : G ↦ show E →L[ℝ] E from adjointContinuousLinearMap (I := I) g⁻¹) :=
      contMDiff_adjointContinuousLinearMap.comp (contMDiff_inv I ∞)
    have h := (of (I := I) (G := G)).contDiff.contMDiff.comp
      (((of (I := I) (G := G)).symm.contDiff.contMDiff.comp contMDiff_snd).clm_comp
        (hAd.comp contMDiff_fst))
    -- Both sides are `a ∘ Ad_{g⁻¹}`, read through the type synonym and the Lie algebra, which is
    -- the model space `E` by definition.
    exact h.congr fun _ ↦ rfl

instance instContinuousSMul : ContinuousSMul G (CoadjointModule I G) :=
  ContMDiffSMul.continuousSMul (I := I) (I' := 𝓘(ℝ, CoadjointModule I G)) ∞

/-- **The stabilizers of the two coadjoint actions agree.** The stabilizer of `a` for the action
on the coadjoint module is the stabilizer of the corresponding functional for the coadjoint
representation on the algebraic dual. -/
theorem stabilizer_eq_stabilizer_coadjointRepresentation (a : CoadjointModule I G) :
    MulAction.stabilizer G a =
      (coadjointRepresentation ℝ I G).stabilizer ((of.symm a : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) := by
  ext g
  -- The functional `of.symm a`, read in `E →ₗ[ℝ] ℝ`, is an element of the algebraic dual only
  -- after unfolding `Module.Dual`, which `rw` does not do, so the two memberships are compared
  -- through `coe_of_symm_smul` as terms.
  refine MulAction.mem_stabilizer_iff.trans ⟨fun h ↦ (coe_of_symm_smul g a).symm.trans ?_,
    fun h ↦ of.symm.injective (ContinuousLinearMap.coe_injective ((coe_of_symm_smul g a).trans h))⟩
  rw [h]

end CoadjointModule

end TauCeti.Lie
