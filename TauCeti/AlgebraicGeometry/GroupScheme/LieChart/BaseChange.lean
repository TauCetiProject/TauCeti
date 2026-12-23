/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.LieChart
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Base change of Lie charts

Let `A` be an abelian scheme over `S` with an action `ρ` of a ring `O` on its commutative group
scheme, and `(U, z, m)` a Lie chart of `A` over a point `s : Spec B ⟶ S`
(`TauCeti.GroupScheme.IsLieChart`). Then the preimage of `U` in the base change `A ×_S Spec B`, with
the pulled-back coordinates and the same matrices, is a Lie chart of the base change, with the
action `(A.endBaseChange s).comp ρ`, over the identity of `Spec B`, and so over every point
`Spec.map φ` of `Spec B` with the matrices `φ (m a)`.

Points of the base change over `Spec C ⟶ Spec B` are points of `A` over `Spec C ⟶ S`
(`TauCeti.GroupScheme.baseChangePointMulEquiv`), compatibly with the group law, the action and the
values of the coordinates; étale coordinates pull back by the lifting criterion
`AlgebraicGeometry.Scheme.Hom.isEtaleCoordinates_iff_existsUnique_lift`.

This is how a Lie chart of a theta family over a point `x : Spec B ⟶ S` (6.1 of the roadmap
chapter AbelianSchemesWithThetaStructures) becomes a Lie chart of the abelian scheme of the object
`x`, on which a uniformization of that object is read in 6.3.

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates.baseChange`: étale coordinates pull back to
  étale coordinates on a base change.
* `TauCeti.GroupScheme.IsLieChart.baseChange`: a Lie chart over `s` gives a Lie chart of the base
  change along `s` over the identity.
* `TauCeti.GroupScheme.IsLieChart.baseChange_specMap`: the same over `Spec.map φ`, with the
  matrices `φ (m a)`.

## Provenance

Written for AbelianSchemesWithThetaStructures 6.3; the proof of `New.Variety.exists_torusModel` in
`src/Lib/Shimura/Uniformisation/ModelExists.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean) reads the Lie chart on the object directly.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **Base change of étale coordinates.** Étale coordinates `z` on an open `U` of `X` over `S`
pull back to étale coordinates on the preimage of `U` in `X ×_S T`, over `T`. -/
theorem IsEtaleCoordinates.baseChange {X S T : Scheme.{u}} {n : Type u} {f : X ⟶ S}
    {U : X.Opens} {z : n → Γ(X, U)} (hz : f.IsEtaleCoordinates U z) (s : T ⟶ S) :
    (pullback.snd f s).IsEtaleCoordinates (pullback.fst f s ⁻¹ᵁ U)
      fun i ↦ (pullback.fst f s).app U (z i) := by
  refine (isEtaleCoordinates_iff_existsUnique_lift _ _ _).2 ?_
  intro C C' ψ hψ hker y' t ht hy' c hc
  have hc' (i : n) : ψ (c i) = (y' ≫ pullback.fst f s).sectionValue (z i) := by
    rw [hc, sectionValue_comp]
  have ht' : (y' ≫ pullback.fst f s) ≫ f = Spec.map ψ ≫ t ≫ s := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ht, Category.assoc]
  obtain ⟨y, ⟨hy₁, hy₂, hy₃⟩, hu⟩ := hz.existsUnique_lift ψ hψ hker (y' ≫ pullback.fst f s)
    (t ≫ s) ht' (by rw [comp_preimage]; exact hy') c hc'
  refine ⟨pullback.lift y t hy₂, ⟨?_, pullback.lift_snd _ _ _, fun i ↦ ?_⟩, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hy₁]
    · rw [Category.assoc, pullback.lift_snd, ht]
  · rw [← sectionValue_comp, pullback.lift_fst, hy₃]
  · rintro w ⟨hw₁, hw₂, hw₃⟩
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst]
      refine hu (w ≫ pullback.fst f s) ⟨by rw [reassoc_of% hw₁], ?_, fun i ↦ ?_⟩
      · rw [Category.assoc, pullback.condition, ← Category.assoc, hw₂]
      · rw [sectionValue_comp]
        exact hw₃ i
    · rw [pullback.lift_snd, hw₂]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}} {B : CommRingCat.{u}} {O : Type*} [Semiring O] {n : Type u}
  [Fintype n] (A : AbelianScheme S) [IsCommMonObj A.toOver]
  {ρ : O →+* End (CommGrp.mk A.toOver)} {s : Spec B ⟶ S} {U : A.toOver.left.Opens}
  {z : n → Γ(A.toOver.left, U)} {m : O → Matrix n n B}

/-- The first projection of a base change, typed on the base change. -/
private noncomputable abbrev fst (s : Spec B ⟶ S) :
    (A.baseChange s).toOver.left ⟶ A.toOver.left :=
  pullback.fst A.toOver.hom s

/-- The point of `A` over `t ≫ s` attached to a point of the base change over `t`. -/
private noncomputable abbrev pt {C : CommRingCat.{u}} (s : Spec B ⟶ S) (t : Spec C ⟶ Spec B) :
    (Over.mk t ⟶ (A.baseChange s).toOver) ≃* (Over.mk (t ≫ s) ⟶ A.toOver) :=
  baseChangePointMulEquiv s (Grp.mk A.toOver) (Over.mk t)

omit [IsCommMonObj A.toOver] in
private theorem pt_left {C : CommRingCat.{u}} (t : Spec C ⟶ Spec B)
    (y : Over.mk t ⟶ (A.baseChange s).toOver) : (pt A s t y).left = y.left ≫ fst A s :=
  baseChangePointMulEquiv_apply_left s (Grp.mk A.toOver) (Over.mk t) y

private theorem one_left_fst {C : CommRingCat.{u}} (t : Spec C ⟶ Spec B) :
    (1 : Over.mk t ⟶ (A.baseChange s).toOver).left ≫ fst A s =
      (1 : Over.mk (t ≫ s) ⟶ A.toOver).left :=
  (pt_left A t 1).symm.trans (congrArg Over.Hom.left (pt A s t).map_one)

omit [Fintype n] in
private theorem unitCoordinates_pt {C : CommRingCat.{u}} (t : Spec C ⟶ Spec B)
    (y : Over.mk t ⟶ (A.baseChange s).toOver) :
    unitCoordinates (fun i ↦ (fst A s).app U (z i)) y = unitCoordinates z (pt A s t y) := by
  funext i
  refine (unitCoordinates_apply _ y i).trans
    (Eq.trans ?_ (unitCoordinates_apply z (pt A s t y) i).symm)
  rw [pt_left, Scheme.Hom.sectionValue_comp, ← one_left_fst, Scheme.Hom.sectionValue_comp]

private theorem pt_mem_infinitesimalPoints {C C' : CommRingCat.{u}} (ψ : C ⟶ C')
    (t : Spec C ⟶ Spec B) {y : Over.mk t ⟶ (A.baseChange s).toOver}
    (hy : y ∈ infinitesimalPoints ((A.baseChange s).toOver) (Spec.map ψ) t) :
    pt A s t y ∈ infinitesimalPoints A.toOver (Spec.map ψ) (t ≫ s) := by
  refine mem_infinitesimalPoints_iff_left.2 ?_
  refine (congrArg (Spec.map ψ ≫ ·) (pt_left A t y)).trans ?_
  rw [reassoc_of% (mem_infinitesimalPoints_iff_left.1 hy), one_left_fst]

private theorem pt_comp_asHom {C : CommRingCat.{u}} (t : Spec C ⟶ Spec B)
    (y : Over.mk t ⟶ (A.baseChange s).toOver) (a : O) :
    pt A s t (y ≫ ((A.endBaseChange s).comp ρ a).asHom.hom.hom.hom) =
      pt A s t y ≫ (ρ a).asHom.hom.hom.hom := by
  have hfst : ((A.endBaseChange s).comp ρ a).asHom.hom.hom.hom.left ≫ fst A s =
      fst A s ≫ (ρ a).asHom.hom.hom.hom.left :=
    (congrArg (fun k ↦ Over.Hom.left k ≫ fst A s)
      (AbelianScheme.endBaseChange_apply_asHom_hom_hom_hom A s (ρ a))).trans
      (pullback.lift_fst _ _ _)
  ext1
  calc (pt A s t (y ≫ ((A.endBaseChange s).comp ρ a).asHom.hom.hom.hom)).left
      = y.left ≫ ((A.endBaseChange s).comp ρ a).asHom.hom.hom.hom.left ≫ fst A s :=
        (pt_left A t _).trans (Category.assoc _ _ _)
    _ = y.left ≫ fst A s ≫ (ρ a).asHom.hom.hom.hom.left := congrArg (y.left ≫ ·) hfst
    _ = (pt A s t y ≫ (ρ a).asHom.hom.hom.hom).left := by
        rw [Over.comp_left, pt_left, Category.assoc]

/-- **Base change of Lie charts.** A Lie chart `(U, z, m)` of `A` over `s : Spec B ⟶ S` gives a
Lie chart of `A ×_S Spec B` over the identity of `Spec B`, on the preimage of `U` under the first
projection, with the pulled-back coordinates and the same matrices. -/
theorem IsLieChart.baseChange (h : IsLieChart A.toOver ρ s U z m) :
    IsLieChart ((A.baseChange s).toOver) ((A.endBaseChange s).comp ρ) (𝟙 _)
      (pullback.fst A.toOver.hom s ⁻¹ᵁ U) (fun i ↦ (pullback.fst A.toOver.hom s).app U (z i))
      m := by
  change IsLieChart ((A.baseChange s).toOver) ((A.endBaseChange s).comp ρ) (𝟙 _)
    (fst A s ⁻¹ᵁ U) (fun i ↦ (fst A s).app U (z i)) m
  refine
    { isEtaleCoordinates := h.isEtaleCoordinates.baseChange s
      preimage_one_eq_top := fun C φ ↦ ?_
      unitCoordinates_mul := fun C C' φ ψ hψ hker y hy x hx ↦ ?_
      unitCoordinates_comp_asHom := fun C C' φ ψ hψ hker y hy a ↦ ?_ }
  · -- the unit point, over `(Spec.map φ ≫ 𝟙) ≫ s = Spec.map φ ≫ s`
    have key : ∀ t : Spec C ⟶ S, t = Spec.map φ ≫ s →
        (1 : Over.mk t ⟶ A.toOver).left ⁻¹ᵁ U = ⊤ := by
      rintro t rfl
      exact h.preimage_one_eq_top φ
    rw [← Scheme.Hom.comp_preimage, one_left_fst]
    exact key _ (by rw [Category.comp_id])
  · -- additivity
    have key : ∀ t : Spec C ⟶ S, t = Spec.map φ ≫ s →
        ∀ y ∈ infinitesimalPoints A.toOver (Spec.map ψ) t,
          ∀ x ∈ infinitesimalPoints A.toOver (Spec.map ψ) t,
            unitCoordinates z (y * x) = unitCoordinates z y + unitCoordinates z x := by
      rintro t rfl
      exact h.unitCoordinates_mul φ ψ hψ hker
    rw [unitCoordinates_pt, unitCoordinates_pt, unitCoordinates_pt, map_mul]
    exact key _ (by rw [Category.comp_id]) _ (pt_mem_infinitesimalPoints A ψ _ hy) _
      (pt_mem_infinitesimalPoints A ψ _ hx)
  · -- the action
    have key : ∀ t : Spec C ⟶ S, t = Spec.map φ ≫ s →
        ∀ y ∈ infinitesimalPoints A.toOver (Spec.map ψ) t,
          unitCoordinates z (y ≫ (ρ a).asHom.hom.hom.hom) =
            (m a).map φ *ᵥ unitCoordinates z y := by
      rintro t rfl
      exact fun y hy ↦ h.unitCoordinates_comp_asHom φ ψ hψ hker y hy a
    rw [unitCoordinates_pt, unitCoordinates_pt, pt_comp_asHom]
    exact key _ (by rw [Category.comp_id]) _ (pt_mem_infinitesimalPoints A ψ _ hy)

/-- **Base change of Lie charts, at a point of the base.** A Lie chart `(U, z, m)` of `A` over
`s : Spec B ⟶ S` gives a Lie chart of `A ×_S Spec B` over `Spec.map φ`, for `φ : B ⟶ C`, with the
pulled-back coordinates and the matrices `φ (m a)`. -/
theorem IsLieChart.baseChange_specMap (h : IsLieChart A.toOver ρ s U z m) {C : CommRingCat.{u}}
    (φ : B ⟶ C) :
    IsLieChart ((A.baseChange s).toOver) ((A.endBaseChange s).comp ρ) (Spec.map φ)
      (pullback.fst A.toOver.hom s ⁻¹ᵁ U) (fun i ↦ (pullback.fst A.toOver.hom s).app U (z i))
      fun a ↦ (m a).map φ := by
  have h' := (h.baseChange A).specMap_comp φ
  change IsLieChart ((A.baseChange s).toOver) ((A.endBaseChange s).comp ρ) (Spec.map φ ≫ 𝟙 _)
    (fst A s ⁻¹ᵁ U) (fun i ↦ (fst A s).app U (z i)) (fun a ↦ (m a).map φ) at h'
  rwa [Category.comp_id] at h'

end TauCeti.GroupScheme
