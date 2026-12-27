/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# Internal Hom and derived completeness on a point

On a one-object site with only the identity arrow, a section of the internal Hom
is a linear map on sections. Evaluation intertwines the telescope of the internal
Hom with the target telescope at each source element. In particular, if the target
module is derived complete, so is the internal Hom for any source.
-/

public section

open CategoryTheory MonoidalClosed Opposite
open TauCeti
open TauCeti.SheafOfModules (ringCatSheaf)

namespace SheafOfModules

universe u

variable {C : Type u} [SmallCategory C] [Subsingleton C] [Quiver.IsThin C]
  {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}} (M N : SheafOfModules.{u} (ringCatSheaf R)) (U : C)

/-- The slice of a point site has just the identity object. -/
private lemma over_eq (Y : (Over U)ᵒᵖ) : Y = op (Over.mk (𝟙 U)) := by
  obtain ⟨⟨V, W, g⟩⟩ := Y
  have h : V = U := Subsingleton.elim _ _
  subst V
  have hW : W = ⟨PUnit.unit⟩ := Subsingleton.elim _ _
  subst W
  have hg : g = 𝟙 U := Subsingleton.elim _ _
  subst g
  rfl

/-- On the point site a section of the internal Hom acts by a linear map on sections. -/
noncomputable def ihomPointLinearEquiv :
    ((ihom M).obj N).val.obj (op U) ≃ₗ[R.obj.obj (op U)]
      (M.val.obj (op U) →ₗ[R.obj.obj (op U)] N.val.obj (op U)) := by
  let e := M.ihomObjEquiv N U
  let a := op (Over.mk (𝟙 U))
  let p : ((ihom M).obj N).val.obj (op U) →ₗ[R.obj.obj (op U)]
      (M.val.obj (op U) →ₗ[R.obj.obj (op U)] N.val.obj (op U)) :=
    { toFun := fun s ↦ ((e s).val.app a).hom
      map_add' := fun s t ↦ LinearMap.ext fun m ↦ M.ihomObjEquiv_add_app N U s t (𝟙 U) m
      map_smul' := fun r s ↦ LinearMap.ext fun m ↦ by
        have h := M.ihomObjEquiv_smul_app N U r s (𝟙 U) m
        rw [op_id, R.obj.map_id] at h
        exact h }
  refine LinearEquiv.ofBijective p ⟨?_, ?_⟩
  · intro s t h
    apply e.injective
    ext Y m
    have hY := over_eq U Y
    subst Y
    exact LinearMap.congr_fun h m
  · intro f
    let g : M.over U ⟶ N.over U := ⟨{
      app := fun Y ↦ by
        have hY := over_eq U Y
        subst Y
        exact ModuleCat.ofHom (R := R.obj.obj (op U)) f
      naturality := by
        intro X Y k
        have h : X = Y := (over_eq U X).trans (over_eq U Y).symm
        subst Y
        have hk : k = 𝟙 X := by
          apply Quiver.Hom.unop_inj
          exact Over.OverMorphism.ext (Subsingleton.elim _ _)
        subst k
        rw [(M.over U).val.map_id, (N.over U).val.map_id]
        ext x
        rfl }⟩
    refine ⟨e.symm g, ?_⟩
    refine (congrArg (fun h : M.over U ⟶ N.over U ↦ (h.val.app a).hom)
      (e.apply_symm_apply g)).trans ?_
    dsimp only [g, a]
    rfl

/-- The comparison evaluates the slice morphism at the identity arrow. -/
-- `ihom_obj` rewrites the section type on the left before this formula can apply.
lemma ihomPointLinearEquiv_apply (s : ((ihom M).obj N).val.obj (op U))
    (m : M.val.obj (op U)) :
    M.ihomPointLinearEquiv N U s m =
      (M.ihomObjEquiv N U s).val.app (op (Over.mk (𝟙 U))) m := (rfl)

/-- Evaluating the telescope of a sequence of internal-Hom sections gives the
target telescope of the sequence of values. -/
lemma telescope_ihomPointLinearEquiv (f : R.obj.obj (op U))
    (s : ℕ → ((ihom M).obj N).val.obj (op U)) (m : M.val.obj (op U)) (n : ℕ) :
    M.ihomPointLinearEquiv N U (telescope _ f s n) m =
      telescope (N.val.obj (op U)) f (fun k ↦ M.ihomPointLinearEquiv N U (s k) m) n := by
  simp only [telescope_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]

/-- On a point, derived completeness of the target suffices for derived completeness
of the internal Hom, with no condition on the source. -/
lemma isDerivedComplete_ihom_of_point {I : Ideal (R.obj.obj (op U))}
    (h : IsDerivedComplete I (N.val.obj (op U))) :
    IsDerivedComplete I (((ihom M).obj N).val.obj (op U)) :=
  h.linearMap.of_linearEquiv (M.ihomPointLinearEquiv N U).symm

end SheafOfModules
