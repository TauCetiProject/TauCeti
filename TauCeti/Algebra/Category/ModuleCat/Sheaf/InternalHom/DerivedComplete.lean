/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism

/-!
# Derived completeness of internal Hom sections

For an arrow into `U`, evaluation of an internal Hom section on the slice
intertwines the telescope with the telescope for the restricted scalar.
If the target sections on every object over `U` are derived complete for
the extended ideal, the internal Hom sections over `U` are derived complete.
The source is arbitrary.
-/

public section

open CategoryTheory MonoidalClosed Opposite
open TauCeti
open TauCeti.SheafOfModules (ringCatSheaf)

namespace SheafOfModules

universe u

variable {C : Type u} [SmallCategory C]
  {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}} (M N : SheafOfModules.{u} (ringCatSheaf R)) (U : C)

/-- Evaluation at a section over a slice object carries the telescope to the
telescope for the scalar restricted along the structure arrow. -/
lemma ihomObjEquiv_telescope_apply (f : R.obj.obj (op U))
    (s : ℕ → ((ihom M).obj N).val.obj (op U)) {V : C} (g : V ⟶ U)
    (m : M.val.obj (op V)) (n : ℕ) :
    (M.ihomObjEquiv N U (telescope _ f s n)).val.app (op (Over.mk g)) m =
      telescope (N.val.obj (op V)) (R.obj.map g.op f)
        (fun k ↦ (M.ihomObjEquiv N U (s k)).val.app (op (Over.mk g)) m) n := by
  let e : ((ihom M).obj N).val.obj (op U) →ₛₗ[(R.obj.map g.op).hom] N.val.obj (op V) :=
    { toFun := fun t ↦ (M.ihomObjEquiv N U t).val.app (op (Over.mk g)) m
      map_add' := fun t t' ↦ M.ihomObjEquiv_add_app N U t t' g m
      map_smul' := fun r t ↦ M.ihomObjEquiv_smul_app N U r t g m }
  change e (telescope _ f s n) = telescope _ (R.obj.map g.op f) (fun k ↦ e (s k)) n
  rw [telescope_apply, telescope_apply, map_sub, e.map_smulₛₗ]

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A telescope solution on each slice object is natural. Both ways of restricting
a solution solve the same equation, whose solution is unique in the target. -/
private lemma solution_naturality (f : R.obj.obj (op U))
    (s : ℕ → (M.over U ⟶ N.over U))
    (z : ∀ X : (Over U)ᵒᵖ, ℕ → M.val.obj (op X.unop.left) →ₗ[R.obj.obj (op X.unop.left)]
      N.val.obj (op X.unop.left))
    (hz : ∀ (X : (Over U)ᵒᵖ) (m : M.val.obj (op X.unop.left)) (n : ℕ),
      telescope (N.val.obj (op X.unop.left)) (R.obj.map X.unop.hom.op f)
        (fun k ↦ z X k m) n = (s n).val.app X m)
    {X Y : (Over U)ᵒᵖ} (a : X ⟶ Y)
    (hi : Function.Injective (telescope (N.val.obj (op Y.unop.left))
      (R.obj.map Y.unop.hom.op f))) (m : M.val.obj (op X.unop.left)) (n : ℕ) :
    z Y n (M.val.map a.unop.left.op m) = N.val.map a.unop.left.op (z X n m) := by
  let ρ : N.val.obj (op X.unop.left) →ₛₗ[(R.obj.map a.unop.left.op).hom]
      N.val.obj (op Y.unop.left) := N.val.restrictₛₗ a.unop.left.op
  have hf : (R.obj.map a.unop.left.op).hom (R.obj.map X.unop.hom.op f) =
      R.obj.map Y.unop.hom.op f := by
    rw [← Over.w a.unop, op_comp, R.obj.map_comp, CommRingCat.comp_apply]
  refine congrFun (@hi (fun k ↦ z Y k (M.val.map a.unop.left.op m))
    (fun k ↦ ρ (z X k m)) (funext fun k ↦ ?_)) n
  refine (hz Y _ k).trans ((PresheafOfModules.naturality_apply (s k).val a m).trans ?_)
  -- Restriction in N.over U along a is restriction in N along a.unop.left by definition.
  -- The slice wrapper hides the pushforward map, so pushforward_obj_map_apply does
  -- not match directly. Use change to expose the semilinear restriction ρ.
  change ρ ((s k).val.app X m) = _
  rw [← hz X m k, telescope_apply, map_sub, ρ.map_smulₛₗ, hf, telescope_apply]

/-- If the target sections over each arrow into `U` are derived complete for
the extended ideal, sections of the internal Hom over `U` are derived complete
for the original ideal, with no completeness hypothesis on the source. -/
lemma isDerivedComplete_ihom {I : Ideal (R.obj.obj (op U))}
    (h : ∀ {V : C} (g : V ⟶ U),
      IsDerivedComplete (I.map (R.obj.map g.op).hom) (N.val.obj (op V))) :
    IsDerivedComplete I (((ihom M).obj N).val.obj (op U)) := by
  refine isDerivedComplete_iff.mpr fun f hf ↦ ?_
  have hb (X : (Over U)ᵒᵖ) := (h X.unop.hom).bijective
    (Ideal.mem_map_of_mem (R.obj.map X.unop.hom.op).hom hf)
  constructor
  · intro s t hst
    funext n
    apply (M.ihomObjEquiv N U).injective
    ext X m
    have hi := (hb X).injective
    refine congrFun (@hi (fun k ↦ (M.ihomObjEquiv N U (s k)).val.app X m)
      (fun k ↦ (M.ihomObjEquiv N U (t k)).val.app X m) (funext fun k ↦ ?_)) n
    exact (M.ihomObjEquiv_telescope_apply N U f s X.unop.hom m k).symm.trans
      ((congrArg (fun y ↦ (M.ihomObjEquiv N U y).val.app X m) (congrFun hst k)).trans
        (M.ihomObjEquiv_telescope_apply N U f t X.unop.hom m k))
  · intro s
    let p := fun k ↦ M.ihomObjEquiv N U (s k)
    choose z hz using fun X : (Over U)ᵒᵖ ↦
      ((h X.unop.hom).linearMap (N := M.val.obj (op X.unop.left)) |>.bijective
        (Ideal.mem_map_of_mem (R.obj.map X.unop.hom.op).hom hf)).surjective
          (fun k ↦ ((p k).val.app X).hom)
    have he (X : (Over U)ᵒᵖ) (m : M.val.obj (op X.unop.left)) (n : ℕ) :
        telescope (N.val.obj (op X.unop.left)) (R.obj.map X.unop.hom.op f)
          (fun k ↦ z X k m) n = (p n).val.app X m :=
      (telescope_apply_compLeft (R.obj.map X.unop.hom.op f) (LinearMap.applyₗ m)
        (z X) n).trans (LinearMap.congr_fun (congrFun (hz X) n) m)
    let q (n : ℕ) : M.over U ⟶ N.over U := ⟨{
      app := fun X ↦ by
        -- At X, the sections and scalars of M.over U are those of M at X.unop.left
        -- by definition. The let fixes the original commutative ring for elaboration.
        let component := ModuleCat.ofHom (R := R.obj.obj (op X.unop.left)) (z X n)
        exact component
      naturality := by
        intro X Y a
        ext m
        -- The slice map along a restricts along a.unop.left by definition.
        -- The component above evaluates to z on these sections.
        exact solution_naturality M N U f p z he a (hb Y).injective m n }⟩
    -- The component of q is the linear map z on the original sections.
    have hq (n : ℕ) (X : (Over U)ᵒᵖ) (m : M.val.obj (op X.unop.left)) :
        (q n).val.app X m = z X n m := rfl
    refine ⟨fun n ↦ (M.ihomObjEquiv N U).symm (q n), funext fun n ↦ ?_⟩
    apply (M.ihomObjEquiv N U).injective
    ext X m
    refine (M.ihomObjEquiv_telescope_apply N U f
      (fun k ↦ (M.ihomObjEquiv N U).symm (q k)) X.unop.hom m n).trans ?_
    simp only [Equiv.apply_symm_apply]
    have hseq : (fun k ↦ (q k).val.app X m) = fun k ↦ z X k m :=
      funext fun k ↦ hq k X m
    rw [hseq]
    exact he X m n

end SheafOfModules
