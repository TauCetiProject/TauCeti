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
The source is arbitrary. The proof applies to presheaves, and the comparison
with the presheaf internal Hom gives the sheaf result.
-/

public section

open CategoryTheory MonoidalClosed Opposite
open TauCeti
open TauCeti.SheafOfModules (ringCatSheaf)

namespace TauCeti.PresheafOfModules

open _root_.PresheafOfModules PresheafOfModulesOfCommRing

universe u

variable {C : Type u} [SmallCategory C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (M N : PresheafOfModulesOfCommRing.{u} R) (U : C)

/-- Evaluation of a slice morphism is additive in its internal Hom section. -/
theorem ihomObjEquiv_add_app (s t : ((ihom M).obj N).obj (op U)) {V : C} (g : V ⟶ U)
    (m : M.obj (op V)) :
    (ihomObjEquiv U M N (s + t)).app' (op (Over.mk g)) m =
      (ihomObjEquiv U M N s).app' (op (Over.mk g)) m +
        (ihomObjEquiv U M N t).app' (op (Over.mk g)) m := by
  simp only [ihomObjEquiv_apply_app]
  -- The evaluation map uses the original scalar ring under the presheaf wrapper.
  -- The tensor rewrite needs that definitional identification.
  erw [map_add, TensorProduct.tmul_add, map_add]
  rfl

/-- Scalar multiplication on sections becomes multiplication by the restricted scalar. -/
theorem ihomObjEquiv_smul_app (r : R.obj (op U)) (s : ((ihom M).obj N).obj (op U))
    {V : C} (g : V ⟶ U) (m : M.obj (op V)) :
    (ihomObjEquiv U M N (r • s)).app' (op (Over.mk g)) m =
      R.map g.op r • ((ihomObjEquiv U M N s).app' (op (Over.mk g)) m : N.obj (op V)) := by
  simp only [ihomObjEquiv_apply_app]
  let P : PresheafOfModulesOfCommRing.{u} R := (ihom M).obj N
  let e : P.obj (op V) →ₗ[R.obj (op V)] N.obj (op V) :=
    (((ihom.ev M).app N).app' (op V)).hom.comp
      (TensorProduct.mk (R.obj (op V)) (M.obj (op V)) (P.obj (op V)) m)
  exact (e.comp (P.restrictₛₗ g.op)).map_smulₛₗ r s

/-- Evaluation at a section over a slice object carries the telescope to the
telescope for the scalar restricted along the structure arrow. -/
lemma ihomObjEquiv_telescope_apply (f : R.obj (op U))
    (s : ℕ → ((ihom M).obj N).obj (op U)) {V : C} (g : V ⟶ U)
    (m : M.obj (op V)) (n : ℕ) :
    (ihomObjEquiv U M N (telescope _ f s n)).app' (op (Over.mk g)) m =
      telescope (N.obj (op V)) (R.map g.op f)
        (fun k ↦ (ihomObjEquiv U M N (s k)).app' (op (Over.mk g)) m) n := by
  let e : ((ihom M).obj N).obj (op U) →ₛₗ[(R.map g.op).hom] N.obj (op V) :=
    { toFun := fun t ↦ (ihomObjEquiv U M N t).app' (op (Over.mk g)) m
      map_add' := fun t t' ↦ ihomObjEquiv_add_app M N U t t' g m
      map_smul' := fun r t ↦ ihomObjEquiv_smul_app M N U r t g m }
  -- The semilinear map e evaluates at m by definition. Sections of the restriction of N
  -- at Over.mk g are sections of N at V. Rewriting does not unfold these slice carriers.
  change e (telescope _ f s n) = telescope _ (R.map g.op f) (fun k ↦ e (s k)) n
  rw [telescope_apply, telescope_apply, map_sub, e.map_smulₛₗ]

/-- A telescope solution on each slice object is natural. Both ways of restricting
a solution solve the same equation, whose solution is unique in the target. -/
private lemma solution_naturality (f : R.obj (op U))
    (s : ℕ → ((pushforward₀ (Over.forget U) R).obj M ⟶ (pushforward₀ (Over.forget U) R).obj N))
    (z : ∀ X : (Over U)ᵒᵖ, ℕ → M.obj (op X.unop.left) →ₗ[R.obj (op X.unop.left)]
      N.obj (op X.unop.left))
    (hz : ∀ (X : (Over U)ᵒᵖ) (m : M.obj (op X.unop.left)) (n : ℕ),
      telescope (N.obj (op X.unop.left)) (R.map X.unop.hom.op f)
        (fun k ↦ z X k m) n = (s n).app' X m)
    {X Y : (Over U)ᵒᵖ} (a : X ⟶ Y)
    (hi : Function.Injective (telescope (N.obj (op Y.unop.left))
      (R.map Y.unop.hom.op f))) (m : M.obj (op X.unop.left)) (n : ℕ) :
    z Y n (M.map a.unop.left.op m) = N.map a.unop.left.op (z X n m) := by
  let ρ : N.obj (op X.unop.left) →ₛₗ[(R.map a.unop.left.op).hom]
      N.obj (op Y.unop.left) := N.restrictₛₗ a.unop.left.op
  have hf : (R.map a.unop.left.op).hom (R.map X.unop.hom.op f) =
      R.map Y.unop.hom.op f := by
    rw [← Over.w a.unop, op_comp, R.map_comp, CommRingCat.comp_apply]
  refine congrFun (@hi (fun k ↦ z Y k (M.map a.unop.left.op m))
    (fun k ↦ ρ (z X k m)) (funext fun k ↦ ?_)) n
  refine (hz Y _ k).trans ((PresheafOfModulesOfCommRing.naturality_apply (s k) a m).trans ?_)
  -- The slice restriction along a is the map of N along a.unop.left by definition.
  -- The slice wrapper hides the pushforward map, so pushforward_obj_map_apply does
  -- not match directly. Use change to expose the semilinear restriction ρ.
  change ρ ((s k).app' X m) = _
  rw [← hz X m k, telescope_apply, map_sub, ρ.map_smulₛₗ, hf, telescope_apply]

/-- If the target sections over each arrow into `U` are derived complete for
the extended ideal, sections of the internal Hom over `U` are derived complete
for the original ideal, with no completeness hypothesis on the source. -/
lemma isDerivedComplete_ihom {I : Ideal (R.obj (op U))}
    (h : ∀ {V : C} (g : V ⟶ U),
      IsDerivedComplete (I.map (R.map g.op).hom) (N.obj (op V))) :
    IsDerivedComplete I (((ihom M).obj N).obj (op U)) := by
  refine isDerivedComplete_iff.mpr fun f hf ↦ ?_
  have hb (X : (Over U)ᵒᵖ) := (h X.unop.hom).bijective
    (Ideal.mem_map_of_mem (R.map X.unop.hom.op).hom hf)
  constructor
  · intro s t hst
    funext n
    apply (ihomObjEquiv U M N).injective
    ext X m
    have hi := (hb X).injective
    refine congrFun (@hi (fun k ↦ (ihomObjEquiv U M N (s k)).app' X m)
      (fun k ↦ (ihomObjEquiv U M N (t k)).app' X m) (funext fun k ↦ ?_)) n
    exact (ihomObjEquiv_telescope_apply M N U f s X.unop.hom m k).symm.trans
      ((congrArg (fun y ↦ (ihomObjEquiv U M N y).app' X m) (congrFun hst k)).trans
        (ihomObjEquiv_telescope_apply M N U f t X.unop.hom m k))
  · intro s
    let p := fun k ↦ ihomObjEquiv U M N (s k)
    choose z hz using fun X : (Over U)ᵒᵖ ↦
      ((h X.unop.hom).linearMap (N := M.obj (op X.unop.left)) |>.bijective
        (Ideal.mem_map_of_mem (R.map X.unop.hom.op).hom hf)).surjective
          (fun k ↦ ((p k).app' X).hom)
    have he (X : (Over U)ᵒᵖ) (m : M.obj (op X.unop.left)) (n : ℕ) :
        telescope (N.obj (op X.unop.left)) (R.map X.unop.hom.op f)
          (fun k ↦ z X k m) n = (p n).app' X m :=
      (telescope_apply_compLeft (R.map X.unop.hom.op f) (LinearMap.applyₗ m)
        (z X) n).trans (LinearMap.congr_fun (congrFun (hz X) n) m)
    let q (n : ℕ) :
        (pushforward₀ (Over.forget U) R).obj M ⟶ (pushforward₀ (Over.forget U) R).obj N := {
      app := fun X ↦ by
        -- At X, the sections and scalars of the restriction of M are those of M at X.unop.left
        -- by definition. The let fixes the original commutative ring for elaboration.
        let component := ModuleCat.ofHom (R := R.obj (op X.unop.left)) (z X n)
        exact component
      naturality := by
        intro X Y a
        ext m
        -- The slice map along a restricts along a.unop.left by definition.
        -- The component above evaluates to z on these sections.
        exact solution_naturality M N U f p z he a (hb Y).injective m n }
    -- The component of q is the linear map z on the original sections.
    have hq (n : ℕ) (X : (Over U)ᵒᵖ) (m : M.obj (op X.unop.left)) :
        (q n).app' X m = z X n m := rfl
    refine ⟨fun n ↦ (ihomObjEquiv U M N).symm (q n), funext fun n ↦ ?_⟩
    apply (ihomObjEquiv U M N).injective
    ext X m
    refine (ihomObjEquiv_telescope_apply M N U f
      (fun k ↦ (ihomObjEquiv U M N).symm (q k)) X.unop.hom m n).trans ?_
    simp only [Equiv.apply_symm_apply]
    have hseq : (fun k ↦ (q k).app' X m) = fun k ↦ z X k m :=
      funext fun k ↦ hq k X m
    rw [hseq]
    exact he X m n

end TauCeti.PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [SmallCategory C]
  {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}} (M N : SheafOfModules.{u} (ringCatSheaf R)) (U : C)

/-- The comparison with the presheaf internal Hom transfers derived completeness to sheaves. -/
lemma isDerivedComplete_ihom {I : Ideal (R.obj.obj (op U))}
    (h : ∀ {V : C} (g : V ⟶ U),
      IsDerivedComplete (I.map (R.obj.map g.op).hom) (N.val.obj (op V))) :
    IsDerivedComplete I (((ihom M).obj N).val.obj (op U)) := by
  let e := ((PresheafOfModules.evaluation _ (op U)).mapIso
    ((ihomCompForgetIso M).app N)).toLinearEquiv
  exact (TauCeti.PresheafOfModules.isDerivedComplete_ihom M.val N.val U h).of_linearEquiv e.symm

end SheafOfModules
