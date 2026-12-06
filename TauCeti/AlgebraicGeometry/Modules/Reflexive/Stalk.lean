/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Reflexive
public import TauCeti.AlgebraicGeometry.Modules.Stalk

import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation

/-!
# Reflexivity on the stalks of a scheme

The stalk of the canonical map to the double dual is the evaluation map of the stalk.
For a finitely presented module with finitely presented dual this identifies sheaf
reflexivity with reflexivity at each stalk.

The proof through the two dual-stalk identifications adapts AxiomMath/Stacks at
revision `0fda22615cc667db43a1f335ab21abba659c976e`, from
`StacksFrontier/AlgebraicGeometry/ReflexiveStalkCriterion/Basic.lean`, lines 94–183,
and `StacksFrontier/AlgebraicGeometry/ReflexiveHull/DualStalk.lean`, lines 125–182
(Apache 2.0).
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct

namespace TauCeti

universe u

noncomputable section

variable {X : Scheme.{u}}

private abbrev structureModule (X : Scheme.{u}) : X.Modules := 𝟙_ X.Modules
private abbrev sheafDual (M : X.Modules) : X.Modules := (ihom M).obj (structureModule X)

private def unitGerm (x : X) : (structureModule X).presheaf.stalk x :=
  (structureModule X).presheaf.germ ⊤ x trivial (1 : Γ(X, ⊤))

private theorem unitGerm_eq (x : X) (U : X.Opens) (hx : x ∈ U) :
    (structureModule X).presheaf.germ U x hx (1 : Γ(X, U)) = unitGerm x := by
  let i : U ⟶ ⊤ := homOfLE le_top
  have h : (structureModule X).presheaf.map i.op (1 : Γ(X, ⊤)) = (1 : Γ(X, U)) :=
    (X.presheaf.map i.op).hom.map_one
  exact (congrArg ((structureModule X).presheaf.germ U x hx) h.symm).trans
    ((structureModule X).presheaf.germ_res_apply i x hx (1 : Γ(X, ⊤)))

private theorem unitModule_germ_eq_smul (x : X) (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)) :
    (structureModule X).presheaf.germ U x hx s =
      X.presheaf.germ U x hx s • unitGerm x := by
  let one : Γ(structureModule X, U) := (1 : Γ(X, U))
  let t : Γ(structureModule X, U) := s
  have h : s • one = t := mul_one s
  exact (congrArg ((structureModule X).presheaf.germ U x hx) h.symm).trans
    (((structureModule X).germ_smul x U hx s one).trans
      (congrArg (X.presheaf.germ U x hx s • ·) (unitGerm_eq x U hx)))

/-- The stalk of the structure sheaf, viewed as a module, is the local ring acting on itself. -/
def _root_.AlgebraicGeometry.Scheme.Modules.unitStalkLinearEquiv (X : Scheme.{u}) (x : X) :
    X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] (𝟙_ X.Modules : X.Modules).presheaf.stalk x :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (unitGerm x)) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
    · intro a ha
      obtain ⟨U, hx, s, rfl⟩ := X.presheaf.exists_germ_eq a
      have hzero : (structureModule X).presheaf.germ U x hx s =
          (structureModule X).presheaf.germ U x hx 0 := by
        rw [unitModule_germ_eq_smul x U hx, map_zero]
        exact ha
      obtain ⟨V, hxV, i, j, h⟩ :=
        (structureModule X).presheaf.germ_eq x hx hx s 0 hzero
      have hres : X.presheaf.map i.op s = 0 := h.trans (map_zero _)
      rw [← X.presheaf.germ_res_apply i x hxV, hres, map_zero]
    · intro a
      obtain ⟨U, hx, s, rfl⟩ := (structureModule X).presheaf.exists_germ_eq a
      exact ⟨X.presheaf.germ U x hx s, (unitModule_germ_eq_smul x U hx s).symm⟩

/-- Under `unitStalkLinearEquiv`, a germ of a function becomes its germ as a module section. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.unitStalkLinearEquiv_germ
    (x : X) (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)) :
    Scheme.Modules.unitStalkLinearEquiv X x (X.presheaf.germ U x hx s) =
      (𝟙_ X.Modules : X.Modules).presheaf.germ U x hx s :=
  (unitModule_germ_eq_smul x U hx s).symm

private theorem doubleDual_app_eval (M : X.Modules) (U : X.Opens)
    (m : Γ(M, U)) (t : Γ(sheafDual M, U)) :
    ((sheafDual M).ihomObjEquiv (R := X.sheaf) (structureModule X) U
      ((doubleDualMap M).app U m)).val.app (op (Over.mk (𝟙 U))) t =
      (M.ihomObjEquiv (R := X.sheaf) (structureModule X) U t).val.app
        (op (Over.mk (𝟙 U))) m := by
  let F := SheafOfModules.forget X.ringCatSheaf
  let D := sheafDual M
  let j := doubleDualMap M
  let ev₁ := (ihom.ev M).app (structureModule X)
  let ev₂ := (ihom.ev D).app (structureModule X)
  let v : (F.obj D ⊗ F.obj M).obj (op U) := t ⊗ₜ[Γ(X, U)] m
  have hw := Functor.LaxMonoidal.μ_natural_right F D j
  have hb := Functor.LaxBraided.braided (F := F) D M
  have h := whiskerLeft_doubleDualMap_comp_ev M
  have hv := congrArg (fun (k : D ⊗ M ⟶ structureModule X) =>
    k.val.app (op U) ((Functor.LaxMonoidal.μ F D M).app (op U) v)) h
  have hwv := congrArg (fun k => k.app (op U) v) hw
  have hbv := congrArg (fun k => k.app (op U) v) hb
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply] at hwv hbv
  have hw' : ((F.obj D ◁ F.map j).app (op U)) v = t ⊗ₜ[Γ(X, U)] j.app U m :=
    ModuleCat.MonoidalCategory.whiskerLeft_apply (R := Γ(X, U))
      (D.val.obj (op U)) (j.val.app (op U)) t m
  have hb' : (β_ (F.obj D) (F.obj M)).hom.app (op U) v = m ⊗ₜ[Γ(X, U)] t :=
    ModuleCat.MonoidalCategory.braiding_hom_apply (R := Γ(X, U)) t m
  rw [hw'] at hwv
  rw [hb'] at hbv
  have he₁ := SheafOfModules.ihom_ev_app_tmul (R := X.sheaf) M (structureModule X) U m t
  have he₂ := SheafOfModules.ihom_ev_app_tmul (R := X.sheaf) D (structureModule X) U t (j.app U m)
  exact he₂.symm.trans ((congrArg (ev₂.val.app (op U)) hwv).trans
    (hv.trans ((congrArg (ev₁.val.app (op U)) hbv).trans he₁)))

/-- The stalk of the dual of a finitely presented sheaf is the dual of its stalk. -/
def _root_.AlgebraicGeometry.Scheme.Modules.dualStalkLinearEquiv (M : X.Modules)
    [M.IsFinitePresentation] (x : X) :
    ((ihom M).obj (𝟙_ X.Modules)).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      Module.Dual (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  let e : (sheafDual M).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (M.presheaf.stalk x →ₗ[X.presheaf.stalk x] (structureModule X).presheaf.stalk x) :=
    M.ihomStalkEquiv (R := X.sheaf) (structureModule X) x
  e.trans (LinearEquiv.arrowCongr (.refl _ _) (Scheme.Modules.unitStalkLinearEquiv X x).symm)

/-- Evaluating the stalk of a local functional on a germ is the germ of its local value. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.dualStalkLinearEquiv_germ_apply (M : X.Modules)
    [M.IsFinitePresentation] (x : X) (U : X.Opens) (hx : x ∈ U)
    (t : Γ(((ihom M).obj (𝟙_ X.Modules)), U)) (m : Γ(M, U)) :
    M.dualStalkLinearEquiv x (((ihom M).obj (𝟙_ X.Modules)).presheaf.germ U x hx t)
      (M.presheaf.germ U x hx m) =
        X.presheaf.germ U x hx
          ((M.ihomObjEquiv (R := X.sheaf) (𝟙_ X.Modules) U t).val.app
            (op (Over.mk (𝟙 U))) m) := by
  let D := sheafDual M
  let e := Scheme.Modules.unitStalkLinearEquiv X x
  let value : Γ(X, U) :=
    (M.ihomObjEquiv (R := X.sheaf) (structureModule X) U t).val.app
      (op (Over.mk (𝟙 U))) m
  have he := M.ihomStalkComparison_germ_apply (R := X.sheaf) (structureModule X) x
    U hx t U (𝟙 U) hx m
  have he' : M.ihomStalkEquiv (R := X.sheaf) (structureModule X) x (D.presheaf.germ U x hx t)
      (M.presheaf.germ U x hx m) = (structureModule X).presheaf.germ U x hx value :=
    (congrArg (fun f => f (M.presheaf.germ U x hx m))
      (M.ihomStalkEquiv_apply (structureModule X) x (D.presheaf.germ U x hx t))).trans he
  change e.symm (M.ihomStalkEquiv (R := X.sheaf) (structureModule X) x
    (D.presheaf.germ U x hx t) (M.presheaf.germ U x hx m)) = X.presheaf.germ U x hx value
  exact (congrArg e.symm he').trans
    (e.symm_apply_eq.mpr (Scheme.Modules.unitStalkLinearEquiv_germ x U hx value).symm)

private theorem dualStalk_evaluation (M : X.Modules) [M.IsFinitePresentation]
    [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation] (x : X)
    (m : M.presheaf.stalk x) (t : ((ihom M).obj (𝟙_ X.Modules)).presheaf.stalk x) :
    ((ihom M).obj (𝟙_ X.Modules)).dualStalkLinearEquiv x ((doubleDualMap M).stalkₗ x m) t =
      M.dualStalkLinearEquiv x t m := by
  let D := sheafDual M
  change D.dualStalkLinearEquiv x ((doubleDualMap M).stalkₗ x m) t = M.dualStalkLinearEquiv x t m
  obtain ⟨U, hxU, m₀, rfl⟩ := M.presheaf.exists_germ_eq m
  obtain ⟨V, hxV, t₀, rfl⟩ := D.presheaf.exists_germ_eq t
  have hx : x ∈ U ⊓ V := ⟨hxU, hxV⟩
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  have hm := M.presheaf.germ_res_apply i x hx m₀
  have ht := D.presheaf.germ_res_apply j x hx t₀
  rw [← hm, ← ht, Scheme.Modules.Hom.stalkₗ_germ,
    Scheme.Modules.dualStalkLinearEquiv_germ_apply,
    Scheme.Modules.dualStalkLinearEquiv_germ_apply]
  exact congrArg (X.presheaf.germ (U ⊓ V) x hx) (doubleDual_app_eval M (U ⊓ V) _ _)

/-- The stalk of the double dual is the double dual of the stalk when the sheaf and its
dual are finitely presented. -/
def _root_.AlgebraicGeometry.Scheme.Modules.doubleDualStalkLinearEquiv (M : X.Modules)
    [M.IsFinitePresentation] [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation] (x : X) :
    (((ihom ((ihom M).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)).presheaf.stalk x)
      ≃ₗ[X.presheaf.stalk x]
        Module.Dual (X.presheaf.stalk x) (Module.Dual (X.presheaf.stalk x) (M.presheaf.stalk x)) :=
  ((sheafDual M).dualStalkLinearEquiv x).trans
    (LinearEquiv.arrowCongr (M.dualStalkLinearEquiv x) (.refl _ _))

/-- The double-dual stalk equivalence identifies the stalk map of sheaf evaluation
with module evaluation. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.doubleDualStalkLinearEquiv_comp_stalkₗ
    (M : X.Modules) [M.IsFinitePresentation] [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation]
    (x : X) :
    (M.doubleDualStalkLinearEquiv x).toLinearMap.comp ((doubleDualMap M).stalkₗ x) =
      Module.Dual.eval (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  ext m t
  let D := sheafDual M
  change D.dualStalkLinearEquiv x ((doubleDualMap M).stalkₗ x m)
    ((M.dualStalkLinearEquiv x).symm t) = t m
  rw [dualStalk_evaluation, LinearEquiv.apply_symm_apply]

/-- At each point, bijectivity of the stalk of the double-dual map is precisely reflexivity
of the stalk module. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.bijective_doubleDualMap_stalkₗ_iff
    (M : X.Modules) [M.IsFinitePresentation] [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation]
    (x : X) :
    Function.Bijective ((doubleDualMap M).stalkₗ x) ↔
      Module.IsReflexive (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  let e := M.doubleDualStalkLinearEquiv x
  let f := (doubleDualMap M).stalkₗ x
  have h : Function.Bijective (e ∘ f) ↔
      Function.Bijective (Module.Dual.eval (X.presheaf.stalk x) (M.presheaf.stalk x)) :=
    Iff.of_eq (congrArg (fun (g : _ →ₗ[X.presheaf.stalk x] _) => Function.Bijective g)
      (M.doubleDualStalkLinearEquiv_comp_stalkₗ x))
  exact ⟨fun hf => ⟨h.mp (e.bijective.comp hf)⟩,
    fun hr => (e.bijective.of_comp_iff' f).mp (h.mpr hr.bijective_dual_eval')⟩

/-- A finitely presented sheaf with finitely presented dual is reflexive exactly when
every stalk is a reflexive module. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isReflexive_iff_forall_stalk_of_isFinitePresentation
    (M : X.Modules) [M.IsFinitePresentation] [((ihom M).obj (𝟙_ X.Modules)).IsFinitePresentation] :
    M.IsReflexive ↔ ∀ x : X, Module.IsReflexive (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  have h : M.IsReflexive ↔ IsIso (doubleDualMap M) :=
    ⟨fun h => h.isIso_doubleDualMap, fun h => ⟨h⟩⟩
  have hmap : (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (doubleDualMap M).val =
      (doubleDualMap M).mapPresheaf := rfl
  exact h.trans ((SheafOfModules.isIso_iff_forall_bijective_stalkMap (R := X.ringCatSheaf)
    (doubleDualMap M)).trans (forall_congr' fun x => by
      rw [hmap]
      exact (Iff.of_eq (congrArg Function.Bijective
        (Scheme.Modules.Hom.coe_stalkₗ (doubleDualMap M) x).symm)).trans
        (M.bijective_doubleDualMap_stalkₗ_iff x)))

end

end TauCeti
