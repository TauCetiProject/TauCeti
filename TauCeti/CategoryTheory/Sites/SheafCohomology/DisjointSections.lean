/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution

/-!
# Detection of cohomology by disjoint restrictions

If sections of an abelian sheaf over an object are the product of its sections on a family,
restrictions to that family detect the vanishing of positive-degree cohomology classes.
A cocycle that is a boundary on each member is already a boundary on the object:
choose local primitives, assemble a section in the preceding degree, and check its
differential componentwise.
-/

public noncomputable section

open Opposite

namespace CategoryTheory.InjectiveResolution

open Limits

universe u v

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] {F : Sheaf J AddCommGrpCat.{v}}

/-- If sections of the resolution in degrees `n` and `n + 1` are products of
their restrictions to a family of objects, those restrictions detect zero
cohomology classes in degree `n + 1`. -/
theorem cohomologyPresheaf_eq_zero_of_restrict_eq_zero
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] (R : InjectiveResolution F)
    (n : ℕ) {ι : Type*} {U : C} {V : ι → C} (f : ∀ i, V i ⟶ U)
    (hsurj : Function.Surjective (fun s : (R.cocomplex.X n).obj.obj (op U) ↦
      fun i ↦ (R.cocomplex.X n).obj.map (f i).op s))
    (hinj : Function.Injective (fun s : (R.cocomplex.X (n + 1)).obj.obj (op U) ↦
      fun i ↦ (R.cocomplex.X (n + 1)).obj.map (f i).op s))
    (x : (F.cohomologyPresheaf (n + 1)).obj (op U))
    (hx : ∀ i, (F.cohomologyPresheaf (n + 1)).map (f i).op x = 0) : x = 0 := by
  have hA (W : C) (j k : ℕ) : Subsingleton ((R.cocomplex.X j).H' (k + 1) W) :=
    Abelian.Ext.subsingleton_of_injective _ (R.cocomplex.X j) k
  obtain ⟨s, hs, rfl⟩ := Sheaf.H'.resolutionClass_surjective (R.ι.f 0)
    R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ U (hA U) x
  have hboundary (i : ι) : ∃ t : (R.cocomplex.X n).obj.obj (op (V i)),
      (R.cocomplex.d n (n + 1)).hom.app (op (V i)) t =
        (R.cocomplex.X (n + 1)).obj.map (f i).op s := by
    have hi := hx i
    rw [Sheaf.H'.cohomologyPresheaf_map_resolutionClass] at hi
    exact (Sheaf.H'.resolutionClass_succ_eq_zero_iff (R.ι.f 0)
      R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ (V i) (hA (V i))
      _ _).mp hi
  choose t ht using hboundary
  obtain ⟨b, hb⟩ := hsurj t
  refine (Sheaf.H'.resolutionClass_succ_eq_zero_iff (R.ι.f 0)
    R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ U (hA U) s hs).mpr ⟨b, ?_⟩
  apply hinj
  funext i
  exact (NatTrans.naturality_apply (R.cocomplex.d n (n + 1)).hom (f i).op b).symm.trans
    ((congrArg (fun z ↦ (R.cocomplex.d n (n + 1)).hom.app (op (V i)) (z i)) hb).trans (ht i))

omit [HasSheafify J AddCommGrpCat.{v}] in
private theorem sections_restrict_bijective_of_isLimit
    {ι : Type*} {U : C} {V : ι → C} (f : ∀ i, V i ⟶ U)
    (G : Sheaf J AddCommGrpCat.{v})
    (t : IsLimit (Fan.mk (G.obj.obj (op U)) fun i ↦ G.obj.map (f i).op)) :
    Function.Bijective (fun s : G.obj.obj (op U) ↦ fun i ↦ G.obj.map (f i).op s) := by
  let h := (Fan.isLimitMapConeEquiv (forget AddCommGrpCat.{v}) _ _)
    (isLimitOfPreserves (forget AddCommGrpCat.{v}) t)
  constructor
  · intro x y hxy
    have heq : (↾fun _ : PUnit.{v + 1} ↦ x) = (↾fun _ ↦ y) :=
      Fan.IsLimit.hom_ext h _ _ (fun i ↦ by ext; exact congrFun hxy i)
    exact congrArg (fun f ↦ f PUnit.unit) heq
  · intro y
    let q : Fan (fun i ↦ (forget AddCommGrpCat.{v}).obj (G.obj.obj (op (V i)))) :=
      Fan.mk PUnit.{v + 1} fun i ↦ ↾fun _ ↦ y i
    exact ⟨h.lift q PUnit.unit, funext fun i ↦
      congrArg (fun f ↦ f PUnit.unit) (h.fac q (Discrete.mk i))⟩

/-- If restriction to a family of objects exhibits sections of every abelian sheaf
as a product, then restriction to those objects detects zero in positive cohomology. -/
theorem cohomologyPresheaf_eq_zero_of_isLimit_restrictions
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] (R : InjectiveResolution F)
    (n : ℕ) {ι : Type*} {U : C} {V : ι → C} (f : ∀ i, V i ⟶ U)
    (t : ∀ G : Sheaf J AddCommGrpCat.{v},
      IsLimit (Fan.mk (G.obj.obj (op U)) fun i ↦ G.obj.map (f i).op))
    (x : (F.cohomologyPresheaf (n + 1)).obj (op U))
    (hx : ∀ i, (F.cohomologyPresheaf (n + 1)).map (f i).op x = 0) : x = 0 :=
  R.cohomologyPresheaf_eq_zero_of_restrict_eq_zero n f
    (sections_restrict_bijective_of_isLimit f (R.cocomplex.X n) (t _)).surjective
    (sections_restrict_bijective_of_isLimit f (R.cocomplex.X (n + 1)) (t _)).injective x hx

end CategoryTheory.InjectiveResolution
