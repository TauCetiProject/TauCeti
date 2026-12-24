/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.Relative
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.UniversalPoints
import TauCeti.Algebra.Homology.Ext.EquivFor
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# A Čech step through a cohomologically dense range

Let `φ : C' ⥤ C` be a functor and `Y` a set-valued functor on `C`. If a subfunctor `U` of `Y` has
the same cohomology as `Y` for given coefficients and contains every point of `Y` after
restriction along `φ`, then bijectivity of the comparison along `φ` up to a degree passes from `U`
to `Y`. For `U` the image of a map of represented functors `h_{D'} → h_D`, this combines with Čech
descent along the wide pushouts of `D → D'` and gives the step of almost descent from the
acyclic cover to an arbitrary perfect algebra.

* `CategoryTheory.Functor.bijectiveUpTo_extComparison_of_dense_range`: the comparison along a
  dense range.
* `CategoryTheory.Functor.bijectiveUpTo_pointComparison_of_widePushoutCover`: its application to
  a map of represented functors.

## Provenance

Adapted from `New.Variety.isAcyclicAt_perfectTilt` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u u' w v' t t'

open CategoryTheory CategoryTheory.Functor CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{w} C] {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  (F : C ⥤ AddCommGrpCat.{w})

/-- Bijectivity up to a degree passes from a cohomologically dense range to the full point functor
when the range contains every point after restriction. -/
theorem bijectiveUpTo_extComparison_of_dense_range {Y : C ⥤ Type w} (U : Subfunctor Y)
    (hU : IsExtEquivFor.{t} F (Functor.whiskerRight U.ι AddCommGrpCat.free))
    (hφ : ∀ d : C', ∀ x : Y.obj (φ.obj d), x ∈ U.obj (φ.obj d))
    {r : ℕ} (h : TauCeti.BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ U.toFunctor ⋙ AddCommGrpCat.free)) n : _ → _)) r) :
    TauCeti.BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ Y ⋙ AddCommGrpCat.free)) n : _ → _)) r := by
  let i := Functor.whiskerRight U.ι AddCommGrpCat.free
  have hi : IsIso (φ.whiskerLeft U.ι) := by
    have (d : C') : IsIso ((φ.whiskerLeft U.ι).app d) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, hφ d x⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have hφi : IsIso (φ.whiskerLeft i) := by
    have (d : C') : IsIso ((φ.whiskerLeft i).app d) :=
      inferInstanceAs (IsIso (AddCommGrpCat.free.map ((φ.whiskerLeft U.ι).app d)))
    exact NatIso.isIso_of_isIso_app _
  refine TauCeti.bijectiveUpTo_def.2 fun n ↦ ?_
  let e₁ := (Ext.mk₀ i).precomp F (zero_add n)
  let e₂ := (Ext.mk₀ (φ.whiskerLeft i)).precomp (φ ⋙ F) (zero_add n)
  have b₁ := hU.bijective n
  have b₂ := (isExtEquivFor_of_isIso (F := φ ⋙ F) (φ.whiskerLeft i)).bijective n
  let f := extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) (𝟙 (φ ⋙ U.toFunctor ⋙ AddCommGrpCat.free)) n
  let g := extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) (𝟙 (φ ⋙ Y ⋙ AddCommGrpCat.free)) n
  have hcomp (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F n) : e₂ (g x) = f (e₁ x) :=
    mk₀_comp_extComparison φ (𝟙 (φ ⋙ F)) (by simp) x
  refine ⟨fun hn x y hxy ↦ ?_, fun hn y ↦ ?_⟩
  · exact b₁.injective (h.injective hn ((hcomp x).symm.trans ((congrArg e₂ hxy).trans (hcomp y))))
  · obtain ⟨x, hx⟩ := h.surjective hn (e₂ y)
    obtain ⟨z, hz⟩ := b₁.surjective x
    exact ⟨z, b₂.injective ((hcomp z).trans ((congrArg f hz).trans hx))⟩


local notation "comparison[" A ", " n "]" => extComparison φ (𝟙 (φ ⋙ F))
    (𝟙 (φ ⋙ (coyoneda.obj (Opposite.op A) ⋙ AddCommGrpCat.free))) n

private theorem bijectiveUpTo_identityComparison_of_iso {M N : C ⥤ AddCommGrpCat.{w}}
    (e : M ≅ N) {r : ℕ}
    (h : TauCeti.BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ M)) n : ∀ n, _ → _) r) :
    TauCeti.BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ N)) n : ∀ n, _ → _) r :=
  bijectiveUpTo_extComparison_of_iso φ _ e (Functor.isoWhiskerLeft φ e)
    (by simp only [Functor.isoWhiskerLeft_hom, Category.comp_id, Category.id_comp]) h

omit [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] in
/-- A pair in the graph of `factorThroughPoints y` restricted along `φ` lies in the graph of
`factorThroughPoints y`. -/
private theorem mem_graph_factorThroughPoints {A D : C} (y : A ⟶ D) (d : C')
    (b : (φ ⋙ (Subfunctor.range (coyoneda.map y.op)).toFunctor).obj d)
    (l : (φ ⋙ coyoneda.obj (Opposite.op D)).obj d)
    (h : (b, l) ∈ (Subfunctor.graph (φ.whiskerLeft (factorThroughPoints y))).obj d) :
    ((NatTrans.id (φ ⋙ (Subfunctor.range (coyoneda.map y.op)).toFunctor)).app d b,
        (NatTrans.id (φ ⋙ coyoneda.obj (Opposite.op D))).app d l) ∈
      (Subfunctor.graph (factorThroughPoints y)).obj (φ.obj d) :=
  (Subfunctor.mem_graph_obj (factorThroughPoints y) _).2
    ((Subfunctor.mem_graph_obj (φ.whiskerLeft (factorThroughPoints y)) _).1 h)

omit [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] in
/-- The witnessed tuples of the graph of `factorThroughPoints y`, restricted along `φ`, are the
witnessed tuples of the restricted graph. -/
private noncomputable def witnessedGraphIso {A D : C} (y : A ⟶ D) (m : ℕ) :
    Witnessed.functor (Subfunctor.graph (φ.whiskerLeft (factorThroughPoints y))) m ≅
      φ ⋙ Witnessed.functor (Subfunctor.graph (factorThroughPoints y)) m :=
  NatIso.ofComponents (fun d ↦
    ({ toFun := fun z ↦ ⟨z.val, fun j ↦ (Subfunctor.mem_graph_obj (factorThroughPoints y) _).2
          ((Subfunctor.mem_graph_obj (φ.whiskerLeft (factorThroughPoints y)) _).1
            (z.property j))⟩
       invFun := fun z ↦ ⟨z.val, fun j ↦
          (Subfunctor.mem_graph_obj (φ.whiskerLeft (factorThroughPoints y)) _).2
            ((Subfunctor.mem_graph_obj (factorThroughPoints y) _).1 (z.property j))⟩
       left_inv := fun _ ↦ Subtype.ext rfl
       right_inv := fun _ ↦ Subtype.ext rfl } :
        (Witnessed.functor (Subfunctor.graph (φ.whiskerLeft (factorThroughPoints y))) m).obj d ≃
          (Witnessed.functor (Subfunctor.graph (factorThroughPoints y)) m).obj
            (φ.obj d)).toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

omit [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] in
/-- The witnessed comparison of the two graphs is `witnessedGraphIso`. -/
private theorem witnessedComparison_graph_eq {A D : C} (y : A ⟶ D) (m : ℕ) :
    witnessedComparison φ _ _ (𝟙 _) (𝟙 _) (mem_graph_factorThroughPoints φ y) m =
      (witnessedGraphIso φ y m).hom := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  refine Subtype.ext (Prod.ext ?_ (funext fun j ↦ ?_))
  · exact witnessedComparison_app_val_fst φ _ _ (𝟙 _) (𝟙 _) _ m d z
  · exact witnessedComparison_app_val_snd φ _ _ (𝟙 _) (𝟙 _) _ m d z j

/-- Bijectivity for the witnessed tuples of the graph moves to the witnessed comparison map. -/
private theorem bijectiveUpTo_freeComparisonMap_witnessed {A D : C} (y : A ⟶ D) (m k : ℕ)
    (h : TauCeti.BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ (Witnessed.functor (Subfunctor.graph (factorThroughPoints y)) m ⋙
        AddCommGrpCat.free))) n : ∀ n, _ → _) k) :
    TauCeti.BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (freeComparisonMap φ (witnessedComparison φ _ _ (𝟙 _) (𝟙 _)
        (mem_graph_factorThroughPoints φ y) m)) n : ∀ n, _ → _) k := by
  let a := Functor.isoWhiskerRight (witnessedGraphIso φ y m) AddCommGrpCat.free ≪≫
    Functor.associator _ _ _
  -- `freeComparisonMap` of a map is its whiskering by `free` followed by the associator.
  rw [witnessedComparison_graph_eq,
    show freeComparisonMap φ (witnessedGraphIso φ y m).hom = a.hom from rfl]
  exact bijectiveUpTo_extComparison_of_iso φ _ (Iso.refl _) a.symm (by simp) h

/-- Čech descent along a map of represented point functors, whose range is cohomologically
dense and contains every point on the tests. -/
theorem bijectiveUpTo_pointComparison_of_widePushoutCover {A D : C} (y : A ⟶ D)
    [∀ m : ℕ, HasWidePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y)]
    (hU : IsExtEquivFor.{t} F (Functor.whiskerRight
      (Subfunctor.range (coyoneda.map y.op)).ι AddCommGrpCat.free))
    (hφ : ∀ d : C', Function.Surjective (fun g : D ⟶ φ.obj d ↦ y ≫ g))
    {r : ℕ} (hD : TauCeti.BijectiveUpTo (fun n ↦ comparison[D, n] : ∀ n, _ → _) (r + 1))
    (hW : ∀ m : ℕ, TauCeti.BijectiveUpTo (fun n ↦
      comparison[widePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y), n] : ∀ n, _ → _) r) :
    TauCeti.BijectiveUpTo (fun n ↦ comparison[A, n] : ∀ n, _ → _) (r + 1) := by
  let U := Subfunctor.range (coyoneda.map y.op)
  let q := factorThroughPoints y
  have hR (B : C) (b : U.toFunctor.obj B) : ∃ l, (b, l) ∈ (Subfunctor.graph q).obj B := by
    obtain ⟨l, hl⟩ := b.prop
    exact ⟨l, (Subfunctor.mem_graph_obj _ _).2 (Subtype.ext hl)⟩
  have hR' (d : C') (b : (φ ⋙ U.toFunctor).obj d) :
      ∃ l, (b, l) ∈ (Subfunctor.graph (φ.whiskerLeft q)).obj d := by
    obtain ⟨l, hl⟩ := b.prop
    exact ⟨l, (Subfunctor.mem_graph_obj _ _).2 (Subtype.ext hl)⟩
  have h0 := bijectiveUpTo_freeComparisonMap_witnessed φ F y 1 (r + 1)
    (bijectiveUpTo_identityComparison_of_iso φ F
      (Functor.isoWhiskerRight (Witnessed.functorOneGraphIso q).symm _) hD)
  have hm (m : ℕ) := bijectiveUpTo_freeComparisonMap_witnessed φ F y (m + 1) r
    (bijectiveUpTo_identityComparison_of_iso φ F (Functor.isoWhiskerRight
      (corepresentableByEquiv (witnessedFactorThroughCorepresentableBy y m)) _) (hW m))
  have hcomp := bijectiveUpTo_extComparison_free_of_witnessed φ (𝟙 (φ ⋙ F))
    _ _ hR hR' (𝟙 _) (𝟙 _) (mem_graph_factorThroughPoints φ y) h0 hm
  have hid : freeComparisonMap φ (𝟙 (φ ⋙ U.toFunctor)) =
      𝟙 (φ ⋙ (U.toFunctor ⋙ AddCommGrpCat.free)) :=
    NatTrans.ext (funext fun d ↦ by
      simp only [freeComparisonMap, NatTrans.comp_app, Functor.whiskerRight_app,
        NatTrans.id_app, Functor.associator_hom_app, AddCommGrpCat.free.map_id]
      exact Category.comp_id (𝟙 (AddCommGrpCat.free.obj ((φ ⋙ U.toFunctor).obj d))))
  rw [hid] at hcomp
  exact bijectiveUpTo_extComparison_of_dense_range φ F U hU (fun d x ↦ hφ d x) hcomp

end CategoryTheory.Functor
