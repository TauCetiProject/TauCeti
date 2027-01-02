/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange.Relative.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.UniversalPoints
import TauCeti.Algebra.Homology.Ext.EquivFor.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Comparisons along equivalences, and a Čech step

A comparison of cohomology along a functor may be checked after pulling back along maps that induce
isomorphisms on `Ext` into the coefficients (`IsExtEquivFor`).

* `CategoryTheory.Functor.isExtComparisonBijective_id_iff_isExtEquivFor`: for the identity
  functor and the identity of the coefficients, the comparison along `α` is bijective exactly when
  `α` is an equivalence for the coefficients.
* `CategoryTheory.Functor.isExtComparisonBijective_iff_of_isExtEquivFor`: in a square
  `a' ≫ a = b ≫ φ.whiskerLeft γ` whose sides `γ` and `a'` are equivalences for the coefficients,
  the comparison is bijective along `a` exactly when it is bijective along `b`. With `γ` and `a'`
  the inclusions of dense subfunctors, a comparison may be checked on dense subfunctors.
* `CategoryTheory.Functor.precomp_injective_of_isExtComparisonBijective`: in any commutative square
  `a' ≫ a = b ≫ φ.whiskerLeft γ` whose comparisons along `a` and `b` are bijective, pull-back along
  `a'` is injective in degree `n` if pull-back along `γ` is.

## A Čech step through a subfunctor with the same cohomology

Let `φ : C' ⥤ C` be a functor and `Y` a set-valued functor on `C`. If the inclusion of a subfunctor
`U` of `Y` induces isomorphisms on `Ext` into given coefficients (`IsExtEquivFor`), and `U`
contains every point of `Y` after restriction along `φ`, then the first `r` conditions of
`TauCeti.BijectiveUpTo` for the comparison along `φ` pass from `U` to `Y`, for every `r`. For `U`
the range of a map of represented functors
`h_{D} → h_A` that is a cover for the coefficients (`IsCoverFor`), this combines with Čech descent
along the wide pushouts of `A → D` and gives the step of almost descent from the acyclic cover to
an arbitrary perfect algebra.

* `CategoryTheory.Functor.bijectiveUpTo_extComparison_of_isExtEquivFor`: the comparison through
  the subfunctor.
* `CategoryTheory.Functor.bijectiveUpTo_extComparison_coyoneda_of_isCoverFor`: its application to
  a map of represented functors.

## Provenance

Adapted from `New.Variety.isAcyclicAt_perfectTilt` in
`src/Lib/PadicComparison/Descent/AlmostDescent.lean` of `leanprover-community/riemann-hypothesis`
at `bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`, Copyright 2026 Anthropic, PBC). The
comparisons along equivalences are adapted from the reduction to dense subfunctors in
`New.Variety.IsChartCovered.pairRestrictBijective` in `src/Lib/PadicComparison/HodgeTate/Map.lean`
of the same repository.
-/

public section

universe u u' w v v' t t'

open CategoryTheory CategoryTheory.Functor CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

section Square

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F M N : C ⥤ AddCommGrpCat.{w}} {F' M' N' : C' ⥤ AddCommGrpCat.{w}}

/-- For the identity functor and the identity of `F`, the comparison along `α` is bijective
exactly when `α` is an equivalence for `F`: its comparison maps are pull-back along `α`. -/
theorem isExtComparisonBijective_id_iff_isExtEquivFor (α : M ⟶ N) :
    IsExtComparisonBijective.{t, t} (𝟭 C) (𝟙 F) α ↔ IsExtEquivFor.{t} F α := by
  rw [isExtComparisonBijective_iff, isExtEquivFor_iff]
  refine forall_congr' fun n ↦ ?_
  have key : ⇑(extComparison.{t, t} (𝟭 C) (𝟙 F) α n) = (Ext.mk₀ α).precomp F (zero_add n) :=
    funext fun x ↦ by simp [extComparison_id_apply, Ext.precomp, Ext.bilinearComp_apply_apply]
  rw [key]

/-- **Comparisons along equivalences.** In a square `a' ≫ a = b ≫ φ.whiskerLeft γ` in which `γ` is
an equivalence for `F` and `a'` an equivalence for `F'`, the comparison of `(φ, β)` is bijective
along `a` exactly when it is bijective along `b`. -/
theorem isExtComparisonBijective_iff_of_isExtEquivFor (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {a' : M' ⟶ N'} {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M}
    (h : a' ≫ a = b ≫ φ.whiskerLeft γ) (hγ : IsExtEquivFor.{t} F γ)
    (ha' : IsExtEquivFor.{t'} F' a') :
    IsExtComparisonBijective.{t, t'} φ β a ↔ IsExtComparisonBijective.{t, t'} φ β b := by
  rw [isExtComparisonBijective_iff, isExtComparisonBijective_iff]
  refine forall_congr' fun n ↦ ?_
  -- pulling back along `a'` after comparing along `a` is comparing along `b` after pulling back
  -- along `γ`
  have key : (Ext.mk₀ a').precomp F' (zero_add n) ∘ extComparison φ β a n =
      extComparison φ β b n ∘ (Ext.mk₀ γ).precomp F (zero_add n) :=
    funext fun x ↦ mk₀_comp_extComparison φ β h x
  rw [← (ha'.bijective n).of_comp_iff' (extComparison φ β a n), key,
    Function.Bijective.of_comp_iff _ (hγ.bijective n)]

/-- **Injectivity along bijective comparisons.** In a square `a' ≫ a = b ≫ φ.whiskerLeft γ` whose
comparisons along `a` and `b` are bijective, if pulling back along `γ` is injective in degree `n`,
so is pulling back along `a'`. -/
theorem precomp_injective_of_isExtComparisonBijective (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {a' : M' ⟶ N'} {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M}
    (h : a' ≫ a = b ≫ φ.whiskerLeft γ) (ha : IsExtComparisonBijective.{t, t'} φ β a)
    (hb : IsExtComparisonBijective.{t, t'} φ β b) (n : ℕ)
    (hγ : Function.Injective ((Ext.mk₀ γ).precomp F (zero_add n))) :
    Function.Injective ((Ext.mk₀ a').precomp F' (zero_add n)) := by
  have key : (Ext.mk₀ a').precomp F' (zero_add n) ∘ extComparison φ β a n =
      extComparison φ β b n ∘ (Ext.mk₀ γ).precomp F (zero_add n) :=
    funext fun x ↦ mk₀_comp_extComparison φ β h x
  rw [← Function.Injective.of_comp_iff' _ (ha.bijective n), key]
  exact (hb.bijective n).injective.comp hγ

end Square

variable {C : Type u} [Category.{w} C] {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  (F : C ⥤ AddCommGrpCat.{w})

/-- The first `r` conditions of `TauCeti.BijectiveUpTo` for the comparison pass from a subfunctor
`U` of `Y` whose inclusion induces isomorphisms on `Ext` into `F` to `Y` itself, when `U` contains
every point of `Y` after restriction along `φ`. -/
theorem bijectiveUpTo_extComparison_of_isExtEquivFor {Y : C ⥤ Type w} (U : Subfunctor Y)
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
  (bijectiveUpTo_extComparison_iff_of_iso φ _ e (Functor.isoWhiskerLeft φ e)
    (by simp only [Functor.isoWhiskerLeft_hom, Category.comp_id, Category.id_comp])).1 h

/-- Bijectivity for the witnessed tuples of the graph moves to the witnessed comparison map. -/
private theorem bijectiveUpTo_freeComparisonMap_witnessed {A D : C} (y : A ⟶ D) (m k : ℕ)
    (h : TauCeti.BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ (Witnessed.functor (Subfunctor.graph (Subfunctor.toRange (coyoneda.map y.op))) m ⋙
        AddCommGrpCat.free))) n : ∀ n, _ → _) k) :
    TauCeti.BijectiveUpTo (fun n ↦ extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (freeComparisonMap φ (witnessedComparison φ _ _ (𝟙 _) (𝟙 _) (Subfunctor.mem_graph_of_comm φ
        (IsPullback.id_horiz (φ.whiskerLeft (Subfunctor.toRange (coyoneda.map y.op)))).w) m)) n :
          ∀ n, _ → _) k := by
  let q := Subfunctor.toRange (coyoneda.map y.op)
  -- Along identity maps the witnessed comparison is the pullback of an isomorphism.
  have := (isPullback_witnessedComparison_graph φ (IsPullback.id_horiz (φ.whiskerLeft q)) m
    ).isIso_fst_of_isIso
  let a := Functor.isoWhiskerRight (asIso (witnessedComparison φ _ _ (𝟙 _) (𝟙 _)
    (Subfunctor.mem_graph_of_comm φ (IsPullback.id_horiz (φ.whiskerLeft q)).w) m))
    AddCommGrpCat.free ≪≫ Functor.associator _ _ _
  -- `freeComparisonMap` of a map is its whiskering by `free` followed by the associator.
  change TauCeti.BijectiveUpTo (fun n ↦ (extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) a.hom n : _ → _)) k
  exact (bijectiveUpTo_extComparison_iff_of_iso φ _ (Iso.refl _) a.symm (by simp [q])).1 h

/-- Čech descent along a map `y : A ⟶ D`: if the range of `h_D → h_A` is a cover for `F` and
every point of `A` in the image of `φ` factors through `y`, then the first `r + 1` conditions of
`TauCeti.BijectiveUpTo` for the comparison for `h_A` follow from the first `r + 1` for `h_D` and the
first `r` for the wide pushouts of copies of `y`. -/
theorem bijectiveUpTo_extComparison_coyoneda_of_isCoverFor {A D : C} (y : A ⟶ D)
    [∀ m : ℕ, HasWidePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y)]
    (hU : IsCoverFor.{t} F (coyoneda.map y.op))
    (hφ : ∀ d : C', Function.Surjective (fun g : D ⟶ φ.obj d ↦ y ≫ g))
    {r : ℕ} (hD : TauCeti.BijectiveUpTo (fun n ↦ comparison[D, n] : ∀ n, _ → _) (r + 1))
    (hW : ∀ m : ℕ, TauCeti.BijectiveUpTo (fun n ↦
      comparison[widePushout A (fun _ : Fin (m + 1) ↦ D) (fun _ ↦ y), n] : ∀ n, _ → _) r) :
    TauCeti.BijectiveUpTo (fun n ↦ comparison[A, n] : ∀ n, _ → _) (r + 1) := by
  let U := Subfunctor.range (coyoneda.map y.op)
  let q := Subfunctor.toRange (coyoneda.map y.op)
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
    _ _ hR hR' (𝟙 _) (𝟙 _)
    (Subfunctor.mem_graph_of_comm φ (IsPullback.id_horiz (φ.whiskerLeft q)).w) h0 hm
  rw [freeComparisonMap_id] at hcomp
  exact bijectiveUpTo_extComparison_of_isExtEquivFor φ F U ((isCoverFor_iff _).1 hU)
    (fun d x ↦ hφ d x) hcomp

end CategoryTheory.Functor
