/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import TauCeti.AlgebraicTopology.Quasicategory.LinearFunctors

/-!
# Linear equivalences and a module with two objects

A *linear equivalence* is a linear functor that is an equivalence in the sense of
`SSet.ihomOver.fixedRestriction.coCartesianFunctors.IsEquivalence`. This file checks this predicate
on a module with two objects, on which the monoidal category with one object acts trivially. It
exhibits a linear equivalence other than the identity, and a linear functor that is no linear
equivalence.

The module is given by a functor `TauCeti.LM.twoPointModule : LM^⊗ ⥤ Type`. It sends a word of
colors to the set of its *markings*, the sets of letters of color `m`, and a morphism takes a
marking to its image. The word `m` has two markings, so it stands for the two objects of the module,
and a word without letters `m` has one. The map
`TauCeti.LM.twoPointModule.proj : N(∫ Φ) ⟶ N(LM^⊗)` is the nerve of the projection from the
category of elements of this functor `Φ`. Its restriction to the algebra color is the identity of
`N(Assoc^⊗)` (`TauCeti.LM.twoPointModule.isPullback_algebraSection`), the monoidal category with one
object. The identity of `N(LM^⊗)` has the same restriction (`CategoryTheory.IsPullback.id_vert`); it
is the module with one object. The predicate is defined for arbitrary maps to `N(LM^⊗)`, and this
file does not prove that `proj` is a left-tensored quasicategory.

* Exchanging the marked and the unmarked letters of color `m` is an automorphism of `proj` that
  fixes the algebra part, hence a linear equivalence
  (`TauCeti.LM.twoPointModule.isLinearEquivalence_swap`).
* The map `proj` itself is a linear functor from the module with two objects to the module with one
  object. It sends the two objects, between which there is no morphism, to one object, so its
  underlying functor is no categorical equivalence and it is no linear equivalence
  (`TauCeti.LM.twoPointModule.not_isLinearEquivalence_projVertex`).

## References

* J. Lurie, *Higher Algebra*, §4.2.1 and §4.6.2.
-/

public noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet
open ihomOver.fixedRestriction.coCartesianFunctors (IsEquivalence ofIso isEquivalence_ofIso
  obj₀EquivCoCartesianFunctor)

namespace TauCeti.LM

/-- The functor `LM^⊗ ⥤ Type` that sends a word of colors to the set of its markings, the sets of
letters of color `m`, and a morphism to the map taking a marking to its image. Its category of
elements over `LM^⊗` is a module with two objects, the two markings of the word `m`, over the
monoidal category with one object. -/
@[expose, simps obj]
def twoPointModule : LM.{u} ⥤ Type where
  obj X := {S : Set (Fin X.len) // ∀ i ∈ S, X.color i = .m}
  map {X Y} f := ↾fun S ↦ ⟨{j | ∃ i ∈ S.val, f.toAssoc.base.toFun i.succ = j.succ}, by
    rintro j ⟨i, hi, hij⟩
    rw [f.color_eq_pushforwardColor, pushforwardColor_eq_m_iff]
    exact ⟨i, hij, S.property i hi⟩⟩
  map_id X := by
    ext S j
    simp [Fin.succ_inj]
  map_comp {X Y Z} f g := by
    ext S k
    constructor
    · rintro ⟨i, hi, hik⟩
      rw [comp_toAssoc, Assoc.comp_base, FinPointed.comp_toFun] at hik
      obtain ⟨j, hj⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero
        (g := g.toAssoc.base) (hik ▸ Fin.succ_ne_zero k)
      exact ⟨j, ⟨i, hi, hj⟩, by rw [← hj, hik]⟩
    · rintro ⟨j, ⟨i, hi, hij⟩, hjk⟩
      exact ⟨i, hi, by rw [comp_toAssoc, Assoc.comp_base, FinPointed.comp_toFun, hij, hjk]⟩

namespace twoPointModule

/-- A letter of the target of `f` is marked in the image of `S` exactly when `S` marks a letter
over it. -/
@[simp]
lemma mem_map_iff {X Y : LM.{u}} (f : X ⟶ Y) (S : twoPointModule.obj X) (j : Fin Y.len) :
    j ∈ (twoPointModule.map f S).val ↔ ∃ i ∈ S.val, f.toAssoc.base.toFun i.succ = j.succ :=
  Iff.rfl

/-- The module with two objects, as the nerve of the projection from the category of elements of
`TauCeti.LM.twoPointModule` to `LM^⊗`. -/
abbrev proj : nerve twoPointModule.{u}.Elements ⟶ nerve LM.{u} :=
  nerveMap (Functor.Elements.π twoPointModule)

/-! ### The restriction to the algebra color -/

/-- The words without letters `m`, with their only marking. -/
def algebraSection : Assoc.{u} ⥤ twoPointModule.{u}.Elements where
  obj X := twoPointModule.elementsMk (Assoc.toLM.obj X) ⟨∅, fun _ h ↦ h.elim⟩
  map f := ⟨Assoc.toLM.map f, Subtype.ext
    (Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ ↦ h.elim)⟩

/-- The words of `algebraSection` are those of `Assoc^⊗`. -/
@[simp]
lemma algebraSection_comp_π :
    algebraSection.{u} ⋙ Functor.Elements.π twoPointModule = Assoc.toLM :=
  (rfl)

/-- A functor to the category of elements whose words have no letter `m` is determined by these
words, since such a word has only the empty marking. -/
private lemma eq_comp_algebraSection {C : Type*} [Category* C]
    {S : C ⥤ twoPointModule.{u}.Elements} {T : C ⥤ Assoc.{u}}
    (h : S ⋙ Functor.Elements.π twoPointModule = T ⋙ Assoc.toLM) : S = T ⋙ algebraSection := by
  have hobj (X : Assoc.{u}) (e : twoPointModule.{u}.Elements) (he : e.obj = Assoc.toLM.obj X) :
      e = algebraSection.obj X := by
    obtain @⟨Y, S⟩ := e
    obtain rfl : Y = Assoc.toLM.obj X := he
    refine congrArg (twoPointModule.elementsMk _) (Subtype.ext
      (Set.eq_empty_of_forall_notMem fun i hi ↦ ?_))
    simpa using (Assoc.toLM_obj_color X i).symm.trans (S.property i hi)
  refine CategoryTheory.Functor.ext (fun c ↦ hobj _ _ (Functor.congr_obj h c)) fun c d f ↦ ?_
  apply (Functor.Elements.π twoPointModule).map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- The restriction of the module with two objects to the algebra color is the identity of
`N(Assoc^⊗)`, the monoidal category with one object. -/
lemma isPullback_algebraSection :
    IsPullback (nerveMap algebraSection.{u}) (𝟙 _) proj (nerveMap Assoc.toLM.{u}) := by
  refine .of_forall_isPullback_app fun n ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun _ _ h ↦ h.2, fun s b hsb ↦ ⟨b, ?_, rfl⟩⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.nerveMap_comp, algebraSection_comp_π,
      Category.id_comp]
  -- The simplices of a nerve are functors, on which `nerveMap` acts by composition.
  · exact (eq_comp_algebraSection (C := Fin (n.unop.len + 1)) (S := s) (T := b) hsb).symm

/-! ### Exchanging the two objects is a linear equivalence -/

/-- Exchanging the marked and the unmarked letters of color `m`. -/
def swap : twoPointModule.{u} ⟶ twoPointModule where
  app X := ↾fun S ↦ ⟨{i | X.color i = .m ∧ i ∉ S.val}, fun _ h ↦ h.1⟩
  naturality X Y f := by
    refine ConcreteCategory.hom_ext _ _ fun S ↦ Subtype.ext (Set.ext fun j ↦ ?_)
    constructor
    · rintro ⟨hj, hjS⟩
      rw [f.color_eq_pushforwardColor, pushforwardColor_eq_m_iff] at hj
      obtain ⟨i, hij, hi⟩ := hj
      exact ⟨i, ⟨hi, fun h ↦ hjS ⟨i, h, hij⟩⟩, hij⟩
    · rintro ⟨i, ⟨hi, hiS⟩, hij⟩
      refine ⟨?_, ?_⟩
      · rw [f.color_eq_pushforwardColor, pushforwardColor_eq_m_iff]
        exact ⟨i, hij, hi⟩
      · rintro ⟨i', hi', hij'⟩
        exact hiS (f.eq_of_color_eq_m hij hij' hi (S.property _ hi') ▸ hi')

/-- A letter is marked after the exchange exactly when it has color `m` and was not marked. -/
@[simp]
lemma mem_swap_app_iff {X : LM.{u}} (S : twoPointModule.obj X) (i : Fin X.len) :
    i ∈ (swap.app X S).val ↔ X.color i = .m ∧ i ∉ S.val :=
  Iff.rfl

/-- Exchanging the marked and the unmarked letters twice does nothing. -/
@[reassoc (attr := simp)]
lemma swap_comp_swap : swap.{u} ≫ swap = 𝟙 _ :=
  NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun S ↦ Subtype.ext
    (Set.sdiff_sdiff_cancel_left (show S.val ⊆ {i | X.color i = .m} from S.property)))

/-- The automorphism of the module with two objects that exchanges the two objects. -/
def swapIso : nerve twoPointModule.{u}.Elements ≅ nerve twoPointModule.{u}.Elements :=
  (Functor.elementsFunctor ⋙ nerveFunctor).mapIso ⟨swap, swap, swap_comp_swap, swap_comp_swap⟩

/-- The exchange is the nerve of the functor that `swap` induces on categories of elements. -/
@[simp]
lemma swapIso_hom : swapIso.{u}.hom = nerveMap swap.mapElements :=
  (rfl)

/-- The exchange is its own inverse. -/
@[simp]
lemma swapIso_inv : swapIso.{u}.inv = nerveMap swap.mapElements :=
  (rfl)

/-- The exchange is an automorphism over `N(LM^⊗)`. -/
lemma swapIso_hom_comp_proj : swapIso.{u}.hom ≫ proj = proj := by
  rw [swapIso_hom, ← Functor.nerveMap_comp, NatTrans.mapElements_comp_π]

/-- The exchange fixes the algebra part. -/
lemma algebraSection_comp_swapIso_hom :
    nerveMap algebraSection.{u} ≫ swapIso.hom = nerveMap algebraSection := by
  have h : (algebraSection.{u} ⋙ swap.mapElements) ⋙ Functor.Elements.π twoPointModule =
      𝟭 _ ⋙ Assoc.toLM := by
    rw [Functor.assoc, NatTrans.mapElements_comp_π, algebraSection_comp_π, Functor.id_comp]
  rw [swapIso_hom, ← Functor.nerveMap_comp, eq_comp_algebraSection h, Functor.id_comp]

/-- **The exchange of the two objects is a linear equivalence** of the module with two objects. -/
lemma isLinearEquivalence_swap :
    IsEquivalence (ofIso swapIso.{u} swapIso_hom_comp_proj algebraSection_comp_swapIso_hom) :=
  isEquivalence_ofIso _ _ _

/-! ### The projection to the module with one object is no linear equivalence -/

/-- The projection `proj`, as a linear functor from the module with two objects to the module with
one object. Every edge is coCartesian for the identity of `N(LM^⊗)`. -/
def projVertex : (linearFunctors (nerveMap algebraSection.{u}) (nerveMap Assoc.toLM)
    ((IsPullback.id_vert (nerveMap Assoc.toLM)).w.trans isPullback_algebraSection.w.symm) :
      SSet) _⦋0⦌ :=
  (obj₀EquivCoCartesianFunctor _ ⟨_, _⟩).symm
    ⟨⟨proj, Category.comp_id _, fun _ _ ↦ Edge.isCoCartesian_of_isIso _ _⟩,
      isPullback_algebraSection.w.trans (Category.id_comp _)⟩

/-- The underlying map of the linear functor `projVertex` is `proj`. -/
lemma obj₀EquivCoCartesianFunctor_projVertex_hom :
    dsimp% (obj₀EquivCoCartesianFunctor _ _ projVertex.{u}).val.hom = proj :=
  congrArg (CoCartesianFunctor.hom ∘ Subtype.val)
    ((obj₀EquivCoCartesianFunctor _ ⟨_, _⟩).apply_symm_apply _)

/-- The object of the module given by a marking of the word `m`. -/
def moduleVertex (S : twoPointModule.{u}.obj ⟨1, fun _ ↦ .m⟩) :
    (LeftTensoredQuasicategory.moduleFiber proj.{u} : SSet) _⦋0⦌ :=
  fiber.basePoint proj (x := nerveEquiv.symm (twoPointModule.elementsMk _ S))
    (nerveMap_app_nerveEquiv_symm _ _)

/-- In the total space, the object of a marking of the word `m` is that word with its marking. -/
@[simp]
lemma coe_moduleVertex (S : twoPointModule.{u}.obj ⟨1, fun _ ↦ .m⟩) :
    (moduleVertex S).val = nerveEquiv.symm (twoPointModule.elementsMk _ S) :=
  fiber.coe_basePoint _ _

/-- No morphism of the module goes from the unmarked object to the marked one. -/
lemma isEmpty_edge_moduleVertex :
    IsEmpty (Edge (moduleVertex.{u} ⟨∅, fun _ h ↦ h.elim⟩)
      (moduleVertex ⟨{0}, fun _ _ ↦ rfl⟩)) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨g, -⟩ := nerve.edgeMk_surjective
    ((e.map (fiber proj LM.Color.m.vertex).ι).ofEq (fiber.ι_app_basePoint _ _)
      (fiber.ι_app_basePoint _ _))
  have h : (0 : Fin 1) ∈ (twoPointModule.map g.hom ⟨∅, fun _ h ↦ h.elim⟩).val :=
    g.map_val ▸ Set.mem_singleton 0
  obtain ⟨i, hi, -⟩ := (mem_map_iff _ _ _).1 h
  exact hi

/-- **The projection to the module with one object is no linear equivalence**: its underlying
functor sends the two objects, between which there is no morphism, to one object. -/
theorem not_isLinearEquivalence_projVertex :
    ¬ IsEquivalence projVertex.{u} := by
  intro hF
  have := (linearFunctors.isCategoricalEquivalence_underlying hF).isEquivalence_mapHomotopyCategory
  rw [ObjectProperty.homMk_hom] at this
  set f := ihomObj₀Equiv _ _ ((linearFunctors.underlying _ _ _).app _ projVertex.{u})
  -- The module quasicategory of the identity is a point.
  have h (x y : (LeftTensoredQuasicategory.moduleFiber proj.{u} : SSet) _⦋0⦌) :
      (mapHomotopyCategory f).obj (.mk x) = (mapHomotopyCategory f).obj (.mk y) := by
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk]
    congr 1
    simpa only [yonedaEquiv_symm_comp, EmbeddingLike.apply_eq_iff_eq] using
      (fiber.isTerminalOfIsIso (𝟙 (nerve LM.{u})) LM.Color.m.vertex).hom_ext
        (yonedaEquiv.symm x ≫ f) (yonedaEquiv.symm y ≫ f)
  obtain ⟨e, -⟩ := HomotopyCategory.homMk_surjective
    ((mapHomotopyCategory f).preimage (eqToHom (h _ _)))
  exact isEmpty_edge_moduleVertex.false e

end twoPointModule

end TauCeti.LM
