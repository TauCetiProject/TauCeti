/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.SelfDuality
public import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# The free self-duality with a central circle

`TauCeti.CircleCentralSelfDualityCat` is the quotient of the free monoidal category on a
self-dual object by the equation equating the left and right actions of its closed circle
on the generator. The equation is imposed at the generator only, with its monoidal closure;
no circle value is prescribed. This is the presentation appropriate for diagrams recording
the number of closed circles, rather than their positions among the strands.

Every self-duality whose circle is central at its underlying object gives a strong monoidal
functor from this quotient, unique up to a monoidal natural isomorphism compatible with the
chosen identification of the generator. The target is an arbitrary monoidal category: it
need not be braided, linear, or strict, and centrality at its other objects is not required.
Conversely, centrality of the circle at `V` is necessary: a strong monoidal functor sending a
self-duality with central circle to the self-duality of `V` makes the circle of `V` central at
`V` (`TauCeti.SendsSelfDuality.circlesCommuteAt`).

`TauCeti.CircleCentralSelfDualityCat.natTrans_ext` determines monoidal natural transformations
between lax monoidal functors by their component at the generator, provided the source's unit
comparison and its tensorators with the generator on the right are epimorphisms.

The construction uses `TauCeti.FreeSelfDualityCat` and the monoidal quotient machinery;
it does not identify the presented category with a combinatorial model of planar diagrams.

## References

* A. Joyal and R. Street, *The geometry of tensor calculus I*, Adv. Math. 88 (1991), §1.
* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845.
-/

public section

universe u v

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti

/-- A strong monoidal functor sending a self-duality of `g` to one of `V` carries centrality of
the closed circle at `g` to centrality of the closed circle at `V`. So centrality of the circle
at `V` is necessary for `V` to be the image of a self-duality with central circle. -/
theorem SendsSelfDuality.circlesCommuteAt {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type*} [Category* D] [MonoidalCategory D] {g : D} [ExactPairing g g] {F : D ⥤ C}
    [F.Monoidal] {V : C} [ExactPairing V V] {e : F.obj g ≅ V} (h : SendsSelfDuality F V e)
    (hg : CirclesCommuteAt (η_ g g ≫ ε_ g g) g) : CirclesCommuteAt (η_ V V ≫ ε_ V V) V := by
  rw [← h.coevaluation_comp_evaluation]
  exact ObjectProperty.prop_of_iso _ e (hg.map F)

namespace CircleCentralSelfDualityCat

open FreeSelfDualityCat in
/-- The single additional relation: a closed circle can pass across the generating strand. -/
inductive Rel : HomRel FreeSelfDualityCat
  | circle : Rel
      ((ρ_ generator).inv ≫ generator ◁ (η_ generator generator ≫ ε_ generator generator) ≫
        (ρ_ generator).hom)
      ((λ_ generator).inv ≫ (η_ generator generator ≫ ε_ generator generator) ▷ generator ≫
        (λ_ generator).hom)

end CircleCentralSelfDualityCat

/-- The free monoidal category on a self-duality whose closed circle acts centrally on the
generating object. Only the two snakes and this one extra equation are imposed. -/
abbrev CircleCentralSelfDualityCat : Type :=
  CategoryTheory.Quotient (HomRel.MonoidalClosure CircleCentralSelfDualityCat.Rel)

namespace CircleCentralSelfDualityCat

/-- The strong monoidal quotient functor imposing circle centrality. -/
abbrev quotientFunctor : FreeSelfDualityCat ⥤ CircleCentralSelfDualityCat :=
  CategoryTheory.Quotient.functor (HomRel.MonoidalClosure Rel)

/-- The self-dual generating object. -/
abbrev generator : CircleCentralSelfDualityCat :=
  quotientFunctor.obj FreeSelfDualityCat.generator

/-- The self-duality descends along the strong monoidal quotient functor. -/
instance : ExactPairing generator generator where
  coevaluation' :=
    quotientFunctor.map (η_ FreeSelfDualityCat.generator FreeSelfDualityCat.generator)
  evaluation' :=
    quotientFunctor.map (ε_ FreeSelfDualityCat.generator FreeSelfDualityCat.generator)
  -- Keep the cup and cap in quotient normal form; the transported pairing includes
  -- identity comparisons, whose simp rules would otherwise rewrite the characteristic API.
  coevaluation_evaluation' := by
    simpa only [Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_evaluation,
      CategoryTheory.Quotient.functor_ε, CategoryTheory.Quotient.functor_δ,
      CategoryTheory.Quotient.functor_μ, CategoryTheory.Quotient.functor_η,
      Category.comp_id, Category.id_comp] using
      (@ExactPairing.coevaluation_evaluation CircleCentralSelfDualityCat _ _ generator generator
        (quotientFunctor.mapExactPairing
          FreeSelfDualityCat.generator FreeSelfDualityCat.generator))
  evaluation_coevaluation' := by
    simpa only [Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_evaluation,
      CategoryTheory.Quotient.functor_ε, CategoryTheory.Quotient.functor_δ,
      CategoryTheory.Quotient.functor_μ, CategoryTheory.Quotient.functor_η,
      Category.comp_id, Category.id_comp] using
      (@ExactPairing.evaluation_coevaluation CircleCentralSelfDualityCat _ _ generator generator
        (quotientFunctor.mapExactPairing
          FreeSelfDualityCat.generator FreeSelfDualityCat.generator))

/-- The generating cup is the class of the free cup. -/
theorem coevaluation_generator :
    η_ generator generator =
      quotientFunctor.map (η_ FreeSelfDualityCat.generator FreeSelfDualityCat.generator) := (rfl)

/-- The generating cap is the class of the free cap. -/
theorem evaluation_generator :
    ε_ generator generator =
      quotientFunctor.map (ε_ FreeSelfDualityCat.generator FreeSelfDualityCat.generator) := (rfl)

/-- The quotient functor preserves the generating self-duality. -/
theorem quotientFunctor_sendsSelfDuality :
    SendsSelfDuality quotientFunctor generator (Iso.refl generator) where
  coevaluation := by simp [coevaluation_generator, quotientFunctor]
  evaluation := by simp [evaluation_generator, quotientFunctor]

/-- The closed circle acts centrally on the generator of the quotient. -/
@[simp]
theorem circlesCommuteAt_generator :
    CirclesCommuteAt (η_ generator generator ≫ ε_ generator generator) generator := by
  rw [circlesCommuteAt_iff, coevaluation_generator, evaluation_generator,
    CategoryTheory.Quotient.rightUnitor_inv_obj, CategoryTheory.Quotient.rightUnitor_hom_obj,
    CategoryTheory.Quotient.leftUnitor_inv_obj, CategoryTheory.Quotient.leftUnitor_hom_obj]
  simp only [← Functor.map_comp, CategoryTheory.Quotient.whiskerLeft_map,
    CategoryTheory.Quotient.map_whiskerRight]
  exact CategoryTheory.Quotient.sound _ (.of Rel.circle)

/-- A monoidal natural transformation between lax monoidal functors out of the quotient is
determined by its component at the generator if `ε F` and `μ F X generator` are epimorphisms. -/
theorem natTrans_ext {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {F G : CircleCentralSelfDualityCat ⥤ C} [F.LaxMonoidal] [Epi (ε F)]
    [∀ X, Epi (μ F X generator)] [G.LaxMonoidal] {α β : F ⟶ G}
    [NatTrans.IsMonoidal α] [NatTrans.IsMonoidal β]
    (h : α.app generator = β.app generator) : α = β :=
  CategoryTheory.Quotient.natTrans_ext _ _
    (TensorSignature.Presented.natTrans_ext (hε := by rw [comp_ε]; infer_instance)
      (hμ := fun _ _ ↦ by rw [comp_μ]; infer_instance) (fun _ ↦ h))

section Lift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : C) [ExactPairing V V]
  (hc : CirclesCommuteAt (η_ V V ≫ ε_ V V) V)

include hc in
/-- When the closed circle of `V` is central at `V`, `FreeSelfDualityCat.lift V` identifies
morphisms related by `Rel`. -/
theorem map_eq_map_of_rel ⦃X Y : FreeSelfDualityCat⦄ ⦃f g : X ⟶ Y⦄ (h : Rel f g) :
    (FreeSelfDualityCat.lift V).map f = (FreeSelfDualityCat.lift V).map g := by
  cases h
  have hd := (FreeSelfDualityCat.lift_sendsSelfDuality V).coevaluation_comp_evaluation
  have hcentral := ObjectProperty.prop_of_iso (CirclesCommuteAt (η_ V V ≫ ε_ V V))
    (FreeSelfDualityCat.liftObjIso V).symm hc
  rw [← hd] at hcentral
  exact (circlesCommuteAt_map_iff _ _ _).1 hcentral

/-- Interpret the presented self-duality in any monoidal category, provided its circle is
central at the chosen object `V`. -/
abbrev lift : CircleCentralSelfDualityCat ⥤ C :=
  CategoryTheory.Quotient.lift _ (FreeSelfDualityCat.lift V) fun _ _ _ _ h =>
    HomRel.MonoidalClosure.map_eq (map_eq_map_of_rel V hc) h

/-- The interpretation on an object represented in the free self-duality category. -/
@[simp]
theorem lift_obj (X : FreeSelfDualityCat) :
    (lift V hc).obj (quotientFunctor.obj X) = (FreeSelfDualityCat.lift V).obj X := (rfl)

/-- The interpretation on a morphism represented in the free self-duality category. -/
@[simp]
theorem lift_map {X Y : FreeSelfDualityCat} (f : X ⟶ Y) :
    (lift V hc).map (quotientFunctor.map f) = (FreeSelfDualityCat.lift V).map f := (rfl)

/-- The tensor comparison of the interpretation is the identity. -/
@[simp]
theorem lift_μ (X Y : CircleCentralSelfDualityCat) : μ (lift V hc) X Y = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_μ _ _ X.as Y.as).trans
    (TensorSignature.Presented.lift_μ _ _ _ X.as Y.as)

/-- The inverse tensor comparison of the interpretation is the identity. -/
@[simp]
theorem lift_δ (X Y : CircleCentralSelfDualityCat) : δ (lift V hc) X Y = 𝟙 _ :=
  (CategoryTheory.Quotient.lift_δ _ _ X.as Y.as).trans
    (TensorSignature.Presented.lift_δ _ _ _ X.as Y.as)

/-- The interpretation preserves left whiskering strictly. -/
@[simp]
theorem lift_map_whiskerLeft (X : CircleCentralSelfDualityCat)
    {Y Z : CircleCentralSelfDualityCat} (f : Y ⟶ Z) :
    (lift V hc).map (X ◁ f) = (lift V hc).obj X ◁ (lift V hc).map f := by
  obtain ⟨f, rfl⟩ := quotientFunctor.map_surjective f
  exact (congrArg (lift V hc).map (CategoryTheory.Quotient.whiskerLeft_map _ _)).trans
    (TensorSignature.Presented.lift_map_whiskerLeft _ _ (FreeSelfDualityCat.map_eq_map_of_rel V)
      X.as f)

/-- The interpretation preserves right whiskering strictly. -/
@[simp]
theorem lift_map_whiskerRight {Y Z : CircleCentralSelfDualityCat} (f : Y ⟶ Z)
    (X : CircleCentralSelfDualityCat) :
    (lift V hc).map (f ▷ X) = (lift V hc).map f ▷ (lift V hc).obj X := by
  obtain ⟨f, rfl⟩ := quotientFunctor.map_surjective f
  exact (congrArg (lift V hc).map (CategoryTheory.Quotient.map_whiskerRight _ _)).trans
    (TensorSignature.Presented.lift_map_whiskerRight _ _ (FreeSelfDualityCat.map_eq_map_of_rel V)
      f X.as)

/-- The interpretation sends the forward associator to the forward associator. -/
@[simp]
theorem lift_map_associator_hom (X Y Z : CircleCentralSelfDualityCat) :
    (lift V hc).map (α_ X Y Z).hom =
      (α_ ((lift V hc).obj X) ((lift V hc).obj Y) ((lift V hc).obj Z)).hom :=
  (congrArg (lift V hc).map (CategoryTheory.Quotient.associator_hom_obj _ _ _)).trans
    (TensorSignature.Presented.lift_map_associator_hom _ _ (FreeSelfDualityCat.map_eq_map_of_rel V)
      X.as Y.as Z.as)

/-- The interpretation sends the inverse associator to the inverse associator. -/
@[simp]
theorem lift_map_associator_inv (X Y Z : CircleCentralSelfDualityCat) :
    (lift V hc).map (α_ X Y Z).inv =
      (α_ ((lift V hc).obj X) ((lift V hc).obj Y) ((lift V hc).obj Z)).inv :=
  (congrArg (lift V hc).map (CategoryTheory.Quotient.associator_inv_obj _ _ _)).trans
    (TensorSignature.Presented.lift_map_associator_inv _ _ (FreeSelfDualityCat.map_eq_map_of_rel V)
      X.as Y.as Z.as)

/- The unitor lemmas are not `@[simp]`, matching `TensorSignature.Presented.lift`. -/

/-- The interpretation sends the forward left unitor to the forward left unitor. -/
theorem lift_map_leftUnitor_hom (X : CircleCentralSelfDualityCat) :
    (lift V hc).map (λ_ X).hom = (λ_ ((lift V hc).obj X)).hom :=
  (congrArg (lift V hc).map (CategoryTheory.Quotient.leftUnitor_hom_obj _)).trans
    (TensorSignature.Presented.lift_map_leftUnitor_hom _ _ (FreeSelfDualityCat.map_eq_map_of_rel V)
      X.as)

/-- The interpretation sends the inverse left unitor to the inverse left unitor. -/
theorem lift_map_leftUnitor_inv (X : CircleCentralSelfDualityCat) :
    (lift V hc).map (λ_ X).inv = (λ_ ((lift V hc).obj X)).inv :=
  (congrArg (lift V hc).map (CategoryTheory.Quotient.leftUnitor_inv_obj _)).trans
    (TensorSignature.Presented.lift_map_leftUnitor_inv _ _ (FreeSelfDualityCat.map_eq_map_of_rel V)
      X.as)

/-- The interpretation sends the forward right unitor to the forward right unitor. -/
theorem lift_map_rightUnitor_hom (X : CircleCentralSelfDualityCat) :
    (lift V hc).map (ρ_ X).hom = (ρ_ ((lift V hc).obj X)).hom :=
  (congrArg (lift V hc).map (CategoryTheory.Quotient.rightUnitor_hom_obj _)).trans
    (TensorSignature.Presented.lift_map_rightUnitor_hom _ _ (FreeSelfDualityCat.map_eq_map_of_rel V)
      X.as)

/-- The interpretation sends the inverse right unitor to the inverse right unitor. -/
theorem lift_map_rightUnitor_inv (X : CircleCentralSelfDualityCat) :
    (lift V hc).map (ρ_ X).inv = (ρ_ ((lift V hc).obj X)).inv :=
  (congrArg (lift V hc).map (CategoryTheory.Quotient.rightUnitor_inv_obj _)).trans
    (TensorSignature.Presented.lift_map_rightUnitor_inv _ _ (FreeSelfDualityCat.map_eq_map_of_rel V)
      X.as)

/-- The image of the generating object is identified with `V`. -/
def liftObjIso : (lift V hc).obj generator ≅ V :=
  FreeSelfDualityCat.liftObjIso V

/-- The generator identification has identity forward map. -/
@[simp]
theorem liftObjIso_hom : (liftObjIso V hc).hom = 𝟙 V :=
  FreeSelfDualityCat.liftObjIso_hom V

/-- The generator identification has identity inverse map. -/
@[simp]
theorem liftObjIso_inv : (liftObjIso V hc).inv = 𝟙 V :=
  FreeSelfDualityCat.liftObjIso_inv V

/-- The interpretation sends the generating cup to the chosen coevaluation. -/
@[simp]
theorem lift_map_coevaluation : (lift V hc).map (η_ generator generator) = η_ V V := by
  rw [coevaluation_generator, CategoryTheory.Quotient.lift_map_functor_map,
    FreeSelfDualityCat.lift_map_coevaluation]

/-- The interpretation sends the generating cap to the chosen evaluation. -/
@[simp]
theorem lift_map_evaluation : (lift V hc).map (ε_ generator generator) = ε_ V V := by
  rw [evaluation_generator, CategoryTheory.Quotient.lift_map_functor_map,
    FreeSelfDualityCat.lift_map_evaluation]

/-- The interpretation preserves the specified self-duality. -/
theorem lift_sendsSelfDuality : SendsSelfDuality (lift V hc) V (liftObjIso V hc) where
  coevaluation := by
    rw [coevaluation_generator, lift_map, CategoryTheory.Quotient.lift_ε,
      CategoryTheory.Quotient.lift_μ]
    exact (FreeSelfDualityCat.lift_sendsSelfDuality V).coevaluation
  evaluation := by
    rw [evaluation_generator, lift_map, CategoryTheory.Quotient.lift_η,
      CategoryTheory.Quotient.lift_μ]
    exact (FreeSelfDualityCat.lift_sendsSelfDuality V).evaluation

/-- A strong monoidal functor sending the generating self-duality to that of `V` is
monoidally naturally isomorphic to its interpretation, compatibly with the identification
of the generator. -/
theorem lift_unique (G : CircleCentralSelfDualityCat ⥤ C) [G.Monoidal]
    (e : G.obj generator ≅ V) (he : SendsSelfDuality G V e) :
    ∃ i : G ≅ lift V hc, NatTrans.IsMonoidal i.hom ∧
      i.hom.app generator = e.hom ≫ (liftObjIso V hc).inv := by
  obtain ⟨i, hi, heq⟩ := FreeSelfDualityCat.lift_unique V (quotientFunctor ⋙ G) e
    (by simpa using quotientFunctor_sendsSelfDuality.comp he)
  have := hi
  let j : quotientFunctor ⋙ G ≅ quotientFunctor ⋙ lift V hc :=
    i ≪≫ (CategoryTheory.Quotient.lift.isLift _ _ _).symm
  have : NatTrans.IsMonoidal j.hom := by dsimp [j]; infer_instance
  refine ⟨CategoryTheory.Quotient.natIsoLift _ j, ?_, ?_⟩
  · rw [CategoryTheory.Quotient.natIsoLift_hom]
    infer_instance
  · rw [CategoryTheory.Quotient.natIsoLift_hom,
      CategoryTheory.Quotient.natTransLift_app]
    simpa only [j, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
      CategoryTheory.Quotient.lift.isLift_inv, Category.comp_id, liftObjIso_inv,
      FreeSelfDualityCat.liftObjIso_inv] using heq

/-- **Necessity of circle centrality**: if a strong monoidal functor out of
`CircleCentralSelfDualityCat` sends the generating self-duality to that of `V`, then the closed
circle of `V` is central at `V`. Together with `lift` and `lift_unique`, this characterizes the
self-dualities that are images of the generating one. -/
theorem circlesCommuteAt_of_sendsSelfDuality (G : CircleCentralSelfDualityCat ⥤ C) [G.Monoidal]
    {e : G.obj generator ≅ V} (he : SendsSelfDuality G V e) :
    CirclesCommuteAt (η_ V V ≫ ε_ V V) V :=
  he.circlesCommuteAt circlesCommuteAt_generator

end Lift

end CircleCentralSelfDualityCat

end TauCeti
