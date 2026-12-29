/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.ActionQuotient
public import TauCeti.CategoryTheory.Comma.Over.Pullback
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Precomp
public import TauCeti.CategoryTheory.Sites.Descent.Over

/-!
# Base change of the fppf quotient stack of an additive action

Let `E` be an additive group scheme over a scheme `X` acting on a scheme `C` over `X`, for instance
a vector bundle acting on a cone, and let `g : Y ⟶ X` be a morphism of schemes. The restriction of
the quotient stack `[C/E]` to schemes over `Y`, along `Over.map g`, is the quotient stack of the
pulled-back action: if `E'` acts on `C'` over `Y`, and `E' ⟶ E`, `C' ⟶ C` are cartesian over `g`,
additive and equivariant, then
`CategoryTheory.Over.addActionQuotient.baseChange : [C'/E'] ⟶ (Over.map g)^* [C/E]`
is an equivalence on every fibre (`CategoryTheory.Over.addActionQuotient.baseChangeEquivalence`),
and it sends the image of a point `t` of `C'` to the image of the corresponding point of `C`
(`CategoryTheory.Over.addActionQuotient.baseChangePointIso`).

The cartesian squares identify the points of `C'` and `E' ×_Y C'` over a scheme `T` over `Y` with
the points of `C` and `E ×_X C` over `T`, so the action groupoid of `E'` on `C'` is isomorphic to
the restriction of the action groupoid of `E` on `C` along `Over.map g`
(`CategoryTheory.Over.addActionQuotient.baseChangeHom`). The quotient stack of this restriction is
the restriction of `[C/E]`, by `TauCeti.Stack.quotient.precompEquivalence`, since `Over.map g` is
cocontinuous for the fppf topologies.

## Main declarations

* `CategoryTheory.Over.addActionQuotient.baseChangeHom`: the morphism from the action groupoid of
  `E'` on `C'` to the restriction of the action groupoid of `E` on `C`, an isomorphism by
  `CategoryTheory.Over.addActionQuotient.isIso_baseChangeHom_homX` and
  `CategoryTheory.Over.addActionQuotient.isIso_baseChangeHom_homR`.
* `CategoryTheory.Over.addActionQuotient.baseChange`: the morphism `[C'/E'] ⟶ (Over.map g)^* [C/E]`.
* `CategoryTheory.Over.addActionQuotient.isEquivalence_baseChange_app`,
  `CategoryTheory.Over.addActionQuotient.baseChangeEquivalence`: it is an equivalence.
* `CategoryTheory.Over.addActionQuotient.baseChangePointIso`: its compatibility with the
  projections from `C'` and `C`.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
-/

public noncomputable section

universe w' u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  Bicategory Pseudofunctor
open _root_.AlgebraicGeometry (Scheme)
open TauCeti.CategoryTheory TauCeti.CategoryTheory.AddModObj
open scoped Pseudofunctor.StrongTrans MonObj AddMonObj

namespace CategoryTheory.Over.addActionQuotient

variable {X Y : Scheme.{u}} {g : Y ⟶ X} {E C : Over X} [AddGrpObj E] [AddModObj E C]
  {E' C' : Over Y} [AddGrpObj E'] [AddModObj E' C']
  {ψE : (Over.map g).obj E' ⟶ E} {ψC : (Over.map g).obj C' ⟶ C}

variable (hE : IsPullback ψE.left E'.hom E.hom g) (hC : IsPullback ψC.left C'.hom C.hom g)
  (hadd : ∀ ⦃T : Over Y⦄ (e e' : T ⟶ E'),
    (Over.map g).map (e + e') ≫ ψE = (Over.map g).map e ≫ ψE + (Over.map g).map e' ≫ ψE)
  (hvadd : ∀ ⦃T : Over Y⦄ (e : T ⟶ E') (x : T ⟶ C'),
    (Over.map g).map (e +ᵥ x) ≫ ψC = ((Over.map g).map e ≫ ψE) +ᵥ ((Over.map g).map x ≫ ψC))

/-- The morphism from `Over.map g (E' ×_Y C')` to `E ×_X C` given by `ψE` and `ψC`. -/
abbrev baseChangeArrows : (Over.map g).obj (E' ⊗ C') ⟶ E ⊗ C :=
  lift ((Over.map g).map (fst E' C') ≫ ψE) ((Over.map g).map (snd E' C') ≫ ψC)

include hadd hvadd in
/-- The morphism from the action groupoid of `E'` on `C'` to the restriction along `Over.map g` of
the action groupoid of `E` on `C`: a point `x` of `C'` goes to the point `ψC x` of `C`, and an arrow
`(e, x)` to the arrow `(ψE e, ψC x)`. -/
@[expose] def baseChangeHom :
    GroupoidObject.Hom (actionGroupoid E' C') ((actionGroupoid E C).precomp (Over.map g)) where
  homX := yonedaMap (Over.map g) C' ≫ Functor.whiskerLeft (Over.map g).op (yoneda.map ψC)
  homR := yonedaMap (Over.map g) (E' ⊗ C') ≫
    Functor.whiskerLeft (Over.map g).op (yoneda.map (baseChangeArrows (ψE := ψE) (ψC := ψC)))
  -- `show` unfolds the sections of representable presheaves to morphisms.
  s_homR T := fun (r : unop T ⟶ E' ⊗ C') ↦
    show ((Over.map g).map r ≫ baseChangeArrows) ≫ snd E C =
      (Over.map g).map (r ≫ snd E' C') ≫ ψC by simp
  t_homR T := fun (r : unop T ⟶ E' ⊗ C') ↦
    show ((Over.map g).map r ≫ baseChangeArrows) ≫ δ[E,C] =
      (Over.map g).map (r ≫ δ[E',C']) ≫ ψC by
    rw [TauCeti.comp_vadd_eq_fst_vadd_snd, TauCeti.comp_vadd_eq_fst_vadd_snd r, hvadd]
    simp
  homR_c T := fun (r r' : unop T ⟶ E' ⊗ C') _ ↦
    show (Over.map g).map (lift (r' ≫ fst E' C' + r ≫ fst E' C') (r ≫ snd E' C')) ≫
        baseChangeArrows =
      lift (((Over.map g).map r' ≫ baseChangeArrows) ≫ fst E C +
          ((Over.map g).map r ≫ baseChangeArrows) ≫ fst E C)
        (((Over.map g).map r ≫ baseChangeArrows) ≫ snd E C) by
    ext1
    · simp only [comp_lift, lift_fst, ← Functor.map_comp_assoc, hadd]
    · simp only [comp_lift, lift_snd, ← Functor.map_comp_assoc]

/-- The morphism `baseChangeHom` sends a point `x` of `C'` to the point `ψC x` of `C`. -/
lemma baseChangeHom_homX_app {T : (Over Y)ᵒᵖ} (x : unop T ⟶ C') :
    (baseChangeHom hadd hvadd).homX.app T x = (Over.map g).map x ≫ ψC :=
  (rfl)

/-- The morphism `baseChangeHom` sends an arrow `r = (e, x)` to the arrow `(ψE e, ψC x)`. -/
lemma baseChangeHom_homR_app {T : (Over Y)ᵒᵖ} (r : unop T ⟶ E' ⊗ C') :
    (baseChangeHom hadd hvadd).homR.app T r =
      (Over.map g).map r ≫ baseChangeArrows (ψE := ψE) (ψC := ψC) :=
  (rfl)

include hC in
/-- If `C' ⟶ C` is cartesian over `g`, then `baseChangeHom` is an isomorphism on objects. -/
lemma isIso_baseChangeHom_homX : IsIso (baseChangeHom hadd hvadd).homX := by
  have (T : (Over Y)ᵒᵖ) : IsIso ((baseChangeHom hadd hvadd).homX.app T) :=
    (isIso_iff_bijective _).2 (Over.bijective_map_comp_of_isPullback hC (unop T))
  exact NatIso.isIso_of_isIso_app _

include hE hC in
/-- If `E' ⟶ E` and `C' ⟶ C` are cartesian over `g`, then `baseChangeHom` is an isomorphism on
arrows: a point of `E ×_X C` over `Over.map g T` is a pair of points of `E` and `C`, which come from
unique points of `E'` and `C'` over `T`. -/
lemma isIso_baseChangeHom_homR : IsIso (baseChangeHom hadd hvadd).homR := by
  have hbij (T : Over Y) : Function.Bijective fun r : T ⟶ E' ⊗ C' ↦
      (Over.map g).map r ≫ baseChangeArrows (ψE := ψE) (ψC := ψC) := by
    refine ⟨fun r r' h ↦ ?_, fun u ↦ ?_⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact (Over.bijective_map_comp_of_isPullback hE T).1 (by
          simpa using congrArg (· ≫ fst E C) h)
      · exact (Over.bijective_map_comp_of_isPullback hC T).1 (by
          simpa using congrArg (· ≫ snd E C) h)
    · obtain ⟨e, he⟩ := (Over.bijective_map_comp_of_isPullback hE T).2 (u ≫ fst E C)
      obtain ⟨x, hx⟩ := (Over.bijective_map_comp_of_isPullback hC T).2 (u ≫ snd E C)
      exact ⟨lift e x, CartesianMonoidalCategory.hom_ext _ _
        (by simpa [← Functor.map_comp_assoc] using he)
        (by simpa [← Functor.map_comp_assoc] using hx)⟩
  have (T : (Over Y)ᵒᵖ) : IsIso ((baseChangeHom hadd hvadd).homR.app T) :=
    (isIso_iff_bijective _).2 (hbij (unop T))
  exact NatIso.isIso_of_isIso_app _

variable (g E C) in
/-- The restriction along `Over.map g` of the action groupoid of `E` on `C` is a prestack: its
presheaf of arrows is the restriction of the representable sheaf of `E ×_X C`. -/
instance isPrestack_toPseudofunctor_precomp :
    (GroupoidObject.toPseudofunctor.{w'} ((actionGroupoid E C).precomp (Over.map g))).IsPrestack
      (Scheme.fppfTopology.over Y) :=
  GroupoidObject.isPrestack_toPseudofunctor_precomp _ (Scheme.fppfTopology.over X)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

include hadd hvadd in
/-- **The base change of a quotient stack.** The morphism from `[C'/E']` to the restriction of
`[C/E]` along `Over.map g` induced by maps `ψE : E' ⟶ E` and `ψC : C' ⟶ C` over `g` compatible
with the group laws and the actions: the morphism of quotient stacks induced by `baseChangeHom`,
followed by the comparison `TauCeti.Stack.quotient.precompMap` of the quotient stack of the
restricted action groupoid with the restricted quotient stack. -/
def baseChange :
    addActionQuotient E' C' ⟶ (Over.map g).op.toPseudofunctor.comp (addActionQuotient E C) :=
  TauCeti.Stack.quotient.map (Scheme.fppfTopology.over Y) (baseChangeHom hadd hvadd) ≫
    TauCeti.Stack.quotient.precompMap (Scheme.fppfTopology.over X) (Scheme.fppfTopology.over Y)
      (actionGroupoid E C) (Over.map g)

include hE hC in
/-- **The quotient stack of a pulled-back action is the pulled-back quotient stack.** If
`E' = Y ×_X E` and `C' = Y ×_X C` with the pulled-back group law and action, then the morphism
`[C'/E'] ⟶ (Over.map g)^* [C/E]` is an equivalence on every fibre. -/
theorem isEquivalence_baseChange_app (T : Over Y) :
    ((baseChange hadd hvadd).app (.mk (op T))).toFunctor.IsEquivalence :=
  have := isIso_baseChangeHom_homX hC hadd hvadd
  have := isIso_baseChangeHom_homR hE hC hadd hvadd
  have := TauCeti.Stack.quotient.isEquivalence_map_app (Scheme.fppfTopology.over Y)
    (baseChangeHom hadd hvadd) GroupoidObject.Hom.isLocalEquivalence_of_isIso T
  have := TauCeti.Stack.quotient.isEquivalence_precompMap_app (Scheme.fppfTopology.over X)
    (Scheme.fppfTopology.over Y) (actionGroupoid E C) (Over.map g) T
  StrongTrans.isEquivalence_comp_app _ _ _

/-- The equivalence between the quotient stack `[C'/E']` of the pulled-back action and the
restriction of `[C/E]` along `Over.map g`. -/
def baseChangeEquivalence :
    Bicategory.Equivalence (addActionQuotient E' C')
      ((Over.map g).op.toPseudofunctor.comp (addActionQuotient E C)) :=
  have (a : LocallyDiscrete (Over Y)ᵒᵖ) : ((baseChange hadd hvadd).app a).toFunctor.IsEquivalence :=
    isEquivalence_baseChange_app hE hC hadd hvadd a.as.unop
  (baseChange hadd hvadd).equivalenceOfIsEquivalence

/-- The equivalence `baseChangeEquivalence` is `baseChange`. -/
@[simp]
lemma baseChangeEquivalence_hom :
    (baseChangeEquivalence hE hC hadd hvadd).hom = baseChange hadd hvadd :=
  (rfl)

/-- The morphism `baseChange` sends the image in `[C'/E']` of a point `t` of `C'` to the image in
`[C/E]` of the point `ψC t` of `C`. -/
def baseChangePointIso {T : Over Y} (t : T ⟶ C') :
    ((baseChange hadd hvadd).app (.mk (op T))).toFunctor.obj (point t) ≅
      point ((Over.map g).map t ≫ ψC) :=
  ((TauCeti.Stack.quotient.precompMap (Scheme.fppfTopology.over X) (Scheme.fppfTopology.over Y)
      (actionGroupoid E C) (Over.map g)).app (.mk (op T))).toFunctor.mapIso
    ((Cat.Hom.toNatIso (StrongTrans.isoApp (TauCeti.Stack.quotient.unitCompMapIso
      (Scheme.fppfTopology.over Y) (baseChangeHom hadd hvadd)) (.mk (op T)))).app ⟨t⟩ ≪≫
    eqToIso (congrArg ((TauCeti.Stack.quotient.unit (Scheme.fppfTopology.over Y)
      ((actionGroupoid E C).precomp (Over.map g))).app (.mk (op T))).toFunctor.obj
        (GroupoidObject.Fiber.ext
          (GroupoidObject.Hom.toPseudofunctorMap_app_toFunctor_obj_as _ _)))) ≪≫
  (Cat.Hom.toNatIso (StrongTrans.isoApp (TauCeti.Stack.quotient.unitCompPrecompMapIso
      (Scheme.fppfTopology.over X) (Scheme.fppfTopology.over Y) (actionGroupoid E C) (Over.map g))
      (.mk (op T)))).app ⟨(Over.map g).map t ≫ ψC⟩

end CategoryTheory.Over.addActionQuotient
