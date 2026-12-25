/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Quotient.Braided
public import TauCeti.CategoryTheory.Quotient.HomRel
public import TauCeti.CategoryTheory.Quotient.Rigid

/-!
# Imposing two families of equations in stages

Let `C` be a monoidal category and `r`, `s` two families of equations between parallel morphisms
of `C`. The monoidal category obtained from `C` by imposing `r` is the quotient
`Quotient (HomRel.MonoidalClosure r)` by the least monoidal relation containing `r`. Imposing `s`
on it afterwards means quotienting again, by the monoidal closure of the image
`HomRel.map (Quotient.functor _) s` of `s` in the first quotient. This file shows that the result
is the monoidal category obtained by imposing both families at once, the quotient by the monoidal
closure of the join `r ⊔ s`: the comparison functors in both directions are factorizations of
quotient functors, so they are strict monoidal, and they are mutually inverse. When `C` is braided,
both comparison functors are braided. Both preserve on the nose the chosen left or right dual of
every object whose underlying object of `C` has one.

This is the analogue for monoidal categories of the isomorphism
`(R ⧸ I) ⧸ J.map (Ideal.Quotient.mk I) ≃+* R ⧸ (I ⊔ J)` for ideals `I` and `J` of a commutative
ring `R`, Mathlib's `DoubleQuot.quotQuotEquivQuotSup`, whose names are followed here. It applies
verbatim to monoidal categories presented by generators and relations, such as the quotients
`TauCeti.TensorSignature.Presented`, `TauCeti.TensorSignature.PresentedBraided` and
`TauCeti.DualitySignature.PresentedRigid` of free monoidal, braided and rigid categories: adding
relations to a presented category gives the category presented by all the relations.

## Main definitions and results

* `CategoryTheory.Quotient.quotQuotToQuotSup r s`: the comparison functor from the iterated
  quotient to the quotient by the join, which sends the class of the class of `f` to the class
  of `f`;
* `CategoryTheory.Quotient.liftSupQuotQuotMk r s`: the comparison functor in the other direction;
* `CategoryTheory.Quotient.quotQuotEquivalenceQuotSup r s`: the equivalence formed by these two
  functors, a monoidal equivalence for their strict monoidal structures
  (`CategoryTheory.Quotient.quotQuotEquivalenceQuotSup_isMonoidal`);
* `CategoryTheory.Quotient.quotQuotToQuotSup_mapRightDualIso`,
  `CategoryTheory.Quotient.liftSupQuotQuotMk_mapRightDualIso` and their left-dual analogues: the
  comparison functors preserve chosen duals on the nose.
-/

public section

universe v u

open CategoryTheory MonoidalCategory HomRel

namespace CategoryTheory.Quotient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (r s : HomRel C)

/-- The comparison functor from the quotient of `C` by `r`, quotiented again by the image of `s`,
to the quotient of `C` by `r ⊔ s`, all relations taken up to monoidal closure. It sends the class
of the class of a morphism `f` to the class of `f`. -/
-- The body is exposed, as for `Quotient.lift`, so that the comparison computes on classes: the
-- statements of its computation rules and monoidal structure only typecheck once its objects
-- `(quotQuotToQuotSup r s).obj X` reduce to classes of objects of `C`. It is implicitly reducible,
-- again as for `Quotient.lift`, so that `simp` and `rw` identify the dual of an image object which
-- instance search finds in a rigid category with the descended dual in the lemmas on duals below.
@[expose, implicit_reducible] def quotQuotToQuotSup :
    Quotient (MonoidalClosure (s.map (functor (MonoidalClosure r)))) ⥤
      Quotient (MonoidalClosure (r ⊔ s)) :=
  lift _ (lift _ (functor _) fun _ _ _ _ h ↦
      MonoidalClosure.map_eq (fun _ _ _ _ h ↦ Quotient.sound _ (.of (sup_iff.2 (.inl h)))) h)
    fun _ _ _ _ h ↦ MonoidalClosure.map_eq (fun _ _ _ _ h ↦ by
      cases h with | mk h => exact Quotient.sound _ (.of (sup_iff.2 (.inr h)))) h

/-- The comparison functor from the quotient of `C` by `r ⊔ s` to the quotient of `C` by `r`,
quotiented again by the image of `s`, all relations taken up to monoidal closure. It sends the
class of a morphism `f` to the class of the class of `f`. -/
-- The body is exposed and implicitly reducible for the same reasons as `quotQuotToQuotSup`.
@[expose, implicit_reducible] def liftSupQuotQuotMk :
    Quotient (MonoidalClosure (r ⊔ s)) ⥤
      Quotient (MonoidalClosure (s.map (functor (MonoidalClosure r)))) :=
  lift _ (functor _ ⋙ functor _) fun _ _ _ _ h ↦ MonoidalClosure.map_eq (fun _ _ _ _ h ↦ by
    rcases sup_iff.1 h with h | h
    · exact congrArg (functor _).map (Quotient.sound _ (.of h))
    · exact Quotient.sound _ (.of (.mk h))) h

/-- The comparison `quotQuotToQuotSup` sends the class of the class of an object to its class. -/
@[simp]
theorem quotQuotToQuotSup_obj (X : C) :
    (quotQuotToQuotSup r s).obj ((functor _).obj ((functor _).obj X)) = (functor _).obj X :=
  (rfl)

/-- The comparison `quotQuotToQuotSup` sends the class of the class of a morphism to its
class. -/
@[simp]
theorem quotQuotToQuotSup_map {X Y : C} (f : X ⟶ Y) :
    (quotQuotToQuotSup r s).map ((functor _).map ((functor _).map f)) = (functor _).map f :=
  (rfl)

/-- The comparison `liftSupQuotQuotMk` sends the class of an object to the class of its class. -/
@[simp]
theorem liftSupQuotQuotMk_obj (X : C) :
    (liftSupQuotQuotMk r s).obj ((functor _).obj X) = (functor _).obj ((functor _).obj X) :=
  (rfl)

/-- The comparison `liftSupQuotQuotMk` sends the class of a morphism to the class of its
class. -/
@[simp]
theorem liftSupQuotQuotMk_map {X Y : C} (f : X ⟶ Y) :
    (liftSupQuotQuotMk r s).map ((functor _).map f) = (functor _).map ((functor _).map f) :=
  (rfl)

/-- The comparison functor `quotQuotToQuotSup` is compatible with the quotient functors from
`C`. -/
theorem functor_comp_functor_comp_quotQuotToQuotSup :
    functor (MonoidalClosure r) ⋙ functor (MonoidalClosure (s.map (functor _))) ⋙
      quotQuotToQuotSup r s = functor (MonoidalClosure (r ⊔ s)) :=
  (rfl)

/-- The comparison functor `liftSupQuotQuotMk` is compatible with the quotient functors from
`C`. -/
theorem functor_comp_liftSupQuotQuotMk :
    functor (MonoidalClosure (r ⊔ s)) ⋙ liftSupQuotQuotMk r s =
      functor (MonoidalClosure r) ⋙ functor (MonoidalClosure (s.map (functor _))) :=
  (rfl)

/-- Imposing the equations `r` and then the equations `s` on a monoidal category `C` gives the
same category as imposing `r ⊔ s` at once: the iterated quotient is equivalent to the quotient by
the join, through the comparison functors `quotQuotToQuotSup` and `liftSupQuotQuotMk`. -/
-- The body is exposed so that the components of the unit and of the counit, which are identities,
-- can be stated as such outside this module: their objects agree only after unfolding.
@[expose] def quotQuotEquivalenceQuotSup :
    Quotient (MonoidalClosure (s.map (functor (MonoidalClosure r)))) ≌
      Quotient (MonoidalClosure (r ⊔ s)) where
  functor := quotQuotToQuotSup r s
  inverse := liftSupQuotQuotMk r s
  -- After precomposing with the quotient functors from `C`, both composites agree by definition.
  unitIso := natIsoLift _ (natIsoLift _ (Iso.refl _))
  counitIso := natIsoLift _ (Iso.refl _)
  -- The components of the unit and of the counit are identities, by construction.
  functor_unitIso_comp X := (Category.comp_id _).trans ((quotQuotToQuotSup r s).map_id X)

@[simp]
theorem quotQuotEquivalenceQuotSup_functor :
    (quotQuotEquivalenceQuotSup r s).functor = quotQuotToQuotSup r s :=
  (rfl)

@[simp]
theorem quotQuotEquivalenceQuotSup_inverse :
    (quotQuotEquivalenceQuotSup r s).inverse = liftSupQuotQuotMk r s :=
  (rfl)

/-- The components of the unit of `quotQuotEquivalenceQuotSup r s` are identities. -/
@[simp]
theorem quotQuotEquivalenceQuotSup_unitIso_hom_app
    (X : Quotient (MonoidalClosure (s.map (functor (MonoidalClosure r))))) :
    (quotQuotEquivalenceQuotSup r s).unitIso.hom.app X = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of the unit of `quotQuotEquivalenceQuotSup r s` are
identities. -/
@[simp]
theorem quotQuotEquivalenceQuotSup_unitIso_inv_app
    (X : Quotient (MonoidalClosure (s.map (functor (MonoidalClosure r))))) :
    (quotQuotEquivalenceQuotSup r s).unitIso.inv.app X = 𝟙 _ :=
  (rfl)

/-- The components of the counit of `quotQuotEquivalenceQuotSup r s` are identities. -/
@[simp]
theorem quotQuotEquivalenceQuotSup_counitIso_hom_app (X : Quotient (MonoidalClosure (r ⊔ s))) :
    (quotQuotEquivalenceQuotSup r s).counitIso.hom.app X = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of the counit of `quotQuotEquivalenceQuotSup r s` are
identities. -/
@[simp]
theorem quotQuotEquivalenceQuotSup_counitIso_inv_app (X : Quotient (MonoidalClosure (r ⊔ s))) :
    (quotQuotEquivalenceQuotSup r s).counitIso.inv.app X = 𝟙 _ :=
  (rfl)

/-! ### Monoidal and braided structure -/

/-- The comparison functor `quotQuotToQuotSup` is strict monoidal. -/
instance : (quotQuotToQuotSup r s).Monoidal :=
  liftMonoidal _ _

/-- The comparison functor `liftSupQuotQuotMk` is strict monoidal. -/
instance : (liftSupQuotQuotMk r s).Monoidal :=
  liftMonoidal _ _

@[simp]
theorem quotQuotToQuotSup_ε : Functor.LaxMonoidal.ε (quotQuotToQuotSup r s) = 𝟙 _ :=
  (rfl)

@[simp]
theorem quotQuotToQuotSup_η : Functor.OplaxMonoidal.η (quotQuotToQuotSup r s) = 𝟙 _ :=
  (rfl)

@[simp]
theorem quotQuotToQuotSup_μ
    (X Y : Quotient (MonoidalClosure (s.map (functor (MonoidalClosure r))))) :
    Functor.LaxMonoidal.μ (quotQuotToQuotSup r s) X Y = 𝟙 _ :=
  (rfl)

@[simp]
theorem quotQuotToQuotSup_δ
    (X Y : Quotient (MonoidalClosure (s.map (functor (MonoidalClosure r))))) :
    Functor.OplaxMonoidal.δ (quotQuotToQuotSup r s) X Y = 𝟙 _ :=
  (rfl)

@[simp]
theorem liftSupQuotQuotMk_ε : Functor.LaxMonoidal.ε (liftSupQuotQuotMk r s) = 𝟙 _ :=
  -- The unit morphism of the factorization is that of the composite of the quotient functors.
  (lift_ε (functor _ ⋙ functor _) _).trans (by simp)

@[simp]
theorem liftSupQuotQuotMk_η : Functor.OplaxMonoidal.η (liftSupQuotQuotMk r s) = 𝟙 _ :=
  -- The counit morphism of the factorization is that of the composite of the quotient functors,
  -- which `simp` reduces to an identity. That identity is stated at the class of the class of
  -- `𝟙_ C`, the goal's at the image of `𝟙_ _` under `liftSupQuotQuotMk r s`: the same object once
  -- the lift is unfolded (`liftSupQuotQuotMk_obj`), which `rfl` does. The objects cannot be
  -- rewritten, since the identities depend on them.
  (lift_η (functor _ ⋙ functor _) _).trans (by simp; rfl)

@[simp]
theorem liftSupQuotQuotMk_μ (X Y : Quotient (MonoidalClosure (r ⊔ s))) :
    Functor.LaxMonoidal.μ (liftSupQuotQuotMk r s) X Y = 𝟙 _ :=
  -- The tensorator of the factorization is that of the composite of the quotient functors. As for
  -- `liftSupQuotQuotMk_η`, `rfl` matches the identity `simp` leaves, at the tensor product of the
  -- classes of the classes of `X.as` and `Y.as`, with the goal's by unfolding the lift.
  (lift_μ (functor _ ⋙ functor _) _ X.as Y.as).trans (by simp; rfl)

@[simp]
theorem liftSupQuotQuotMk_δ (X Y : Quotient (MonoidalClosure (r ⊔ s))) :
    Functor.OplaxMonoidal.δ (liftSupQuotQuotMk r s) X Y = 𝟙 _ :=
  -- The inverse tensorator of the factorization is that of the composite of the quotient functors.
  -- As for `liftSupQuotQuotMk_μ`, `rfl` unfolds the lift in the objects of the remaining identity.
  (lift_δ (functor _ ⋙ functor _) _ X.as Y.as).trans (by simp; rfl)

instance : (quotQuotEquivalenceQuotSup r s).functor.Monoidal :=
  inferInstanceAs (quotQuotToQuotSup r s).Monoidal

instance : (quotQuotEquivalenceQuotSup r s).inverse.Monoidal :=
  inferInstanceAs (liftSupQuotQuotMk r s).Monoidal

/-- The equivalence between the iterated quotient and the quotient by the join is monoidal. -/
instance quotQuotEquivalenceQuotSup_isMonoidal :
    (quotQuotEquivalenceQuotSup r s).IsMonoidal where
  -- The structure morphisms of both comparison functors, and the components of the unit and of the
  -- counit of the equivalence, are identities.
  leftAdjoint_ε := (liftSupQuotQuotMk_ε r s).trans
    ((Category.id_comp _).trans ((liftSupQuotQuotMk r s).map_id _)).symm
  leftAdjoint_μ X Y := (liftSupQuotQuotMk_μ r s X Y).trans
    ((Category.id_comp _).trans ((congrArg (liftSupQuotQuotMk r s).map
      ((Category.id_comp _).trans (id_tensorHom_id _ _))).trans
        ((liftSupQuotQuotMk r s).map_id _))).symm

section Braided

variable [BraidedCategory C]

/-- The comparison functor `quotQuotToQuotSup` is braided. -/
noncomputable instance : (quotQuotToQuotSup r s).Braided :=
  liftBraided _ _ _

/-- The comparison functor `liftSupQuotQuotMk` is braided. -/
noncomputable instance : (liftSupQuotQuotMk r s).Braided :=
  liftBraided _ _ _

noncomputable instance : (quotQuotEquivalenceQuotSup r s).functor.Braided :=
  inferInstanceAs (quotQuotToQuotSup r s).Braided

noncomputable instance : (quotQuotEquivalenceQuotSup r s).inverse.Braided :=
  inferInstanceAs (liftSupQuotQuotMk r s).Braided

end Braided

/-! ### Chosen duals

Instance search does not see that the comparison functors send classes to classes, so the statements
below name the descended dual of the image object explicitly. -/

/-- The comparison functor `quotQuotToQuotSup` preserves chosen right duals on the nose: its
comparison between the image of a right dual and the right dual of the image is the identity. -/
@[simp]
theorem quotQuotToQuotSup_mapRightDualIso
    (X : Quotient (MonoidalClosure (s.map (functor (MonoidalClosure r))))) [HasRightDual X.as.as] :
    (quotQuotToQuotSup r s).mapRightDualIso X (_hFX := instHasRightDualObj X.as.as) = Iso.refl _ :=
  (lift_mapRightDualIso _ _ X (hFX := _)).trans
    ((lift_mapRightDualIso _ _ X.as (hFX := _)).trans (functor_mapRightDualIso X.as.as))

/-- The comparison functor `liftSupQuotQuotMk` preserves chosen right duals on the nose: its
comparison between the image of a right dual and the right dual of the image is the identity. -/
@[simp]
theorem liftSupQuotQuotMk_mapRightDualIso (X : Quotient (MonoidalClosure (r ⊔ s)))
    [HasRightDual X.as] :
    (liftSupQuotQuotMk r s).mapRightDualIso X
      (_hFX := instHasRightDualObj ((functor _).obj X.as)) = Iso.refl _ := by
  refine (lift_mapRightDualIso _ _ X (hFX := _)).trans
    ((Functor.mapRightDualIso_comp _ X.as).trans ?_)
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.refl_hom]
  rw [functor_mapRightDualIso_hom, Functor.map_id, Category.id_comp]
  exact functor_mapRightDualIso_hom ((functor _).obj X.as)

/-- The comparison functor `quotQuotToQuotSup` preserves chosen left duals on the nose: its
comparison between the image of a left dual and the left dual of the image is the identity. -/
@[simp]
theorem quotQuotToQuotSup_mapLeftDualIso
    (X : Quotient (MonoidalClosure (s.map (functor (MonoidalClosure r))))) [HasLeftDual X.as.as] :
    (quotQuotToQuotSup r s).mapLeftDualIso X (_hFY := instHasLeftDualObj X.as.as) = Iso.refl _ :=
  (lift_mapLeftDualIso _ _ X (hFX := _)).trans
    ((lift_mapLeftDualIso _ _ X.as (hFX := _)).trans (functor_mapLeftDualIso X.as.as))

/-- The comparison functor `liftSupQuotQuotMk` preserves chosen left duals on the nose: its
comparison between the image of a left dual and the left dual of the image is the identity. -/
@[simp]
theorem liftSupQuotQuotMk_mapLeftDualIso (X : Quotient (MonoidalClosure (r ⊔ s)))
    [HasLeftDual X.as] :
    (liftSupQuotQuotMk r s).mapLeftDualIso X
      (_hFY := instHasLeftDualObj ((functor _).obj X.as)) = Iso.refl _ := by
  refine (lift_mapLeftDualIso _ _ X (hFX := _)).trans
    ((Functor.mapLeftDualIso_comp _ X.as).trans ?_)
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.refl_hom]
  rw [functor_mapLeftDualIso_hom, Functor.map_id, Category.id_comp]
  exact functor_mapLeftDualIso_hom ((functor _).obj X.as)

end CategoryTheory.Quotient
