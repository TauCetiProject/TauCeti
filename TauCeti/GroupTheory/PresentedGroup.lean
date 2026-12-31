/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Words and changes of relators in presented groups

A signed word is a list of pairs `(x, b)`, with `true` denoting a generator and `false` its
inverse. This file gives the product formula for the image of such a word under the quotient map
to a presented group. The corresponding formulas for free groups are in
`TauCeti.GroupTheory.FreeGroup.Basic`.

Equality of the normal closures of two relator sets gives a canonical isomorphism of the
presented groups, preserving the image of every word. Imposing further relators `S` on the group
presented by `R` is the quotient by the normal closure of their images.

Generators that occur in no relator span a free factor of the presented group.

A group presented on finitely many generators is finitely generated.

## Main results

* `PresentedGroup.mk_mk`: the class of a word is the product of its signed generators.
* `PresentedGroup.exists_comp_mk_eq_iff`: a homomorphism from the free group factors through the
  presented group exactly when it kills every relator.
* `PresentedGroup.fg`: a group presented on finitely many generators is finitely generated.
* `PresentedGroup.unionEquivQuotient`: the group presented by `R ∪ S` is the quotient of the
  group presented by `R` by the normal closure of the images of `S`.
* `PresentedGroup.equivQuotientNormalClosure`: the group presented by a set of relators is the
  quotient of the free group by the normal closure of those relators.
* `PresentedGroup.emptyEquivFreeGroup`: the group presented without relators is free.
* `PresentedGroup.equivCoprodFreeGroup`: if the relators only involve the generators from a part
  `α` of the generators `α ⊕ β`, the presented group is the free product of the group presented
  on `α` and the free group on `β`.
-/

public section

namespace PresentedGroup

/-- The presented-group generator is the image of the corresponding free-group generator. -/
theorem of_eq_mk_of {ι : Type*} {rels : Set (FreeGroup ι)} (i : ι) :
    PresentedGroup.of (rels := rels) i = PresentedGroup.mk rels (FreeGroup.of i) :=
  rfl

/-- Lifting the canonical generators is the quotient map on every free-group element. -/
@[simp]
theorem lift_of_eq_mk {α : Type*} {rels : Set (FreeGroup α)} (x : FreeGroup α) :
    FreeGroup.lift (of : α → PresentedGroup rels) x = mk rels x :=
  (FreeGroup.lift_unique (mk rels) (fun _ => rfl)).symm

/-- Lifting the values of a homomorphism at the canonical generators gives its composite with the
quotient map. -/
theorem freeGroupLift_comp_of {α G : Type*} [Group G] {rels : Set (FreeGroup α)}
    (φ : PresentedGroup rels →* G) :
    FreeGroup.lift (fun x ↦ φ (of x)) = φ.comp (mk rels) :=
  FreeGroup.ext_hom _ _ fun x ↦ by rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, of_eq_mk_of]

/-- The induced homomorphism evaluates a presented word by the free-group lift. -/
@[simp]
theorem toGroup_mk {α G : Type*} [Group G] {f : α → G} {rels : Set (FreeGroup α)}
    (h : ∀ r ∈ rels, FreeGroup.lift f r = 1) (x : FreeGroup α) :
    toGroup h (mk rels x) = FreeGroup.lift f x := (rfl)

/-- **The universal property of a presented group**: a homomorphism from the free group factors
through the presented group exactly when it kills every relator. -/
theorem exists_comp_mk_eq_iff {α G : Type*} [Group G] {rels : Set (FreeGroup α)}
    (f : FreeGroup α →* G) :
    (∃ φ : PresentedGroup rels →* G, φ.comp (mk rels) = f) ↔ ∀ r ∈ rels, f r = 1 := by
  constructor
  · rintro ⟨φ, rfl⟩ r hr
    rw [MonoidHom.comp_apply, one_of_mem hr, map_one]
  · intro h
    obtain ⟨g, rfl⟩ := FreeGroup.lift.surjective f
    exact ⟨toGroup h, MonoidHom.ext (toGroup_mk h)⟩

/-- The homomorphism of presented groups induced by a homomorphism of free groups sends the class
of a word to the class of its image. -/
@[simp]
theorem map_mk {α β : Type*} (f : FreeGroup α →* FreeGroup β) {s : Set (FreeGroup α)}
    {t : Set (FreeGroup β)} (hst : s.MapsTo f t) (x : FreeGroup α) :
    PresentedGroup.map f hst (mk s x) = mk t (f x) := (rfl)

/-- The homomorphism of presented groups induced by a homomorphism of free groups sends a
generator to the class of its image. -/
@[simp]
theorem map_of {α β : Type*} (f : FreeGroup α →* FreeGroup β) {s : Set (FreeGroup α)}
    {t : Set (FreeGroup β)} (hst : s.MapsTo f t) (a : α) :
    PresentedGroup.map f hst (of a) = mk t (f (FreeGroup.of a)) := (rfl)

/-- Relator sets with the same normal closure present canonically isomorphic groups. -/
def equivOfNormalClosureEq {α : Type*} {S T : Set (FreeGroup α)}
    (h : Subgroup.normalClosure S = Subgroup.normalClosure T) :
    PresentedGroup S ≃* PresentedGroup T where
  toFun := QuotientGroup.quotientMulEquivOfEq h
  invFun := (QuotientGroup.quotientMulEquivOfEq h).symm
  left_inv := (QuotientGroup.quotientMulEquivOfEq h).left_inv
  right_inv := (QuotientGroup.quotientMulEquivOfEq h).right_inv
  map_mul' := (QuotientGroup.quotientMulEquivOfEq h).map_mul

/-- The canonical change of relators preserves every word. -/
@[simp]
theorem equivOfNormalClosureEq_mk {α : Type*} {S T : Set (FreeGroup α)}
    (h : Subgroup.normalClosure S = Subgroup.normalClosure T) (w : FreeGroup α) :
    equivOfNormalClosureEq h (mk S w) = mk T w :=
  QuotientGroup.quotientMulEquivOfEq_mk h w

/-- The canonical change of relators preserves every generator. -/
@[simp]
theorem equivOfNormalClosureEq_of {α : Type*} {S T : Set (FreeGroup α)}
    (h : Subgroup.normalClosure S = Subgroup.normalClosure T) (a : α) :
    equivOfNormalClosureEq h (of a) = of a :=
  equivOfNormalClosureEq_mk h (FreeGroup.of a)

/-- The inverse change of relators also preserves every word. -/
@[simp]
theorem equivOfNormalClosureEq_symm_mk {α : Type*} {S T : Set (FreeGroup α)}
    (h : Subgroup.normalClosure S = Subgroup.normalClosure T) (w : FreeGroup α) :
    (equivOfNormalClosureEq h).symm (mk T w) = mk S w := by
  apply (equivOfNormalClosureEq h).injective
  simp

/-- The inverse change of relators also preserves every generator. -/
@[simp]
theorem equivOfNormalClosureEq_symm_of {α : Type*} {S T : Set (FreeGroup α)}
    (h : Subgroup.normalClosure S = Subgroup.normalClosure T) (a : α) :
    (equivOfNormalClosureEq h).symm (of a) = of a :=
  equivOfNormalClosureEq_symm_mk h (FreeGroup.of a)

/-- Relabeling generators relabels every word by the induced free-group isomorphism. -/
@[simp]
theorem equivPresentedGroup_mk {α β : Type*} (S : Set (FreeGroup α)) (e : α ≃ β)
    (w : FreeGroup α) :
    equivPresentedGroup S e (mk S w) = mk _ (FreeGroup.freeGroupCongr e w) :=
  (rfl)

/-- The group presented by generators `α` and relators `rels` is the quotient of the free group on
`α` by the normal closure of `rels`. -/
@[expose] def equivQuotientNormalClosure {α : Type*} (rels : Set (FreeGroup α)) :
    PresentedGroup rels ≃* FreeGroup α ⧸ Subgroup.normalClosure rels where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The inverse identification sends the class of a free-group element to its image in the
presented group. -/
@[simp]
theorem equivQuotientNormalClosure_symm_mk {α : Type*} (rels : Set (FreeGroup α))
    (w : FreeGroup α) :
    (equivQuotientNormalClosure rels).symm
        (w : FreeGroup α ⧸ Subgroup.normalClosure rels) = mk rels w :=
  -- `PresentedGroup rels` is defined as this quotient, and both maps send `w` to its class.
  (rfl)

/-- A group presented by generators and no relators is the free group on these generators. -/
def emptyEquivFreeGroup {α : Type*} : PresentedGroup (∅ : Set (FreeGroup α)) ≃* FreeGroup α :=
  (QuotientGroup.quotientMulEquivOfEq Subgroup.normalClosure_empty).trans QuotientGroup.quotientBot

@[simp]
theorem emptyEquivFreeGroup_mk {α : Type*} (w : FreeGroup α) :
    emptyEquivFreeGroup (mk ∅ w) = w := (rfl)

@[simp]
theorem emptyEquivFreeGroup_of {α : Type*} (a : α) :
    emptyEquivFreeGroup (of (rels := ∅) a) = FreeGroup.of a := (rfl)

@[simp]
theorem emptyEquivFreeGroup_symm_apply {α : Type*} (w : FreeGroup α) :
    emptyEquivFreeGroup.symm w = mk ∅ w := (rfl)

/-- The image of a word in a presented group is the product of the images of its signed
letters. -/
theorem mk_mk {α : Type*} (S : Set (FreeGroup α)) (L : List (α × Bool)) :
    mk S (FreeGroup.mk L) =
      (L.map fun p => cond p.2 (of p.1) (of p.1)⁻¹).prod :=
  (mk S).apply_freeGroup_mk L

/-- A group presented on finitely many generators is finitely generated. -/
instance fg {α : Type*} [Finite α] (rels : Set (FreeGroup α)) : Group.FG (PresentedGroup rels) :=
  Group.fg_of_surjective (mk_surjective rels)

section Union

variable {α : Type*} (R S : Set (FreeGroup α))

/-- **Imposing further relators is passing to a quotient.** The group presented by the relators
`R ∪ S` is the quotient of the group presented by `R` by the normal closure of the images of the
relators `S`; every word is sent to the class of its image. It is an instance of Noether's third
isomorphism theorem for the normal closures of `R` and of `R ∪ S`. -/
def unionEquivQuotient :
    PresentedGroup (R ∪ S) ≃* PresentedGroup R ⧸ Subgroup.normalClosure (mk R '' S) :=
  (QuotientGroup.quotientQuotientEquivQuotient _ _
    (Subgroup.normalClosure_mono Set.subset_union_left)).symm.trans <|
    QuotientGroup.quotientMulEquivOfEq
      (N := Subgroup.normalClosure (QuotientGroup.mk' (Subgroup.normalClosure R) '' S)) <| by
      rw [Subgroup.normalClosure_union, Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq,
        Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective _)]

/-- The quotient description of `PresentedGroup (R ∪ S)` sends a word to the class of its
image in `PresentedGroup R`. -/
@[simp]
theorem unionEquivQuotient_mk (w : FreeGroup α) :
    unionEquivQuotient R S (mk (R ∪ S) w) =
      ((mk R w : PresentedGroup R) : PresentedGroup R ⧸ Subgroup.normalClosure (mk R '' S)) :=
  (rfl)

/-- The quotient description sends a generator to the class of the generator. -/
@[simp]
theorem unionEquivQuotient_of (a : α) :
    unionEquivQuotient R S (of a) =
      ((of a : PresentedGroup R) : PresentedGroup R ⧸ Subgroup.normalClosure (mk R '' S)) :=
  unionEquivQuotient_mk R S (FreeGroup.of a)

/-- The inverse of the quotient description sends the class of the image of a word to the class
of the word. -/
@[simp]
theorem unionEquivQuotient_symm_mk (w : FreeGroup α) :
    (unionEquivQuotient R S).symm
        ((mk R w : PresentedGroup R) : PresentedGroup R ⧸ Subgroup.normalClosure (mk R '' S)) =
      mk (R ∪ S) w :=
  (rfl)

/-- The inverse of the quotient description sends the class of a generator to the generator. -/
@[simp]
theorem unionEquivQuotient_symm_of (a : α) :
    (unionEquivQuotient R S).symm
        ((of a : PresentedGroup R) : PresentedGroup R ⧸ Subgroup.normalClosure (mk R '' S)) =
      of a :=
  unionEquivQuotient_symm_mk R S (FreeGroup.of a)

end Union

section CoprodFreeGroup

variable {α β γ : Type*} (rels : Set (FreeGroup α)) (e : α ⊕ β ≃ γ)

/-- Generators occurring in no relator span a free factor: if the generators `γ` split as
`α ⊕ β` and the relators are words in the generators from `α`, then the presented group is the
free product of the group presented by these relators on `α` and the free group on `β`. This is
the free product of presentations `PresentedGroup.coprodPresentations`, with no relators on `β`. -/
def equivCoprodFreeGroup :
    PresentedGroup (FreeGroup.map (e ∘ Sum.inl) '' rels) ≃*
      Monoid.Coprod (PresentedGroup rels) (FreeGroup β) :=
  (equivOfNormalClosureEq <| congrArg _ <| by
      simp [Set.image_image, ← FreeGroup.map.comp]).trans <|
    (equivPresentedGroup _ e).symm.trans <| (coprodPresentations rels ∅).trans <|
      MulEquiv.coprodCongr (.refl _) emptyEquivFreeGroup

/-- The free-factor isomorphism sends a generator of `γ` to the generator of the factor it comes
from. -/
@[simp]
theorem equivCoprodFreeGroup_of (c : γ) :
    equivCoprodFreeGroup rels e (of c) =
      Sum.elim (fun a => Monoid.Coprod.inl (of a)) (fun b => Monoid.Coprod.inr (FreeGroup.of b))
        (e.symm c) := by
  obtain ⟨c, rfl⟩ := e.surjective c
  cases c <;>
    simp [equivCoprodFreeGroup, coprodPresentations, toCoprod, equivPresentedGroup_symm_apply_of]

/-- The free-factor isomorphism sends the class of a word to the product of the images of its
letters. -/
@[simp]
theorem equivCoprodFreeGroup_mk (w : FreeGroup γ) :
    equivCoprodFreeGroup rels e (mk _ w) =
      FreeGroup.lift (fun c => Sum.elim (fun a => Monoid.Coprod.inl (of a))
        (fun b => Monoid.Coprod.inr (FreeGroup.of b)) (e.symm c)) w :=
  FreeGroup.lift_unique ((equivCoprodFreeGroup rels e).toMonoidHom.comp (mk _))
    (equivCoprodFreeGroup_of rels e)

@[simp]
theorem equivCoprodFreeGroup_symm_inl_of (a : α) :
    (equivCoprodFreeGroup rels e).symm (Monoid.Coprod.inl (of a)) = of (e (Sum.inl a)) := by
  simp [MulEquiv.symm_apply_eq]

/-- The inverse of the free-factor isomorphism relabels a word of the presented factor along
`e ∘ Sum.inl`. -/
@[simp]
theorem equivCoprodFreeGroup_symm_inl_mk (w : FreeGroup α) :
    (equivCoprodFreeGroup rels e).symm (Monoid.Coprod.inl (mk rels w)) =
      mk _ (FreeGroup.map (e ∘ Sum.inl) w) :=
  DFunLike.congr_fun (FreeGroup.ext_hom
    ((equivCoprodFreeGroup rels e).symm.toMonoidHom.comp (Monoid.Coprod.inl.comp (mk rels)))
    ((mk _).comp (FreeGroup.map (e ∘ Sum.inl))) (equivCoprodFreeGroup_symm_inl_of rels e)) w

@[simp]
theorem equivCoprodFreeGroup_symm_inr_of (b : β) :
    (equivCoprodFreeGroup rels e).symm (Monoid.Coprod.inr (FreeGroup.of b)) =
      of (e (Sum.inr b)) := by
  simp [MulEquiv.symm_apply_eq]

end CoprodFreeGroup

end PresentedGroup
