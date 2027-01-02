/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.RightFreeBiset
public import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The Burnside module of two groups

For groups `G` and `H`, the Burnside module `A(G, H)` is the Grothendieck group of right-free
`(G, H)`-bisets with finitely many right orbits, under disjoint union. For finite `G` and `H` these
are the finite sets with commuting actions of `G` on the left and `H` on the right, the action of
`H` being free. Such a set is a principal `H`-bundle over a finite `G`-set, so it gives a finite
covering of `BG` with a map from its total space to `BH`, and hence a stable map from `BG` to `BH`.
This is how `A(G, H)` describes stable maps between classifying spaces.

As in `TauCeti.GroupTheory.GroupAction.RightFreeBiset`, a biset is a set with an action of
`G × H`, where `(g, h)` acts as `x ↦ g x h⁻¹`. Only the number of right orbits is required to be
finite, so that the definition also has content for infinite `H`. The construction does not use
inverses in `G`, and is stated for a monoid `G`.

## Main definitions and results

* `TauCeti.BurnsideModule G H`: the group `A(G, H)`.
* `TauCeti.BurnsideModule.mk G H X`: the class of a biset `X`, in any universe. It depends only on
  the isomorphism class (`TauCeti.BurnsideModule.mk_congr`) and takes finite disjoint unions to sums
  (`TauCeti.BurnsideModule.mk_sum`, `TauCeti.BurnsideModule.mk_sigma`).
* `TauCeti.BurnsideModule.lift`, `TauCeti.BurnsideModule.hom_ext`: the universal property. An
  isomorphism invariant of bisets that is additive on disjoint unions extends uniquely to a
  homomorphism from `A(G, H)`.
* `TauCeti.BurnsideModule.exists_eq_mk_sub_mk`: every element is a difference of two classes.
* `TauCeti.BurnsideModule.augmentation`: the homomorphism `A(G, H) →+ ℤ` counting right orbits.

## References

* W. Dwyer, E. Friedlander and S. Mitchell, *The generalized Burnside ring and the
  K-theory of a ring with roots of unity*, K-Theory 6 (1992), §2.
-/

public section

namespace TauCeti

universe u v w w'

variable (G : Type u) (H : Type v) [Monoid G] [Group H]

namespace BurnsideModule

/-- A biset carried by one of the standard sets `Fin n × H`. Every right-free biset with finitely
many right orbits is isomorphic to one of these, whatever its universe. -/
private structure Model where
  /-- The parameter `n` of the standard set `Fin n × H`. -/
  rank : ℕ
  /-- The action on the standard set. -/
  [action : MulAction (G × H) (Fin rank × H)]
  /-- The action is right-free with finitely many right orbits. -/
  [isFinite : IsRightFreeBisetWithFiniteRightOrbits G H (Fin rank × H)]

attribute [local instance] Model.action Model.isFinite

/-- Isomorphism of standard bisets. -/
private instance Model.setoid : Setoid (Model G H) where
  r P Q := ∃ e : Fin P.rank × H ≃ Fin Q.rank × H, ∀ (a : G × H) x, e (a • x) = a • e x
  iseqv :=
    { refl := fun _ ↦ ⟨.refl _, fun _ _ ↦ rfl⟩
      symm := fun ⟨e, he⟩ ↦ ⟨e.symm, fun a x ↦ by rw [e.symm_apply_eq, he, e.apply_symm_apply]⟩
      trans := fun ⟨e, he⟩ ⟨f, hf⟩ ↦ ⟨e.trans f, fun a x ↦ by simp [he, hf]⟩ }

/-- Isomorphism classes of right-free bisets with finitely many right orbits. -/
private def IsoClass : Type (max u v) := Quotient (Model.setoid G H)

private theorem exists_model (X : Type w) [MulAction (G × H) X]
    [IsRightFreeBisetWithFiniteRightOrbits G H X] :
    ∃ (P : Model G H) (e : X ≃ Fin P.rank × H), ∀ (a : G × H) x, e (a • x) = a • e x := by
  obtain ⟨n, _, _, e, he⟩ := IsRightFreeBisetWithFiniteRightOrbits.exists_equiv_fin_prod G H X
  exact ⟨⟨n⟩, e, he⟩

/-- The isomorphism class of a biset in any universe. -/
private noncomputable def isoClass (X : Type w) [MulAction (G × H) X]
    [IsRightFreeBisetWithFiniteRightOrbits G H X] : IsoClass G H :=
  Quotient.mk _ (exists_model G H X).choose

variable {G H}

private theorem isoClass_congr {X : Type w} {Y : Type w'} [MulAction (G × H) X]
    [MulAction (G × H) Y] [IsRightFreeBisetWithFiniteRightOrbits G H X]
    [IsRightFreeBisetWithFiniteRightOrbits G H Y]
    (e : X ≃ Y) (he : ∀ (a : G × H) x, e (a • x) = a • e x) :
    isoClass G H X = isoClass G H Y := by
  obtain ⟨f, hf⟩ := (exists_model G H X).choose_spec
  obtain ⟨g, hg⟩ := (exists_model G H Y).choose_spec
  refine Quotient.sound ⟨(f.symm.trans e).trans g, fun a x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := f.surjective x
  rw [← hf]
  simp [he, hg]

private theorem mk_eq_isoClass (P : Model G H) :
    (Quotient.mk _ P : IsoClass G H) = isoClass G H (Fin P.rank × H) :=
  Quotient.sound (exists_model G H (Fin P.rank × H)).choose_spec

/-- Every isomorphism class is represented in the universe of `H`. -/
private theorem IsoClass.ind {p : IsoClass G H → Prop}
    (h : ∀ (X : Type v) [MulAction (G × H) X] [IsRightFreeBisetWithFiniteRightOrbits G H X],
      p (isoClass G H X)) (c : IsoClass G H) : p c := by
  induction c using Quotient.inductionOn with
  | h P => exact mk_eq_isoClass P ▸ h _

/-- Addition of isomorphism classes is disjoint union. -/
private noncomputable instance : Add (IsoClass G H) where
  add := Quotient.map₂ (fun P Q ↦ (exists_model G H ((Fin P.rank × H) ⊕ (Fin Q.rank × H))).choose)
    fun _ _ ⟨e, he⟩ _ _ ⟨f, hf⟩ ↦ Quotient.exact <| isoClass_congr (e.sumCongr f) fun a x ↦ by
      cases x <;> simp [he, hf]

private theorem isoClass_sum (X : Type w) (Y : Type w') [MulAction (G × H) X]
    [MulAction (G × H) Y] [IsRightFreeBisetWithFiniteRightOrbits G H X]
    [IsRightFreeBisetWithFiniteRightOrbits G H Y] :
    isoClass G H (X ⊕ Y) = isoClass G H X + isoClass G H Y := by
  obtain ⟨e, he⟩ := (exists_model G H X).choose_spec
  obtain ⟨f, hf⟩ := (exists_model G H Y).choose_spec
  exact isoClass_congr (e.sumCongr f) fun a x ↦ by cases x <;> simp [he, hf]

/-- The zero class is the class of the empty biset. -/
private noncomputable instance : Zero (IsoClass G H) where
  zero := isoClass G H (Σ _ : Empty, G × H)

private theorem isoClass_of_isEmpty (X : Type w) [MulAction (G × H) X] [IsEmpty X] :
    isoClass G H X = 0 :=
  isoClass_congr (.equivOfIsEmpty _ _) fun _ x ↦ isEmptyElim x

private theorem IsoClass.zero_add' (a : IsoClass G H) : 0 + a = a := by
  induction a using IsoClass.ind with | h X => ?_
  rw [← isoClass_of_isEmpty (Σ _ : Empty, G × H), ← isoClass_sum]
  exact isoClass_congr (.emptySum _ X) fun a x ↦ by rcases x with x | x <;> [cases x.1; simp]

private theorem IsoClass.add_comm' (a b : IsoClass G H) : a + b = b + a := by
  induction a using IsoClass.ind with | h X => ?_
  induction b using IsoClass.ind with | h Y => ?_
  simp only [← isoClass_sum]
  exact isoClass_congr (.sumComm X Y) fun a x ↦ by cases x <;> simp

private noncomputable instance : AddCommMonoid (IsoClass G H) where
  add_assoc a b c := by
    induction a using IsoClass.ind with | h X => ?_
    induction b using IsoClass.ind with | h Y => ?_
    induction c using IsoClass.ind with | h Z => ?_
    simp only [← isoClass_sum]
    exact isoClass_congr (.sumAssoc X Y Z) fun a x ↦ by rcases x with (x | x) | x <;> simp
  add_comm := IsoClass.add_comm'
  zero_add := IsoClass.zero_add'
  add_zero a := (IsoClass.add_comm' a 0).trans a.zero_add'
  nsmul := nsmulRec

end BurnsideModule

/-- The Burnside module `A(G, H)`: the Grothendieck group, under disjoint union, of the
isomorphism classes of right-free `(G, H)`-bisets with finitely many right orbits. -/
def BurnsideModule (G : Type u) (H : Type v) [Monoid G] [Group H] : Type (max u v) :=
  Algebra.GrothendieckAddGroup (BurnsideModule.IsoClass G H)

namespace BurnsideModule

variable {G H}

attribute [local instance] Model.action Model.isFinite

@[no_expose]
noncomputable instance : AddCommGroup (BurnsideModule G H) :=
  inferInstanceAs (AddCommGroup (Algebra.GrothendieckAddGroup (IsoClass G H)))

/-- The inclusion of the monoid of isomorphism classes. -/
private noncomputable def ofIsoClass : IsoClass G H →+ BurnsideModule G H :=
  Algebra.GrothendieckAddGroup.of

variable (G H) in
/-- The class in the Burnside module of a right-free biset with finitely many right orbits. -/
noncomputable def mk (X : Type w) [MulAction (G × H) X]
    [IsRightFreeBisetWithFiniteRightOrbits G H X] : BurnsideModule G H :=
  ofIsoClass (isoClass G H X)

section mk

variable {X : Type w} {Y : Type w'} [MulAction (G × H) X] [MulAction (G × H) Y]
  [IsRightFreeBisetWithFiniteRightOrbits G H X] [IsRightFreeBisetWithFiniteRightOrbits G H Y]

/-- Isomorphic bisets have the same class. -/
theorem mk_congr (e : X ≃ Y) (he : ∀ (a : G × H) x, e (a • x) = a • e x) :
    mk G H X = mk G H Y :=
  congrArg _ (isoClass_congr e he)

variable (X Y) in
/-- The class of a disjoint union is the sum of the classes. -/
@[simp]
theorem mk_sum : mk G H (X ⊕ Y) = mk G H X + mk G H Y :=
  (congrArg _ (isoClass_sum X Y)).trans (map_add _ _ _)

end mk

/-- The class of the empty biset is zero. -/
@[simp]
theorem mk_of_isEmpty {X : Type w} [MulAction (G × H) X] [IsEmpty X] : mk G H X = 0 :=
  (congrArg _ (isoClass_of_isEmpty X)).trans (map_zero _)

/-- The class of a finite disjoint union is the sum of the classes. -/
@[simp]
theorem mk_sigma {ι : Type*} [Fintype ι] (Z : ι → Type w) [∀ i, MulAction (G × H) (Z i)]
    [∀ i, IsRightFreeBisetWithFiniteRightOrbits G H (Z i)] :
    mk G H (Σ i, Z i) = ∑ i, mk G H (Z i) := by
  refine Fintype.induction_empty_option (P := fun ι _ ↦ ∀ (Z : ι → Type w)
    [∀ i, MulAction (G × H) (Z i)] [∀ i, IsRightFreeBisetWithFiniteRightOrbits G H (Z i)],
    mk G H (Σ i, Z i) = ∑ i, mk G H (Z i)) ?_ ?_ ?_ ι Z
  · intro α β _ e ih Z _ _
    let := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← ih fun i ↦ Z (e i)]
    exact (mk_congr (.sigmaCongrLeft e) fun _ _ ↦ rfl).symm
  · simp
  · intro α _ ih Z _ _
    -- Write `Option α` as `α ⊕ PUnit` and distribute the disjoint union over the sum.
    let e : (Σ i, Z i) ≃ (Σ i, Z (some i)) ⊕ Σ _ : PUnit, Z none :=
      (Equiv.sigmaCongrLeft (β := Z) (Equiv.optionEquivSumPUnit.{0} α).symm).symm.trans
        (Equiv.sumSigmaDistrib _)
    have he (a : G × H) (z : Σ i, Z i) : e (a • z) = a • e z := by
      obtain ⟨_ | i, z⟩ := z <;> rfl
    rw [mk_congr e he, mk_sum, ih, mk_congr (Equiv.uniqueSigma _) fun _ _ ↦ rfl,
      Fintype.sum_option, add_comm]

/-- Every element of the Burnside module is a difference of classes of bisets. -/
theorem exists_eq_mk_sub_mk (a : BurnsideModule G H) :
    ∃ (X Y : Type v) (_ : MulAction (G × H) X) (_ : MulAction (G × H) Y)
      (_ : IsRightFreeBisetWithFiniteRightOrbits G H X)
      (_ : IsRightFreeBisetWithFiniteRightOrbits G H Y),
      a = mk G H X - mk G H Y := by
  obtain ⟨b, c, h⟩ := Algebra.GrothendieckAddGroup.exists_add_of_eq_of a
  induction b using IsoClass.ind with | h X => ?_
  induction c using IsoClass.ind with | h Y => ?_
  -- `mk` is by definition the inclusion of the isomorphism class in the Grothendieck group.
  change a + mk G H Y = mk G H X at h
  exact ⟨X, Y, _, _, _, _, eq_sub_of_add_eq h⟩

/-- Homomorphisms out of the Burnside module agree if they agree on classes of bisets. -/
@[ext]
theorem hom_ext {A : Type*} [AddMonoid A] {f g : BurnsideModule G H →+ A}
    (h : ∀ (X : Type v) [MulAction (G × H) X] [IsRightFreeBisetWithFiniteRightOrbits G H X],
      f (mk G H X) = g (mk G H X)) : f = g := by
  refine DFunLike.ext _ _ fun a ↦ ?_
  obtain ⟨X, Y, _, _, _, _, rfl⟩ := exists_eq_mk_sub_mk a
  have hY := (AddGroup.isAddUnit (mk G H Y)).map f
  refine hY.add_right_cancel ?_
  rw [← map_add, sub_add_cancel, h, h Y, ← map_add, sub_add_cancel]

section lift

variable {A : Type*} [AddCommGroup A]
    (f : ∀ (X : Type v) [MulAction (G × H) X] [IsRightFreeBisetWithFiniteRightOrbits G H X], A)
    (hcongr : ∀ (X Y : Type v) [MulAction (G × H) X] [MulAction (G × H) Y]
      [IsRightFreeBisetWithFiniteRightOrbits G H X]
      [IsRightFreeBisetWithFiniteRightOrbits G H Y] (e : X ≃ Y),
      (∀ (a : G × H) x, e (a • x) = a • e x) → f X = f Y)
    (hadd : ∀ (X Y : Type v) [MulAction (G × H) X] [MulAction (G × H) Y]
      [IsRightFreeBisetWithFiniteRightOrbits G H X] [IsRightFreeBisetWithFiniteRightOrbits G H Y],
      f (X ⊕ Y) = f X + f Y)

/-- The value of an invariant on isomorphism classes, before additivity is used. -/
private def isoClassValue (c : IsoClass G H) : A :=
  Quotient.lift (s := Model.setoid G H) (fun P ↦ f (Fin P.rank × H))
    (fun _ _ ⟨e, he⟩ ↦ hcongr _ _ e he) c

omit [AddCommGroup A] in
private theorem isoClassValue_isoClass (X : Type v) [MulAction (G × H) X]
    [IsRightFreeBisetWithFiniteRightOrbits G H X] :
    isoClassValue f hcongr (isoClass G H X) = f X := by
  obtain ⟨e, he⟩ := (exists_model G H X).choose_spec
  exact (hcongr _ _ e he).symm

include hadd in
private theorem isoClassValue_add (a b : IsoClass G H) :
    isoClassValue f hcongr (a + b) = isoClassValue f hcongr a + isoClassValue f hcongr b := by
  induction a using IsoClass.ind with | h X => ?_
  induction b using IsoClass.ind with | h Y => ?_
  simp only [← isoClass_sum, isoClassValue_isoClass, hadd]

/-- The homomorphism out of the Burnside module given by an isomorphism invariant of bisets that is
additive on disjoint unions. It suffices to define the invariant in the universe of `H`. -/
noncomputable def lift : BurnsideModule G H →+ A :=
  Algebra.GrothendieckAddGroup.lift
    { toFun := isoClassValue f hcongr
      map_zero' := by simpa using isoClassValue_add f hcongr hadd 0 0
      map_add' := isoClassValue_add f hcongr hadd }

/-- The lifted homomorphism has the prescribed values. -/
@[simp]
theorem lift_mk (X : Type v) [MulAction (G × H) X] [IsRightFreeBisetWithFiniteRightOrbits G H X] :
    lift f hcongr hadd (mk G H X) = f X :=
  (Algebra.GrothendieckAddGroup.lift_of _ _).trans (isoClassValue_isoClass f hcongr X)

end lift

variable (G H) in
/-- The augmentation of the Burnside module, counting right orbits. Geometrically it is the number
of sheets of the covering of `BG` given by a biset. -/
noncomputable def augmentation : BurnsideModule G H →+ ℤ :=
  lift (fun X _ _ ↦ (Nat.card (BisetRightOrbits G H X) : ℤ))
    (fun _ _ _ _ _ _ e he ↦
      congrArg _ (Nat.card_congr (BisetRightOrbits.congr e fun h ↦ he (1, h))))
    (fun _ _ _ _ _ _ ↦ by rw [Nat.card_congr BisetRightOrbits.sumEquiv, Nat.card_sum, Nat.cast_add])

@[simp]
theorem augmentation_mk (X : Type w) [MulAction (G × H) X]
    [IsRightFreeBisetWithFiniteRightOrbits G H X] :
    augmentation G H (mk G H X) = Nat.card (BisetRightOrbits G H X) := by
  obtain ⟨n, _, _, e, he⟩ := IsRightFreeBisetWithFiniteRightOrbits.exists_equiv_fin_prod G H X
  rw [mk_congr e he, Nat.card_congr (BisetRightOrbits.congr e fun h ↦ he (1, h))]
  exact lift_mk _ _ _ (Fin n × H)

end BurnsideModule

end TauCeti
