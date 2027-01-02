/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.AlternatingSum
public import TauCeti.CategoryTheory.Exact.Equivalence
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.GrothendieckGroup.Split

/-!
# Exact `K₀` of a Quillen exact category

The exact Grothendieck group `TauCeti.ExactK0 E` of an essentially small additive category `C`
equipped with a Quillen exact structure `E` is the free abelian group on the isomorphism classes
of objects modulo the relations `[X₂] = [X₁] + [X₃]`, one for each `E`-conflation
`X₁ ↪ X₂ ↠ X₃`. It is the universal recipient of an invariant which is constant on isomorphism
classes and additive on conflations.

The construction is the presentation engine of
`TauCeti/CategoryTheory/GrothendieckGroup/Presentation.lean` applied to the conflation relations,
so the skeleton and shrink choices are made once and for all there, and the whole public API
below is phrased in terms of objects and conflations of `C`.

Exact `K₀` is monotone in the exact structure: an exact structure with more conflations imposes
more relations, and `TauCeti.ExactK0.ofLE` is the resulting surjective comparison. The split
exact structure is the smallest one (`TauCeti.ExactStructure.conflation_of_splitting`), so
`TauCeti.ExactK0.fromSplit` compares `TauCeti.SplitK0 C` with the exact `K₀` of an arbitrary exact
structure on the same category. The theorem
`TauCeti.ExactK0.fromSplit_eq_ofLE_comp_fromSplitEquiv` identifies this comparison with
`ofLE` after identifying split `K₀` with the exact `K₀` of the split structure. Both maps
are characterized by their values on object classes and are natural in conflation-exact functors.

For an exact-additive invariant, this file also provides finite Euler sums of explicitly supported
`ℤ`-graded object families, together with support independence, reindexing, pointwise isomorphism,
biproduct, and degreewise-conflation formulas.

## Main definitions

* `TauCeti.conflationRelation S`: the relation `[X₂] - [X₁] - [X₃]` attached to a short complex,
  and `TauCeti.exactRelations E` the family of those attached to the conflations of `E`.
* `TauCeti.ExactK0 E`: exact `K₀`, with class map `TauCeti.ExactK0.of`.
* `TauCeti.ExactK0.AdditiveInvariant E G`: an isomorphism-invariant, conflation-additive function
  on objects, and `TauCeti.ExactK0.lift` the bijection between such invariants and homomorphisms
  out of `K₀`.
* `TauCeti.ExactK0.AdditiveInvariant.finiteEulerSum`: the finite Euler sum of the values of an
  exact-additive invariant on a family of objects.
* `TauCeti.ExactK0.RightAdditiveInvariant C E' G`: an object-level invariant additive on
  conflations in its second variable, and `TauCeti.ExactK0.RightAdditiveInvariant.rightLift` its
  one-sided descent.
* `TauCeti.ExactK0.BiadditiveInvariant E E' G`: a right-additive invariant which is also additive
  on conflations in its first variable, and `TauCeti.ExactK0.BiadditiveInvariant.bilift` its
  descent to both exact Grothendieck groups.
* `TauCeti.ExactK0.map` and `TauCeti.ExactK0.mapEquiv`: functoriality for conflation-exact
  functors and invariance under exact equivalences, with `TauCeti.ExactK0.transportEquiv` the
  instance of the latter for a transported exact structure.
* `TauCeti.ExactK0.map₂`: the biadditive map induced by a bifunctor which is conflation-exact in
  each variable, with `TauCeti.ExactK0.map₂_of_of` its value `[F(X, Y)]` on a pair of classes.
* `TauCeti.ExactK0.ofLE` and `TauCeti.ExactK0.fromSplit`: the comparison induced by the identity
  functor towards an exact structure with more conflations, and its instance out of the split
  Grothendieck group; `TauCeti.ExactK0.ofLEEquiv` is the comparison isomorphism between exact
  structures with the same conflations.
* `TauCeti.exactObjectRelations E`: the conflation relations as integral combinations of objects,
  and `TauCeti.ExactK0.isoClassModelEquiv m`: the canonical isomorphism from `ExactK0 E` to the
  group they present over a model `m` of the isomorphism classes of `C`
  (`TauCeti.IsoClassModel`), such as a chosen skeleton.

## Main results

* `TauCeti.ExactK0.of_conflation`: the defining relation, with `TauCeti.ExactK0.of_biprod` and
  `TauCeti.ExactK0.of_eq_zero_of_isZero` its biproduct and zero-object consequences.
* `TauCeti.ExactK0.lift`: the universal property. Conflation-additive invariants with values
  in `G` correspond bijectively to homomorphisms `ExactK0 E →+ G`.
* `TauCeti.ExactK0.AdditiveInvariant.finiteEulerSum_biprod` and
  `TauCeti.ExactK0.AdditiveInvariant.finiteEulerSum_conflation`: additivity under pointwise
  biproducts and degreewise conflations.
* `TauCeti.ExactK0.RightAdditiveInvariant.rightLift_of` and
  `TauCeti.ExactK0.RightAdditiveInvariant.rightLift_unique`: evaluation and uniqueness of the
  one-sided descent.
* `TauCeti.ExactK0.BiadditiveInvariant.bilift_of_of` and
  `TauCeti.ExactK0.BiadditiveInvariant.bilift_unique`: evaluation and uniqueness of the
  two-variable descent.
* `TauCeti.ExactK0.ofLE_unique` and `TauCeti.ExactK0.ofLE_surjective`: the comparison map is the
  unique homomorphism preserving object classes, and it is surjective, so exact `K₀` is a
  quotient of the exact `K₀` of any smaller exact structure.
* `TauCeti.ExactK0.fromSplitEquiv`: if every conflation splits, the canonical comparison from
  split `K₀` is an equivalence.
* `TauCeti.ExactK0.map_comp_ofLE`: naturality of the comparison in a conflation-exact functor.
* `TauCeti.ExactK0.map_surjective`: an essentially surjective conflation-exact functor induces a
  surjection of exact `K₀`; `TauCeti.ExactK0.map_lift_surjective` is the version for the
  restriction to extension-closed full subcategories.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Section 7,
  where `K₀` of an exact category is presented by the conflation relations and its universal
  property for additive invariants is stated, and Section 6 for the presentation and the
  set-theoretic care taken in the engine consumed here.
* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1–69, Section 13.1
  for the split exact structure, the smallest one, whose comparison map is
  `TauCeti.ExactK0.fromSplit`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w w' w'' v v' v'' u u' u''

section Relations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [EssentiallySmall.{w} C]

/-- The relation `[X₂] - [X₁] - [X₃]` attached to a short complex. Exact `K₀` imposes it for every
conflation. -/
noncomputable def conflationRelation (S : ShortComplex C) : FreeAddCommGroup (ObjectCode C) :=
  freeOf S.X₂ - freeOf S.X₁ - freeOf S.X₃

/-- The defining equation of `TauCeti.conflationRelation`. -/
@[simp]
lemma conflationRelation_def (S : ShortComplex C) :
    conflationRelation S = freeOf S.X₂ - freeOf S.X₁ - freeOf S.X₃ := (rfl)

/-- An additive homomorphism annihilates the relation of a short complex exactly when it is
additive on that complex. This evaluates a conflation relation once and for all, for both the
quotient map presenting exact `K₀` and the free extension of an invariant. -/
lemma map_conflationRelation_eq_zero_iff {G : Type*} [AddGroup G]
    (f : FreeAddCommGroup (ObjectCode C) →+ G) (S : ShortComplex C) :
    f (conflationRelation S) = 0 ↔ f (freeOf S.X₂) = f (freeOf S.X₁) + f (freeOf S.X₃) := by
  rw [conflationRelation_def, sub_sub, map_sub, map_add, sub_eq_zero]

/-- The free map of a functor carries the relation of a short complex to the relation of its
image. -/
lemma freeMap_conflationRelation {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
    [EssentiallySmall.{w'} D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (S : ShortComplex C) :
    freeMap F (conflationRelation S) = conflationRelation (S.map F) := by
  simp only [conflationRelation_def, map_sub, freeMap_freeOf, ShortComplex.map_X₁,
    ShortComplex.map_X₂, ShortComplex.map_X₃]

end Relations

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

section ExactRelations

variable [EssentiallySmall.{w} C]

/-- The family of conflation relations presenting the exact `K₀` of an exact structure. -/
def exactRelations (E : ExactStructure C) : Set (FreeAddCommGroup (ObjectCode C)) :=
  {r | ∃ S : ShortComplex C, E.Conflation S ∧ r = conflationRelation S}

variable {E E' : ExactStructure C}

/-- Membership in the family of conflation relations. -/
@[simp]
lemma mem_exactRelations_iff {r : FreeAddCommGroup (ObjectCode C)} :
    r ∈ exactRelations E ↔ ∃ S : ShortComplex C, E.Conflation S ∧ r = conflationRelation S :=
  (Iff.rfl)

lemma conflationRelation_mem_exactRelations {S : ShortComplex C} (hS : E.Conflation S) :
    conflationRelation S ∈ exactRelations E :=
  mem_exactRelations_iff.2 ⟨S, hS, rfl⟩

/-- An exact structure with more conflations imposes more relations. -/
lemma exactRelations_mono (h : ∀ S : ShortComplex C, E.Conflation S → E'.Conflation S) :
    exactRelations E ⊆ exactRelations E' := by
  rintro _ ⟨S, hS, rfl⟩
  exact conflationRelation_mem_exactRelations (h S hS)

end ExactRelations

section ExactK0

variable [EssentiallySmall.{w} C]

/-- The Grothendieck group of a Quillen exact structure `E` on an essentially small additive
category: the free abelian group on the isomorphism classes of objects, modulo
`[X₂] = [X₁] + [X₃]` for every `E`-conflation `X₁ ↪ X₂ ↠ X₃`. -/
def ExactK0 (E : ExactStructure C) : Type w := PresentedK0 (exactRelations E)

instance (E : ExactStructure C) : AddCommGroup (ExactK0 E) :=
  inferInstanceAs (AddCommGroup (PresentedK0 (exactRelations E)))

end ExactK0

namespace ExactK0

variable {E : ExactStructure C}

section Basic

variable [EssentiallySmall.{w} C]

/-- The class of an object in exact `K₀`. -/
noncomputable def of (X : C) : ExactK0 E := PresentedK0.of X

lemma of_congr {X Y : C} (e : X ≅ Y) : (of X : ExactK0 E) = of Y :=
  PresentedK0.of_congr e

/-- **The defining relation of exact `K₀`**: the class of the middle term of a conflation is the
sum of the classes of its outer terms. -/
theorem of_conflation {S : ShortComplex C} (hS : E.Conflation S) :
    (of S.X₂ : ExactK0 E) = of S.X₁ + of S.X₃ := by
  have h := (map_conflationRelation_eq_zero_iff (PresentedK0.mk (rels := exactRelations E)) S).1
    (PresentedK0.mk_eq_zero_of_mem (conflationRelation_mem_exactRelations hS))
  rwa [PresentedK0.mk_freeOf, PresentedK0.mk_freeOf, PresentedK0.mk_freeOf] at h

/-- The defining relation of exact `K₀`, stated for a conflation presented by its two maps. -/
theorem of_eq_add_of_conflation {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z} (zero : i ≫ p = 0)
    (hS : E.Conflation (ShortComplex.mk i p zero)) : (of Y : ExactK0 E) = of X + of Z :=
  of_conflation hS

/-- The class of the subobject of a conflation is the difference of the other two classes. -/
theorem of_eq_sub_of_conflation {S : ShortComplex C} (hS : E.Conflation S) :
    (of S.X₁ : ExactK0 E) = of S.X₂ - of S.X₃ := by
  rw [of_conflation hS, add_sub_cancel_right]

/-- The class of a biproduct is the sum of the classes: every exact structure contains the
biproduct conflations. -/
@[simp]
theorem of_biprod (X Z : C) : (of (X ⊞ Z) : ExactK0 E) = of X + of Z :=
  of_conflation (E.conflation_biprodShortComplex X Z)

/-- The class of an object which is zero vanishes. -/
@[simp]
theorem of_eq_zero_of_isZero {X : C} (hX : IsZero X) : (of X : ExactK0 E) = 0 := by
  have h := of_biprod (E := E) X X
  rw [of_congr (isoBiprodZero hX).symm] at h
  exact add_eq_right.1 h.symm

/-- The class of the zero object vanishes. -/
@[simp]
theorem of_zero : (of (0 : C) : ExactK0 E) = 0 :=
  of_eq_zero_of_isZero (isZero_zero C)

/-- The image of the class map generates exact `K₀`. -/
theorem closure_range_of : AddSubgroup.closure (Set.range (of : C → ExactK0 E)) = ⊤ :=
  PresentedK0.closure_range_of

/-- The range of a homomorphism out of exact `K₀` is generated by the images of the classes of
objects. -/
theorem range_eq_closure {G : Type*} [AddGroup G] (f : ExactK0 E →+ G) :
    f.range = AddSubgroup.closure (Set.range fun X : C ↦ f (of X)) :=
  PresentedK0.range_eq_closure f

/-- Induction on the classes of objects of `C`: no skeleton representative is ever mentioned. -/
@[elab_as_elim]
theorem induction_on {motive : ExactK0 E → Prop} (x : ExactK0 E) (zero : motive 0)
    (of : ∀ X : C, motive (ExactK0.of X)) (add : ∀ a b, motive a → motive b → motive (a + b))
    (neg : ∀ a, motive a → motive (-a)) : motive x :=
  PresentedK0.induction_on x zero of add neg

/-- Two homomorphisms out of exact `K₀` agreeing on the classes of objects are equal. -/
@[ext]
theorem hom_ext {G : Type*} [AddMonoid G] {f g : ExactK0 E →+ G}
    (h : ∀ X : C, f (of X) = g (of X)) : f = g :=
  PresentedK0.hom_ext h

/-- A homomorphism into exact `K₀` whose range contains the class of every object is surjective. -/
theorem surjective_of_forall_of_mem_range {G : Type*} [AddGroup G] {f : G →+ ExactK0 E}
    (h : ∀ X : C, of X ∈ f.range) : Function.Surjective f :=
  PresentedK0.surjective_of_forall_of_mem_range h

end Basic

section FullSubcategory

variable {P : ObjectProperty C} [EssentiallySmall.{w} P.FullSubcategory] [P.ContainsZero]
  [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)

/-- An ambient conflation whose outer terms satisfy an extension-closed property gives the
defining relation in the exact `K₀` of the induced full subcategory. -/
theorem of_conflation_fullSubcategory {S : ShortComplex C} (hS : E.Conflation S)
    (h₁ : P S.X₁) (h₃ : P S.X₃) :
    (of ⟨S.X₂, hP.prop_X₂ hS h₁ h₃⟩ : ExactK0 (E.fullSubcategory P hP)) =
      of ⟨S.X₁, h₁⟩ + of ⟨S.X₃, h₃⟩ := by
  have hzero : (ObjectProperty.homMk S.f :
        (⟨S.X₁, h₁⟩ : P.FullSubcategory) ⟶ ⟨S.X₂, hP.prop_X₂ hS h₁ h₃⟩) ≫
      (ObjectProperty.homMk S.g :
        (⟨S.X₂, hP.prop_X₂ hS h₁ h₃⟩ : P.FullSubcategory) ⟶ ⟨S.X₃, h₃⟩) = 0 :=
    ObjectProperty.hom_ext _ S.zero
  refine of_eq_add_of_conflation hzero ?_
  rw [ExactStructure.fullSubcategory_conflation_iff]
  exact hS

/-- The class of an explicitly presented ambient biproduct in the exact `K₀` of an induced full
subcategory is the sum of the classes of its summands. The middle object is the one supplied by
closure under binary products; by proof irrelevance the statement applies to any presentation of
it. -/
theorem of_biprod_fullSubcategory {X Y : C} (hX : P X) (hY : P Y) :
    (of ⟨X ⊞ Y, P.prop_biprod_of_isClosedUnderBinaryProducts hX hY⟩ :
        ExactK0 (E.fullSubcategory P hP)) =
      of ⟨X, hX⟩ + of ⟨Y, hY⟩ :=
  of_conflation_fullSubcategory hP (E.conflation_biprodShortComplex X Y) hX hY

end FullSubcategory

variable {G : Type*} [AddCommGroup G]

variable (E) in
/-- An additive invariant for exact `K₀`: a function on objects of `C` additive on the conflations
of `E`. It is then constant on isomorphism classes (`TauCeti.ExactK0.AdditiveInvariant.map_iso`).
These are exactly the data that factor through `TauCeti.ExactK0 E`; see
`TauCeti.ExactK0.lift`. -/
@[ext]
structure AdditiveInvariant (G : Type*) [AddCommGroup G] where
  /-- The value of the invariant on an object. -/
  obj : C → G
  /-- The value on the middle term of a conflation is the sum of the outer values. -/
  map_conflation : ∀ ⦃S : ShortComplex C⦄, E.Conflation S → obj S.X₂ = obj S.X₁ + obj S.X₃

/-- **An additive invariant takes equal values on isomorphic objects.** Additivity on conflations
alone forces invariance under isomorphisms of objects, which is the invariance the presentation of
exact `K₀` requires. -/
theorem AdditiveInvariant.map_iso (a : AdditiveInvariant E G) ⦃X Y : C⦄ (e : X ≅ Y) :
    a.obj X = a.obj Y := by
  have h0 : a.obj (0 : C) = 0 := by
    simpa using a.map_conflation (E.conflation_id_zero (0 : C))
  have hY := a.map_conflation (E.conflation_of_splitting
    (S := ShortComplex.mk e.hom (0 : Y ⟶ (0 : C)) (by simp))
    (ShortComplex.Splitting.ofIsIsoOfIsZero _ inferInstance (isZero_zero C)))
  simpa [h0] using hY.symm

/-- An additive invariant vanishes on zero objects. -/
theorem AdditiveInvariant.obj_eq_zero_of_isZero (a : AdditiveInvariant E G) {X : C}
    (hX : IsZero X) : a.obj X = 0 := by
  rw [a.map_iso (hX.iso (isZero_zero C))]
  simpa using a.map_conflation (E.conflation_id_zero (0 : C))

section Lift

variable [EssentiallySmall.{w} C]

private def AdditiveInvariant.toPresented (a : AdditiveInvariant E G) :
    PresentedK0.AdditiveInvariant (exactRelations E) G where
  obj := a.obj
  map_iso := a.map_iso
  map_rel := by
    rintro _ ⟨S, hS, rfl⟩
    rw [map_conflationRelation_eq_zero_iff, freeLift_freeOf a.map_iso,
      freeLift_freeOf a.map_iso, freeLift_freeOf a.map_iso]
    exact a.map_conflation hS

/-- **The universal property of exact `K₀`**: conflation-additive invariants with values in `G`
correspond bijectively to additive homomorphisms `ExactK0 E →+ G`. -/
noncomputable def lift : AdditiveInvariant E G ≃ (ExactK0 E →+ G) where
  toFun a := PresentedK0.lift a.toPresented
  invFun f :=
    { obj := fun X => f (of X)
      map_conflation := fun _ hS => by rw [of_conflation hS, map_add] }
  left_inv a := by ext X; exact PresentedK0.lift_of a.toPresented X
  right_inv f := hom_ext fun X => PresentedK0.lift_of _ X

@[simp]
lemma lift_of (a : AdditiveInvariant E G) (X : C) : lift a (of X) = a.obj X :=
  PresentedK0.lift_of a.toPresented X

/-- Any homomorphism agreeing with a conflation-additive invariant on object classes is its
induced lift. -/
theorem lift_unique (a : AdditiveInvariant E G) (f : ExactK0 E →+ G)
    (hf : ∀ X : C, f (of X) = a.obj X) : f = lift a :=
  hom_ext fun X => by rw [hf, lift_of]

@[simp]
lemma lift_symm_apply_obj (f : ExactK0 E →+ G) (X : C) :
    ((lift (E := E) (G := G)).symm f).obj X = f (of X) := (rfl)

end Lift

/-! ### Finite Euler sums of exact-additive invariants -/

namespace AdditiveInvariant

variable (a : ExactK0.AdditiveInvariant E G)

/-- The Euler sum of an exact-additive invariant on a `ℤ`-indexed family of objects, over an
explicit finite set of degrees. -/
def finiteEulerSum (X : ℤ → C) (s : Finset ℤ) : G :=
  TauCeti.finiteEulerSum (fun n ↦ a.obj (X n)) s

/-- The object-family Euler sum is its defining finite alternating sum. -/
theorem finiteEulerSum_def (X : ℤ → C) (s : Finset ℤ) :
    a.finiteEulerSum X s = ∑ n ∈ s, (n.negOnePow : ℤ) • a.obj (X n) :=
  by rw [AdditiveInvariant.finiteEulerSum, TauCeti.finiteEulerSum_def]

@[simp]
theorem finiteEulerSum_empty (X : ℤ → C) : a.finiteEulerSum X ∅ = 0 :=
  TauCeti.finiteEulerSum_empty _

/-- Adjoining a new degree adds its signed value to an object-family Euler sum. -/
@[simp]
theorem finiteEulerSum_insert (X : ℤ → C) {s : Finset ℤ} {n : ℤ} (hn : n ∉ s) :
    a.finiteEulerSum X (insert n s) =
      (n.negOnePow : ℤ) • a.obj (X n) + a.finiteEulerSum X s :=
  TauCeti.finiteEulerSum_insert _ hn

/-- If the object family is zero outside each of two finite sets, both sets compute the same
Euler sum. -/
theorem finiteEulerSum_eq_of_isZero (X : ℤ → C) {s t : Finset ℤ}
    (hs : ∀ n, n ∉ s → IsZero (X n)) (ht : ∀ n, n ∉ t → IsZero (X n)) :
    a.finiteEulerSum X s = a.finiteEulerSum X t :=
  TauCeti.finiteEulerSum_eq_of_eq_zero _
    (fun n _ hn ↦ a.obj_eq_zero_of_isZero (hs n hn))
    (fun n _ hn ↦ a.obj_eq_zero_of_isZero (ht n hn))

/-- Pointwise isomorphic object families have the same Euler sum. -/
theorem finiteEulerSum_iso {X Y : ℤ → C} {s : Finset ℤ}
    (e : ∀ n ∈ s, X n ≅ Y n) : a.finiteEulerSum X s = a.finiteEulerSum Y s :=
  TauCeti.finiteEulerSum_congr fun n hn ↦ a.map_iso (e n hn)

/-- Translating the degrees of an object family changes its Euler sum by the parity sign of the
translation. -/
theorem finiteEulerSum_reindex_add (X : ℤ → C) (m : ℤ) (s : Finset ℤ) :
    a.finiteEulerSum (fun n ↦ X (n + m)) s =
      (m.negOnePow : ℤ) •
        a.finiteEulerSum X (s.map (Equiv.addRight m).toEmbedding) :=
  by
    rw [finiteEulerSum, finiteEulerSum]
    exact TauCeti.finiteEulerSum_reindex_add (G := G) (fun n ↦ a.obj (X n)) m s

/-- The Euler sum of pointwise biproducts is the sum of the two Euler sums. -/
@[simp]
theorem finiteEulerSum_biprod (X Y : ℤ → C) (s : Finset ℤ) :
    a.finiteEulerSum (fun n ↦ X n ⊞ Y n) s =
      a.finiteEulerSum X s + a.finiteEulerSum Y s := by
  rw [finiteEulerSum, finiteEulerSum, finiteEulerSum, ← TauCeti.finiteEulerSum_add]
  apply TauCeti.finiteEulerSum_congr
  intro n _
  exact a.map_conflation (E.conflation_biprodShortComplex (X n) (Y n))

/-- A degreewise family of conflations gives an additive identity of Euler sums. Only the
degrees in the stated finite range need to be conflations. -/
theorem finiteEulerSum_conflation (S : ℤ → ShortComplex C) (s : Finset ℤ)
    (hS : ∀ n ∈ s, E.Conflation (S n)) :
    a.finiteEulerSum (fun n ↦ (S n).X₂) s =
      a.finiteEulerSum (fun n ↦ (S n).X₁) s +
        a.finiteEulerSum (fun n ↦ (S n).X₃) s := by
  rw [finiteEulerSum, finiteEulerSum, finiteEulerSum, ← TauCeti.finiteEulerSum_add]
  apply TauCeti.finiteEulerSum_congr
  intro n hn
  exact a.map_conflation (hS n hn)

end AdditiveInvariant

/-! ### Biadditive invariants -/

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] {E' : ExactStructure D}

/-- An object-level invariant on an indexing category and an exact category which is invariant
under isomorphisms in the first variable and additive on conflations in the second variable.
Additivity already makes it invariant under isomorphisms in the second variable
(`TauCeti.ExactK0.RightAdditiveInvariant.map_iso₂`). -/
@[ext]
structure RightAdditiveInvariant (I : Type u) [Category.{v} I] (E' : ExactStructure D)
    (G : Type*) [AddCommGroup G] where
  /-- The value of the invariant on a pair of objects. -/
  obj : I → D → G
  /-- Isomorphic objects in the first variable receive equal values. -/
  map_iso₁ : ∀ {X X' : I}, (X ≅ X') → ∀ Y : D, obj X Y = obj X' Y
  /-- The invariant is additive on conflations in the second variable. -/
  map_conflation₂ : ∀ (X : I) {S : ShortComplex D}, E'.Conflation S →
    obj X S.X₂ = obj X S.X₁ + obj X S.X₃

namespace RightAdditiveInvariant

variable {I : Type u} [Category.{v} I] (a : RightAdditiveInvariant I E' G)

private def additiveInvariant (X : I) : AdditiveInvariant E' G where
  obj := a.obj X
  map_conflation := fun {_} hS ↦ a.map_conflation₂ X hS

/-- A right-additive invariant takes equal values on isomorphic objects in its second variable,
since it is additive on conflations there. -/
theorem map_iso₂ (X : I) {Y Y' : D} (e : Y ≅ Y') : a.obj X Y = a.obj X Y' :=
  (a.additiveInvariant X).map_iso e

variable [EssentiallySmall.{w'} D]

/-- A right-additive invariant with its first argument fixed, descended through the exact
Grothendieck group in its second variable. -/
noncomputable def rightLift (X : I) : ExactK0 E' →+ G :=
  lift (a.additiveInvariant X)

/-- Evaluation of the one-sided descent on an object class. -/
@[simp]
lemma rightLift_of (X : I) (Y : D) : a.rightLift X (of Y) = a.obj X Y :=
  lift_of _ Y

/-- Any homomorphism agreeing with the invariant on the object classes of the second variable is
its one-sided descent. -/
theorem rightLift_unique (X : I) (f : ExactK0 E' →+ G) (hf : ∀ Y : D, f (of Y) = a.obj X Y) :
    f = a.rightLift X :=
  hom_ext fun Y ↦ by rw [hf, a.rightLift_of]

/-- Isomorphic indexing objects induce the same one-sided descent. -/
theorem rightLift_congr {X X' : I} (i : X ≅ X') : a.rightLift X = a.rightLift X' := by
  refine hom_ext fun Y ↦ ?_
  rw [a.rightLift_of, a.rightLift_of]
  exact a.map_iso₁ i Y

end RightAdditiveInvariant

/-- An object-level invariant on two exact categories which is invariant under isomorphisms and
additive on conflations in each variable. -/
@[ext]
structure BiadditiveInvariant (E : ExactStructure C) (E' : ExactStructure D)
    (G : Type*) [AddCommGroup G] extends RightAdditiveInvariant C E' G where
  /-- The invariant is additive on conflations in the first variable. -/
  map_conflation₁ : ∀ {S : ShortComplex C}, E.Conflation S → ∀ Y : D,
    obj S.X₂ Y = obj S.X₁ Y + obj S.X₃ Y

namespace BiadditiveInvariant

variable [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D] (a : BiadditiveInvariant E E' G)

/-- Regard a conflation-additive invariant in two variables as an invariant for the two
`exactRelations` presentations. -/
private def toPresented :
    PresentedK0.BiadditiveInvariant (exactRelations E) (exactRelations E') G where
  obj := a.obj
  map_iso₁ _ _ e Y := a.map_iso₁ e Y
  map_iso₂ X _ _ e := a.toRightAdditiveInvariant.map_iso₂ X e
  map_rel₁ r hr Y :=
    ({ obj := fun X => a.obj X Y
       map_conflation _ hS := a.map_conflation₁ hS Y } : AdditiveInvariant E G).toPresented.map_rel
      r hr
  map_rel₂ X := (a.toRightAdditiveInvariant.additiveInvariant X).toPresented.map_rel

/-- Descend an object-level biadditive invariant through both exact Grothendieck groups. -/
noncomputable def bilift : ExactK0 E →+ ExactK0 E' →+ G :=
  a.toPresented.bilift

/-- The two-variable descent at an object class of the first variable is the one-sided descent in
the second variable. -/
@[simp]
lemma bilift_of (X : C) : a.bilift (of X) = a.toRightAdditiveInvariant.rightLift X := by
  refine hom_ext fun Y => ?_
  rw [RightAdditiveInvariant.rightLift_of, bilift]
  exact a.toPresented.bilift_of_of X Y

/-- The two-variable descent evaluates on object classes as the original invariant. -/
lemma bilift_of_of (X : C) (Y : D) : a.bilift (of X) (of Y) = a.obj X Y := by
  rw [bilift_of, RightAdditiveInvariant.rightLift_of]

/-- The two-variable descent is the unique biadditive map with the prescribed values on pairs of
object classes. -/
theorem bilift_unique (b : ExactK0 E →+ ExactK0 E' →+ G)
    (hb : ∀ (X : C) (Y : D), b (of X) (of Y) = a.obj X Y) : b = a.bilift := by
  rw [bilift]
  exact a.toPresented.bilift_unique b hb

end BiadditiveInvariant

variable [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D]

section Functoriality

variable (F : C ⥤ D) [F.Additive]

/-- A conflation-exact functor carries every chosen relation of the source into the relations of
the target. -/
private theorem mapsTo_exactRelations (hF : E.IsConflationExact E' F) :
    ∀ r ∈ exactRelations E, freeMap F r ∈ AddSubgroup.closure (exactRelations E') := by
  rintro _ ⟨S, hS, rfl⟩
  rw [freeMap_conflationRelation]
  exact AddSubgroup.subset_closure
    (conflationRelation_mem_exactRelations (hF.map_conflation hS))

/-- **Functoriality of exact `K₀`**: a conflation-exact functor induces a homomorphism of exact
Grothendieck groups. -/
noncomputable def map (hF : E.IsConflationExact E' F) : ExactK0 E →+ ExactK0 E' :=
  PresentedK0.map F (mapsTo_exactRelations F hF)

@[simp]
lemma map_of (hF : E.IsConflationExact E' F) (X : C) :
    map F hF (of X) = (of (F.obj X) : ExactK0 E') :=
  PresentedK0.map_of F _ X

/-- Any homomorphism sending object classes to the classes of their images is the induced map. -/
theorem map_unique (hF : E.IsConflationExact E' F) (f : ExactK0 E →+ ExactK0 E')
    (hf : ∀ X : C, f (of X) = (of (F.obj X) : ExactK0 E')) : f = map F hF :=
  hom_ext fun X => by rw [hf, map_of]

/-- An essentially surjective conflation-exact functor induces a surjection of exact `K₀`. -/
theorem map_surjective [F.EssSurj] (hF : E.IsConflationExact E' F) :
    Function.Surjective (map F hF) :=
  surjective_of_forall_of_mem_range fun Y =>
    ⟨of (F.objPreimage Y), by rw [map_of, of_congr (F.objObjPreimageIso Y)]⟩

omit [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D] in
/-- The restriction of a conflation-exact functor to extension-closed full subcategories induces a
surjection of exact `K₀` when every object of the target property is isomorphic to the image of an
object of the source property. -/
theorem map_lift_surjective {P : ObjectProperty C} [EssentiallySmall.{w} P.FullSubcategory]
    [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
    {P' : ObjectProperty D} [EssentiallySmall.{w'} P'.FullSubcategory] [P'.ContainsZero]
    [P'.IsClosedUnderBinaryProducts] (hP' : E'.IsExtensionClosed P')
    (hF : E.IsConflationExact E' F) (hFP : ∀ X : P.FullSubcategory, P' (F.obj X.obj))
    (hP'F : P' ≤ P.map F) :
    Function.Surjective (map (P'.lift (P.ι ⋙ F) hFP) (E.isConflationExact_lift hP hP' F hF hFP)) :=
  have : (P'.lift (P.ι ⋙ F) hFP).EssSurj := by
    rwa [ObjectProperty.essSurj_lift_iff, Functor.essImage_ι_comp]
  map_surjective _ _

variable (E) in
/-- The identity functor induces the identity of exact `K₀`. -/
@[simp]
theorem map_id : map (𝟭 C) ExactStructure.IsConflationExact.id = AddMonoidHom.id (ExactK0 E) :=
  hom_ext fun X => by rw [map_of, AddMonoidHom.id_apply, Functor.id_obj]

/-- The induced maps of a composite of conflation-exact functors compose. -/
theorem map_comp {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K]
    [HasBinaryBiproducts K] [EssentiallySmall.{w''} K] {E'' : ExactStructure K} (H : D ⥤ K)
    [H.Additive] (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H) :
    map (F ⋙ H) (hF.comp hH) = (map H hH).comp (map F hF) :=
  hom_ext fun X => by rw [map_of, AddMonoidHom.comp_apply, map_of, map_of, Functor.comp_obj]

/-- Conflation-exact functors with isomorphic values on every object induce the same map. -/
theorem map_congr {F' : C ⥤ D} [F'.Additive] (h : ∀ X : C, Nonempty (F.obj X ≅ F'.obj X))
    (hF : E.IsConflationExact E' F) (hF' : E.IsConflationExact E' F') : map F hF = map F' hF' :=
  PresentedK0.map_congr h (mapsTo_exactRelations F hF) (mapsTo_exactRelations F' hF')

/-- **Equivalence invariance of exact `K₀`**: an exact equivalence, that is an equivalence whose
two functors are conflation-exact, induces an isomorphism of exact Grothendieck groups. -/
noncomputable def mapEquiv (e : C ≌ D) [e.functor.Additive]
    (hF : E.IsConflationExact E' e.functor) (hG : E'.IsConflationExact E e.inverse) :
    ExactK0 E ≃+ ExactK0 E' :=
  PresentedK0.mapEquiv e (mapsTo_exactRelations _ hF) (mapsTo_exactRelations _ hG)

@[simp]
lemma mapEquiv_of (e : C ≌ D) [e.functor.Additive] (hF : E.IsConflationExact E' e.functor)
    (hG : E'.IsConflationExact E e.inverse) (X : C) :
    mapEquiv e hF hG (of X) = (of (e.functor.obj X) : ExactK0 E') :=
  PresentedK0.mapEquiv_of e _ _ X

@[simp]
lemma mapEquiv_symm_of (e : C ≌ D) [e.functor.Additive] (hF : E.IsConflationExact E' e.functor)
    (hG : E'.IsConflationExact E e.inverse) (Y : D) :
    (mapEquiv e hF hG).symm (of Y) = (of (e.inverse.obj Y) : ExactK0 E) :=
  PresentedK0.mapEquiv_symm_of e _ _ Y

/-- Transporting an exact structure along an additive equivalence does not change its exact
`K₀`. -/
noncomputable def transportEquiv (E : ExactStructure C) (e : C ≌ D) [e.functor.Additive] :
    ExactK0 E ≃+ ExactK0 (E.transport e) :=
  mapEquiv e (E.isConflationExact_functor_transport e) (E.isConflationExact_inverse_transport e)

@[simp]
lemma transportEquiv_of (E : ExactStructure C) (e : C ≌ D) [e.functor.Additive] (X : C) :
    transportEquiv E e (of X) = (of (e.functor.obj X) : ExactK0 (E.transport e)) :=
  mapEquiv_of e _ _ X

end Functoriality

section Bifunctor

variable {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K]
  [HasBinaryBiproducts K] [EssentiallySmall.{w''} K] {E'' : ExactStructure K}
  (F : C ⥤ D ⥤ K) [∀ X, (F.obj X).Additive] [∀ Y, (F.flip.obj Y).Additive]

/-- The class `[F(X, Y)]` of a bifunctor which is conflation-exact in each variable, as a
biadditive invariant. -/
private noncomputable def map₂Invariant (h₁ : ∀ Y, E.IsConflationExact E'' (F.flip.obj Y))
    (h₂ : ∀ X, E'.IsConflationExact E'' (F.obj X)) : BiadditiveInvariant E E' (ExactK0 E'') where
  obj X Y := of ((F.obj X).obj Y)
  map_iso₁ e Y := of_congr ((F.mapIso e).app Y)
  map_conflation₂ X _ hS := of_conflation ((h₂ X).map_conflation hS)
  map_conflation₁ hS Y := of_conflation ((h₁ Y).map_conflation hS)

/-- **Biadditivity of exact `K₀`**: a bifunctor which is conflation-exact in each variable
separately induces a biadditive map of exact Grothendieck groups, sending the pair of classes
`([X], [Y])` to `[F(X, Y)]`. -/
noncomputable def map₂ (h₁ : ∀ Y, E.IsConflationExact E'' (F.flip.obj Y))
    (h₂ : ∀ X, E'.IsConflationExact E'' (F.obj X)) : ExactK0 E →+ ExactK0 E' →+ ExactK0 E'' :=
  (map₂Invariant F h₁ h₂).bilift

/-- The biadditive map induced by a bifunctor sends a pair of object classes to the class of the
image of the pair. -/
@[simp]
lemma map₂_of_of (h₁ : ∀ Y, E.IsConflationExact E'' (F.flip.obj Y))
    (h₂ : ∀ X, E'.IsConflationExact E'' (F.obj X)) (X : C) (Y : D) :
    map₂ F h₁ h₂ (of X) (of Y) = (of ((F.obj X).obj Y) : ExactK0 E'') :=
  (map₂Invariant F h₁ h₂).bilift_of_of X Y

end Bifunctor

section Comparison

variable {E'' : ExactStructure C}

/-- **The comparison map of two exact structures**: enlarging the class of conflations imposes
more relations, and the identity functor induces a homomorphism of exact Grothendieck groups. -/
noncomputable def ofLE (h : ∀ S : ShortComplex C, E.Conflation S → E''.Conflation S) :
    ExactK0 E →+ ExactK0 E'' :=
  PresentedK0.ofLE fun _ hr => AddSubgroup.subset_closure (exactRelations_mono h hr)

@[simp]
lemma ofLE_of (h : ∀ S : ShortComplex C, E.Conflation S → E''.Conflation S) (X : C) :
    ofLE h (of X) = (of X : ExactK0 E'') :=
  PresentedK0.ofLE_of _ X

/-- **The comparison isomorphism** between two exact structures with the same conflations: the
comparison maps `TauCeti.ExactK0.ofLE` in both directions are mutually inverse. -/
noncomputable def ofLEEquiv (h : ∀ S : ShortComplex C, E.Conflation S ↔ E''.Conflation S) :
    ExactK0 E ≃+ ExactK0 E'' :=
  AddMonoidHom.toAddEquiv (ofLE fun S => (h S).mp) (ofLE fun S => (h S).mpr)
    (hom_ext fun X => by simp) (hom_ext fun X => by simp)

@[simp]
lemma ofLEEquiv_of (h : ∀ S : ShortComplex C, E.Conflation S ↔ E''.Conflation S) (X : C) :
    ofLEEquiv h (of X) = (of X : ExactK0 E'') :=
  ofLE_of _ X

@[simp]
lemma ofLEEquiv_symm_of (h : ∀ S : ShortComplex C, E.Conflation S ↔ E''.Conflation S) (X : C) :
    (ofLEEquiv h).symm (of X) = (of X : ExactK0 E) :=
  ofLE_of _ X

/-- **The universal characterization of the comparison map**: it is the unique homomorphism
preserving the classes of objects. -/
theorem ofLE_unique (h : ∀ S : ShortComplex C, E.Conflation S → E''.Conflation S)
    (f : ExactK0 E →+ ExactK0 E'') (hf : ∀ X : C, f (of X) = (of X : ExactK0 E'')) :
    f = ofLE h :=
  hom_ext fun X => by rw [hf, ofLE_of]

/-- The comparison map is surjective: exact `K₀` is a quotient of the exact `K₀` of any exact
structure with fewer conflations. -/
theorem ofLE_surjective (h : ∀ S : ShortComplex C, E.Conflation S → E''.Conflation S) :
    Function.Surjective (ofLE h) :=
  surjective_of_forall_of_mem_range fun X => ⟨of X, ofLE_of h X⟩

/-- The comparison map of an exact structure with itself is the identity. -/
@[simp]
theorem ofLE_refl : ofLE (E := E) (E'' := E) (fun _ hS => hS) = AddMonoidHom.id (ExactK0 E) :=
  hom_ext fun X => by rw [ofLE_of, AddMonoidHom.id_apply]

/-- Comparison maps for successive enlargements of the class of conflations compose. -/
theorem ofLE_comp {E₃ : ExactStructure C}
    (h : ∀ S : ShortComplex C, E.Conflation S → E''.Conflation S)
    (h' : ∀ S : ShortComplex C, E''.Conflation S → E₃.Conflation S) :
    (ofLE h').comp (ofLE h) = ofLE fun S hS => h' S (h S hS) :=
  hom_ext fun X => by rw [AddMonoidHom.comp_apply, ofLE_of, ofLE_of, ofLE_of]

/-- **Naturality of the comparison map** in a functor which is conflation-exact for both pairs of
exact structures. -/
theorem map_comp_ofLE {E₁' E₂' : ExactStructure D}
    (h : ∀ S : ShortComplex C, E.Conflation S → E''.Conflation S)
    (h' : ∀ S : ShortComplex D, E₁'.Conflation S → E₂'.Conflation S) (F : C ⥤ D) [F.Additive]
    (hF : E.IsConflationExact E₁' F) (hF' : E''.IsConflationExact E₂' F) :
    (map F hF').comp (ofLE h) = (ofLE h').comp (map F hF) :=
  hom_ext fun X => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ofLE_of, map_of, map_of, ofLE_of]

variable (E) in
/-- **The canonical comparison from split `K₀` to exact `K₀`.** It is induced by the class map,
which respects biproduct relations because every exact structure contains the biproduct
conflations. -/
noncomputable def fromSplit : SplitK0 C →+ ExactK0 E :=
  SplitK0.lift
    { obj := fun X => of X
      map_iso := fun _ _ e => of_congr e
      map_biprod := of_biprod }

@[simp]
lemma fromSplit_of (X : C) : fromSplit E (SplitK0.of X) = (of X : ExactK0 E) :=
  SplitK0.lift_of _ X

/-- The class of a finite biproduct in exact `K₀` is the sum of the classes of its summands. -/
@[simp]
theorem of_biproduct {J : Type*} [Fintype J] (f : J → C) [HasBiproduct f] :
    (of (⨁ f) : ExactK0 E) = ∑ j, of (f j) := by
  rw [← fromSplit_of (E := E), SplitK0.of_biproduct, map_sum]
  simp_rw [fromSplit_of]

omit [EssentiallySmall.{w} C] in
/-- The class of an explicitly presented ambient finite biproduct in the exact `K₀` of an induced
full subcategory is the sum of the classes of its summands. -/
theorem of_biproduct_fullSubcategory {P : ObjectProperty C}
    [EssentiallySmall.{w} P.FullSubcategory] [P.ContainsZero] [P.IsClosedUnderBinaryProducts]
    (hP : E.IsExtensionClosed P) {J : Type*} [Fintype J] (f : J → C) [HasBiproduct f]
    (hf : ∀ j, P (f j)) (hPf : P (⨁ f)) :
    (of ⟨⨁ f, hPf⟩ : ExactK0 (E.fullSubcategory P hP)) = ∑ j, of ⟨f j, hf j⟩ := by
  have := hasFiniteBiproducts_of_hasBinaryBiproducts (C := P.FullSubcategory)
  let g : J → P.FullSubcategory := fun j => ⟨f j, hf j⟩
  have e : (⟨⨁ f, hPf⟩ : P.FullSubcategory) ≅ ⨁ g :=
    P.fullyFaithfulι.preimageIso (P.ι.mapBiproduct g).symm
  rw [of_congr e, of_biproduct]

/-- The canonical comparison out of split `K₀` is the unique homomorphism preserving the classes
of objects. -/
theorem fromSplit_unique (f : SplitK0 C →+ ExactK0 E)
    (hf : ∀ X : C, f (SplitK0.of X) = (of X : ExactK0 E)) : f = fromSplit E :=
  SplitK0.hom_ext fun X => by rw [hf, fromSplit_of]

/-- The canonical comparison out of split `K₀` is surjective: the classes of objects generate
exact `K₀`, so the exact `K₀` of any exact structure is a quotient of split `K₀`. -/
theorem fromSplit_surjective : Function.Surjective (fromSplit E) :=
  surjective_of_forall_of_mem_range fun X => ⟨SplitK0.of X, fromSplit_of (E := E) X⟩

/-- The canonical comparison from split `K₀` to exact `K₀` is an equivalence when every
conflation splits. -/
noncomputable def fromSplitEquiv
    (h : ∀ {S : ShortComplex C}, E.Conflation S → Nonempty S.Splitting) :
    SplitK0 C ≃+ ExactK0 E :=
  let a : AdditiveInvariant E (SplitK0 C) :=
    { obj := SplitK0.of
      map_conflation := fun {S} hS ↦ by
        obtain ⟨s⟩ := h hS
        rw [SplitK0.of_congr s.isoBinaryBiproduct, SplitK0.of_biprod] }
  (fromSplit E).toAddEquiv (lift a)
    (SplitK0.hom_ext fun X ↦ by
      rw [AddMonoidHom.comp_apply, fromSplit_of, lift_of, AddMonoidHom.id_apply])
    (hom_ext fun X ↦ by
      rw [AddMonoidHom.comp_apply, lift_of, AddMonoidHom.id_apply]
      exact fromSplit_of X)

/-- The split-to-exact equivalence acts by the canonical comparison homomorphism. -/
@[simp]
lemma fromSplitEquiv_apply
    (h : ∀ {S : ShortComplex C}, E.Conflation S → Nonempty S.Splitting) (x : SplitK0 C) :
    fromSplitEquiv h x = fromSplit E x :=
  (rfl)

/-- The inverse split-to-exact equivalence sends an object class to its split class. -/
@[simp]
lemma fromSplitEquiv_symm_of
    (h : ∀ {S : ShortComplex C}, E.Conflation S → Nonempty S.Splitting) (X : C) :
    (fromSplitEquiv h).symm (of X) = SplitK0.of X := by
  apply (fromSplitEquiv h).injective
  simp

variable (E) in
/-- After identifying split `K₀` with the exact `K₀` of `ExactStructure.split C`, the canonical
comparison `fromSplit E` is the map `ofLE` induced by the identity functor. -/
theorem fromSplit_eq_ofLE_comp_fromSplitEquiv :
    fromSplit E =
      (ofLE fun _ hS => E.conflation_of_split_conflation hS).comp
        (fromSplitEquiv (E := ExactStructure.split C)
          (fun {S} hS => (ExactStructure.split_conflation S).mp hS)).toAddMonoidHom := by
  symm
  apply fromSplit_unique
  intro X
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, fromSplitEquiv_apply,
    fromSplit_of, ofLE_of]

/-- The canonical comparison out of split `K₀` is natural in a conflation-exact functor: every
additive functor is conflation-exact for the split exact structures. -/
theorem map_comp_fromSplit (F : C ⥤ D) [F.Additive] (hF : E.IsConflationExact E' F) :
    (map F hF).comp (fromSplit E) =
      (fromSplit E').comp (SplitK0.map F) :=
  SplitK0.hom_ext fun X => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, fromSplit_of, map_of,
      SplitK0.map_of, fromSplit_of]

end Comparison

end ExactK0

section IsoClassModel

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The conflation relations `[X₂] - [X₁] - [X₃]` of an exact structure `E` as integral
combinations of objects of `C`, before passing to isomorphism classes. Their codes are the
relations `TauCeti.exactRelations E`, so they present exact `K₀` over every model of the
isomorphism classes of `C`. -/
def exactObjectRelations (E : ExactStructure C) : Set (FreeAddCommGroup C) :=
  {r | ∃ S : ShortComplex C, E.Conflation S ∧ r = .of S.X₂ - .of S.X₁ - .of S.X₃}

variable {E : ExactStructure C}

/-- Membership in the family of object-level conflation relations. -/
@[simp]
lemma mem_exactObjectRelations_iff {r : FreeAddCommGroup C} :
    r ∈ exactObjectRelations E ↔
      ∃ S : ShortComplex C, E.Conflation S ∧ r = .of S.X₂ - .of S.X₁ - .of S.X₃ :=
  (Iff.rfl)

variable [EssentiallySmall.{w} C]

/-- The codes of the object-level conflation relations are the conflation relations presenting
exact `K₀`. -/
lemma image_exactObjectRelations :
    FreeAddCommGroup.map objectCode '' exactObjectRelations E = exactRelations E := by
  ext r
  simp [conflationRelation_def, freeOf_def, eq_comm]

namespace ExactK0

variable {I J : Type*}

/-- Exact `K₀` presented over a model `m` of the isomorphism classes of `C`: the canonical
isomorphism from `ExactK0 E` to the free abelian group on the index type of `m` modulo the codes
of the conflation relations. It preserves the class of every object, so exact `K₀` does not
depend on the skeleton used to build it. -/
noncomputable def isoClassModelEquiv (m : IsoClassModel C I) :
    ExactK0 E ≃+ m.K0 (exactObjectRelations E) :=
  IsoClassModel.K0.presentedK0Equiv m image_exactObjectRelations

@[simp]
lemma isoClassModelEquiv_of (m : IsoClassModel C I) (X : C) :
    isoClassModelEquiv m (of X : ExactK0 E) = IsoClassModel.K0.of X :=
  IsoClassModel.K0.presentedK0Equiv_of _ X

@[simp]
lemma isoClassModelEquiv_symm_of (m : IsoClassModel C I) (X : C) :
    (isoClassModelEquiv m).symm (IsoClassModel.K0.of X) = (of X : ExactK0 E) :=
  IsoClassModel.K0.presentedK0Equiv_symm_of _ X

/-- The presentations of exact `K₀` over two models differ by the canonical isomorphism
`TauCeti.IsoClassModel.K0.equiv` between them. -/
@[simp]
lemma isoClassModelEquiv_trans_equiv (m : IsoClassModel C I) (m' : IsoClassModel C J) :
    (isoClassModelEquiv (E := E) m).trans
        (IsoClassModel.K0.equiv m m' (exactObjectRelations E)) =
      isoClassModelEquiv m' :=
  AddEquiv.toAddMonoidHom_injective (hom_ext fun X => by simp)

end ExactK0

end IsoClassModel

end TauCeti
