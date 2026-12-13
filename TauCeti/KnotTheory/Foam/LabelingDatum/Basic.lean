/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Labelling data and changes of decorations

A `DecorationDatum` assigns a commutative algebra to each label. This is the input for
nilvalent decorated surfaces. A `LabelingDatum` additionally equips labels with an associative
addition, used in the ordered seam equation `a + b = c` for trivalent foams. Addition need
not commute. A neutral label, when used, is supplied separately by `NeutralLabel`, together
with the required identification of its decorations with the coefficient ring.

Changes of labelling data consist of an additive map on labels and an algebra map on each
decoration algebra. Their composition does not require maps between decorations of distinct
labels within a datum. Restricting labels along an additive map and extending coefficients
are constructions on the data, before any foam category or evaluation is formed.

The definitions follow H. Goertz, L. Marino and P. Wedrich,
*Monoidal 2-categories from foam evaluation*, arXiv:2602.11120v1, Definition 2.4.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w v' w' v'' w''

/-- Labels and their commutative decoration algebras, without a seam operation.
This is the labelling input for nilvalent surfaces. -/
structure DecorationDatum (R : Type u) [CommRing R] where
  /-- The set of labels. -/
  Label : Type v
  /-- Decorations allowed on a facet with the given label. -/
  Decoration : Label → Type w
  /-- Each decoration algebra is a commutative ring. -/
  [decorationCommRing : ∀ a, CommRing (Decoration a)]
  /-- Decorations are algebras over the common coefficient ring. -/
  [decorationAlgebra : ∀ a, Algebra R (Decoration a)]

attribute [instance] DecorationDatum.decorationCommRing DecorationDatum.decorationAlgebra

/-- A trivalent labelling datum: decoration algebras indexed by an additive semigroup.
The inputs of a seam are ordered, so commutativity is not required. -/
structure LabelingDatum (R : Type u) [CommRing R] extends DecorationDatum.{u, v, w} R where
  /-- The associative operation on labels. -/
  [labelAddSemigroup : AddSemigroup Label]

attribute [instance] LabelingDatum.labelAddSemigroup

namespace DecorationDatum

variable {R : Type u} [CommRing R]

/-- The single-label decoration datum for Bar-Natan surfaces with decoration algebra `A`.
It imposes no Frobenius or grading assumptions on `A`. -/
abbrev single (A : Type w) [CommRing A] [Algebra R A] : DecorationDatum.{u, 0, w} R where
  Label := Unit
  Decoration _ := A

/-- Extend every decoration algebra to the new coefficient ring. -/
abbrev baseChange (L : DecorationDatum.{u, v, w} R) (S : Type*) [CommRing S] [Algebra R S] :
    DecorationDatum S where
  Label := L.Label
  Decoration a := S ⊗[R] L.Decoration a

end DecorationDatum

namespace LabelingDatum

variable {R : Type u} [CommRing R]

/-- A specified two-sided neutral label, whose decorations are precisely scalars.
Neutrality is data independent of any merge/split role in a web or foam. -/
structure NeutralLabel (L : LabelingDatum R) where
  /-- The neutral label. -/
  label : L.Label
  /-- It is a left identity for the label operation. -/
  zero_add : ∀ a, label + a = a
  /-- It is a right identity for the label operation. -/
  add_zero : ∀ a, a + label = a
  /-- Decorating a neutral facet amounts to choosing a coefficient. -/
  decorationEquiv : L.Decoration label ≃ₐ[R] R

/-- Two neutral labels have the same underlying label. -/
theorem NeutralLabel.label_eq {L : LabelingDatum R} (z z' : L.NeutralLabel) :
    z.label = z'.label := by
  rw [← z'.zero_add z.label, z.add_zero]

/-- A neutral label, including its scalar decoration comparison, is uniquely determined. -/
instance {L : LabelingDatum R} : Subsingleton L.NeutralLabel where
  allEq z z' := by
    have h := z.label_eq z'
    cases z
    cases z'
    cases h
    congr 1
    exact Subsingleton.elim _ _

/-- Restrict a labelling datum along an additive map of label semigroups.
For example, positive labels are obtained by restricting natural labels. -/
abbrev comap (L : LabelingDatum.{u, v, w} R) {Λ : Type v'} [AddSemigroup Λ]
    (f : Λ →ₙ+ L.Label) : LabelingDatum.{u, v', w} R where
  Label := Λ
  Decoration a := L.Decoration (f a)

/-- Extend all decorations, retaining the original semigroup of labels. -/
abbrev baseChange (L : LabelingDatum.{u, v, w} R) (S : Type*) [CommRing S] [Algebra R S] :
    LabelingDatum S where
  toDecorationDatum := L.toDecorationDatum.baseChange S
  labelAddSemigroup := L.labelAddSemigroup

/-- A change of trivalent labelling data preserves ordered label sums and sends each
facet decoration by an algebra homomorphism. -/
structure Hom (L : LabelingDatum.{u, v, w} R) (M : LabelingDatum.{u, v', w'} R) where
  /-- The map on labels preserves the ordered operation. -/
  label : L.Label →ₙ+ M.Label
  /-- The map on decorations, over the mapped label. -/
  decoration : ∀ a, L.Decoration a →ₐ[R] M.Decoration (label a)

namespace Hom

variable {L : LabelingDatum.{u, v, w} R} {M : LabelingDatum.{u, v', w'} R}
  {K : LabelingDatum.{u, v'', w''} R}

/-- Equality of changes of datum is equality on labels and on their decoration maps. -/
@[ext] theorem ext {f g : L.Hom M} (hl : f.label = g.label)
    (hd : HEq f.decoration g.decoration) : f = g := by
  cases f
  cases g
  cases hl
  cases hd
  rfl

/- The constructors are reducible so their label maps compute in the types of decoration maps. -/

/-- The identity change of labelling data. -/
abbrev id (L : LabelingDatum.{u, v, w} R) : L.Hom L where
  label := AddHom.id _
  decoration _ := AlgHom.id R _

@[simp] theorem id_label (L : LabelingDatum.{u, v, w} R) (a : L.Label) :
    (id L).label a = a := (rfl)

@[simp] theorem id_decoration (L : LabelingDatum.{u, v, w} R) (a : L.Label)
    (x : L.Decoration a) : (id L).decoration a x = x := (rfl)

/-- Composition applies the first change of datum and then the second. -/
abbrev comp (g : M.Hom K) (f : L.Hom M) : L.Hom K where
  label := g.label.comp f.label
  decoration a := (g.decoration (f.label a)).comp (f.decoration a)

@[simp] theorem comp_label (g : M.Hom K) (f : L.Hom M) (a : L.Label) :
    (g.comp f).label a = g.label (f.label a) := (rfl)

@[simp] theorem comp_decoration (g : M.Hom K) (f : L.Hom M) (a : L.Label)
    (x : L.Decoration a) :
    (g.comp f).decoration a x = g.decoration (f.label a) (f.decoration a x) := (rfl)

@[simp] theorem id_comp (f : L.Hom M) : (id M).comp f = f := by
  cases f
  rfl

@[simp] theorem comp_id (f : L.Hom M) : f.comp (id L) = f := by
  cases f
  rfl

/-- Changes of labelling data compose associatively. -/
theorem comp_assoc {P : LabelingDatum R} (h : K.Hom P) (g : M.Hom K) (f : L.Hom M) :
    (h.comp g).comp f = h.comp (g.comp f) := (rfl)

/-- Extend the decoration maps along a coefficient algebra. -/
abbrev baseChange (f : L.Hom M) (S : Type*) [CommRing S] [Algebra R S] :
    (L.baseChange S).Hom (M.baseChange S) where
  label := f.label
  decoration a := Algebra.TensorProduct.map (AlgHom.id S S) (f.decoration a)

@[simp] theorem baseChange_label (f : L.Hom M) (S : Type*) [CommRing S] [Algebra R S]
    (a : L.Label) : (f.baseChange S).label a = f.label a := (rfl)

/-- Extension of a change of decorations acts factorwise on pure tensors. -/
@[simp] theorem baseChange_decoration_tmul (f : L.Hom M) (S : Type*) [CommRing S]
    [Algebra R S] (a : L.Label) (s : S) (x : L.Decoration a) :
    (f.baseChange S).decoration a (s ⊗ₜ[R] x) = s ⊗ₜ[R] f.decoration a x := (rfl)

@[simp] theorem baseChange_id (S : Type*) [CommRing S] [Algebra R S] :
    (id L).baseChange S = id (L.baseChange S) := by
  apply Hom.ext (f := (id L).baseChange S) (g := id (L.baseChange S)) rfl
  exact heq_of_eq (funext fun a ↦ Algebra.TensorProduct.map_id)

/-- Extension of coefficients commutes with composing changes of labelling data. -/
@[simp] theorem baseChange_comp (g : M.Hom K) (f : L.Hom M) (S : Type*) [CommRing S]
    [Algebra R S] : (g.comp f).baseChange S = (g.baseChange S).comp (f.baseChange S) := by
  apply Hom.ext (f := (g.comp f).baseChange S)
    (g := (g.baseChange S).comp (f.baseChange S)) rfl
  apply heq_of_eq
  funext a
  exact Algebra.TensorProduct.map_id_comp _ _

end Hom

/-- The canonical change of datum from `L.comap f` to `L`, acting by `f` on labels
and by the identity on decorations. -/
abbrev comapHom (L : LabelingDatum.{u, v, w} R) {Λ : Type v'} [AddSemigroup Λ]
    (f : Λ →ₙ+ L.Label) : (L.comap f).Hom L where
  label := f
  decoration _ := AlgHom.id R _

@[simp] theorem comapHom_label (L : LabelingDatum.{u, v, w} R) {Λ : Type v'}
    [AddSemigroup Λ] (f : Λ →ₙ+ L.Label) (a : Λ) : (L.comapHom f).label a = f a := (rfl)

@[simp] theorem comapHom_decoration (L : LabelingDatum.{u, v, w} R) {Λ : Type v'}
    [AddSemigroup Λ] (f : Λ →ₙ+ L.Label) (a : Λ) (x : L.Decoration (f a)) :
    (L.comapHom f).decoration a x = x := (rfl)

/-- Restrict a change of decorations to an additive family of source labels.
The target family is restricted along the composite map on labels. -/
abbrev Hom.comap {L : LabelingDatum.{u, v, w} R} {M : LabelingDatum.{u, v', w'} R}
    (f : L.Hom M) {Λ : Type v''} [AddSemigroup Λ] (h : Λ →ₙ+ L.Label) :
    (L.comap h).Hom (M.comap (f.label.comp h)) where
  label := AddHom.id _
  decoration a := f.decoration (h a)

@[simp] theorem Hom.comap_label {L : LabelingDatum.{u, v, w} R}
    {M : LabelingDatum.{u, v', w'} R} (f : L.Hom M) {Λ : Type v''} [AddSemigroup Λ]
    (h : Λ →ₙ+ L.Label) (a : Λ) : (f.comap h).label a = a := (rfl)

@[simp] theorem Hom.comap_decoration {L : LabelingDatum.{u, v, w} R}
    {M : LabelingDatum.{u, v', w'} R} (f : L.Hom M) {Λ : Type v''} [AddSemigroup Λ]
    (h : Λ →ₙ+ L.Label) (a : Λ) (x : L.Decoration (h a)) :
    (f.comap h).decoration a x = f.decoration (h a) x := (rfl)

/-- A change of decorations commutes with the canonical maps from restricted data. -/
theorem Hom.comp_comapHom {L : LabelingDatum.{u, v, w} R}
    {M : LabelingDatum.{u, v', w'} R} (f : L.Hom M) {Λ : Type v''} [AddSemigroup Λ]
    (h : Λ →ₙ+ L.Label) :
    f.comp (L.comapHom h) = (M.comapHom (f.label.comp h)).comp (f.comap h) := (rfl)

/-- Restricting along the identity preserves the datum. -/
@[simp] theorem comap_id (L : LabelingDatum.{u, v, w} R) : L.comap (AddHom.id _) = L := by
  cases L
  rfl

/-- Successive restrictions of labels compose in the same order as the additive maps. -/
theorem comap_comap (L : LabelingDatum.{u, v, w} R) {Λ : Type v'} {Λ' : Type v''}
    [AddSemigroup Λ] [AddSemigroup Λ'] (f : Λ →ₙ+ L.Label) (g : Λ' →ₙ+ Λ) :
    (L.comap f).comap g = L.comap (f.comp g) := (rfl)

/-- Restriction of labels commutes with extension of coefficients. -/
theorem baseChange_comap (L : LabelingDatum.{u, v, w} R) {Λ : Type v'} [AddSemigroup Λ]
    (f : Λ →ₙ+ L.Label) (S : Type*) [CommRing S] [Algebra R S] :
    (L.comap f).baseChange S = (L.baseChange S).comap f := (rfl)

/-- A neutral label remains neutral after extending coefficients; its decoration algebra
is identified with the new coefficient ring by the tensor right unitor. -/
abbrev NeutralLabel.baseChange {L : LabelingDatum.{u, v, w} R} (z : L.NeutralLabel)
    (S : Type*) [CommRing S] [Algebra R S] : (L.baseChange S).NeutralLabel where
  label := z.label
  zero_add := z.zero_add
  add_zero := z.add_zero
  decorationEquiv := (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    z.decorationEquiv).trans (Algebra.TensorProduct.rid R S S)

@[simp] theorem NeutralLabel.baseChange_label {L : LabelingDatum.{u, v, w} R}
    (z : L.NeutralLabel) (S : Type*) [CommRing S] [Algebra R S] :
    (z.baseChange S).label = z.label := (rfl)

/-- The scalar comparison after coefficient extension acts on pure tensors by scalar action. -/
@[simp] theorem NeutralLabel.baseChange_decorationEquiv_tmul
    {L : LabelingDatum.{u, v, w} R} (z : L.NeutralLabel) (S : Type*) [CommRing S]
    [Algebra R S] (s : S) (x : L.Decoration z.label) :
    (z.baseChange S).decorationEquiv (s ⊗ₜ[R] x) = z.decorationEquiv x • s := (rfl)

end LabelingDatum
end TauCeti
