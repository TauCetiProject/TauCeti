/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Reedy.Basic

/-!
# Reedy categories with automorphisms

Mathlib's `HomotopicalAlgebra.ReedyStructure W₁ W₂ α` describes *strict* Reedy categories.
Every non-identity morphism in `W₁` strictly lowers degree, and every non-identity morphism
in `W₂` strictly raises degree. Every morphism factors uniquely as a morphism in `W₁` followed
by one in `W₂`. Together these conditions force every isomorphism to be an identity.

`TauCeti.ReedyData` imposes the strict degree inequalities only on non-invertible morphisms.
Objects may have non-identity automorphisms, and distinct objects may be isomorphic. The two
classes meet in the class of all isomorphisms, and factorizations are unique only up to an
isomorphism of the middle object.

For example, a groupoid, with both classes consisting of all morphisms and a constant degree, is a
Reedy category in this sense, and it is strict only when all its morphisms are identities.

## Main definitions and results

* `TauCeti.ReedyData`: a Reedy structure on a category that may have non-identity
  isomorphisms.
* `TauCeti.ReedyData.toReedyStructure`: Mathlib's strict Reedy structure obtained when
  every isomorphism is an identity.
* `HomotopicalAlgebra.ReedyStructure.toReedyData`: the converse construction, which needs no
  hypothesis.
* `TauCeti.ReedyData.exists_reedyStructure` and
  `TauCeti.ReedyData.exists_of_reedyStructure`: the same comparisons as existence
  statements, with the degree function preserved.

## References

* E. Riehl, *Inductive presentations of generalized Reedy categories*, Definition 4.1.
* C. Berger and I. Moerdijk, *On an extension of the notion of Reedy category*, Mathematische
  Zeitschrift 269 (2011), 977–1004. Their generalized Reedy categories satisfy in addition that
  automorphisms act freely on the degree-lowering morphisms.
-/

public section

open CategoryTheory MorphismProperty HomotopicalAlgebra

namespace TauCeti

/-- A Reedy structure on a category `C` that may have non-identity isomorphisms. Here `W₁` is the
class of degree-lowering morphisms, `W₂` is the class of degree-raising morphisms, and `α` is a
well-ordered type of degrees, with the same order instances as in Mathlib's strict
`ReedyStructure`.

The inclusion `W₁ ⊓ W₂ ≤ isomorphisms C` in `inf_eq` follows from `lt₁` and `lt₂`. The field is
stated as an equality to match the usual definition; the opposite inclusion is independent of the
other fields, as is `deg_eq_of_iso`. For instance, on a non-trivial group one could otherwise take
all morphisms for `W₁` and only the identity for `W₂`, and on a groupoid with two isomorphic
objects one could give these objects different degrees. -/
@[ext]
structure ReedyData {C : Type*} [Category* C] (W₁ W₂ : MorphismProperty C)
    [W₁.IsMultiplicative] [W₂.IsMultiplicative]
    (α : Type*) [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α] where
  /-- The degree of an object. -/
  deg : C → α
  /-- Isomorphic objects have the same degree. -/
  deg_eq_of_iso {X Y : C} (e : X ≅ Y) : deg X = deg Y
  /-- The non-invertible morphisms of `W₁` strictly lower the degree. -/
  lt₁ {X Y : C} (f : X ⟶ Y) (hf : W₁ f) (hf' : ¬ IsIso f) : deg Y < deg X
  /-- The non-invertible morphisms of `W₂` strictly raise the degree. -/
  lt₂ {X Y : C} (f : X ⟶ Y) (hf : W₂ f) (hf' : ¬ IsIso f) : deg X < deg Y
  /-- The morphisms which are both in `W₁` and in `W₂` are the isomorphisms. -/
  inf_eq : W₁ ⊓ W₂ = isomorphisms C
  /-- Every morphism factors as a morphism of `W₁` followed by a morphism of `W₂`. -/
  exists_fac {X Y : C} (f : X ⟶ Y) : Nonempty (W₁.MapFactorizationData W₂ f)
  /-- Two factorizations of a morphism are related by an isomorphism of the middle objects which is
  compatible with both factors. -/
  exists_iso {X Y : C} (f : X ⟶ Y) (h h' : W₁.MapFactorizationData W₂ f) :
    ∃ e : h.Z ≅ h'.Z, h.i ≫ e.hom = h'.i ∧ e.hom ≫ h'.p = h.p

variable {C : Type*} [Category* C] {W₁ W₂ : MorphismProperty C}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

namespace ReedyData

variable (R : ReedyData W₁ W₂ α)

include R in
/-- In a Reedy category, every isomorphism is degree-lowering. -/
lemma prop₁_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : W₁ f :=
  (R.inf_eq.ge f (isomorphisms.infer_property f)).1

include R in
/-- In a Reedy category, every isomorphism is degree-raising. -/
lemma prop₂_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : W₂ f :=
  (R.inf_eq.ge f (isomorphisms.infer_property f)).2

/-- The morphisms of `W₁` do not raise the degree. -/
lemma le₁ {X Y : C} (f : X ⟶ Y) (hf : W₁ f) : R.deg Y ≤ R.deg X := by
  by_cases hf' : IsIso f
  · exact (R.deg_eq_of_iso (asIso f)).ge
  · exact (R.lt₁ f hf hf').le

/-- The morphisms of `W₂` do not lower the degree. -/
lemma le₂ {X Y : C} (f : X ⟶ Y) (hf : W₂ f) : R.deg X ≤ R.deg Y := by
  by_cases hf' : IsIso f
  · exact (R.deg_eq_of_iso (asIso f)).le
  · exact (R.lt₂ f hf hf').le

/-- A morphism of `W₁` that does not strictly lower the degree, for instance one between objects of
equal degree, is an isomorphism. -/
lemma isIso_of_prop₁_of_le {X Y : C} {f : X ⟶ Y} (hf : W₁ f) (h : R.deg X ≤ R.deg Y) :
    IsIso f := by
  by_contra hf'
  exact h.not_gt (R.lt₁ f hf hf')

/-- A morphism of `W₂` that does not strictly raise the degree, for instance one between objects of
equal degree, is an isomorphism. -/
lemma isIso_of_prop₂_of_le {X Y : C} {f : X ⟶ Y} (hf : W₂ f) (h : R.deg Y ≤ R.deg X) :
    IsIso f := by
  by_contra hf'
  exact h.not_gt (R.lt₂ f hf hf')

/-- A chosen factorization of a morphism as a morphism of `W₁` followed by a morphism of `W₂`. It is
unique up to isomorphism, by `ReedyData.exists_iso`. -/
noncomputable def mapFactorizationData {X Y : C} (f : X ⟶ Y) : W₁.MapFactorizationData W₂ f :=
  (R.exists_fac f).some

/-- If every isomorphism is an identity, then a Reedy structure is a strict Reedy structure in the
sense of Mathlib, with the same degree function. In particular, factorizations are unique. -/
def toReedyStructure (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso f → identities C f) :
    ReedyStructure W₁ W₂ α where
  deg := R.deg
  lt₁ f hf hf' := R.lt₁ f hf fun hf'' ↦ hf' (h f hf'')
  lt₂ f hf hf' := R.lt₂ f hf fun hf'' ↦ hf' (h f hf'')
  nonempty_unique f := by
    obtain ⟨φ⟩ := R.exists_fac f
    refine ⟨⟨⟨φ⟩, fun ψ ↦ ?_⟩⟩
    obtain ⟨e, hi, hp⟩ := R.exists_iso f ψ φ
    have he := h e.hom inferInstance
    obtain ⟨Z, i, p, _, _, _⟩ := φ
    obtain ⟨Z', i', p', _, _, _⟩ := ψ
    obtain ⟨g, g', _, _⟩ := e
    -- The hom of the displayed isomorphism reduces to its first field.
    change identities C g at he
    obtain ⟨_⟩ := he
    simp_all

@[simp]
lemma toReedyStructure_deg (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso f → identities C f)
    (a : C) : (R.toReedyStructure h).deg a = R.deg a := by
  simp [toReedyStructure]

end ReedyData

/-- A strict Reedy structure in the sense of Mathlib is a Reedy structure, with the same degree
function. -/
def _root_.HomotopicalAlgebra.ReedyStructure.toReedyData (r : ReedyStructure W₁ W₂ α) :
    ReedyData W₁ W₂ α where
  deg := r.deg
  deg_eq_of_iso := r.deg_eq_of_iso
  lt₁ f hf hf' := r.lt₁ f hf (by rintro ⟨_⟩; exact hf' inferInstance)
  lt₂ f hf hf' := r.lt₂ f hf (by rintro ⟨_⟩; exact hf' inferInstance)
  inf_eq := by
    refine le_antisymm (fun X Y f hf ↦ ?_) fun X Y f hf ↦
      have : IsIso f := by rwa [isomorphisms.iff] at hf
      ⟨r.prop₁_of_iso (asIso f), r.prop₂_of_iso (asIso f)⟩
    obtain ⟨_⟩ := r.identities_of_prop₁_of_eq hf.1 (le_antisymm (r.le₂ f hf.2) (r.le₁ f hf.1))
    exact isomorphisms.infer_property _
  exists_fac f := ⟨r.mapFactorizationData f⟩
  exists_iso f φ ψ := by
    have := r.subsingleton_mapFactorizationData f
    obtain rfl := Subsingleton.elim φ ψ
    exact ⟨Iso.refl _, by simp⟩

@[simp]
lemma _root_.HomotopicalAlgebra.ReedyStructure.toReedyData_deg
    (r : ReedyStructure W₁ W₂ α) (a : C) : r.toReedyData.deg a = r.deg a := by
  simp [ReedyStructure.toReedyData]

/-- A Reedy category in which every isomorphism is an identity carries a strict Reedy structure in
the sense of Mathlib with the same degree function. -/
theorem ReedyData.exists_reedyStructure (R : ReedyData W₁ W₂ α)
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso f → identities C f) :
    ∃ r : ReedyStructure W₁ W₂ α, r.deg = R.deg :=
  ⟨R.toReedyStructure h, funext (R.toReedyStructure_deg h)⟩

/-- Every strict Reedy structure in the sense of Mathlib gives a `ReedyData` with the same degree
function. -/
theorem ReedyData.exists_of_reedyStructure (r : ReedyStructure W₁ W₂ α) :
    ∃ R : ReedyData W₁ W₂ α, R.deg = r.deg :=
  ⟨r.toReedyData, funext r.toReedyData_deg⟩

end TauCeti
