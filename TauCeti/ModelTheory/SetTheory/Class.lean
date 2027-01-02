/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.ZFSet
public import TauCeti.SetTheory.ZFC.Class.Transitive
import Mathlib.ModelTheory.Skolem

/-!
# Classes of sets as structures for the language of set theory

A class of sets `C : ZFClass`, read as the type `↥C` of its elements with the membership they
inherit from the universe `ZFSet`, is a structure for the first-order language of set theory
`FirstOrder.Language.set`. This extends the structure `ZFSet.instStructureCoe` on a set to
arbitrary classes, such as the class of all ordinals or an inner model, which are not sets; for
the class of members of a set it is the same structure (`ZFSet.coeClassEquiv`).

A class embeds into the universe, and a class `C` included in a class `D` embeds into `D`. When
`C` is transitive, every member of an element of `C` lies in `C`, so these embeddings are end
extensions and `Δ₀` formulas, whose quantifiers are bounded by an element, are absolute: such a
formula holds in `C` exactly when it holds at the same elements in the universe, or in `D`. This
is how statements about a transitive class are compared with the same statements read in the
universe. Every class satisfies Foundation, since membership is well-founded, and a transitive
class satisfies Extensionality.

A class `C` is regarded as the substructure `ZFClass.toSubstructure C` of the universe (the
language has no function symbols), and its structure, its embeddings into the universe and into
larger classes, and Foundation and Extensionality are those of substructures.

## Main declarations

* `ZFClass.toSubstructure`: a class of sets as a substructure of the universe of sets.
* `ZFClass.instStructure`: a class of sets as a structure for the language of set theory, with the
  inherited membership.
* `ZFClass.subtypeEmbedding`: a class embeds into the universe of sets.
* `ZFClass.inclusion`: a class embeds into every class including it.
* `ZFClass.equivOfEq`: equal classes of sets are isomorphic structures.
* `FirstOrder.Language.Equiv.toMemRelIso`: an isomorphism of structures between two classes, as an
  isomorphism of their membership relations.
* `ZFSet.coeClassEquiv`: a set and the class of its members are isomorphic structures, so they
  satisfy the same sentences (`ZFSet.realize_sentence_coe_iff`).
* `ZFSet.realize_univ_iff`: realization of a formula in the universe of sets agrees with
  realization in the universal class `Set.univ`.
* `ZFClass.IsTransitive.realize_val_comp`, `ZFClass.IsTransitive.formula_realize_val_comp`: `Δ₀`
  formulas are absolute between a transitive class and the universe of sets.
* `ZFClass.IsTransitive.realize_inclusion_comp`,
  `ZFClass.IsTransitive.formula_realize_inclusion_comp`: `Δ₀` formulas are absolute between a
  transitive class and a class including it.
* `ZFClass.realize_foundation`: every class satisfies Foundation.
* `ZFClass.realize_extensionality_iff`: a class satisfies Extensionality exactly when its
  inherited membership relation is extensional.
* `ZFClass.IsTransitive.realize_extensionality`: a transitive class satisfies Extensionality.
* `ZFClass.exists_countable_superset_elementaryEmbedding`: every countable class is contained in a
  countable class elementarily embedded in the universe via the inclusion.
* `ZFClass.model_zfc_univ`: the universe class `Set.univ` satisfies ZFC.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12
  (transitive models and the absoluteness of `Δ₀` formulas).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.

## Implementation notes

This file adapts the corresponding declarations for sets in
`TauCeti.ModelTheory.SetTheory.ZFSet`: `ZFClass.instStructure` and `ZFClass.subtypeEmbedding`
follow `ZFSet.instStructureCoe` and `ZFSet.subtypeEmbedding`; `ZFClass.realize_foundation` and
`ZFClass.IsTransitive.realize_extensionality` follow `ZFSet.realize_foundation_coe` and
`ZFSet.IsTransitive.realize_extensionality`, and are derived from
`ZFSet.realize_foundation_substructure` and `ZFSet.realize_extensionality_substructure`; and the
absoluteness theorems follow
`FirstOrder.Language.BoundedFormula.IsDeltaZero.realize_val_comp` and
`FirstOrder.Language.BoundedFormula.IsDeltaZero.formula_realize_val_comp`.
-/

public section

universe u

open FirstOrder Language Structure

namespace ZFClass

variable {C D : ZFClass.{u}}

/-- A class of sets `C` as a substructure of the universe of sets. The language of set theory has
no function symbols, so every class is closed under them. -/
@[expose] def toSubstructure (C : ZFClass.{u}) : Language.set.Substructure ZFSet.{u} where
  carrier := C
  fun_mem f := isEmptyElim f

/-- The elements of the substructure `C.toSubstructure` are the elements of `C`. -/
@[simp]
theorem mem_toSubstructure {x : ZFSet.{u}} : x ∈ C.toSubstructure ↔ x ∈ C :=
  Iff.rfl

/-- The carrier of the substructure `C.toSubstructure` is `C`. -/
@[simp]
theorem coe_toSubstructure (C : ZFClass.{u}) : (C.toSubstructure : Set ZFSet.{u}) = C :=
  rfl

/-- A class included in another gives a smaller substructure. -/
@[gcongr]
theorem toSubstructure_mono (h : C ⊆ D) : C.toSubstructure ≤ D.toSubstructure :=
  h

/-- A class of sets `C` is a structure for the language of set theory, as the type of its elements
with the membership they inherit from the universe of sets: the structure
`FirstOrder.Language.Substructure.inducedStructure` of `C.toSubstructure`. -/
instance instStructure (C : ZFClass.{u}) : Language.set.Structure C :=
  inferInstanceAs (Language.set.Structure C.toSubstructure)

/-- In a class `C` with the inherited membership, the membership symbol holds of a pair exactly
when its first entry, coerced to `ZFSet`, belongs to its second. -/
@[simp]
theorem relMap_mem (x : Fin 2 → C) :
    RelMap Language.mem x ↔ (x 0 : ZFSet.{u}) ∈ (x 1 : ZFSet.{u}) :=
  ZFSet.relMap_mem_substructure (S := C.toSubstructure) x

/-- A class of sets, with the inherited membership, embeds into the universe of sets as a
structure: the embedding `FirstOrder.Language.Substructure.subtype` of `C.toSubstructure`. -/
def subtypeEmbedding (C : ZFClass.{u}) : C ↪[Language.set] ZFSet.{u} :=
  C.toSubstructure.subtype

/-- The embedding of a class into the universe sends an element to itself. -/
@[simp]
theorem coe_subtypeEmbedding (C : ZFClass.{u}) : ⇑C.subtypeEmbedding = Subtype.val :=
  Substructure.coe_subtype C.toSubstructure

/-- A class of sets `C` included in a class `D` embeds into `D` as a structure, by the inclusion
of elements: the embedding `FirstOrder.Language.Substructure.inclusion` of substructures. -/
def inclusion (h : C ⊆ D) : C ↪[Language.set] D :=
  Substructure.inclusion (toSubstructure_mono h)

/-- The embedding of a class into a larger class is the inclusion of elements. -/
@[simp]
theorem coe_inclusion (h : C ⊆ D) : ⇑(inclusion h) = Set.inclusion h :=
  Substructure.coe_inclusion (toSubstructure_mono h)

/-- Embedding a class into a larger class and then into the universe is embedding it into the
universe. -/
@[simp]
theorem subtypeEmbedding_comp_inclusion (h : C ⊆ D) :
    D.subtypeEmbedding.comp (inclusion h) = C.subtypeEmbedding :=
  Substructure.subtype_comp_inclusion (toSubstructure_mono h)

/-- Equal classes of sets are isomorphic as structures for the language of set theory. -/
def equivOfEq (h : C = D) : C ≃[Language.set] D :=
  h ▸ Language.Equiv.refl Language.set C

/-- The isomorphism `ZFClass.equivOfEq` does not change the underlying set of an element. -/
@[simp]
theorem coe_equivOfEq_apply (h : C = D) (x : C) :
    ((equivOfEq h x : D) : ZFSet.{u}) = x := by
  cases h; rfl

/-- The inverse of `ZFClass.equivOfEq` does not change the underlying set of an element. -/
@[simp]
theorem coe_equivOfEq_symm_apply (h : C = D) (x : D) :
    (((equivOfEq h).symm x : C) : ZFSet.{u}) = x := by
  cases h; rfl

/-- Every class of sets satisfies Foundation, since membership is well-founded. -/
@[simp high]
theorem realize_foundation (C : ZFClass.{u}) : C ⊨ set.foundation :=
  ZFSet.realize_foundation_substructure C.toSubstructure

/-- A class of sets satisfies Extensionality exactly when its inherited membership relation is
extensional. -/
theorem realize_extensionality_iff :
    C ⊨ set.extensionality ↔
      ∀ x y : C, (∀ z : C, (z : ZFSet.{u}) ∈ (x : ZFSet.{u}) ↔
        (z : ZFSet.{u}) ∈ (y : ZFSet.{u})) → x = y := by
  simp [set.realize_extensionality]

/-- A transitive class satisfies Extensionality: two of its elements with the same elements in it
have the same elements, all of which belong to it. -/
@[simp high]
theorem IsTransitive.realize_extensionality (hC : C.IsTransitive) :
    C ⊨ set.extensionality :=
  ZFSet.realize_extensionality_substructure (S := C.toSubstructure) fun _ hx _ hy ↦
    hC.mem_trans hy hx

open Cardinal in
/-- Every countable class of sets is contained in a countable class that embeds elementarily
into the universe via the inclusion map. -/
theorem exists_countable_superset_elementaryEmbedding (C : ZFClass.{u}) (hC : C.Countable) :
    ∃ X : ZFClass.{u}, X.Countable ∧ C ⊆ X ∧
      ∃ f : X ↪ₑ[Language.set] ZFSet.{u}, ∀ x : X, f x = x := by
  have hC_card : Cardinal.lift.{0} #C ≤ Cardinal.lift.{u + 1} (ℵ₀ : Cardinal.{0}) := by
    rw [Cardinal.lift_uzero, Cardinal.lift_aleph0]
    exact Cardinal.le_aleph0_iff_set_countable.2 hC
  have hlang : Cardinal.lift.{0} Language.set.card ≤ Cardinal.lift.{0} (ℵ₀ : Cardinal.{0}) :=
    Cardinal.lift_le.2 (Cardinal.mk_le_aleph0 (α := Language.set.Symbols))
  have : Infinite ZFSet.{u} :=
    Infinite.of_injective (fun n : ℕ ↦ (n : Ordinal.{u}).toZFSet) fun m n h ↦
      Nat.cast_injective (Ordinal.toZFSet_injective h)
  have hinf : Cardinal.lift.{u + 1} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0} #ZFSet.{u} := by
    rw [Cardinal.lift_uzero, Cardinal.lift_aleph0]
    exact Cardinal.aleph0_le_mk ZFSet.{u}
  obtain ⟨S, hCS, hS⟩ :=
    FirstOrder.Language.exists_elementarySubstructure_card_eq Language.set C
      (ℵ₀ : Cardinal.{0}) le_rfl hC_card hlang hinf
  let X : ZFClass.{u} := (S : Set ZFSet.{u})
  have hX_count : X.Countable :=
    Cardinal.mk_le_aleph0_iff.1 (by simpa [X, Cardinal.lift_aleph0] using hS : #X = ℵ₀).le
  let e : X ≃[Language.set] S :=
    { toEquiv := Equiv.subtypeEquivRight fun _ ↦ SetLike.mem_coe
      map_rel' := by
        rintro _ ⟨⟩ v
        rw [← S.subtype.map_rel Language.mem, ZFSet.relMap_mem, ZFClass.relMap_mem]
        simp only [Function.comp_apply, S.subtype_apply, Equiv.toFun_as_coe,
          Equiv.subtypeEquivRight_apply] }
  refine ⟨X, hX_count, hCS, S.subtype.comp e.toElementaryEmbedding, fun x ↦ ?_⟩
  rw [ElementaryEmbedding.comp_apply, Equiv.coe_toElementaryEmbedding, S.subtype_apply]
  rfl

section Absoluteness

variable {α : Type*} {n : ℕ} {φ : Language.set.BoundedFormula α n}

/-- **Absoluteness of `Δ₀` formulas for transitive classes.** A `Δ₀` formula holds in a transitive
class `C`, with the inherited membership, exactly when it holds in the universe of sets at the same
elements. -/
theorem IsTransitive.realize_val_comp (hC : C.IsTransitive) (hφ : φ.IsDeltaZero) {v : α → C}
    {xs : Fin n → C} :
    φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs :=
  hφ.realize_embedding C.subtypeEmbedding fun x y hy ↦ ⟨⟨y, hC.mem_trans hy x.prop⟩, rfl⟩

/-- **Absoluteness of `Δ₀` formulas for transitive classes.** A `Δ₀` formula with no bound
variables holds in a transitive class `C`, with the inherited membership, exactly when it holds in
the universe of sets at the same elements. -/
theorem IsTransitive.formula_realize_val_comp {φ : Language.set.Formula α} (hC : C.IsTransitive)
    (hφ : φ.IsDeltaZero) {v : α → C} :
    φ.Realize (Subtype.val ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← hC.realize_val_comp hφ]
  exact Iff.of_eq (congrArg _ (Subsingleton.elim _ _))

/-- **Absoluteness of `Δ₀` formulas between classes.** A `Δ₀` formula holds in a transitive class
`C` exactly when it holds at the same elements in a class `D` including `C`. Only `C` needs to be
transitive: the members, in `D`, of an element of `C` are then its members in the universe, which
lie in `C`. -/
theorem IsTransitive.realize_inclusion_comp (hC : C.IsTransitive) (h : C ⊆ D)
    (hφ : φ.IsDeltaZero) {v : α → C} {xs : Fin n → C} :
    φ.Realize (Set.inclusion h ∘ v) (Set.inclusion h ∘ xs) ↔ φ.Realize v xs :=
  hφ.realize_embedding (inclusion h) fun x y hy ↦ ⟨⟨y, hC.mem_trans hy x.prop⟩, rfl⟩

/-- **Absoluteness of `Δ₀` formulas between classes.** A `Δ₀` formula with no bound variables holds
in a transitive class `C` exactly when it holds at the same elements in a class `D` including
`C`. -/
theorem IsTransitive.formula_realize_inclusion_comp {φ : Language.set.Formula α}
    (hC : C.IsTransitive) (h : C ⊆ D) (hφ : φ.IsDeltaZero) {v : α → C} :
    φ.Realize (Set.inclusion h ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← hC.realize_inclusion_comp h hφ]
  exact Iff.of_eq (congrArg _ (Subsingleton.elim _ _))

end Absoluteness

/-- The universe class `Set.univ` is a model of ZFC. -/
instance model_zfc_univ : (Set.univ : ZFClass.{u}) ⊨ Theory.zfc :=
  StrongHomClass.theory_model (Substructure.topEquiv (L := Language.set) (M := ZFSet.{u})).symm

end ZFClass

namespace FirstOrder.Language.Equiv

variable {C D : ZFClass.{u}}

/-- An isomorphism of structures for the language of set theory between two classes of sets, as an
isomorphism between their membership relations. -/
def toMemRelIso (e : C ≃[Language.set] D) :
    (fun a b : C ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u})) ≃r
      fun a b : D ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u}) where
  toEquiv := EquivLike.toEquiv e
  map_rel_iff' {a b} := by
    simpa only [ZFClass.relMap_mem, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, EquivLike.coe_coe] using e.map_rel Language.mem ![a, b]

/-- The isomorphism `FirstOrder.Language.Equiv.toMemRelIso` has the same underlying map. -/
@[simp]
theorem toMemRelIso_apply (e : C ≃[Language.set] D) (x : C) : e.toMemRelIso x = e x :=
  (rfl)

/-- The inverse of `FirstOrder.Language.Equiv.toMemRelIso` is the inverse isomorphism of
structures. -/
@[simp]
theorem toMemRelIso_symm_apply (e : C ≃[Language.set] D) (x : D) :
    e.toMemRelIso.symm x = e.symm x :=
  (rfl)

end FirstOrder.Language.Equiv

namespace ZFSet

/-- A set `M` and the class `(M : Set ZFSet)` of its members carry the same structure for the
language of set theory: the identity of elements is an isomorphism between `ZFSet.instStructureCoe`
and `ZFClass.instStructure`. -/
def coeClassEquiv (M : ZFSet.{u}) : M ≃[Language.set] (M : Set ZFSet.{u}) where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ SetLike.mem_coe.symm
  map_rel' := by
    rintro _ ⟨⟩ x
    rfl

/-- The isomorphism `ZFSet.coeClassEquiv` does not change the underlying set of an element. -/
theorem coe_coeClassEquiv_apply (M : ZFSet.{u}) (x : M) :
    ((M.coeClassEquiv x : (M : Set ZFSet.{u})) : ZFSet.{u}) = x :=
  (rfl)

/-- The inverse of the isomorphism `ZFSet.coeClassEquiv` does not change the underlying set of an
element. -/
theorem coe_coeClassEquiv_symm_apply (M : ZFSet.{u}) (x : (M : Set ZFSet.{u})) :
    ((M.coeClassEquiv.symm x : M) : ZFSet.{u}) = x :=
  (rfl)

/-- The class of the members of a set `M` satisfies the same sentences as `M`. -/
theorem realize_sentence_coe_iff (M : ZFSet.{u}) (φ : Language.set.Sentence) :
    (M : Set ZFSet.{u}) ⊨ φ ↔ M ⊨ φ :=
  (StrongHomClass.realize_sentence M.coeClassEquiv φ).symm

/-- Realization of a formula in the universe of sets is equivalent to realization in the
universal class `Set.univ`. -/
theorem realize_univ_iff {α : Type*} {φ : Language.set.Formula α} (v : α → ZFSet.{u}) :
    φ.Realize v ↔ φ.Realize (fun i ↦ (⟨v i, Set.mem_univ _⟩ : (Set.univ : ZFClass.{u}))) :=
  (Substructure.realize_formula_top (L := Language.set) (M := ZFSet.{u})
    (φ := φ) (v := fun i ↦ ⟨v i, Set.mem_univ _⟩)).symm

end ZFSet
