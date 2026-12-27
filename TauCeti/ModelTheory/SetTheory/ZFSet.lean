/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.ZFC.Ordinal
public import TauCeti.ModelTheory.SetTheory.DeltaZero
public import TauCeti.ModelTheory.SetTheory.ZFC

/-!
# Sets as structures for the language of set theory

Mathlib's universe of sets `ZFSet` is a structure for the first-order language of set theory
`FirstOrder.Language.set`, with membership interpreted as membership. So is each set `M`, as the
type of its elements with the membership they inherit from `ZFSet`: this is how a transitive set
is regarded as a model of set theory, such as the ground model of a forcing extension.

The universe of sets satisfies every axiom of ZFC (`ZFSet.model_zfc`); for the Axiom of Choice, a
set of nonempty pairwise disjoint sets has a selector, a set meeting each of them in exactly one
element (`ZFSet.exists_selector`), and a transitive set satisfying Choice contains such a selector
for each of its elements (`ZFSet.IsTransitive.exists_selector_mem`). A set satisfies Foundation,
since membership is well-founded, and a transitive set satisfies Extensionality; a transitive set
satisfies the Empty Set Axiom exactly when the empty set belongs to it. The remaining axioms
depend on closure properties of the set.

The same holds for substructures of the universe of sets, such as a generic extension: each
satisfies Foundation, a nonempty one satisfies the Empty Set Axiom, and one that is transitive, in
that the elements of its members are members, satisfies Extensionality. Infinity is upward
absolute: a substructure containing a transitive set satisfying Infinity satisfies it too. A
substructure whose members are the elements of a set is isomorphic to that set, so the two satisfy
the same sentences.

A set embeds into the universe of sets as a structure. When the set is transitive, the universe is
an end extension of it, so `Δ₀` formulas are absolute: such a formula holds in a transitive set
exactly when it holds in the universe at the same elements.

## Main declarations

* `ZFSet.instStructureSet`: the universe of sets as a structure for the language of set theory.
* `ZFSet.instStructureCoe`: a set `M` as a structure for the language of set theory, with the
  inherited membership.
* `ZFSet.subtypeEmbedding`: a set embeds into the universe of sets.
* `FirstOrder.Language.BoundedFormula.IsDeltaZero.realize_val_comp`,
  `FirstOrder.Language.BoundedFormula.IsDeltaZero.formula_realize_val_comp`: `Δ₀` formulas are
  absolute between a transitive set and the universe of sets.
* `ZFSet.exists_selector`: a set of nonempty pairwise disjoint sets has a selector.
* `ZFSet.IsTransitive.exists_selector_mem`: in a transitive set satisfying Choice, the selector can
  be taken in the set.
* `ZFSet.model_zfc`: the universe of sets is a model of ZFC.
* `ZFSet.realize_foundation_coe`: every set satisfies Foundation.
* `ZFSet.IsTransitive.coe_eq_iff_forall_mem`, `ZFSet.IsTransitive.forall_mem_imp_iff_forall_mem`,
  `ZFSet.IsTransitive.exists_mem_and_iff_exists_mem`,
  `ZFSet.IsTransitive.exists_mem_mem_and_iff_exists_mem`: in a transitive set, equality of an
  element with a set of elements, and quantifiers bounded by an element, are determined inside the
  set.
* `ZFSet.IsTransitive.pair_mem_sep_prod_iff`: in a transitive set, membership of a pair in a
  relation between two of its elements, cut out of their product by quantifiers over the set.
* `ZFSet.IsTransitive.realize_extensionality`: a transitive set satisfies Extensionality.
* `ZFSet.IsTransitive.realize_emptySet_iff`: a transitive set satisfies the Empty Set Axiom
  exactly when it contains the empty set.
* `ZFSet.IsTransitive.sep_mem_of_realize_separation`: a transitive set satisfying an instance of
  the Separation schema is closed under the corresponding separation.
* `ZFSet.realize_foundation_substructure`, `ZFSet.realize_emptySet_substructure`,
  `ZFSet.realize_extensionality_substructure`: Foundation, Empty Set and Extensionality in
  substructures of the universe of sets.
* `ZFSet.realize_sentence_substructure_iff`: a substructure of the universe of sets whose members
  form a set satisfies the same sentences as that set.
* `ZFSet.IsTransitive.exists_mem_of_realize_infinity`: a transitive set satisfying Infinity has
  an element containing `∅` and closed under `y ↦ y ∪ {y}`.
* `ZFSet.IsTransitive.realize_infinity_substructure`: a substructure of the universe of sets
  containing a transitive set that satisfies Infinity satisfies Infinity.

## References

* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapters I and II.
-/

public section

universe u

open FirstOrder Language Structure

namespace ZFSet

/-! ### The universe of sets -/

/-- The universe of sets is a structure for the language of set theory, with membership
interpreted as membership. -/
instance instStructureSet : Language.set.Structure ZFSet.{u} where
  RelMap | .mem => fun x ↦ x 0 ∈ x 1

/-- In the universe of sets, the membership symbol holds of a pair exactly when its first entry
belongs to its second. -/
@[simp]
theorem relMap_mem (x : Fin 2 → ZFSet.{u}) : RelMap Language.mem x ↔ x 0 ∈ x 1 :=
  Iff.rfl

/-- A set `F` of nonempty pairwise disjoint sets has a selector: a set `S` meeting each member of
`F` in exactly one element. The selector is the set of values of a choice function on `F`. -/
theorem exists_selector {F : ZFSet.{u}} (hne : ∀ x ∈ F, x.Nonempty)
    (hdisj : ∀ x ∈ F, ∀ x' ∈ F, (∃ z, z ∈ x ∧ z ∈ x') → x = x') :
    ∃ S : ZFSet.{u}, ∀ x ∈ F, ∃! z, z ∈ S ∧ z ∈ x := by
  choose c hc using hne
  refine ⟨range fun x : F ↦ c x x.prop, fun x hx ↦
    ⟨c x hx, ⟨mem_range_self (⟨x, hx⟩ : F), hc x hx⟩, ?_⟩⟩
  rintro z ⟨hzS, hzx⟩
  obtain ⟨⟨x', hx'⟩, rfl⟩ := mem_range.1 hzS
  obtain rfl := hdisj x hx x' hx' ⟨_, hzx, hc x' hx'⟩
  rfl

/-- The universe of sets is a model of ZFC. -/
instance model_zfc : ZFSet.{u} ⊨ Theory.zfc := by
  simp only [Theory.zfc_model_iff, Theory.zf_model_iff, set.realize_choice,
    set.realize_extensionality, set.realize_emptySet, set.realize_pairing, set.realize_union,
    set.realize_powerSet, set.realize_infinity, set.realize_separation,
    set.realize_replacement, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun F hne hdisj ↦ exists_selector hne fun x hx x' hx' ↦ hdisj x x' hx hx',
    fun x y h ↦ ext h, ⟨∅, fun y ↦ notMem_empty y⟩,
    fun x y ↦ ⟨{x, y}, by simp, by simp⟩,
    fun F ↦ ⟨⋃₀ F, fun Y x hxY hYF ↦ mem_sUnion_of_mem hxY hYF⟩,
    fun x ↦ ⟨powerset x, fun z hz ↦ mem_powerset.2 fun u hu ↦ hz u hu⟩,
    ⟨omega, ⟨∅, omega_zero, notMem_empty⟩,
      fun y hy ↦ ⟨insert y y, omega_succ hy, by simp [or_comm]⟩⟩,
    set.realize_foundation_of_wellFounded (by simpa using mem_wf),
    fun n φ v z ↦ ⟨z.sep fun x ↦ φ.Realize (Sum.elim v ![x]), by simp⟩,
    fun n φ v A h ↦ ?_⟩
  -- Replacement: collect the values of the function defined on `A`.
  choose f hf using h
  exact ⟨range fun x : A ↦ f x x.prop, fun x hx ↦
    ⟨f x hx, mem_range_self (⟨x, hx⟩ : A), (hf x hx).left⟩⟩

/-! ### Sets with the inherited membership -/

/-- A set `M` is a structure for the language of set theory, as the type of its elements with the
membership they inherit from the universe of sets. -/
instance instStructureCoe (M : ZFSet.{u}) : Language.set.Structure M where
  RelMap | .mem => fun x ↦ (x 0 : ZFSet.{u}) ∈ (x 1 : ZFSet.{u})

/-- In a set `M` with the inherited membership, the membership symbol holds of a pair exactly when
its first entry, coerced to `ZFSet`, belongs to its second. -/
@[simp]
theorem relMap_mem_coe {M : ZFSet.{u}} (x : Fin 2 → M) :
    RelMap Language.mem x ↔ (x 0 : ZFSet.{u}) ∈ (x 1 : ZFSet.{u}) :=
  Iff.rfl

/-- In a substructure `S` of the universe of sets, the membership symbol holds of a pair exactly
when its first entry, coerced to `ZFSet`, belongs to its second. -/
@[simp]
theorem relMap_mem_substructure {S : Language.set.Substructure ZFSet.{u}} (x : Fin 2 → S) :
    RelMap Language.mem x ↔ (x 0 : ZFSet.{u}) ∈ (x 1 : ZFSet.{u}) := by
  rw [← S.subtype.map_rel, relMap_mem, Function.comp_apply, Function.comp_apply,
    Substructure.coe_subtype]

/-- A set `M`, with the inherited membership, embeds into the universe of sets as a structure. -/
def subtypeEmbedding (M : ZFSet.{u}) : M ↪[Language.set] ZFSet.{u} where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel' := by
    rintro _ ⟨⟩ x
    rfl

@[simp]
theorem coe_subtypeEmbedding (M : ZFSet.{u}) : ⇑M.subtypeEmbedding = Subtype.val :=
  (rfl)

/-- Every set satisfies Foundation, since membership is well-founded. -/
@[simp high]
theorem realize_foundation_coe (M : ZFSet.{u}) : M ⊨ set.foundation :=
  set.realize_foundation_of_wellFounded <| by
    simp only [relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact InvImage.wf Subtype.val mem_wf

/-- An element `s` of a transitive set `M` is equal to a set `y` of elements of `M` as soon as
it has the same elements of `M` as `y`: all elements of `s` lie in `M`. -/
theorem IsTransitive.coe_eq_iff_forall_mem {M : ZFSet.{u}} (hM : M.IsTransitive) (s : M)
    {y : ZFSet.{u}} (hy : y ⊆ M) :
    (s : ZFSet.{u}) = y ↔ ∀ t : M, (t : ZFSet.{u}) ∈ (s : ZFSet.{u}) ↔ ↑t ∈ y := by
  refine ⟨fun h t ↦ by rw [h], fun h ↦ ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · exact (h ⟨z, hM.mem_trans hz s.prop⟩).1 hz
  · exact (h ⟨z, hy hz⟩).2 hz

/-- In a transitive set `M`, a quantifier over the elements of `M` that belong to an element `X`
of `M` is a quantifier over the elements of `X`, all of which belong to `M`. -/
theorem IsTransitive.forall_mem_imp_iff_forall_mem {M X : ZFSet.{u}} (hM : M.IsTransitive)
    (hX : X ∈ M) {φ : ZFSet.{u} → Prop} : (∀ a ∈ M, a ∈ X → φ a) ↔ ∀ a ∈ X, φ a :=
  ⟨fun h a ha ↦ h a (hM.mem_trans ha hX) ha, fun h a _ ha ↦ h a ha⟩

/-- In a transitive set `M`, an existential quantifier over the elements of `M` that belong to an
element `X` of `M` is an existential quantifier over the elements of `X`. -/
theorem IsTransitive.exists_mem_and_iff_exists_mem {M X : ZFSet.{u}} (hM : M.IsTransitive)
    (hX : X ∈ M) {φ : ZFSet.{u} → Prop} : (∃ a ∈ M, a ∈ X ∧ φ a) ↔ ∃ a ∈ X, φ a :=
  ⟨fun ⟨a, _, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, hM.mem_trans ha hX, ha, h⟩⟩

/-- In a transitive set `M`, the elements of an element `X` of `M` belong to `M`, so an existential
quantifier over the elements of `X` need not ask its witness to belong to `M`. This is the form
that `simp` gives to the left side of `ZFSet.IsTransitive.exists_mem_and_iff_exists_mem`. -/
theorem IsTransitive.exists_mem_mem_and_iff_exists_mem {M X : ZFSet.{u}} (hM : M.IsTransitive)
    (hX : X ∈ M) {φ : ZFSet.{u} → Prop} : (∃ a ∈ X, a ∈ M ∧ φ a) ↔ ∃ a ∈ X, φ a :=
  ⟨fun ⟨a, ha, _, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, hM.mem_trans ha hX, h⟩⟩

/-- In a transitive set `M`, a pair belongs to the subset of a product `X × Y` of elements of `M`
cut out by a relation `p`, quantified over the elements of `M`, exactly when its entries lie in
`X` and `Y` and are related by `p`. -/
theorem IsTransitive.pair_mem_sep_prod_iff {M X Y x y : ZFSet.{u}} (hM : M.IsTransitive)
    {p : ZFSet.{u} → ZFSet.{u} → Prop} (hX : X ∈ M) (hY : Y ∈ M) :
    pair x y ∈ (prod X Y).sep (fun w ↦ ∃ x y : M, w = pair (x : ZFSet.{u}) y ∧ p x y) ↔
      x ∈ X ∧ y ∈ Y ∧ p x y := by
  simp only [mem_sep, pair_mem_prod, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨⟨hx, hy⟩, x', -, y', -, he, h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    exact ⟨hx, hy, h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨⟨hx, hy⟩, x, hM.mem_trans hx hX, y, hM.mem_trans hy hY, rfl, h⟩

/-- A transitive set satisfies Extensionality: two of its elements with the same elements in it
have the same elements, all of which belong to it. -/
@[simp high]
theorem IsTransitive.realize_extensionality {M : ZFSet.{u}} (hM : M.IsTransitive) :
    M ⊨ set.extensionality := by
  rw [set.realize_extensionality]
  refine fun x y h ↦ Subtype.ext <| ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · simpa using (h ⟨z, hM.mem_trans hz x.prop⟩).1 (by simpa using hz)
  · simpa using (h ⟨z, hM.mem_trans hz y.prop⟩).2 (by simpa using hz)

/-- A transitive set satisfies the Empty Set Axiom exactly when the empty set belongs to it: an
element of a transitive set with no elements in it has no elements at all. -/
@[simp high]
theorem IsTransitive.realize_emptySet_iff {M : ZFSet.{u}} (hM : M.IsTransitive) :
    M ⊨ set.emptySet ↔ ∅ ∈ M := by
  rw [set.realize_emptySet]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨⟨∅, h⟩, fun y ↦ by simp⟩⟩
  convert x.prop
  exact ((eq_empty x).2 fun z hz ↦ hx ⟨z, hM.mem_trans hz x.prop⟩ (by simpa using hz)).symm

/-- A transitive set `M` satisfying the Separation instance for a formula `φ` is closed under
separation by `φ`: for values `v` of the parameters in `M` and each element `z` of `M`, the
elements of `z` satisfying `φ` in `M` form an element of `M`. -/
theorem IsTransitive.sep_mem_of_realize_separation {M : ZFSet.{u}} (hM : M.IsTransitive)
    {α : Type*} [Finite α] {φ : Language.set.Formula (α ⊕ Fin 1)} (h : M ⊨ set.separation φ)
    (v : α → M) {z : ZFSet.{u}} (hz : z ∈ M) :
    z.sep (fun x ↦ ∃ hx : x ∈ M, φ.Realize (Sum.elim v ![⟨x, hx⟩])) ∈ M := by
  obtain ⟨y, hy⟩ := (set.realize_separation φ).1 h v ⟨z, hz⟩
  suffices z.sep (fun x ↦ ∃ hx : x ∈ M, φ.Realize (Sum.elim v ![⟨x, hx⟩])) = y from
    this ▸ y.prop
  refine ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨hwz, hwM, hφ⟩ := mem_sep.1 hw
    exact (hy ⟨w, hwM⟩).2 ⟨hwz, hφ⟩
  · have hwM := hM.mem_trans hw y.prop
    obtain ⟨hwz, hφ⟩ := (hy ⟨w, hwM⟩).1 hw
    exact mem_sep.2 ⟨hwz, hwM, hφ⟩

/-! ### Substructures of the universe of sets -/

section Substructure

variable {S : Language.set.Substructure ZFSet.{u}}

/-- Every substructure of the universe of sets satisfies Foundation, since membership is
well-founded. -/
@[simp high]
theorem realize_foundation_substructure (S : Language.set.Substructure ZFSet.{u}) :
    S ⊨ set.foundation :=
  set.realize_foundation_of_wellFounded <| by
    simp only [relMap_mem_substructure, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact InvImage.wf Subtype.val mem_wf

/-- A nonempty substructure of the universe of sets satisfies the Empty Set Axiom. -/
theorem realize_emptySet_substructure (hS : (S : Set ZFSet.{u}).Nonempty) : S ⊨ set.emptySet := by
  -- A member of `S` that is minimal for membership has no elements in `S`.
  rw [set.realize_emptySet]
  obtain ⟨x, hx, hmin⟩ := mem_wf.has_min _ hS
  exact ⟨⟨x, hx⟩, fun y hy ↦ hmin y y.prop (by simpa using hy)⟩

/-- A substructure `S` of the universe of sets that is transitive, in that the elements of its
members are members of it, satisfies Extensionality. -/
theorem realize_extensionality_substructure (hS : ∀ x : ZFSet.{u}, x ∈ S → ∀ y ∈ x, y ∈ S) :
    S ⊨ set.extensionality := by
  rw [set.realize_extensionality]
  refine fun x y h ↦ Subtype.ext <| ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · simpa using (h ⟨z, hS _ x.prop z hz⟩).1 (by simpa using hz)
  · simpa using (h ⟨z, hS _ y.prop z hz⟩).2 (by simpa using hz)

/-- A substructure `S` of the universe of sets whose members are the elements of a set `E`
satisfies the same sentences as `E` with the inherited membership: the two structures are
isomorphic. -/
theorem realize_sentence_substructure_iff {E : ZFSet.{u}} (h : ∀ x, x ∈ S ↔ x ∈ E)
    (φ : Language.set.Sentence) : S ⊨ φ ↔ E ⊨ φ :=
  StrongHomClass.realize_sentence
    ({ toEquiv := Equiv.subtypeEquivRight h
       map_rel' := by
         rintro _ ⟨⟩ x
         simp } : S ≃[Language.set] E) φ

/-- A transitive set `M` satisfying Infinity has an element containing `∅` and closed under
`y ↦ y ∪ {y}`. -/
theorem IsTransitive.exists_mem_of_realize_infinity {M : ZFSet.{u}} (hM : M.IsTransitive)
    (h : M ⊨ set.infinity) : ∃ I ∈ M, ∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I := by
  simp only [set.realize_infinity, relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  obtain ⟨x, ⟨e, hex, he⟩, hsucc⟩ := h
  -- In the transitive set `M`, the empty set and the successor `y ∪ {y}` are recognised by their
  -- elements in `M`.
  have he' : (e : ZFSet.{u}) = ∅ :=
    (eq_empty _).2 fun z hz ↦ he ⟨z, hM.mem_trans hz e.prop⟩ hz
  refine ⟨x, x.prop, he' ▸ hex, fun y hy ↦ ?_⟩
  have hyM : y ∈ M := hM.mem_trans hy x.prop
  obtain ⟨s, hsx, hs⟩ := hsucc ⟨y, hyM⟩ hy
  have hs' : (s : ZFSet.{u}) = insert y y := by
    refine (hM.coe_eq_iff_forall_mem s fun z hz ↦ ?_).2 fun t ↦ ?_
    · rcases mem_insert_iff.1 hz with rfl | hz
      exacts [hyM, hM.mem_trans hz hyM]
    · rw [hs t, mem_insert_iff, or_comm, Subtype.ext_iff]
  exact hs' ▸ hsx

/-- **Infinity is upward absolute.** If a transitive set `M` satisfies Infinity, so does every
substructure of the universe of sets containing all elements of `M`. -/
theorem IsTransitive.realize_infinity_substructure {M : ZFSet.{u}} (hM : M.IsTransitive)
    (h : M ⊨ set.infinity) (hMS : ∀ x ∈ M, x ∈ S) : S ⊨ set.infinity := by
  -- An element of `M` containing `∅` and closed under successors is a witness for `S`.
  obtain ⟨I, hIM, h0, hs⟩ := hM.exists_mem_of_realize_infinity h
  simp only [set.realize_infinity, relMap_mem_substructure, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨⟨I, hMS _ hIM⟩, ⟨⟨∅, hMS _ (hM.mem_trans h0 hIM)⟩, h0, fun z ↦ notMem_empty _⟩,
    fun y hy ↦ ⟨⟨insert (y : ZFSet.{u}) y, hMS _ (hM.mem_trans (hs _ hy) hIM)⟩, hs _ hy,
      fun z ↦ ?_⟩⟩
  rw [mem_insert_iff, or_comm, Subtype.ext_iff]

end Substructure

/-- **Choice in a transitive set.** A transitive set `M` satisfying the Axiom of Choice contains a
selector for each of its elements `F` whose members are nonempty and pairwise disjoint: an element
`S` of `M` meeting each member of `F` in exactly one element. This is `ZFSet.exists_selector`
inside `M`. -/
theorem IsTransitive.exists_selector_mem {M : ZFSet.{u}} (hM : M.IsTransitive)
    (hC : M ⊨ set.choice) {F : ZFSet.{u}} (hF : F ∈ M) (hne : ∀ x ∈ F, x.Nonempty)
    (hdisj : ∀ x ∈ F, ∀ x' ∈ F, (∃ z, z ∈ x ∧ z ∈ x') → x = x') :
    ∃ S ∈ M, ∀ x ∈ F, ∃! z, z ∈ S ∧ z ∈ x := by
  simp only [set.realize_choice, relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one] at hC
  obtain ⟨S, hS⟩ := hC ⟨F, hF⟩
    (fun x hx ↦ (hne x hx).elim fun y hy ↦ ⟨⟨y, hM.mem_trans hy x.prop⟩, hy⟩)
    fun x x' hx hx' ⟨z, hzx, hzx'⟩ ↦ Subtype.ext (hdisj x hx x' hx' ⟨z, hzx, hzx'⟩)
  refine ⟨S, S.prop, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, huniq⟩ := hS ⟨x, hM.mem_trans hx hF⟩ hx
  exact ⟨z, hz, fun w hw ↦ congrArg Subtype.val (huniq ⟨w, hM.mem_trans hw.1 S.prop⟩ hw)⟩

end ZFSet

namespace FirstOrder.Language.BoundedFormula

open ZFSet

variable {M : ZFSet.{u}} {α : Type*} {n : ℕ} {φ : Language.set.BoundedFormula α n}

/-- **Absoluteness of `Δ₀` formulas for transitive sets.** A `Δ₀` formula holds in a transitive
set `M`, with the inherited membership, exactly when it holds in the universe of sets at the same
elements. Applied to two transitive sets `M ⊆ N`, this shows that `Δ₀` formulas are absolute
between `M` and `N`. -/
theorem IsDeltaZero.realize_val_comp (hφ : φ.IsDeltaZero) (hM : M.IsTransitive) {v : α → M}
    {xs : Fin n → M} :
    φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs :=
  hφ.realize_embedding M.subtypeEmbedding fun x y hy ↦ ⟨⟨y, hM.mem_trans hy x.prop⟩, rfl⟩

/-- **Absoluteness of `Δ₀` formulas for transitive sets.** A `Δ₀` formula with no bound variables
holds in a transitive set `M`, with the inherited membership, exactly when it holds in the universe
of sets at the same elements. -/
theorem IsDeltaZero.formula_realize_val_comp {φ : Language.set.Formula α} (hφ : φ.IsDeltaZero)
    (hM : M.IsTransitive) {v : α → M} :
    φ.Realize (Subtype.val ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← hφ.realize_val_comp hM]
  exact Iff.of_eq (congrArg _ (Subsingleton.elim _ _))

end FirstOrder.Language.BoundedFormula
