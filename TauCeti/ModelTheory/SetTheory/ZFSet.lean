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
element (`ZFSet.exists_selector`). A set satisfies Foundation,
since membership is well-founded, and a transitive set satisfies Extensionality; a transitive set
satisfies the Empty Set Axiom exactly when the empty set belongs to it, and the Axiom of Infinity
exactly when one of its elements is an inductive set. The remaining axioms depend on closure
properties of the set. These four facts hold more generally for every structure embedded into the
universe of sets whose image contains the members of its elements, such as a substructure of the
universe of sets with this property, for instance a generic extension of a ground model.

A set embeds into the universe of sets as a structure. When the set is transitive, the universe is
an end extension of it, so `Δ₀` formulas are absolute: such a formula holds in a transitive set
exactly when it holds in the universe at the same elements.

## Main declarations

* `ZFSet.instStructureSet`: the universe of sets as a structure for the language of set theory.
* `ZFSet.instStructureCoe`: a set `M` as a structure for the language of set theory, with the
  inherited membership.
* `ZFSet.subtypeEmbedding`: a set embeds into the universe of sets.
* `ZFSet.realize_foundation_of_embedding`, `ZFSet.realize_extensionality_of_embedding`,
  `ZFSet.realize_emptySet_iff_of_embedding`, `ZFSet.realize_infinity_iff_of_embedding`:
  Foundation, Extensionality, Empty Set and Infinity in a structure embedded into the universe of
  sets, the last three when the image contains the members of its elements.
* `ZFSet.coe_eq_iff_forall_mem_of_embedding`: in a structure embedded into the universe of sets
  whose image contains the members of its elements, the image of an element equals a set of
  elements of the image exactly when they have the same elements of the image.
* `FirstOrder.Language.BoundedFormula.IsDeltaZero.realize_val_comp`,
  `FirstOrder.Language.BoundedFormula.IsDeltaZero.formula_realize_val_comp`: `Δ₀` formulas are
  absolute between a transitive set and the universe of sets.
* `ZFSet.exists_selector`: a set of nonempty pairwise disjoint sets has a selector.
* `ZFSet.model_zfc`: the universe of sets is a model of ZFC.
* `ZFSet.realize_foundation_coe`: every set satisfies Foundation.
* `ZFSet.IsTransitive.coe_eq_iff_forall_mem`, `ZFSet.IsTransitive.forall_mem_imp_iff_forall_mem`,
  `ZFSet.IsTransitive.exists_mem_and_iff_exists_mem`,
  `ZFSet.IsTransitive.exists_mem_mem_and_iff_exists_mem`: in a transitive set, equality of an
  element with a set of elements, and quantifiers bounded by an element, are determined inside the
  set.
* `ZFSet.IsTransitive.realize_extensionality`: a transitive set satisfies Extensionality.
* `ZFSet.IsTransitive.realize_emptySet_iff`: a transitive set satisfies the Empty Set Axiom
  exactly when it contains the empty set.
* `ZFSet.IsTransitive.realize_infinity_iff`: a transitive set satisfies the Axiom of Infinity
  exactly when one of its elements is an inductive set.
* `ZFSet.IsTransitive.sep_mem_of_realize_separation`: a transitive set satisfying an instance of
  the Separation schema is closed under the corresponding separation.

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

/-! ### Structures embedded into the universe of sets

A structure `A` for the language of set theory embedded into the universe of sets by `f` has
*transitive range* when every member of an element of the image of `f` lies in the image:
`∀ x y, y ∈ f x → y ∈ Set.range f`. This is the case for a transitive set `M`, embedded by
`ZFSet.subtypeEmbedding`, and for a substructure of the universe of sets that contains the
elements of its elements, embedded by its inclusion, such as a generic extension of a ground model.
The axioms of Foundation, Extensionality, Empty Set and Infinity are decided in such a structure by
the elements of its image. -/

section Embedding

variable {A : Type*} [Language.set.Structure A] (f : A ↪[Language.set] ZFSet.{u})

/-- In a structure embedded into the universe of sets, the membership symbol holds of a pair
exactly when the image of its first entry belongs to the image of its second. -/
theorem relMap_mem_iff_of_embedding (a b : A) : RelMap Language.mem ![a, b] ↔ f a ∈ f b := by
  rw [← f.map_rel, relMap_mem]
  simp

/-- Every structure embedded into the universe of sets satisfies Foundation, since membership is
well-founded. -/
theorem realize_foundation_of_embedding (f : A ↪[Language.set] ZFSet.{u}) : A ⊨ set.foundation :=
  set.realize_foundation_of_wellFounded <| by
    simp only [relMap_mem_iff_of_embedding f]
    exact InvImage.wf f mem_wf

/-- In a structure embedded into the universe of sets with transitive range, the image of an
element `s` is equal to a set `y` of elements of the image as soon as it has the same elements of
the image as `y`: all elements of the image of `s` lie in the image. -/
theorem coe_eq_iff_forall_mem_of_embedding (hf : ∀ (x : A) (y : ZFSet.{u}), y ∈ f x →
    y ∈ Set.range f) (s : A) {y : ZFSet.{u}} (hy : ∀ z ∈ y, z ∈ Set.range f) :
    f s = y ↔ ∀ c, f c ∈ f s ↔ f c ∈ y := by
  refine ⟨fun h c ↦ by rw [h], fun h ↦ ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · obtain ⟨c, rfl⟩ := hf s z hz
    exact (h c).1 hz
  · obtain ⟨c, rfl⟩ := hy z hz
    exact (h c).2 hz

/-- A structure embedded into the universe of sets with transitive range satisfies
Extensionality: two of its elements with the same elements in it have images with the same
elements, all of which lie in the image. -/
theorem realize_extensionality_of_embedding (hf : ∀ (x : A) (y : ZFSet.{u}), y ∈ f x →
    y ∈ Set.range f) : A ⊨ set.extensionality := by
  simp only [set.realize_extensionality, relMap_mem_iff_of_embedding f]
  exact fun x y h ↦ f.injective <| (coe_eq_iff_forall_mem_of_embedding f hf x (hf y)).2 h

/-- In a structure embedded into the universe of sets with transitive range, an element with no
elements in the structure has an image with no elements at all. -/
private theorem eq_empty_of_embedding (hf : ∀ (x : A) (y : ZFSet.{u}), y ∈ f x →
    y ∈ Set.range f) {x : A} (hx : ∀ c, f c ∉ f x) : f x = ∅ :=
  (coe_eq_iff_forall_mem_of_embedding f hf x fun z hz ↦ (notMem_empty z hz).elim).2 fun c ↦
    iff_of_false (hx c) (notMem_empty _)

/-- A structure embedded into the universe of sets with transitive range satisfies the Empty Set
Axiom exactly when the empty set lies in the image: an element with no elements in the structure
has an image with no elements at all. -/
theorem realize_emptySet_iff_of_embedding (hf : ∀ (x : A) (y : ZFSet.{u}), y ∈ f x →
    y ∈ Set.range f) : A ⊨ set.emptySet ↔ ∅ ∈ Set.range f := by
  simp only [set.realize_emptySet, relMap_mem_iff_of_embedding f]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, eq_empty_of_embedding f hf hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, fun y ↦ hx ▸ notMem_empty _⟩⟩

/-- A structure embedded into the universe of sets with transitive range satisfies the Axiom of
Infinity exactly when an inductive set lies in the image: a set containing the empty set and, with
each of its elements `y`, the successor `insert y y`. The empty set and the successors that the
axiom asks for inside the structure have images that are the true ones, since all their elements
lie in the image. -/
theorem realize_infinity_iff_of_embedding (hf : ∀ (x : A) (y : ZFSet.{u}), y ∈ f x →
    y ∈ Set.range f) :
    A ⊨ set.infinity ↔ ∃ I ∈ Set.range f, ∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I := by
  simp only [set.realize_infinity, relMap_mem_iff_of_embedding f]
  have hsucc (b c : A) : f c ∈ insert (f b) (f b) ↔ f c ∈ f b ∨ c = b := by
    rw [mem_insert_iff, f.injective.eq_iff, or_comm]
  constructor
  · rintro ⟨I, ⟨e, he, he'⟩, hI⟩
    refine ⟨f I, ⟨I, rfl⟩, eq_empty_of_embedding f hf he' ▸ he, fun y hy ↦ ?_⟩
    obtain ⟨b, rfl⟩ := hf I y hy
    obtain ⟨s, hs, hs'⟩ := hI b hy
    convert hs
    refine ((coe_eq_iff_forall_mem_of_embedding f hf s fun z hz ↦ ?_).2 fun c ↦ ?_).symm
    · obtain rfl | hz := mem_insert_iff.1 hz
      exacts [⟨b, rfl⟩, hf b z hz]
    · rw [hs' c, hsucc]
  · rintro ⟨_, ⟨I, rfl⟩, h0, hI⟩
    obtain ⟨e, he⟩ := hf I ∅ h0
    refine ⟨I, ⟨e, he ▸ h0, fun z hz ↦ notMem_empty _ (he ▸ hz)⟩, fun y hy ↦ ?_⟩
    obtain ⟨s, hs⟩ := hf I _ (hI _ hy)
    exact ⟨s, hs ▸ hI _ hy, fun z ↦ hs ▸ hsucc y z⟩

end Embedding

/-- Every set satisfies Foundation, since membership is well-founded. -/
@[simp high]
theorem realize_foundation_coe (M : ZFSet.{u}) : M ⊨ set.foundation :=
  realize_foundation_of_embedding M.subtypeEmbedding

/-- A transitive set has transitive range in the universe of sets: every member of one of its
elements belongs to it. -/
theorem IsTransitive.mem_range_subtypeEmbedding {M : ZFSet.{u}} (hM : M.IsTransitive) (x : M)
    (y : ZFSet.{u}) (hy : y ∈ M.subtypeEmbedding x) : y ∈ Set.range M.subtypeEmbedding :=
  ⟨⟨y, hM.mem_trans hy x.prop⟩, rfl⟩

/-- An element `s` of a transitive set `M` is equal to a set `y` of elements of `M` as soon as
it has the same elements of `M` as `y`: all elements of `s` lie in `M`. -/
theorem IsTransitive.coe_eq_iff_forall_mem {M : ZFSet.{u}} (hM : M.IsTransitive) (s : M)
    {y : ZFSet.{u}} (hy : y ⊆ M) :
    (s : ZFSet.{u}) = y ↔ ∀ t : M, (t : ZFSet.{u}) ∈ (s : ZFSet.{u}) ↔ ↑t ∈ y :=
  coe_eq_iff_forall_mem_of_embedding M.subtypeEmbedding hM.mem_range_subtypeEmbedding s
    fun z hz ↦ ⟨⟨z, hy hz⟩, rfl⟩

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

/-- A transitive set satisfies Extensionality: two of its elements with the same elements in it
have the same elements, all of which belong to it. -/
@[simp high]
theorem IsTransitive.realize_extensionality {M : ZFSet.{u}} (hM : M.IsTransitive) :
    M ⊨ set.extensionality :=
  realize_extensionality_of_embedding M.subtypeEmbedding hM.mem_range_subtypeEmbedding

/-- A transitive set satisfies the Empty Set Axiom exactly when the empty set belongs to it: an
element of a transitive set with no elements in it has no elements at all. -/
@[simp high]
theorem IsTransitive.realize_emptySet_iff {M : ZFSet.{u}} (hM : M.IsTransitive) :
    M ⊨ set.emptySet ↔ ∅ ∈ M := by
  simp [realize_emptySet_iff_of_embedding M.subtypeEmbedding hM.mem_range_subtypeEmbedding]

/-- A transitive set satisfies the Axiom of Infinity exactly when one of its elements is an
inductive set, containing the empty set and, with each of its elements `y`, the successor
`insert y y`. -/
@[simp high]
theorem IsTransitive.realize_infinity_iff {M : ZFSet.{u}} (hM : M.IsTransitive) :
    M ⊨ set.infinity ↔ ∃ I ∈ M, ∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I := by
  simp [realize_infinity_iff_of_embedding M.subtypeEmbedding hM.mem_range_subtypeEmbedding]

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
