/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class
public import TauCeti.ModelTheory.SetTheory.Ordinal
public import TauCeti.SetTheory.ZFC.Ordinal
import TauCeti.Data.Fin.VecNotation
import TauCeti.ModelTheory.SetTheory.Pair

/-!
# The axioms of ZFC in a transitive class

A class of sets `C : ZFClass`, with the membership it inherits from the universe `ZFSet`, satisfies
an axiom of ZFC when the axiom holds with every quantifier restricted to `C`. This file replaces
each such statement by a closure property of `C` phrased with the operations of the universe. For
instance, a transitive class satisfies Union exactly when the union of each of its members is
included in a member of the class. These criteria are the way to verify the axioms in a concrete
class, such as a level `V_ α` of the cumulative hierarchy, a set `H_ κ` or an inner model.

The axioms of Pairing, Union, Power Set and Infinity only ask for a member of `C` *containing* the
required elements. When `C` also satisfies Separation, the required set itself is a member of `C`:
the pair `{x, y}`, the union `⋃₀ x`, the set of the subsets of `x` that lie in `C`, and `ω`. The
set of subsets of `x` need not be the power set of `x`, since `C` may omit some of them.

Separation and Replacement are schemas, whose criteria mention a formula and its truth in `C`. Two
stronger closure properties without formulas imply all their instances: that `C` contains every
subset of its members, and that the range of every function from a member of `C` to `C` is included
in a member of `C`.

Transitivity is assumed only where it is needed. The Empty Set Axiom, Pairing and Replacement have
the same criterion in every class, and the two sufficient conditions imply Separation and
Replacement in every class, transitive or not.

The criterion for Infinity shows that Infinity is upward absolute: a substructure of the universe
that contains every member of a transitive class satisfying Infinity satisfies it too.

A set and the class of its members satisfy the same sentences, so the criteria for Separation,
Infinity and Choice, and the upward absoluteness of Infinity, also apply to transitive sets.

## Main declarations

* `ZFClass.realize_emptySet_iff`, `ZFClass.realize_pairing_iff`,
  `ZFClass.IsTransitive.realize_union_iff`, `ZFClass.IsTransitive.realize_powerSet_iff`,
  `ZFClass.IsTransitive.realize_infinity_iff`, `ZFClass.IsTransitive.realize_separation_iff`,
  `ZFClass.realize_replacement_iff`, `ZFClass.IsTransitive.realize_choice_iff`: the criteria.
* `ZFClass.IsTransitive.realize_infinity_substructure`: a substructure of the universe of sets
  containing every member of a transitive class that satisfies Infinity satisfies Infinity.
* `ZFClass.realize_separation_of_forall_subset_mem`,
  `ZFClass.realize_replacement_of_forall_exists_range_subset`,
  `ZFClass.IsTransitive.realize_choice_of_union_of_forall_subset_mem`,
  `ZFClass.IsTransitive.realize_powerSet_iff_forall_powerset_mem`: the sufficient conditions for
  Separation, Replacement, Choice and Power Set.
* `ZFClass.IsTransitive.sep_mem_of_realize_iff`: closure of a transitive class satisfying the
  Separation instance for a formula under separation by a predicate that the formula expresses in
  the class.
* `ZFClass.IsTransitive.insert_singleton_mem_of_pairing`,
  `ZFClass.IsTransitive.sUnion_mem_of_union`,
  `ZFClass.IsTransitive.sep_powerset_mem_of_powerSet`,
  `ZFClass.IsTransitive.omega_mem_of_infinity`,
  `ZFClass.IsTransitive.realize_infinity_iff_omega_mem`: a transitive class satisfying Separation
  and one of Pairing, Union, Power Set and Infinity contains the set that the axiom describes, and
  satisfies Infinity exactly when it contains `ω`.
* `ZFClass.exists_sep_of_formula`: in any class satisfying ZF, Separation holds for any
  first-order formula with arbitrary parameter index type.
* `ZFClass.IsTransitive.sep_mem_of_formula`, `ZFClass.IsTransitive.range_mem_of_formula`,
  `ZFClass.IsTransitive.empty_mem_of_model_zf`, `ZFClass.IsTransitive.insert_singleton_mem`,
  `ZFClass.IsTransitive.singleton_mem`, `ZFClass.IsTransitive.sUnion_mem`,
  `ZFClass.IsTransitive.union_mem`, `ZFClass.IsTransitive.inter_mem`,
  `ZFClass.IsTransitive.insert_mem`, `ZFClass.IsTransitive.pair_mem`,
  `ZFClass.IsTransitive.sep_powerset_mem`, `ZFClass.IsTransitive.omega_mem`,
  `ZFClass.IsTransitive.restrictGraph_mem`, `ZFClass.IsTransitive.relDom_mem`,
  `ZFClass.IsTransitive.relField_mem`: closure properties of a transitive class satisfying ZF.
* `ZFClass.model_zfc_univ`: the universe class `Set.univ` satisfies ZFC.
* `ZFSet.IsTransitive.sep_mem_of_realize_separation`,
  `ZFSet.IsTransitive.exists_mem_of_realize_infinity`, `ZFSet.IsTransitive.exists_selector_mem`: the
  consequences of the criteria for Separation, Infinity and Choice in a transitive set.
* `ZFSet.IsTransitive.realize_infinity_substructure`: the upward absoluteness of Infinity from a
  transitive set.

Extensionality and Foundation, which hold in every transitive class and in every class, are
`ZFClass.IsTransitive.realize_extensionality` and `ZFClass.realize_foundation` respectively.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 12 (the axioms
  of ZFC in transitive models).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.2
  (relativization of the axioms to transitive classes).
-/

public section

universe u

open FirstOrder Language Structure BoundedFormula ZFSet

namespace ZFClass

variable {C : ZFClass.{u}} {α : Type*}

/-! ### The criteria -/

/-- A class satisfies the Empty Set Axiom exactly when it is nonempty: a member of the class that is
minimal for membership has no elements in the class. -/
@[simp high]
theorem realize_emptySet_iff : C ⊨ set.emptySet ↔ C.Nonempty := by
  refine ⟨fun h ↦ ?_, fun h ↦ realize_emptySet_substructure (S := C.toSubstructure) h⟩
  obtain ⟨x, -⟩ := set.realize_emptySet.1 h
  exact ⟨x, x.prop⟩

/-- A class `C` satisfies Pairing exactly when any two members of `C` belong to a common member of
`C`. -/
@[simp high]
theorem realize_pairing_iff :
    C ⊨ set.pairing ↔ ∀ x ∈ C, ∀ y ∈ C, ∃ z ∈ C, x ∈ z ∧ y ∈ z := by
  simp only [set.realize_pairing, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one,
    Subtype.forall, Subtype.exists, exists_prop]

/-- A transitive class `C` satisfies Union exactly when the union of each member of `C` is included
in a member of `C`. -/
@[simp high]
theorem IsTransitive.realize_union_iff (hC : C.IsTransitive) :
    C ⊨ set.union ↔ ∀ x ∈ C, ∃ z ∈ C, (⋃₀ x : ZFSet.{u}) ⊆ z := by
  simp only [set.realize_union, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one,
    Subtype.forall, Subtype.exists, exists_prop]
  refine forall₂_congr fun x hx ↦ exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h t ht ↦ ?_, fun h Y _ t _ ht hY ↦ h (mem_sUnion_of_mem ht hY)⟩
  obtain ⟨Y, hY, htY⟩ := ZFSet.mem_sUnion.1 ht
  have hYC := hC.mem_trans hY hx
  exact h Y hYC t (hC.mem_trans htY hYC) htY hY

/-- A transitive class `C` satisfies Power Set exactly when, for each member `x` of `C`, the subsets
of `x` that lie in `C` belong to a common member of `C`. -/
@[simp high]
theorem IsTransitive.realize_powerSet_iff (hC : C.IsTransitive) :
    C ⊨ set.powerSet ↔ ∀ x ∈ C, ∃ z ∈ C, ∀ y ∈ C, y ⊆ x → y ∈ z := by
  simp only [set.realize_powerSet, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one,
    Subtype.forall, Subtype.exists, exists_prop]
  refine forall₂_congr fun x _ ↦ exists_congr fun z ↦ and_congr_right fun _ ↦
    forall₂_congr fun y hy ↦ imp_congr_left ?_
  exact ⟨fun h t ht ↦ h t (hC.mem_trans ht hy) ht, fun h t _ ht ↦ h ht⟩

/-- A transitive class `C` satisfies Infinity exactly when some member of `C` contains `∅` and, with
each of its members `y`, the successor `y ∪ {y}`. -/
@[simp high]
theorem IsTransitive.realize_infinity_iff (hC : C.IsTransitive) :
    C ⊨ set.infinity ↔ ∃ z ∈ C, ∅ ∈ z ∧ ∀ y ∈ z, insert y y ∈ z := by
  simp only [set.realize_infinity, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one,
    Subtype.forall, Subtype.exists, exists_prop, Subtype.mk.injEq]
  refine exists_congr fun z ↦ and_congr_right fun hz ↦ and_congr ?_ ?_
  · -- The empty set is recognised by its elements in `C`.
    refine ⟨fun ⟨e, he, hez, h⟩ ↦ ?_, fun h ↦ ⟨∅, hC.mem_trans h hz, h, fun t _ ↦ notMem_empty t⟩⟩
    rwa [← (eq_empty e).2 fun t ht ↦ h t (hC.mem_trans ht he) ht]
  · -- So is the successor of a member of `z`.
    refine ⟨fun h y hy ↦ ?_, fun h y _ hy ↦ ⟨insert y y, hC.mem_trans (h y hy) hz, h y hy,
      fun t _ ↦ by rw [mem_insert_iff, or_comm]⟩⟩
    have hyC := hC.mem_trans hy hz
    obtain ⟨s, hsC, hsz, hs⟩ := h y hyC hy
    convert hsz
    ext t
    rw [mem_insert_iff, or_comm]
    refine ⟨fun ht ↦ (hs t ?_).2 ht, fun ht ↦ (hs t (hC.mem_trans ht hsC)).1 ht⟩
    exact ht.elim (hC.mem_trans · hyC) (· ▸ hyC)

/-- A transitive class `C` satisfies the Separation instance for a formula `φ` exactly when, for all
values `v` of the parameters in `C` and each member `z` of `C`, the set of the elements of `z` at
which `φ` holds in `C` is a member of `C`. -/
@[simp high]
theorem IsTransitive.realize_separation_iff (hC : C.IsTransitive) [Finite α]
    {φ : Language.set.Formula (α ⊕ Fin 1)} :
    C ⊨ set.separation φ ↔ ∀ v : α → C, ∀ z ∈ C,
      z.sep (fun x ↦ ∃ hx : x ∈ C, φ.Realize (Sum.elim v ![⟨x, hx⟩])) ∈ C := by
  simp only [set.realize_separation, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine forall_congr' fun v ↦ ⟨fun h z hz ↦ ?_, fun h z ↦ ⟨⟨_, h z z.prop⟩, fun x ↦ by simp⟩⟩
  obtain ⟨y, hy⟩ := h ⟨z, hz⟩
  convert y.prop
  ext x
  rw [mem_sep]
  exact ⟨fun ⟨hxz, hx, hφ⟩ ↦ (hy ⟨x, hx⟩).2 ⟨hxz, hφ⟩, fun hx ↦
    have hxC := hC.mem_trans hx y.prop
    ((hy ⟨x, hxC⟩).1 hx).imp_right fun hφ ↦ ⟨hxC, hφ⟩⟩

/-- A class `C` satisfies the Replacement instance for a formula `φ` exactly when, for all values
`v` of the parameters in `C` and each member `A` of `C` on which `φ` defines a function in `C`, the
values of that function belong to a common member of `C`. -/
@[simp high]
theorem realize_replacement_iff [Finite α] {φ : Language.set.Formula (α ⊕ Fin 2)} :
    C ⊨ set.replacement φ ↔ ∀ v : α → C, ∀ A ∈ C,
      (∀ x : C, ↑x ∈ A → ∃! y, φ.Realize (Sum.elim v ![x, y])) →
      ∃ z ∈ C, ∀ x y : C, ↑x ∈ A → φ.Realize (Sum.elim v ![x, y]) → ↑y ∈ z := by
  simp only [set.realize_replacement, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine forall_congr' fun v ↦ ⟨fun h A hA hφ ↦ ?_, fun h A hφ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := h ⟨A, hA⟩ hφ
    refine ⟨B, B.prop, fun x y hx hy ↦ ?_⟩
    obtain ⟨y', hy'B, hy'⟩ := hB x hx
    rwa [(hφ x hx).unique hy hy']
  · obtain ⟨B, hBC, hB⟩ := h A A.prop hφ
    refine ⟨⟨B, hBC⟩, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, -⟩ := hφ x hx
    exact ⟨y, hB x y hx hy, hy⟩

/-- A transitive class `C` satisfies Choice exactly when each member of `C` whose members are
nonempty and pairwise disjoint has a selector in `C`: a member of `C` meeting each of them in
exactly one element. -/
@[simp high]
theorem IsTransitive.realize_choice_iff (hC : C.IsTransitive) :
    C ⊨ set.choice ↔ ∀ F ∈ C, (∀ x ∈ F, x.Nonempty) →
      (∀ x ∈ F, ∀ x' ∈ F, (∃ z, z ∈ x ∧ z ∈ x') → x = x') →
      ∃ S ∈ C, ∀ x ∈ F, ∃! z, z ∈ S ∧ z ∈ x := by
  simp only [set.realize_choice, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun h F hF hne hdisj ↦ ?_, fun h F hne hdisj ↦ ?_⟩
  · obtain ⟨S, hS⟩ := h ⟨F, hF⟩
      (fun x hx ↦ (hne x hx).elim fun y hy ↦ ⟨⟨y, hC.mem_trans hy x.prop⟩, hy⟩)
      fun x x' hx hx' ⟨z, hzx, hzx'⟩ ↦ Subtype.ext (hdisj x hx x' hx' ⟨z, hzx, hzx'⟩)
    refine ⟨S, S.prop, fun x hx ↦ ?_⟩
    obtain ⟨z, hz, huniq⟩ := hS ⟨x, hC.mem_trans hx hF⟩ hx
    exact ⟨z, hz, fun w hw ↦ congrArg Subtype.val (huniq ⟨w, hC.mem_trans hw.1 S.prop⟩ hw)⟩
  · have hFC {x : ZFSet.{u}} (hx : x ∈ (F : ZFSet.{u})) : x ∈ C := hC.mem_trans hx F.prop
    obtain ⟨S, hSC, hS⟩ := h F F.prop
      (fun x hx ↦ (hne ⟨x, hFC hx⟩ hx).elim fun y hy ↦ nonempty_of_mem hy)
      fun x hx x' hx' ⟨z, hzx, hzx'⟩ ↦ congrArg Subtype.val <|
        hdisj ⟨x, hFC hx⟩ ⟨x', hFC hx'⟩ hx hx' ⟨⟨z, hC.mem_trans hzx (hFC hx)⟩, hzx, hzx'⟩
    refine ⟨⟨S, hSC⟩, fun x hx ↦ ?_⟩
    obtain ⟨z, hz, huniq⟩ := hS x hx
    exact ⟨⟨z, hC.mem_trans hz.1 hSC⟩, hz, fun w hw ↦ Subtype.ext (huniq w hw)⟩

/-! ### Upward absoluteness of Infinity -/

/-- **Infinity is upward absolute.** If a transitive class `C` satisfies Infinity, so does every
substructure of the universe of sets containing all members of `C`. -/
theorem IsTransitive.realize_infinity_substructure {S : Language.set.Substructure ZFSet.{u}}
    (hC : C.IsTransitive) (h : C ⊨ set.infinity) (hCS : ∀ x ∈ C, x ∈ S) : S ⊨ set.infinity := by
  -- A member of `C` containing `∅` and closed under successors is a witness for `S`.
  obtain ⟨I, hIC, h0, hs⟩ := hC.realize_infinity_iff.1 h
  simp only [set.realize_infinity, relMap_mem_substructure, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨⟨I, hCS _ hIC⟩, ⟨⟨∅, hCS _ (hC.mem_trans h0 hIC)⟩, h0, fun z ↦ notMem_empty _⟩,
    fun y hy ↦ ⟨⟨insert (y : ZFSet.{u}) y, hCS _ (hC.mem_trans (hs _ hy) hIC)⟩, hs _ hy,
      fun z ↦ ?_⟩⟩
  rw [mem_insert_iff, or_comm, Subtype.ext_iff]

/-! ### Sufficient conditions without formulas -/

/-- A class containing every subset of each of its members satisfies every instance of
Separation. -/
theorem realize_separation_of_forall_subset_mem (h : ∀ x ∈ C, ∀ y ⊆ x, y ∈ C) [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 1)) : C ⊨ set.separation φ := by
  simp only [set.realize_separation, relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact fun v z ↦ ⟨⟨z.val.sep fun x ↦ ∃ hx : x ∈ C, φ.Realize (Sum.elim v ![⟨x, hx⟩]),
    h z z.prop _ sep_subset⟩, fun x ↦ by simp⟩

/-- A class `C` such that the range of every function from a member of `C` to `C` is included in a
member of `C` satisfies every instance of Replacement. The functions here are arbitrary, not only
those definable over `C`. -/
theorem realize_replacement_of_forall_exists_range_subset
    (h : ∀ x ∈ C, ∀ f : x → C, ∃ z ∈ C, ∀ y, ↑(f y) ∈ z) [Finite α]
    (φ : Language.set.Formula (α ⊕ Fin 2)) : C ⊨ set.replacement φ := by
  classical
  rw [realize_replacement_iff]
  intro v A hA hφ
  -- An element of `A` outside `C`, where `φ` gives no value, is sent to `A`.
  obtain ⟨z, hz, hf⟩ := h A hA fun x ↦
    if hx : (x : ZFSet.{u}) ∈ C then (hφ ⟨x, hx⟩ x.prop).choose else ⟨A, hA⟩
  refine ⟨z, hz, fun x y hx hy ↦ ?_⟩
  have := hf ⟨x, hx⟩
  rw [dite_eq_left x.prop] at this
  rwa [(hφ x hx).unique hy (hφ x hx).choose_spec.1]

/-- A transitive class satisfying Union and containing every subset of each of its members
satisfies the Axiom of Choice: for any family `F ∈ C` of nonempty pairwise disjoint sets,
intersecting a selector `S` with `⋃₀ F` produces a subset of a member of `C` containing `⋃₀ F`,
and hence a selector in `C`. -/
theorem IsTransitive.realize_choice_of_union_of_forall_subset_mem (hC : C.IsTransitive)
    (hU : C ⊨ set.union) (hsub : ∀ x ∈ C, ∀ y ⊆ x, y ∈ C) : C ⊨ set.choice := by
  rw [hC.realize_choice_iff]
  intro F hF hne hdisj
  obtain ⟨U, hUC, hFU⟩ := hC.realize_union_iff.1 hU F hF
  obtain ⟨S, hS⟩ := exists_selector hne hdisj
  refine ⟨S ∩ ⋃₀ F, hsub U hUC _ fun _ hz ↦ hFU (mem_inter.1 hz).2, fun x hx ↦ ?_⟩
  have hmem (z : ZFSet.{u}) : z ∈ S ∩ ⋃₀ F ∧ z ∈ x ↔ z ∈ S ∧ z ∈ x := by
    rw [mem_inter]
    exact ⟨fun ⟨⟨hS, _⟩, hzx⟩ ↦ ⟨hS, hzx⟩,
      fun ⟨hS, hzx⟩ ↦ ⟨⟨hS, mem_sUnion_of_mem hzx hx⟩, hzx⟩⟩
  simpa only [hmem] using hS x hx

/-- A transitive class `C` containing every subset of each of its members satisfies Power Set
exactly when it is closed under power sets. -/
theorem IsTransitive.realize_powerSet_iff_forall_powerset_mem (hC : C.IsTransitive)
    (hsub : ∀ x ∈ C, ∀ y ⊆ x, y ∈ C) :
    C ⊨ set.powerSet ↔ ∀ x ∈ C, ZFSet.powerset x ∈ C := by
  rw [hC.realize_powerSet_iff]
  refine forall₂_congr fun x hx ↦ ⟨fun ⟨z, hz, hxz⟩ ↦ ?_, fun hx' ↦ ?_⟩
  · exact hsub z hz _ fun y hy ↦
      hxz y (hsub x hx y (ZFSet.mem_powerset.1 hy)) (ZFSet.mem_powerset.1 hy)
  · exact ⟨ZFSet.powerset x, hx', fun y _ hy ↦ ZFSet.mem_powerset.2 hy⟩

/-! ### Closure of a transitive class satisfying Separation -/

/-- In a transitive class `C` satisfying the Separation instance for a formula `φ`, the elements of
a member `z` of `C` satisfying a predicate `p` form a member of `C`, as soon as `φ`, for some values
of the parameters in `C`, expresses `p` in `C` on the elements of `z`. -/
theorem IsTransitive.sep_mem_of_realize_iff (hC : C.IsTransitive) [Finite α]
    {φ : Language.set.Formula (α ⊕ Fin 1)} (hφ : C ⊨ set.separation φ) (v : α → C)
    {p : ZFSet.{u} → Prop} {z : ZFSet.{u}} (hz : z ∈ C)
    (h : ∀ x : C, ↑x ∈ z → (φ.Realize (Sum.elim v ![x]) ↔ p x)) : z.sep p ∈ C := by
  convert hC.realize_separation_iff.1 hφ v z hz using 1
  ext x
  simp only [mem_sep]
  refine and_congr_right fun hx ↦ ?_
  have hxC := hC.mem_trans hx hz
  simp [hxC, h ⟨x, hxC⟩ hx]

section Separation

variable (hC : C.IsTransitive)
  (hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)), C ⊨ set.separation φ)
include hC hsep

/-- **Pairing in a transitive class satisfying Separation.** The unordered pair of two members of
the class is a member of the class. -/
theorem IsTransitive.insert_singleton_mem_of_pairing (hP : C ⊨ set.pairing) {x y : ZFSet.{u}}
    (hx : x ∈ C) (hy : y ∈ C) : ({x, y} : ZFSet.{u}) ∈ C := by
  obtain ⟨z, hz, hxz, hyz⟩ := realize_pairing_iff.1 hP x hx y hy
  have heq : ({x, y} : ZFSet.{u}) = z.sep fun t ↦ t = x ∨ t = y := by
    ext t
    simp only [mem_pair, mem_sep, iff_and_self]
    rintro (rfl | rfl)
    exacts [hxz, hyz]
  rw [heq]
  refine hC.sep_mem_of_realize_iff (α := Fin 2) (set.realize_separation_of_forall_fin hsep <|
      (var (.inr 0)).equal (var (.inl 0)) ⊔ (var (.inr 0)).equal (var (.inl 1)))
    ![⟨x, hx⟩, ⟨y, hy⟩] hz fun t _ ↦ ?_
  simp [Subtype.ext_iff]

/-- **Union in a transitive class satisfying Separation.** The union of a member of the class is a
member of the class. -/
theorem IsTransitive.sUnion_mem_of_union (hU : C ⊨ set.union) {x : ZFSet.{u}} (hx : x ∈ C) :
    (⋃₀ x : ZFSet.{u}) ∈ C := by
  obtain ⟨z, hz, hxz⟩ := hC.realize_union_iff.1 hU x hx
  have heq : (⋃₀ x : ZFSet.{u}) = z.sep fun t ↦ ∃ Y ∈ x, t ∈ Y := by
    ext t
    simp only [mem_sep, ZFSet.mem_sUnion]
    exact ⟨fun h ↦ ⟨hxz (ZFSet.mem_sUnion.2 h), h⟩, And.right⟩
  rw [heq]
  refine hC.sep_mem_of_realize_iff (α := Unit) (set.realize_separation_of_forall_fin hsep <|
      (mem.boundedFormula₂ (var (.inl (.inr 0))) &0).exMem (var (.inl (.inl ()))))
    (fun _ ↦ ⟨x, hx⟩) hz fun t _ ↦ ?_
  simp only [Formula.Realize, realize_exMem, realize_rel₂, relMap_mem]
  exact ⟨fun ⟨Y, hY, ht⟩ ↦ ⟨Y, hY, ht⟩, fun ⟨Y, hY, ht⟩ ↦ ⟨⟨Y, hC.mem_trans hY hx⟩, hY, ht⟩⟩

/-- **Power Set in a transitive class satisfying Separation.** The subsets of a member of the class
that lie in the class form a member of the class. -/
theorem IsTransitive.sep_powerset_mem_of_powerSet (hP : C ⊨ set.powerSet) {x : ZFSet.{u}}
    (hx : x ∈ C) : (ZFSet.powerset x).sep (· ∈ C) ∈ C := by
  obtain ⟨z, hz, hxz⟩ := hC.realize_powerSet_iff.1 hP x hx
  have heq : (ZFSet.powerset x).sep (· ∈ C) = z.sep (· ⊆ x) := by
    ext t
    simp only [mem_sep, ZFSet.mem_powerset]
    exact ⟨fun ⟨ht, htC⟩ ↦ ⟨hxz t htC ht, ht⟩, fun ⟨htz, ht⟩ ↦ ⟨ht, hC.mem_trans htz hz⟩⟩
  rw [heq]
  exact hC.sep_mem_of_realize_iff (set.realize_separation_of_forall_fin hsep _)
    (fun _ : Unit ↦ ⟨x, hx⟩) hz fun t _ ↦ hC.realize_subsetFormula _ (Sum.inr 0) (Sum.inl ())

/-- **Infinity in a transitive class satisfying Separation.** The set `ω` of the finite von Neumann
ordinals is a member of the class. -/
theorem IsTransitive.omega_mem_of_infinity (hI : C ⊨ set.infinity) : omega ∈ C := by
  obtain ⟨z, hz, h0, hs⟩ := hC.realize_infinity_iff.1 hI
  have hω : omega ⊆ z := fun x hx ↦ by
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 hx
    clear hx
    induction n with
    | zero => simpa using h0
    | succ n ih => simpa [Ordinal.toZFSet_add_one] using hs _ ih
  -- The ordinals that are both members and subsets of `z` form an ordinal, which includes `ω`.
  have ho : (z.sep fun x ↦ x.IsOrdinal ∧ x ⊆ z) ∈ C := by
    refine hC.sep_mem_of_realize_iff (set.realize_separation_of_forall_fin hsep <|
        set.isOrdinalFormula.relabel Sum.inr ⊓ set.subsetFormula (.inr 0) (.inl ()))
      (fun _ : Unit ↦ ⟨z, hz⟩) hz fun t _ ↦ ?_
    rw [Formula.realize_inf, hC.realize_subsetFormula, Formula.realize_relabel,
      hC.realize_isOrdinalFormula]
    simp
  have hot : (z.sep fun x ↦ x.IsOrdinal ∧ x ⊆ z).IsOrdinal := by
    rw [isOrdinal_iff_forall_mem_isOrdinal]
    refine ⟨fun x hx y hy ↦ ?_, fun x hx ↦ (mem_sep.1 hx).2.1⟩
    obtain ⟨-, hxo, hxz⟩ := mem_sep.1 hx
    exact mem_sep.2 ⟨hxz hy, hxo.mem hy, fun t ht ↦ hxz (hxo.isTransitive.mem_trans ht hy)⟩
  have hωo : omega ⊆ z.sep fun x ↦ x.IsOrdinal ∧ x ⊆ z := fun x hx ↦ by
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 hx
    refine mem_sep.2 ⟨hω hx, isOrdinal_toZFSet _, fun t ht ↦ hω ?_⟩
    rw [← Ordinal.toZFSet_omega0] at hx ⊢
    exact (isOrdinal_toZFSet _).isTransitive.mem_trans ht hx
  have hωord : omega.IsOrdinal := Ordinal.toZFSet_omega0 ▸ isOrdinal_toZFSet _
  rcases (hωord.subset_iff_eq_or_mem hot).1 hωo with h | h
  exacts [h ▸ ho, hC.mem_trans h ho]

/-- A transitive class satisfying Separation satisfies Infinity exactly when `ω` is a member of the
class. -/
theorem IsTransitive.realize_infinity_iff_omega_mem : C ⊨ set.infinity ↔ omega ∈ C :=
  ⟨hC.omega_mem_of_infinity hsep,
    fun hω ↦ hC.realize_infinity_iff.2 ⟨omega, hω, omega_zero, fun _ ↦ omega_succ⟩⟩

end Separation

private theorem exists_restrictParams {k : ℕ} (φ : Language.set.Formula (α ⊕ Fin k)) :
    ∃ (s : Finset α) (ψ : Language.set.Formula (s ⊕ Fin k)),
      ∀ (v : α → C) (w : Fin k → C),
        ψ.Realize (Sum.elim (v ∘ Subtype.val) w) ↔ φ.Realize (Sum.elim v w) := by
  classical
  refine ⟨φ.freeVarFinset.toLeft,
    φ.restrictFreeVar fun x ↦ match hx : x.val with
      | .inl a => .inl ⟨a, Finset.mem_toLeft.2 (hx ▸ x.prop)⟩
      | .inr i => .inr i,
    fun v w ↦ BoundedFormula.realize_restrictFreeVar (Sum.elim v w) fun ⟨x, hx⟩ ↦ by
      cases x <;> rfl⟩

/-- In any class `C` satisfying ZF, separation by any first-order formula `φ` (with arbitrary
parameter index type) produces a member of `C` containing exactly the elements of `z : C`
satisfying `φ` in `C`. -/
theorem exists_sep_of_formula [C ⊨ Theory.zf] (φ : Language.set.Formula (α ⊕ Fin 1))
    (v : α → C) (z : C) :
    ∃ y : C, ∀ x : C, (x : ZFSet.{u}) ∈ (y : ZFSet.{u}) ↔
      (x : ZFSet.{u}) ∈ (z : ZFSet.{u}) ∧ φ.Realize (Sum.elim v ![x]) := by
  obtain ⟨s, ψ, hψ⟩ := exists_restrictParams (C := C) φ
  obtain ⟨y, hy⟩ := (set.realize_separation ψ).1 (set.realize_separation_of_model_zf ψ)
    (v ∘ Subtype.val) z
  exact ⟨y, fun x ↦ by
    simpa only [relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one, hψ v ![x] ] using hy x⟩

section ModelZF

variable (hC : C.IsTransitive) [C ⊨ Theory.zf]
include hC

/-- In a transitive class `C` satisfying ZF, the elements of a member `z` of `C` satisfying a
predicate `p` expressed in `C` by a formula `φ` (with arbitrary parameter index type) form a
member of `C`. -/
theorem IsTransitive.sep_mem_of_formula
    (φ : Language.set.Formula (α ⊕ Fin 1)) (v : α → C)
    {p : ZFSet.{u} → Prop} {z : ZFSet.{u}} (hz : z ∈ C)
    (h : ∀ x : C, ↑x ∈ z → (φ.Realize (Sum.elim v ![x]) ↔ p x)) : z.sep p ∈ C := by
  obtain ⟨s, ψ, hψ⟩ := exists_restrictParams (C := C) φ
  exact hC.sep_mem_of_realize_iff (set.realize_separation_of_model_zf ψ) (v ∘ Subtype.val) hz
    fun x hx ↦ (hψ v ![x]).trans (h x hx)

/-- A transitive class satisfying ZF contains the empty set. -/
theorem IsTransitive.empty_mem_of_model_zf : (∅ : ZFSet.{u}) ∈ C :=
  hC.empty_mem (realize_emptySet_iff.1 (Theory.realize_sentence_of_mem Theory.zf (by simp)))

/-- A transitive class satisfying ZF contains the unordered pair of any two of its members. -/
theorem IsTransitive.insert_singleton_mem {x y : ZFSet.{u}} (hx : x ∈ C) (hy : y ∈ C) :
    ({x, y} : ZFSet.{u}) ∈ C :=
  hC.insert_singleton_mem_of_pairing (fun _ φ ↦ set.realize_separation_of_model_zf φ)
    (Theory.realize_sentence_of_mem Theory.zf (by simp)) hx hy

/-- A transitive class satisfying ZF contains the singleton of each of its members. -/
theorem IsTransitive.singleton_mem {x : ZFSet.{u}} (hx : x ∈ C) : ({x} : ZFSet.{u}) ∈ C :=
  pair_eq_singleton x ▸ hC.insert_singleton_mem hx hx

/-- A transitive class satisfying ZF contains the union of each of its members. -/
theorem IsTransitive.sUnion_mem {x : ZFSet.{u}} (hx : x ∈ C) : (⋃₀ x : ZFSet.{u}) ∈ C :=
  hC.sUnion_mem_of_union (fun _ φ ↦ set.realize_separation_of_model_zf φ)
    (Theory.realize_sentence_of_mem Theory.zf (by simp)) hx

/-- A transitive class satisfying ZF contains the binary union of any two of its members. -/
theorem IsTransitive.union_mem {x y : ZFSet.{u}} (hx : x ∈ C) (hy : y ∈ C) : x ∪ y ∈ C :=
  sUnion_pair x y ▸ hC.sUnion_mem (hC.insert_singleton_mem hx hy)

/-- A transitive class satisfying ZF contains the intersection of any two of its members. -/
theorem IsTransitive.inter_mem {x y : ZFSet.{u}} (hx : x ∈ C) (hy : y ∈ C) : x ∩ y ∈ C :=
  sep_mem x y ▸ hC.sep_mem_of_formula (α := Unit)
    (mem.formula₂ (var (.inr 0)) (var (.inl ()))) (fun _ ↦ ⟨y, hy⟩) hx fun t _ ↦ by simp

/-- A transitive class satisfying ZF is closed under `insert`. -/
theorem IsTransitive.insert_mem {x y : ZFSet.{u}} (hx : x ∈ C) (hy : y ∈ C) : insert x y ∈ C :=
  insert_eq x y ▸ hC.union_mem (hC.singleton_mem hx) hy

/-- A transitive class satisfying ZF contains the Kuratowski ordered pair of any two of its
members. -/
theorem IsTransitive.pair_mem {x y : ZFSet.{u}} (hx : x ∈ C) (hy : y ∈ C) :
    ZFSet.pair x y ∈ C :=
  hC.insert_singleton_mem (hC.singleton_mem hx) (hC.insert_singleton_mem hx hy)

/-- A transitive class satisfying ZF contains the set of subsets of `x` that lie in `C`. -/
theorem IsTransitive.sep_powerset_mem {x : ZFSet.{u}} (hx : x ∈ C) :
    (ZFSet.powerset x).sep (· ∈ C) ∈ C :=
  hC.sep_powerset_mem_of_powerSet (fun _ φ ↦ set.realize_separation_of_model_zf φ)
    set.realize_powerSet_of_model_zf hx

/-- A transitive class satisfying ZF contains `ZFSet.omega`. -/
theorem IsTransitive.omega_mem : omega ∈ C :=
  hC.omega_mem_of_infinity (fun _ φ ↦ set.realize_separation_of_model_zf φ)
    (Theory.realize_sentence_of_mem Theory.zf (by simp))

/-- In a transitive class `C` satisfying ZF, the range of a function `F : A → C` on a member `A` of
`C` that is defined on `A` by a formula `φ` with parameters in `C` (indexed by an arbitrary type)
belongs to `C`. -/
theorem IsTransitive.range_mem_of_formula
    (φ : Language.set.Formula (α ⊕ Fin 2)) (v : α → C)
    {A : ZFSet.{u}} (hA : A ∈ C) {F : A → C}
    (h : ∀ (x : A) (y : C),
      φ.Realize (Sum.elim v ![⟨x.val, hC.mem_trans x.prop hA⟩, y]) ↔ y = F x) :
    (ZFSet.range fun x : A ↦ (F x : ZFSet.{u})) ∈ C := by
  obtain ⟨s, ψ, hψ⟩ := exists_restrictParams (C := C) φ
  obtain ⟨z, hz, hFz⟩ := realize_replacement_iff.1 (set.realize_replacement_of_model_zf ψ)
    (v ∘ Subtype.val) A hA fun x hx ↦
      ⟨F ⟨x.val, hx⟩, (hψ v ![x, F ⟨x.val, hx⟩]).2 ((h ⟨x.val, hx⟩ _).2 rfl),
        fun y hy ↦ (h ⟨x.val, hx⟩ y).1 ((hψ v ![x, y]).1 hy)⟩
  have heq : (ZFSet.range fun x : A ↦ (F x : ZFSet.{u})) =
      z.sep fun y ↦ ∃ x : A, y = (F x : ZFSet.{u}) := by
    ext y
    simp only [ZFSet.mem_range, mem_sep]
    exact ⟨fun ⟨x, hy⟩ ↦ ⟨hFz ⟨x.val, hC.mem_trans x.prop hA⟩ (F x) x.prop
        ((hψ v ![⟨x.val, hC.mem_trans x.prop hA⟩, F x]).2 ((h x (F x)).2 rfl)) |> fun hmem ↦
          hy ▸ hmem, x, hy.symm⟩,
      fun ⟨_, x, hy⟩ ↦ ⟨x, hy.symm⟩⟩
  rw [heq]
  let g : α ⊕ Fin 2 → ((α ⊕ Unit) ⊕ Fin 1) ⊕ Fin 1 :=
    Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) ![Sum.inr 0, Sum.inl (Sum.inr 0)]
  let χ : Language.set.Formula ((α ⊕ Unit) ⊕ Fin 1) :=
    (BoundedFormula.relabel (k := 0) g φ).exMem (var (Sum.inl (Sum.inl (Sum.inr ()))))
  refine hC.sep_mem_of_formula χ (Sum.elim v fun _ ↦ ⟨A, hA⟩) hz fun y _ ↦ ?_
  rw [Formula.Realize, Matrix.empty_eq (default : Fin 0 → C)]
  simp only [χ, g, realize_exMem, relMap_mem, Term.realize_var,
    Formula.boundedFormula_realize_relabel, Matrix.Fin.snoc_vecEmpty, Sum.comp_elim,
    ← Function.comp_assoc, Sum.elim_comp_inl, Matrix.comp_vec2, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨x, hxA, hxφ⟩
    exact ⟨⟨x, hxA⟩, congrArg Subtype.val ((h ⟨x, hxA⟩ y).1 hxφ)⟩
  · rintro ⟨⟨x, hxA⟩, hy⟩
    exact ⟨⟨x, hC.mem_trans hxA hA⟩, hxA, (h ⟨x, hxA⟩ y).2 (Subtype.ext hy)⟩

/-- In a transitive class `C` satisfying ZF, the restriction `ZFSet.restrictGraph g z` of a graph
`g ∈ C` to a domain `z ∈ C` belongs to `C`. -/
theorem IsTransitive.restrictGraph_mem {g z : ZFSet.{u}} (hg : g ∈ C) (hz : z ∈ C) :
    ZFSet.restrictGraph g z ∈ C := by
  let ψ : Language.set.Formula (Unit ⊕ Fin 1) :=
    (∃' BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl (Sum.inr 0)]
      set.pairFormula).exMem (var (Sum.inl (Sum.inl ())))
  have heq : ZFSet.restrictGraph g z = g.sep fun p ↦ ∃ a ∈ z, ∃ b, p = ZFSet.pair a b :=
    ZFSet.ext fun _ ↦ by rw [ZFSet.mem_restrictGraph, ZFSet.mem_sep]
  rw [heq]
  refine hC.sep_mem_of_formula ψ (fun _ ↦ ⟨z, hz⟩) hg fun p _ ↦ ?_
  rw [Formula.Realize, Matrix.empty_eq (default : Fin 0 → C)]
  simp only [ψ, realize_exMem, realize_ex, relMap_mem, Term.realize_var,
    Formula.boundedFormula_realize_relabel, hC.realize_pairFormula,
    Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons, Sum.elim_inl, Sum.elim_inr,
    Matrix.comp_vec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Subtype.exists, exists_prop,
    hC.exists_mem_class_iff hz]
  exact exists_congr fun a ↦ and_congr_right fun _ ↦
    ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩,
      fun ⟨b, hb⟩ ↦ ⟨b, hC.mem_of_pair_mem_right (hb ▸ p.prop), hb⟩⟩

/-- In a transitive class `C` satisfying ZF, the domain `ZFSet.relDom r` of any member `r ∈ C`
belongs to `C`. -/
theorem IsTransitive.relDom_mem {r : ZFSet.{u}} (hr : r ∈ C) : ZFSet.relDom r ∈ C := by
  let ψ : Language.set.Formula (Unit ⊕ Fin 1) :=
    ∃' BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inl (Sum.inl ())]
      set.pairMemFormula
  have heq : ZFSet.relDom r = (⋃₀ ⋃₀ r).sep fun a ↦ ∃ b, ZFSet.pair a b ∈ r :=
    ZFSet.ext fun _ ↦ by
      simp only [ZFSet.mem_relDom, ZFSet.mem_sep]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨ZFSet.mem_sUnion_sUnion_of_pair_mem_left hb, b, hb⟩, And.right⟩
  rw [heq]
  refine hC.sep_mem_of_formula ψ (fun _ ↦ ⟨r, hr⟩) (hC.sUnion_mem (hC.sUnion_mem hr)) fun a _ ↦ ?_
  rw [Formula.Realize, Matrix.empty_eq (default : Fin 0 → C)]
  simp only [ψ, realize_ex, Formula.boundedFormula_realize_relabel, hC.realize_pairMemFormula,
    Matrix.Fin.snoc_vecEmpty, Sum.elim_inl, Sum.elim_inr, Matrix.comp_vec3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Subtype.exists, exists_prop]
  exact ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, hC.mem_of_pair_mem_right (hC.mem_trans hb hr), hb⟩⟩

/-- In a transitive class `C` satisfying ZF, the field `ZFSet.relField r` of any member `r ∈ C`
belongs to `C`. -/
theorem IsTransitive.relField_mem {r : ZFSet.{u}} (hr : r ∈ C) : ZFSet.relField r ∈ C := by
  let ψ : Language.set.Formula (Unit ⊕ Fin 1) :=
    ∃' (BoundedFormula.relabel (k := 0) ![Sum.inl (Sum.inr 0), Sum.inr 0, Sum.inl (Sum.inl ())]
        set.pairMemFormula ⊔
      BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl (Sum.inr 0), Sum.inl (Sum.inl ())]
        set.pairMemFormula)
  have heq : ZFSet.relField r =
      (⋃₀ ⋃₀ r).sep fun t ↦ ∃ u, ZFSet.pair t u ∈ r ∨ ZFSet.pair u t ∈ r :=
    ZFSet.ext fun _ ↦ by
      simp only [ZFSet.mem_relField, ZFSet.mem_sep]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨hu.elim ZFSet.mem_sUnion_sUnion_of_pair_mem_left
        ZFSet.mem_sUnion_sUnion_of_pair_mem_right, u, hu⟩, And.right⟩
  rw [heq]
  refine hC.sep_mem_of_formula ψ (fun _ ↦ ⟨r, hr⟩) (hC.sUnion_mem (hC.sUnion_mem hr)) fun t _ ↦ ?_
  rw [Formula.Realize, Matrix.empty_eq (default : Fin 0 → C)]
  simp only [ψ, realize_ex, realize_sup, Formula.boundedFormula_realize_relabel,
    hC.realize_pairMemFormula, Matrix.Fin.snoc_vecEmpty, Sum.elim_inl,
    Sum.elim_inr, Matrix.comp_vec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Subtype.exists, exists_prop]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦
    ⟨u, hu.elim (fun h ↦ hC.mem_of_pair_mem_right (hC.mem_trans h hr))
      (fun h ↦ hC.mem_of_pair_mem_left (hC.mem_trans h hr)), hu⟩⟩

end ModelZF

/-- The universe class `Set.univ` is a model of ZFC. -/
instance model_zfc_univ : (Set.univ : ZFClass.{u}) ⊨ Theory.zfc :=
  StrongHomClass.theory_model (Substructure.topEquiv (L := Language.set) (M := ZFSet.{u})).symm

end ZFClass

/-! ### Transitive sets -/

namespace ZFSet

variable {M : ZFSet.{u}}

/-- A transitive set `M` satisfying the Separation instance for a formula `φ` is closed under
separation by `φ`: for values `v` of the parameters in `M` and each element `z` of `M`, the
elements of `z` satisfying `φ` in `M` form an element of `M`. -/
theorem IsTransitive.sep_mem_of_realize_separation (hM : M.IsTransitive) {α : Type*} [Finite α]
    {φ : Language.set.Formula (α ⊕ Fin 1)} (h : M ⊨ set.separation φ) (v : α → M) {z : ZFSet.{u}}
    (hz : z ∈ M) : z.sep (fun x ↦ ∃ hx : x ∈ M, φ.Realize (Sum.elim v ![⟨x, hx⟩])) ∈ M := by
  -- The isomorphism with the class of the members of `M` preserves the truth of `φ`.
  have hφ (x : ZFSet.{u}) (hx : x ∈ M) : φ.Realize (Sum.elim (M.coeClassEquiv ∘ v)
      ![(⟨x, hx⟩ : (M : Set ZFSet.{u}))]) ↔ φ.Realize (Sum.elim v ![⟨x, hx⟩]) := by
    rw [← StrongHomClass.realize_formula M.coeClassEquiv φ, Sum.comp_elim]
    refine Iff.of_eq (congrArg (fun w ↦ φ.Realize (Sum.elim _ w)) (funext fun i ↦ ?_))
    exact Subtype.ext (by simpa using (coe_coeClassEquiv_apply M ⟨x, hx⟩).symm)
  simpa only [SetLike.mem_coe, hφ] using (ZFClass.isTransitive_coe.2 hM).realize_separation_iff.1
    ((M.realize_sentence_coe_iff _).2 h) (M.coeClassEquiv ∘ v) z hz

/-- A transitive set `M` satisfying Infinity has an element containing `∅` and closed under
`y ↦ y ∪ {y}`. -/
theorem IsTransitive.exists_mem_of_realize_infinity (hM : M.IsTransitive) (h : M ⊨ set.infinity) :
    ∃ I ∈ M, ∅ ∈ I ∧ ∀ y ∈ I, insert y y ∈ I :=
  (ZFClass.isTransitive_coe.2 hM).realize_infinity_iff.1 ((M.realize_sentence_coe_iff _).2 h)

/-- **Infinity is upward absolute.** If a transitive set `M` satisfies Infinity, so does every
substructure of the universe of sets containing all elements of `M`. This is
`ZFClass.IsTransitive.realize_infinity_substructure` for the class of the members of `M`. -/
theorem IsTransitive.realize_infinity_substructure {S : Language.set.Substructure ZFSet.{u}}
    (hM : M.IsTransitive) (h : M ⊨ set.infinity) (hMS : ∀ x ∈ M, x ∈ S) : S ⊨ set.infinity :=
  (ZFClass.isTransitive_coe.2 hM).realize_infinity_substructure
    ((M.realize_sentence_coe_iff _).2 h) hMS

/-- **Choice in a transitive set.** A transitive set `M` satisfying the Axiom of Choice contains a
selector for each of its elements `F` whose members are nonempty and pairwise disjoint: an element
`S` of `M` meeting each member of `F` in exactly one element. This is `ZFSet.exists_selector`
inside `M`. -/
theorem IsTransitive.exists_selector_mem (hM : M.IsTransitive) (hC : M ⊨ set.choice)
    {F : ZFSet.{u}} (hF : F ∈ M) (hne : ∀ x ∈ F, x.Nonempty)
    (hdisj : ∀ x ∈ F, ∀ x' ∈ F, (∃ z, z ∈ x ∧ z ∈ x') → x = x') :
    ∃ S ∈ M, ∀ x ∈ F, ∃! z, z ∈ S ∧ z ∈ x :=
  (ZFClass.isTransitive_coe.2 hM).realize_choice_iff.1 ((M.realize_sentence_coe_iff _).2 hC) F hF
    hne hdisj

end ZFSet
