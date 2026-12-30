/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Definability
public import Mathlib.SetTheory.ZFC.Cardinal
public import TauCeti.ModelTheory.SetTheory.Definable
import TauCeti.ModelTheory.SetTheory.Class.Axioms

/-!
# Formulas for functions, injections and surjections, and their absoluteness

A function from a set `x` to a set `y` is coded, as in Mathlib's `ZFSet.IsFunc`, by its graph: a
set `f` of Kuratowski ordered pairs `⟨a, b⟩` with `a ∈ x` and `b ∈ y`, containing exactly one pair
with first entry `a` for each `a ∈ x`. This file adds the injective and surjective functions
(`ZFSet.IsInjFunc`, `ZFSet.IsSurjFunc`), compares them with cardinalities, and writes the three
assertions as formulas of the first-order language of set theory.

The cardinality comparison is the usual one: an injection from `x` to `y` exists exactly when
`ZFSet.card x ≤ ZFSet.card y` (`ZFSet.exists_isInjFunc_iff_card_le`), and a surjection bounds the
cardinality of its target by that of its source (`ZFSet.IsSurjFunc.card_le`).

The formulas are written with every quantifier bounded by `x`, by `y` or by the graph `f`, so that
they are `Δ₀` and hence absolute for transitive sets and transitive classes: in a transitive set
`M` or transitive class `C` with the inherited membership, the formula holds of three elements
exactly when the third is the graph of a function (an injection, a surjection) from the first to
the second. A transitive set computes cardinalities through these formulas: it regards `x` as no
larger than `y` when it contains the graph of an injection from `x` to `y`, and such a graph is an
injection in the universe of sets, while an injection in the universe of sets need not belong to
`M`.

A transitive model `M` of ZF contains the domain of each function whose graph belongs to it, the
graph of the inclusion of one of its elements into a larger one, and the graph of the composite of
two injections whose graphs belong to it. If `M` also satisfies Choice, then `M` contains a choice
function for each relation in `M`: the graph of a function included in the relation, defined
wherever the relation relates an element to something.

## Main declarations

* `ZFSet.isFunc_iff_forall_mem`: functions with bounded quantifiers.
* `ZFSet.IsFunction`, `ZFSet.IsInjFunc`, `ZFSet.IsSurjFunc`: functions (without fixed domain and
  codomain), injective functions and surjective functions between sets.
* `ZFSet.IsFunc.exists_fun`: a function between sets has an underlying function of types.
* `ZFSet.IsFunc.exists_pair_toZFSet_mem`: the values of a function to a von Neumann ordinal are
  smaller ordinals.
* `ZFSet.IsInjFunc.card_le`, `ZFSet.IsSurjFunc.card_le`, `ZFSet.exists_isInjFunc_iff_card_le`:
  comparison with cardinalities.
* `ZFSet.finite_coe_iff_exists_isInjFunc`: hence a set is finite exactly when it injects into a
  natural number.
* `FirstOrder.Language.set.isFuncFormula`, `FirstOrder.Language.set.isInjFuncFormula`,
  `FirstOrder.Language.set.isSurjFuncFormula`: the `Δ₀` formulas.
* `FirstOrder.Language.set.isDeltaZero_isFuncFormula`,
  `FirstOrder.Language.set.isDeltaZero_isInjFuncFormula`,
  `FirstOrder.Language.set.isDeltaZero_isSurjFuncFormula`: they are `Δ₀`.
* `ZFSet.realize_isFuncFormula`, `ZFSet.realize_isInjFuncFormula`,
  `ZFSet.realize_isSurjFuncFormula`: their satisfaction in the universe of sets.
* `ZFSet.IsTransitive.realize_isFuncFormula`, `ZFSet.IsTransitive.realize_isInjFuncFormula`,
  `ZFSet.IsTransitive.realize_isSurjFuncFormula`: their absoluteness for transitive sets.
* `ZFClass.IsTransitive.realize_isFuncFormula`, `ZFClass.IsTransitive.realize_isInjFuncFormula`,
  `ZFClass.IsTransitive.realize_isSurjFuncFormula`: their absoluteness for transitive classes.
* `ZFSet.IsTransitive.definable_isInjFunc`: hence injections are definable over a transitive set.
* `ZFSet.IsTransitive.mem_of_isFunc_left`: a transitive model of ZF contains the domain of each of
  its functions.
* `ZFSet.IsTransitive.exists_mem_isInjFunc_of_subset`: a transitive model of ZF contains the
  inclusion of each of its elements into a larger one.
* `ZFSet.IsTransitive.exists_mem_isInjFunc_of_isInjFunc`: a transitive model of ZF is closed under
  composition of injections.
* `ZFSet.IsTransitive.exists_mem_isFunc_subset`: choice functions in a transitive model of ZFC.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter I (functions as sets of ordered pairs) and Chapter IV (absoluteness of functions,
  injections and surjections for transitive models).
-/

public section

universe u

open Cardinal

namespace ZFSet

variable {x y f : ZFSet.{u}}

/-- `ZFSet.IsFunc` with its quantifiers bounded: `f` is a set of pairs in `x × y`, every element of
`x` is related to an element of `y`, and to at most one. -/
theorem isFunc_iff_forall_mem : IsFunc x y f ↔ f ⊆ prod x y ∧ (∀ a ∈ x, ∃ b ∈ y, pair a b ∈ f) ∧
    ∀ a ∈ x, ∀ b ∈ y, ∀ b' ∈ y, pair a b ∈ f → pair a b' ∈ f → b = b' := by
  refine ⟨fun ⟨hsub, h⟩ ↦ ⟨hsub, fun a ha ↦ ?_, fun a ha b _ b' _ hb hb' ↦ (h a ha).unique hb hb'⟩,
    fun ⟨hsub, htot, huniq⟩ ↦ ⟨hsub, fun a ha ↦ ?_⟩⟩
  · obtain ⟨b, hb, -⟩ := h a ha
    exact ⟨b, (pair_mem_prod.1 (hsub hb)).2, hb⟩
  · obtain ⟨b, hby, hb⟩ := htot a ha
    exact ⟨b, hb, fun b' hb' ↦ huniq a ha b' (pair_mem_prod.1 (hsub hb')).2 b hby hb' hb⟩

/-- The graph of a function from `x` to `y` relates each element of `x` to an element of `y`. -/
theorem IsFunc.exists_mem (hf : IsFunc x y f) {a : ZFSet.{u}} (ha : a ∈ x) :
    ∃ b ∈ y, pair a b ∈ f :=
  (isFunc_iff_forall_mem.1 hf).2.1 a ha

/-- The graph of a function relates each element of its domain to at most one element. -/
theorem IsFunc.eq_of_pair_mem (hf : IsFunc x y f) {a b b' : ZFSet.{u}} (hb : pair a b ∈ f)
    (hb' : pair a b' ∈ f) : b = b' :=
  (hf.2 a (pair_mem_prod.1 (hf.1 hb)).1).unique hb hb'

/-- A function from `x` to `y`, coded by its graph, has an underlying function of types from the
elements of `x` to the elements of `y`. -/
theorem IsFunc.exists_fun (hf : IsFunc x y f) : ∃ g : x → y, ∀ a : x, pair a (g a) ∈ f := by
  choose g hgy hg using fun a : x ↦ hf.exists_mem a.prop
  exact ⟨fun a ↦ ⟨g a, hgy a⟩, hg⟩

/-- A function from `x` to a von Neumann ordinal `o` takes as values von Neumann ordinals smaller
than `o`. -/
theorem IsFunc.exists_pair_toZFSet_mem {x f z : ZFSet.{u}} {o : Ordinal.{u}}
    (hf : IsFunc x o.toZFSet f) (hz : z ∈ x) : ∃ a < o, pair z a.toZFSet ∈ f := by
  obtain ⟨y, hy, hzy⟩ := hf.exists_mem hz
  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
  exact ⟨a, ha, hzy⟩

/-- `IsInjFunc x y f` is the assertion that `f` is the graph of an injective function from `x` to
`y`: a function, in the sense of `ZFSet.IsFunc`, taking distinct values at distinct points. -/
def IsInjFunc (x y f : ZFSet.{u}) : Prop :=
  IsFunc x y f ∧ ∀ a a' b, pair a b ∈ f → pair a' b ∈ f → a = a'

/-- `IsSurjFunc x y f` is the assertion that `f` is the graph of a surjective function from `x`
onto `y`: a function, in the sense of `ZFSet.IsFunc`, taking every element of `y` as a value. -/
def IsSurjFunc (x y f : ZFSet.{u}) : Prop :=
  IsFunc x y f ∧ ∀ b ∈ y, ∃ a, pair a b ∈ f

/-- An injective function, restated. -/
theorem isInjFunc_iff :
    IsInjFunc x y f ↔ IsFunc x y f ∧ ∀ a a' b, pair a b ∈ f → pair a' b ∈ f → a = a' :=
  Iff.rfl

/-- A surjective function, restated. -/
theorem isSurjFunc_iff : IsSurjFunc x y f ↔ IsFunc x y f ∧ ∀ b ∈ y, ∃ a, pair a b ∈ f :=
  Iff.rfl

/-- An injective function is a function. -/
theorem IsInjFunc.isFunc (hf : IsInjFunc x y f) : IsFunc x y f :=
  hf.1

/-- An injective function relates each element of its target to at most one element. -/
theorem IsInjFunc.eq_of_pair_mem (hf : IsInjFunc x y f) {a a' b : ZFSet.{u}} (ha : pair a b ∈ f)
    (ha' : pair a' b ∈ f) : a = a' :=
  hf.2 a a' b ha ha'

/-- A surjective function is a function. -/
theorem IsSurjFunc.isFunc (hf : IsSurjFunc x y f) : IsFunc x y f :=
  hf.1

/-- `ZFSet.IsInjFunc` with its quantifiers bounded by `x` and `y`. -/
theorem isInjFunc_iff_forall_mem : IsInjFunc x y f ↔
    IsFunc x y f ∧ ∀ a ∈ x, ∀ a' ∈ x, ∀ b ∈ y, pair a b ∈ f → pair a' b ∈ f → a = a' := by
  refine and_congr_right fun hf ↦ ⟨fun h a _ a' _ b _ ↦ h a a' b, fun h a a' b hab ha'b ↦ ?_⟩
  have hab' := pair_mem_prod.1 (hf.1 hab)
  exact h a hab'.1 a' (pair_mem_prod.1 (hf.1 ha'b)).1 b hab'.2 hab ha'b

/-- `ZFSet.IsSurjFunc` with its quantifiers bounded by `x` and `y`. -/
theorem isSurjFunc_iff_forall_mem :
    IsSurjFunc x y f ↔ IsFunc x y f ∧ ∀ b ∈ y, ∃ a ∈ x, pair a b ∈ f := by
  refine and_congr_right fun hf ↦ forall₂_congr fun b _ ↦
    ⟨fun ⟨a, ha⟩ ↦ ⟨a, (pair_mem_prod.1 (hf.1 ha)).1, ha⟩, fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩⟩

/-- A surjective function relates each element of its target to some element of its source. -/
theorem IsSurjFunc.exists_mem (hf : IsSurjFunc x y f) {b : ZFSet.{u}} (hb : b ∈ y) :
    ∃ a ∈ x, pair a b ∈ f :=
  (isSurjFunc_iff_forall_mem.1 hf).2 b hb

/-- `IsFunction f` is the assertion that `f` is the graph of a function: every element of `f` is a
Kuratowski ordered pair, and no two pairs in `f` share the same first entry with distinct second
entries. -/
def IsFunction (f : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ a b, p = pair a b) ∧ ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b'

/-- A function graph, restated. -/
theorem isFunction_iff : IsFunction f ↔
    (∀ p ∈ f, ∃ a b, p = pair a b) ∧ ∀ a b b', pair a b ∈ f → pair a b' ∈ f → b = b' :=
  Iff.rfl

/-- Every element of a function graph is a Kuratowski ordered pair. -/
theorem IsFunction.exists_pair_eq (hf : IsFunction f) {p : ZFSet.{u}} (hp : p ∈ f) :
    ∃ a b, p = pair a b :=
  hf.1 p hp

/-- A function graph relates each element to at most one value. -/
theorem IsFunction.eq_of_pair_mem (hf : IsFunction f) {a b b' : ZFSet.{u}} (hb : pair a b ∈ f)
    (hb' : pair a b' ∈ f) : b = b' :=
  hf.2 a b b' hb hb'

/-- A function from `x` to `y` is a function graph. -/
theorem IsFunc.isFunction (hf : IsFunc x y f) : IsFunction f :=
  ⟨fun _ hp ↦ let ⟨a, _, b, _, h⟩ := mem_prod.1 (hf.1 hp); ⟨a, b, h⟩,
    fun _ _ _ hb hb' ↦ hf.eq_of_pair_mem hb hb'⟩

/-- A set is a function graph exactly when it is a function from some set to some set. -/
theorem isFunction_iff_exists_isFunc : IsFunction f ↔ ∃ x y, IsFunc x y f := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, _, h⟩ ↦ h.isFunction⟩
  refine ⟨(⋃₀ ⋃₀ f).sep fun a ↦ ∃ b, pair a b ∈ f, (⋃₀ ⋃₀ f).sep fun b ↦ ∃ a, pair a b ∈ f,
    ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩⟩
  · obtain ⟨a, b, rfl⟩ := hf.exists_pair_eq hp
    exact pair_mem_prod.2 ⟨mem_sep.2 ⟨mem_sUnion_sUnion_of_pair_mem_left hp, b, hp⟩,
      mem_sep.2 ⟨mem_sUnion_sUnion_of_pair_mem_right hp, a, hp⟩⟩
  · obtain ⟨-, b, hab⟩ := mem_sep.1 ha
    exact ⟨b, hab, fun b' hb' ↦ hf.eq_of_pair_mem hb' hab⟩

/-- Cardinalities of sets compare as the cardinalities of their types of elements. -/
theorem card_le_card_iff_mk_le : card x ≤ card y ↔ #x ≤ #y := by
  simp [cardinalMk_coe_sort]

/-- The source of an injective function has cardinality at most that of its target. -/
theorem IsInjFunc.card_le (hf : IsInjFunc x y f) : card x ≤ card y := by
  obtain ⟨g, hg⟩ := hf.isFunc.exists_fun
  rw [card_le_card_iff_mk_le]
  exact mk_le_of_injective (f := g) fun a a' h ↦
    Subtype.ext <| hf.eq_of_pair_mem (hg a) (by rw [h]; exact hg a')

/-- The target of a surjective function has cardinality at most that of its source. -/
theorem IsSurjFunc.card_le (hf : IsSurjFunc x y f) : card y ≤ card x := by
  obtain ⟨g, hg⟩ := hf.isFunc.exists_fun
  rw [card_le_card_iff_mk_le]
  refine mk_le_of_surjective (f := g) fun b ↦ ?_
  obtain ⟨a, hax, hab⟩ := hf.exists_mem b.prop
  exact ⟨⟨a, hax⟩, Subtype.ext <| hf.isFunc.eq_of_pair_mem (hg ⟨a, hax⟩) hab⟩

/-- An injection from `x` to `y` exists exactly when `x` has cardinality at most that of `y`. -/
theorem exists_isInjFunc_iff_card_le : (∃ f, IsInjFunc x y f) ↔ card x ≤ card y := by
  refine ⟨fun ⟨f, hf⟩ ↦ hf.card_le, fun h ↦ ?_⟩
  rw [card_le_card_iff_mk_le, le_def] at h
  obtain ⟨g⟩ := h
  have hmem {c : ZFSet.{u}} : c ∈ range (fun a : x ↦ pair a (g a)) ↔ ∃ a : x, pair a (g a) = c :=
    mem_range
  refine ⟨range fun a : x ↦ pair a (g a), ⟨⟨fun c hc ↦ ?_, fun a ha ↦ ?_⟩, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hmem.1 hc
    exact pair_mem_prod.2 ⟨a.prop, (g a).prop⟩
  · refine ⟨g ⟨a, ha⟩, hmem.2 ⟨⟨a, ha⟩, rfl⟩, fun b hb ↦ ?_⟩
    obtain ⟨a', h⟩ := hmem.1 hb
    obtain ⟨rfl, rfl⟩ := pair_injective h
    rfl
  · intro a a' b ha ha'
    obtain ⟨c, hc⟩ := hmem.1 ha
    obtain ⟨c', hc'⟩ := hmem.1 ha'
    obtain ⟨rfl, hcb⟩ := pair_injective hc
    obtain ⟨rfl, hcb'⟩ := pair_injective hc'
    exact congrArg Subtype.val (g.injective (Subtype.ext (hcb.trans hcb'.symm)))

/-- A set is finite exactly when it injects into a natural number, written as a von Neumann
ordinal. -/
theorem finite_coe_iff_exists_isInjFunc :
    (x : Set ZFSet.{u}).Finite ↔ ∃ n : ℕ, ∃ f, IsInjFunc x (n : Ordinal.{u}).toZFSet f := by
  simp only [exists_isInjFunc_iff_card_le, Ordinal.card_toZFSet, Ordinal.card_nat]
  rw [finite_coe_iff_card_lt_aleph0]
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt natCast_lt_aleph0⟩
  obtain ⟨n, hn⟩ := lt_aleph0.1 h
  exact ⟨n, hn.le⟩

/-! ### Functions in a transitive model of ZF -/

section Model

open FirstOrder Language

variable {M : ZFSet.{u}} [M ⊨ Theory.zf] (hM : M.IsTransitive)
include hM

/-- In a transitive model `M` of ZF, the domain `x` of a function whose graph `f` belongs to `M`
belongs to `M`: it consists of the first entries of the pairs of `f`. -/
theorem IsTransitive.mem_of_isFunc_left (hf : f ∈ M) (hxf : IsFunc x y f) : x ∈ M := by
  have hx : x = (⋃₀ ⋃₀ f).sep fun a ↦ ∃ b : M, pair a (b : ZFSet.{u}) ∈ f := by
    ext a
    rw [mem_sep]
    refine ⟨fun ha ↦ ?_, fun ⟨_, b, hab⟩ ↦ (pair_mem_prod.1 (hxf.1 hab)).1⟩
    obtain ⟨b, -, hab⟩ := hxf.exists_mem ha
    exact ⟨mem_sUnion_sUnion_of_pair_mem_left hab,
      ⟨b, hM.mem_of_pair_mem_right (hM.mem_trans hab hf)⟩, hab⟩
  rw [hx]
  exact hM.sep_mem_of_definable (Set.Definable.ofPred_exists (hM.definable_pair_mem_const hf _ _))
    (hM.sUnion_mem (hM.sUnion_mem hf))

/-- **Inclusions in a transitive model of ZF.** If `x ⊆ y` are elements of a transitive model `M`
of ZF, then `M` contains the graph of the inclusion of `x` into `y`. -/
theorem IsTransitive.exists_mem_isInjFunc_of_subset (hx : x ∈ M) (hy : y ∈ M) (hxy : x ⊆ y) :
    ∃ g ∈ M, IsInjFunc x y g := by
  refine ⟨(prod x y).sep fun w ↦ ∃ a : M, w = pair (a : ZFSet.{u}) (a : ZFSet.{u}),
    hM.sep_mem_of_definable (Set.Definable.ofPred_exists (hM.definable_eq_pair _ _ _ _))
      (hM.prod_mem hx hy), isInjFunc_iff.2 ⟨isFunc_iff_forall_mem.2 ⟨sep_subset, fun a ha ↦
        ⟨a, hxy ha, mem_sep.2 ⟨pair_mem_prod.2 ⟨ha, hxy ha⟩, ⟨a, hM.mem_trans ha hx⟩, rfl⟩⟩,
      fun a _ b _ b' _ h h' ↦ ?_⟩, fun a a' b h h' ↦ ?_⟩⟩
  · obtain ⟨-, c, hc⟩ := mem_sep.1 h
    obtain ⟨-, c', hc'⟩ := mem_sep.1 h'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 hc
    exact (pair_inj.1 hc').1.trans (pair_inj.1 hc').2.symm
  · obtain ⟨-, c, hc⟩ := mem_sep.1 h
    obtain ⟨-, c', hc'⟩ := mem_sep.1 h'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 hc
    exact (pair_inj.1 hc').2.trans (pair_inj.1 hc').1.symm

/-- **Composition in a transitive model of ZF.** If `g` and `f`, elements of a transitive model `M`
of ZF, are the graphs of injective functions from `x` to `y` and from `y` to `z`, then `M` contains
the graph of an injective function from `x` to `z`, the graph of their composite. -/
theorem IsTransitive.exists_mem_isInjFunc_of_isInjFunc {z g : ZFSet.{u}} (hg : g ∈ M)
    (hf : f ∈ M) (hgi : IsInjFunc x y g) (hfi : IsInjFunc y z f) : ∃ h ∈ M, IsInjFunc x z h := by
  -- The composite consists of the pairs `⟨a, c⟩` with `⟨a, b⟩ ∈ g` and `⟨b, c⟩ ∈ f` for some `b`;
  -- its entries lie in the unions of the unions of `g` and of `f`, which belong to `M`.
  have hmem : (prod (⋃₀ ⋃₀ g) (⋃₀ ⋃₀ f)).sep (fun w ↦ ∃ a b c : M,
      w = pair (a : ZFSet.{u}) c ∧ pair (a : ZFSet.{u}) b ∈ g ∧ pair (b : ZFSet.{u}) c ∈ f) ∈ M :=
    hM.sep_mem_of_definable
      (Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
        (hM.definable_eq_pair _ _ _ _).inter <|
          (hM.definable_pair_mem_const hg _ _).inter (hM.definable_pair_mem_const hf _ _))
      (hM.prod_mem (hM.sUnion_mem (hM.sUnion_mem hg)) (hM.sUnion_mem (hM.sUnion_mem hf)))
  refine ⟨_, hmem, ⟨fun w hw ↦ ?_, fun a ha ↦ ?_⟩, fun a a' c ha ha' ↦ ?_⟩
  · obtain ⟨-, a, b, c, rfl, hab, hbc⟩ := mem_sep.1 hw
    exact pair_mem_prod.2 ⟨(pair_mem_prod.1 (hgi.1.1 hab)).1, (pair_mem_prod.1 (hfi.1.1 hbc)).2⟩
  · obtain ⟨b, hby, hab⟩ := hgi.isFunc.exists_mem ha
    obtain ⟨c, -, hbc⟩ := hfi.isFunc.exists_mem hby
    refine ⟨c, mem_sep.2 ⟨pair_mem_prod.2 ⟨?_, ?_⟩,
      ⟨a, hM.mem_of_pair_mem_left (hM.mem_trans hab hg)⟩,
      ⟨b, hM.mem_of_pair_mem_right (hM.mem_trans hab hg)⟩,
      ⟨c, hM.mem_of_pair_mem_right (hM.mem_trans hbc hf)⟩, rfl, hab, hbc⟩, fun c' hc' ↦ ?_⟩
    · exact mem_sUnion_of_mem (mem_singleton.2 rfl)
        (mem_sUnion_of_mem (singleton_mem_pair a b) hab)
    · exact mem_sUnion_of_mem (mem_insert_of_mem _ (mem_singleton.2 rfl))
        (mem_sUnion_of_mem (pair_mem_pair b c) hbc)
    · obtain ⟨-, a', b', c'', he, hab', hbc'⟩ := mem_sep.1 hc'
      obtain ⟨rfl, rfl⟩ := pair_inj.1 he
      rw [hgi.isFunc.eq_of_pair_mem hab hab'] at hbc
      exact hfi.isFunc.eq_of_pair_mem hbc' hbc
  · obtain ⟨-, a₁, b₁, c₁, he₁, hab₁, hbc₁⟩ := mem_sep.1 ha
    obtain ⟨-, a₂, b₂, c₂, he₂, hab₂, hbc₂⟩ := mem_sep.1 ha'
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he₁
    obtain ⟨rfl, hc⟩ := pair_inj.1 he₂
    rw [hc] at hbc₁
    rw [hfi.eq_of_pair_mem hbc₁ hbc₂] at hab₁
    exact hgi.eq_of_pair_mem hab₁ hab₂

/-- **Choice functions in a transitive model of ZFC.** Let `M` be a transitive model of ZF
satisfying the Axiom of Choice, and `R` an element of `M` relating each element of an element `x` of
`M` to some element of an element `y` of `M`. Then `M` contains the graph of a function from `x` to
`y` included in `R`. -/
theorem IsTransitive.exists_mem_isFunc_subset (hC : M ⊨ set.choice) {R : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) (hR : R ∈ M) (h : ∀ a ∈ x, ∃ b ∈ y, pair a b ∈ R) :
    ∃ f ∈ M, IsFunc x y f ∧ f ⊆ R := by
  -- A selector for the family of the sets `R ∩ ({a} × y)`, for `a ∈ x`, picks a value at each `a`.
  have hmem {a w : ZFSet.{u}} : w ∈ R ∩ prod {a} y ↔ w ∈ R ∧ ∃ b ∈ y, w = pair a b := by
    rw [mem_inter, mem_prod]
    simp only [mem_singleton, exists_eq_left]
  have hdef : (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = R ∩ prod {(v 0 : ZFSet.{u})} y} := by
    have h' : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∀ t : M,
        (t : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ↔
          (t : ZFSet.{u}) ∈ R ∧ ∃ b ∈ y, (t : ZFSet.{u}) = pair (v 0 : ZFSet.{u}) b} :=
      Set.Definable.ofPred_forall ((definable_mem _ _ _).ofPred_iff
        ((definable_mem_const hR (Sum.inr ())).inter
          (hM.definable_exists_mem hy (hM.definable_eq_pair _ _ _ _))))
    convert h' using 1
    ext v
    simp only [Set.mem_ofPred_eq]
    rw [hM.coe_eq_iff_forall_mem (v 1) fun t ht ↦ hM.mem_trans (mem_inter.1 ht).1 hR]
    exact forall_congr' fun t ↦ iff_congr Iff.rfl hmem
  have hF : (range fun a : x ↦ R ∩ prod {a.val} y) ∈ M :=
    hM.range_mem_of_definable hdef hx fun a ha ↦
      hM.inter_mem hR (hM.prod_mem (hM.singleton_mem (hM.mem_trans ha hx)) hy)
  obtain ⟨S, hSM, hS⟩ := hM.exists_selector_mem hC hF
    (fun s hs ↦ by
      obtain ⟨⟨a, ha⟩, rfl⟩ := mem_range.1 hs
      obtain ⟨b, hb, hab⟩ := h a ha
      exact ⟨_, hmem.2 ⟨hab, b, hb, rfl⟩⟩)
    fun s hs s' hs' ⟨w, hw, hw'⟩ ↦ by
      obtain ⟨⟨a, ha⟩, rfl⟩ := mem_range.1 hs
      obtain ⟨⟨a', ha'⟩, rfl⟩ := mem_range.1 hs'
      obtain ⟨-, b, -, rfl⟩ := hmem.1 hw
      obtain ⟨-, b', -, he⟩ := hmem.1 hw'
      rw [(pair_inj.1 he).1]
  refine ⟨S ∩ (R ∩ prod x y), hM.inter_mem hSM (hM.inter_mem hR (hM.prod_mem hx hy)),
    ⟨fun w hw ↦ (mem_inter.1 (mem_inter.1 hw).2).2, fun a ha ↦ ?_⟩,
    fun w hw ↦ (mem_inter.1 (mem_inter.1 hw).2).1⟩
  obtain ⟨w, ⟨hwS, hw⟩, huniq⟩ := hS _ (mem_range_self (⟨a, ha⟩ : x))
  obtain ⟨hwR, b, hb, rfl⟩ := hmem.1 hw
  refine ⟨b, mem_inter.2 ⟨hwS, mem_inter.2 ⟨hwR, pair_mem_prod.2 ⟨ha, hb⟩⟩⟩, fun b' hb' ↦ ?_⟩
  obtain ⟨hb'S, hb'⟩ := mem_inter.1 hb'
  obtain ⟨hb'R, hb'p⟩ := mem_inter.1 hb'
  exact (pair_inj.1 (huniq _ ⟨hb'S, hmem.2 ⟨hb'R, b', (pair_mem_prod.1 hb'p).2, rfl⟩⟩)).2

end Model

end ZFSet

namespace FirstOrder

namespace Language

open Structure BoundedFormula

namespace set

/-- The `Δ₀` formula saying that `f` (variable `2`) is the graph of a function from `x`
(variable `0`) to `y` (variable `1`): every element of `f` is an ordered pair `⟨a, b⟩` with
`a ∈ x` and `b ∈ y`, every `a ∈ x` is related by `f` to some `b ∈ y`, and to at most one. -/
def isFuncFormula : Language.set.Formula (Fin 3) :=
  (((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inr 0] pairFormula).exMem
      (var (Sum.inl 1))).exMem (var (Sum.inl 0))).allMem (var (Sum.inl 2)) ⊓
    ((BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl 2] pairMemFormula).exMem
      (var (Sum.inl 1))).allMem (var (Sum.inl 0)) ⊓
    (((BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 1, Sum.inl 2] pairMemFormula ⟹
        BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 2, Sum.inl 2] pairMemFormula ⟹
        &1 =' &2).allMem (var (Sum.inl 1))).allMem (var (Sum.inl 1))).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `f` (variable `2`) is the graph of an injective function from `x`
(variable `0`) to `y` (variable `1`): it is the graph of a function, and two elements of `x`
related by `f` to the same element of `y` are equal. -/
def isInjFuncFormula : Language.set.Formula (Fin 3) :=
  isFuncFormula ⊓
    (((BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inr 2, Sum.inl 2] pairMemFormula ⟹
        BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 2, Sum.inl 2] pairMemFormula ⟹
        &0 =' &1).allMem (var (Sum.inl 1))).allMem (var (Sum.inl 0))).allMem (var (Sum.inl 0))

/-- The `Δ₀` formula saying that `f` (variable `2`) is the graph of a surjective function from `x`
(variable `0`) onto `y` (variable `1`): it is the graph of a function, and every element of `y` is
related by `f` to some element of `x`. -/
def isSurjFuncFormula : Language.set.Formula (Fin 3) :=
  isFuncFormula ⊓
    ((BoundedFormula.relabel (k := 0) ![Sum.inr 1, Sum.inr 0, Sum.inl 2] pairMemFormula).exMem
      (var (Sum.inl 0))).allMem (var (Sum.inl 1))

@[simp]
theorem isDeltaZero_isFuncFormula : isFuncFormula.IsDeltaZero :=
  ((((isDeltaZero_pairFormula.relabel _).exMem _).exMem _).allMem _).inf
    (((isDeltaZero_pairMemFormula.relabel _).exMem _).allMem _) |>.inf
    ((((isDeltaZero_pairMemFormula.relabel _).imp
      ((isDeltaZero_pairMemFormula.relabel _).imp (isDeltaZero_equal _ _))).allMem _).allMem
      _ |>.allMem _)

@[simp]
theorem isDeltaZero_isInjFuncFormula : isInjFuncFormula.IsDeltaZero :=
  isDeltaZero_isFuncFormula.inf
    ((((isDeltaZero_pairMemFormula.relabel _).imp
      ((isDeltaZero_pairMemFormula.relabel _).imp (isDeltaZero_equal _ _))).allMem _).allMem
      _ |>.allMem _)

@[simp]
theorem isDeltaZero_isSurjFuncFormula : isSurjFuncFormula.IsDeltaZero :=
  isDeltaZero_isFuncFormula.inf (((isDeltaZero_pairMemFormula.relabel _).exMem _).allMem _)

end set

end Language

end FirstOrder

namespace ZFSet

open FirstOrder Language Structure BoundedFormula

variable {M : ZFSet.{u}}

/-- In the universe of sets, `f` satisfies `isFuncFormula` from `x` to `y` exactly when `f` is the
graph of a function from `x` to `y`. -/
@[simp]
theorem realize_isFuncFormula (v : Fin 3 → ZFSet.{u}) :
    set.isFuncFormula.Realize v ↔ IsFunc (v 0) (v 1) (v 2) := by
  rw [set.isFuncFormula, Formula.Realize, isFunc_iff_forall_mem]
  simp [Formula.boundedFormula_realize_relabel, subset_def, and_assoc, relMap_mem, Fin.snoc]

/-- In the universe of sets, `f` satisfies `isInjFuncFormula` from `x` to `y` exactly when `f` is
the graph of an injective function from `x` to `y`. -/
@[simp]
theorem realize_isInjFuncFormula (v : Fin 3 → ZFSet.{u}) :
    set.isInjFuncFormula.Realize v ↔ IsInjFunc (v 0) (v 1) (v 2) := by
  rw [set.isInjFuncFormula, Formula.realize_inf, realize_isFuncFormula, isInjFunc_iff_forall_mem,
    Formula.Realize]
  simp [Formula.boundedFormula_realize_relabel, relMap_mem, Fin.snoc]

/-- In the universe of sets, `f` satisfies `isSurjFuncFormula` from `x` to `y` exactly when `f`
is the graph of a surjective function from `x` onto `y`. -/
@[simp]
theorem realize_isSurjFuncFormula (v : Fin 3 → ZFSet.{u}) :
    set.isSurjFuncFormula.Realize v ↔ IsSurjFunc (v 0) (v 1) (v 2) := by
  rw [set.isSurjFuncFormula, Formula.realize_inf, realize_isFuncFormula, isSurjFunc_iff_forall_mem,
    Formula.Realize]
  simp [Formula.boundedFormula_realize_relabel, relMap_mem, Fin.snoc]

/-- **Absoluteness of functions**: in a transitive set, `f` is the graph of a function from `x` to
`y` in the sense of the set exactly when it is. -/
theorem IsTransitive.realize_isFuncFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.isFuncFormula.Realize v ↔
      IsFunc (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) (v 2 : ZFSet.{u}) := by
  rw [← set.isDeltaZero_isFuncFormula.formula_realize_val_comp hM,
    ZFSet.realize_isFuncFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- **Absoluteness of injections**: in a transitive set, `f` is the graph of an injective function
from `x` to `y` in the sense of the set exactly when it is. -/
theorem IsTransitive.realize_isInjFuncFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.isInjFuncFormula.Realize v ↔
      IsInjFunc (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) (v 2 : ZFSet.{u}) := by
  rw [← set.isDeltaZero_isInjFuncFormula.formula_realize_val_comp hM,
    ZFSet.realize_isInjFuncFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- **Absoluteness of surjections**: in a transitive set, `f` is the graph of a surjective function
from `x` onto `y` in the sense of the set exactly when it is. -/
theorem IsTransitive.realize_isSurjFuncFormula (hM : M.IsTransitive) (v : Fin 3 → M) :
    set.isSurjFuncFormula.Realize v ↔
      IsSurjFunc (v 0 : ZFSet.{u}) (v 1 : ZFSet.{u}) (v 2 : ZFSet.{u}) := by
  rw [← set.isDeltaZero_isSurjFuncFormula.formula_realize_val_comp hM,
    ZFSet.realize_isSurjFuncFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- The relation that a graph is a function between two sets is definable over a transitive
set, with the domain, codomain and graph at arbitrary coordinates. -/
theorem IsTransitive.definable_isFunc (hM : M.IsTransitive) {α : Type*} (A : Set M)
    (i j k : α) :
    A.Definable Language.set {v : α → M | IsFunc (v i : ZFSet.{u}) (v j) (v k)} := by
  refine (Set.empty_definable_iff.2 ⟨set.isFuncFormula.relabel ![i, j, k], ?_⟩).mono
    (Set.empty_subset A)
  ext v
  simp [Formula.realize_relabel, hM.realize_isFuncFormula]

/-- In a transitive set `M`, the condition that `f` is the graph of an injective function from `x`
to `y`, between entries of a tuple of elements of `M`, is definable over `M`. -/
theorem IsTransitive.definable_isInjFunc (hM : M.IsTransitive) {α : Type*} (A : Set M)
    (i j k : α) :
    A.Definable Language.set
      {v : α → M | IsInjFunc (v i : ZFSet.{u}) (v j : ZFSet.{u}) (v k : ZFSet.{u})} := by
  refine (Set.empty_definable_iff.2 ⟨set.isInjFuncFormula.relabel ![i, j, k], ?_⟩).mono
    (Set.empty_subset A)
  ext v
  simp [Formula.realize_relabel, hM.realize_isInjFuncFormula]

end ZFSet

namespace ZFClass

open FirstOrder Language

variable {C : ZFClass.{u}}

/-- **Absoluteness of functions**: in a transitive class, `f` is the graph of a function from `x`
to `y` in the sense of the class exactly when it is. -/
theorem IsTransitive.realize_isFuncFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.isFuncFormula.Realize v ↔
      ZFSet.IsFunc (v 0 : ZFSet.{u}) (v 1) (v 2) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isFuncFormula,
    ZFSet.realize_isFuncFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- **Absoluteness of injections**: in a transitive class, `f` is the graph of an injective
function from `x` to `y` in the sense of the class exactly when it is. -/
theorem IsTransitive.realize_isInjFuncFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.isInjFuncFormula.Realize v ↔
      ZFSet.IsInjFunc (v 0 : ZFSet.{u}) (v 1) (v 2) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isInjFuncFormula,
    ZFSet.realize_isInjFuncFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

/-- **Absoluteness of surjections**: in a transitive class, `f` is the graph of a surjective
function from `x` onto `y` in the sense of the class exactly when it is. -/
theorem IsTransitive.realize_isSurjFuncFormula (hC : C.IsTransitive) (v : Fin 3 → C) :
    set.isSurjFuncFormula.Realize v ↔
      ZFSet.IsSurjFunc (v 0 : ZFSet.{u}) (v 1) (v 2) := by
  rw [← hC.formula_realize_val_comp set.isDeltaZero_isSurjFuncFormula,
    ZFSet.realize_isSurjFuncFormula, Function.comp_apply, Function.comp_apply, Function.comp_apply]

end ZFClass
