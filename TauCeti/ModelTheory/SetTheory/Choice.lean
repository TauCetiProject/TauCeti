/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.ModelTheory.SetTheory.Rank

/-!
# The well-ordering theorem in a transitive model of ZFC

Let `M` be a transitive set satisfying ZF, with the inherited membership. This file proves the
well-ordering theorem inside `M`: if `M` satisfies the Axiom of Choice, then each element `E` of
`M` injects into an ordinal of `M` by an injection whose graph belongs to `M`
(`ZFSet.IsTransitive.exists_mem_isInjFunc_toZFSet`). Conversely, a transitive set satisfying
Separation and Union in which every element injects in this way into an ordinal satisfies Choice
(`ZFSet.IsTransitive.realize_choice_of_forall_exists_mem_isInjFunc`), so for a transitive model of
ZF the two conditions are equivalent (`ZFSet.IsTransitive.realize_choice_iff`).

The injection is a well-ordering of `E` that `M` contains, and it well-orders every subset of `E`,
not only those belonging to `M`: through it, a set that `M` does not see, such as a set of
elements of `E` defined from a filter generic over `M`, still has a least element. This is how
Choice passes from a ground model to a generic extension, whose sets are indexed by names of the
ground. A choice function in `M` does not suffice for that purpose, since it chooses only from
the sets that belong to `M`.

The proof is Zermelo's. Choice in `M` gives a function `c ∈ M` choosing, for each subset `S ∈ M` of
`E` other than `E`, an element of `E` outside `S` (`ZFSet.IsTransitive.exists_mem_isFunc_subset`).
The sets enumerated by `c` before an ordinal `α`, defined by the `∈`-recursion
`A(y) = ⋃_{z ∈ y} (A(z) ∪ {c(A(z))})`, consist of the values `c(A(β))` for `β < α`, which are
distinct. The recursion step is definable over `M`, so `M` contains `A(α)` for each of its
ordinals `α`, and the graph of `A` is definable over `M`
(`ZFSet.IsTransitive.apply_mem_of_recursion`). If `A(α)` were different from `E` for every ordinal
`α` of `M`, then the value `c(A(α))` would be defined for each of them, and Replacement in `M`,
applied to `E` and the inverse of `α ↦ c(A(α))`, would put the set of all ordinals of `M`, which
has the rank of `M`, inside an element of `M`. Hence `A(λ) = E` for some ordinal `λ` of `M`, and
`E` injects into `λ` by sending `c(A(α))` to `α`.

## Main declarations

* `ZFSet.IsTransitive.exists_mem_isInjFunc_toZFSet`: **the well-ordering theorem in a transitive
  model of ZFC**, every element of the model injects into one of its ordinals by an injection in
  the model.
* `ZFSet.IsTransitive.exists_mem_subset_isInjFunc`: in a transitive set satisfying Separation, a
  relation from a set to an ordinal relating each element to some ordinal, and each ordinal to at
  most one element, contains an injection belonging to the set.
* `ZFSet.IsTransitive.realize_choice_of_forall_exists_mem_isInjFunc`: a transitive set satisfying
  Separation and Union, each of whose elements injects into an ordinal by an injection in the set,
  satisfies Choice.
* `ZFSet.IsTransitive.realize_choice_iff`: a transitive model of ZF satisfies Choice exactly when
  each of its elements injects in this way into one of its ordinals.

## References

* Ernst Zermelo, *Beweis, daß jede Menge wohlgeordnet werden kann*, Mathematische Annalen 59
  (1904), the well-ordering theorem from a choice function.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Theorem 5.1 (the
  well-ordering theorem) and Chapter 14 (Choice in a generic extension, from a well-ordering of the
  names in the ground model).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Section I.12 (the
  well-ordering theorem from the Axiom of Choice) and Chapter II.4 (functions defined by
  recursion in transitive models).
-/

public section

universe u

open FirstOrder Language

namespace ZFSet

variable {M E c : ZFSet.{u}}

/-! ### The sets enumerated by a choice function -/

/-- The step of the enumeration of `E` by a function `c` on subsets of `E`: from the set `C` of the
sets enumerated so far, it forms their union together with the values of `c` at them. -/
private noncomputable def enumStep (E c C : ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ C ∪ E.sep fun b ↦ ∃ S ∈ C, pair S b ∈ c

/-- The sets enumerated by `c`: `enum E c y` is defined by `∈`-recursion as the union of the sets
`enum E c z`, for `z ∈ y`, with the values of `c` at these sets. At a von Neumann ordinal `α` it
consists of the values of `c` at the sets enumerated before `α`. -/
private noncomputable def enum (E c : ZFSet.{u}) (y : ZFSet.{u}) : ZFSet.{u} :=
  enumStep E c (range fun z : y ↦ enum E c z.val)
termination_by y
decreasing_by exact z.property

/-- The recursion equation of the enumeration. -/
private theorem enum_eq (y : ZFSet.{u}) :
    enum E c y = enumStep E c (range fun z : y ↦ enum E c z.val) := by
  rw [enum]

/-- A quantifier over the sets enumerated before a von Neumann ordinal `o` is a quantifier over
the ordinals smaller than `o`. -/
private theorem exists_mem_range_enum_iff {o : Ordinal.{u}} {p : ZFSet.{u} → Prop} :
    (∃ S ∈ range (fun z : o.toZFSet ↦ enum E c z.val), p S) ↔
      ∃ a < o, p (enum E c a.toZFSet) := by
  simp only [mem_range, Subtype.exists, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨S, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, h⟩
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, h⟩

section Choice

/-! Throughout, `c` relates a set `S` only to elements of `E` outside `S`. -/

variable (hc : ∀ S b, pair S b ∈ c → b ∈ E ∧ b ∉ S)
include hc

/-- At a von Neumann ordinal `o`, the sets enumerated by `c` consist of the values of `c` at the
sets enumerated before `o`. -/
private theorem mem_enum_toZFSet_iff {o : Ordinal.{u}} {b : ZFSet.{u}} :
    b ∈ enum E c o.toZFSet ↔ ∃ a < o, pair (enum E c a.toZFSet) b ∈ c := by
  induction o using WellFoundedLT.induction generalizing b with
  | ind o ih =>
    rw [enum_eq, enumStep, mem_union, mem_sUnion, mem_sep, exists_mem_range_enum_iff,
      exists_mem_range_enum_iff]
    constructor
    · rintro (⟨a, ha, hb⟩ | ⟨-, a, ha, hb⟩)
      · obtain ⟨a', ha', hb⟩ := (ih a ha).1 hb
        exact ⟨a', ha'.trans ha, hb⟩
      · exact ⟨a, ha, hb⟩
    · rintro ⟨a, ha, hb⟩
      exact Or.inr ⟨(hc _ _ hb).1, a, ha, hb⟩

/-- The sets enumerated by `c` at von Neumann ordinals are subsets of `E`. -/
private theorem enum_toZFSet_subset (o : Ordinal.{u}) : enum E c o.toZFSet ⊆ E := fun _ hb ↦ by
  obtain ⟨a, -, hb⟩ := (mem_enum_toZFSet_iff hc).1 hb
  exact (hc _ _ hb).1

/-- The values of `c` at the sets enumerated at distinct ordinals are distinct: a value at the
sets enumerated before `a` is enumerated before every larger ordinal, where `c` avoids it. -/
private theorem eq_of_pair_enum_mem {a a' : Ordinal.{u}} {b : ZFSet.{u}}
    (h : pair (enum E c a.toZFSet) b ∈ c) (h' : pair (enum E c a'.toZFSet) b ∈ c) : a = a' := by
  rcases lt_trichotomy a a' with ha | rfl | ha
  · exact ((hc _ _ h').2 ((mem_enum_toZFSet_iff hc).2 ⟨a, ha, h⟩)).elim
  · rfl
  · exact ((hc _ _ h).2 ((mem_enum_toZFSet_iff hc).2 ⟨a', ha, h'⟩)).elim

end Choice

/-! ### The enumeration in a transitive model -/

/-- The ordinal indexing a value of `c` in the enumeration: the union of the von Neumann ordinals
`α` of `M` at which `b` is the value of `c` at the sets enumerated before `α`. It is that ordinal
when there is one, and the empty set otherwise. -/
private noncomputable def enumIndex (M E c b : ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ (M.sep fun a ↦ a = (rank a).toZFSet ∧ pair (enum E c a) b ∈ c)

section Model

variable (hM : M.IsTransitive) [M ⊨ Theory.zf] (hE : E ∈ M) (hcM : c ∈ M)
include hM hE hcM

omit [M ⊨ Theory.zf] in
/-- In a transitive set containing `E` and `c`, the graph of the step of the enumeration, taken
as a function of an ignored argument `v 0` and of `C = v 1`, is definable. -/
private theorem definable_eq_enumStep :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 3 → M | (v 2 : ZFSet.{u}) = enumStep E c (v 1)} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M | ∀ w : M,
      (w : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) ↔
        ((∃ S : M, (S : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∧ (w : ZFSet.{u}) ∈ (S : ZFSet.{u})) ∨
          (w : ZFSet.{u}) ∈ E ∧
            ∃ S : M, (S : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∧ pair (S : ZFSet.{u}) w ∈ c)} := by
    refine Set.Definable.ofPred_forall (L := Language.set) ?_
    refine (definable_mem Set.univ _ _).ofPred_iff ?_
    rw [Set.ofPred_or]
    exact (Set.Definable.ofPred_exists ((definable_mem Set.univ _ _).inter
      (definable_mem Set.univ _ _))).union ((definable_mem_const hE _).inter
        (Set.Definable.ofPred_exists ((definable_mem Set.univ _ _).inter
          (hM.definable_pair_mem_const hcM _ _))))
  convert hdef using 1
  ext v
  have hsub : enumStep E c (v 1) ⊆ M := fun w hw ↦ by
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨S, hS, hwS⟩ := mem_sUnion.1 hw
      exact hM.mem_trans hwS (hM.mem_trans hS (v 1).prop)
    · exact hM.mem_trans (mem_sep.1 hw).1 hE
  simp only [Set.mem_ofPred_eq]
  rw [hM.coe_eq_iff_forall_mem (v 2) hsub]
  simp only [enumStep, mem_union, mem_sUnion, mem_sep, Subtype.exists, exists_prop,
    hM.exists_mem_and_iff_exists_mem (v 1).prop]

/-- A transitive model of ZF containing `E` and `c` is closed under the step of the
enumeration. -/
private theorem enumStep_mem {C : ZFSet.{u}} (hC : C ∈ M) : enumStep E c C ∈ M :=
  hM.union_mem (hM.sUnion_mem hC) (hM.sep_mem_of_definable
    (hM.definable_exists_mem hC (hM.definable_pair_mem_const hcM _ _)) hE)

/-- A transitive model of ZF containing `E` and `c` contains the sets they enumerate at its
elements. -/
private theorem enum_mem {y : ZFSet.{u}} (hy : y ∈ M) : enum E c y ∈ M :=
  hM.apply_mem_of_recursion enum_eq (definable_eq_enumStep hM hE hcM)
    (fun _ _ _ hC ↦ enumStep_mem hM hE hcM hC) hy

/-- In a transitive model of ZF containing `E` and `c`, the condition that `v j` is the value of
`c` at the set enumerated at `v i` is definable. -/
private theorem definable_pair_enum_mem {α : Type*} (i j : α) :
    (Set.univ : Set M).Definable Language.set
      {v : α → M | pair (enum E c (v i)) (v j : ZFSet.{u}) ∈ c} := by
  have hgraph := hM.definable_eq_apply_of_recursion enum_eq (definable_eq_enumStep hM hE hcM)
    (fun _ _ _ hC ↦ enumStep_mem hM hE hcM hC)
  have he : (Set.univ : Set M).Definable Language.set {w : α ⊕ Unit → M |
      (w (Sum.inr ()) : ZFSet.{u}) = enum E c (w (Sum.inl i))} := by
    simpa using hgraph.preimage_comp ![Sum.inl i, Sum.inr ()]
  convert Set.Definable.ofPred_exists (L := Language.set) (p := fun (v : α → M) (S : M) ↦
    (S : ZFSet.{u}) = enum E c (v i) ∧ pair (S : ZFSet.{u}) (v j) ∈ c)
    (he.inter (hM.definable_pair_mem_const hcM _ _)) using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨⟨_, enum_mem hM hE hcM (v i).prop⟩, rfl, h⟩, ?_⟩
  rintro ⟨S, hS, h⟩
  rwa [hS] at h

/-- In a transitive model of ZF containing `E` and `c`, the graph of `enumIndex` is
definable. -/
private theorem definable_eq_enumIndex :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = enumIndex M E c (v 0)} := by
  have hord {β : Type} (i : β) : (Set.univ : Set M).Definable Language.set
      {w : β → M | (w i : ZFSet.{u}) = (rank (w i : ZFSet.{u})).toZFSet} := by
    simpa using hM.definable_eq_toZFSet_rank.preimage_comp ![i, i]
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∀ t : M,
      (t : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ↔ ∃ a : M,
        ((a : ZFSet.{u}) = (rank (a : ZFSet.{u})).toZFSet ∧
          pair (enum E c a) (v 0 : ZFSet.{u}) ∈ c) ∧ (t : ZFSet.{u}) ∈ (a : ZFSet.{u})} :=
    Set.Definable.ofPred_forall (L := Language.set) ((definable_mem Set.univ _ _).ofPred_iff
      (Set.Definable.ofPred_exists (((hord _).inter
        (definable_pair_enum_mem hM hE hcM _ _)).inter (definable_mem Set.univ _ _))))
  convert hdef using 1
  ext v
  have hsub : enumIndex M E c (v 0) ⊆ M := fun t ht ↦ by
    obtain ⟨a, ha, hta⟩ := mem_sUnion.1 ht
    exact hM.mem_trans hta (mem_sep.1 ha).1
  simp only [Set.mem_ofPred_eq]
  rw [hM.coe_eq_iff_forall_mem (v 1) hsub]
  simp only [enumIndex, mem_sUnion, mem_sep, Subtype.exists, exists_prop, and_assoc]

variable (hc : ∀ S b, pair S b ∈ c → b ∈ E ∧ b ∉ S)
include hc

omit hE hcM in
/-- When `b` is the value of `c` at the sets enumerated before an ordinal `o` of `M`, the ordinal
indexing `b` is `o`. -/
private theorem enumIndex_eq {o : Ordinal.{u}} (ho : o < rank M) {b : ZFSet.{u}}
    (hb : pair (enum E c o.toZFSet) b ∈ c) : enumIndex M E c b = o.toZFSet := by
  ext t
  simp only [enumIndex, mem_sUnion, mem_sep]
  constructor
  · rintro ⟨a, ⟨-, ha, hab⟩, hta⟩
    rw [ha] at hab hta
    rwa [← eq_of_pair_enum_mem hc hab hb]
  · exact fun ht ↦ ⟨o.toZFSet, ⟨(hM.toZFSet_mem_iff o).2 ho, by rw [Ordinal.rank_toZFSet], hb⟩,
      ht⟩

omit hE hcM in
/-- A transitive model of ZF contains the ordinal indexing each set. -/
private theorem enumIndex_mem (b : ZFSet.{u}) : enumIndex M E c b ∈ M := by
  by_cases h : ∃ o < rank M, pair (enum E c o.toZFSet) b ∈ c
  · obtain ⟨o, ho, hb⟩ := h
    rw [enumIndex_eq hM hc ho hb]
    exact (hM.toZFSet_mem_iff o).2 ho
  · -- No ordinal of `M` indexes `b`, so the union defining its index is empty.
    convert hM.empty_mem
    refine (eq_empty _).2 fun t ht ↦ h ?_
    simp only [enumIndex, mem_sUnion, mem_sep] at ht
    obtain ⟨a, ⟨haM, ha, hab⟩, -⟩ := ht
    refine ⟨rank a, ?_, ha ▸ hab⟩
    rw [ha] at haM
    exact (hM.toZFSet_mem_iff _).1 haM

/-- **The enumeration exhausts `E`.** If `c` is defined at every subset of `E` that belongs to `M`
other than `E`, then `E` is the set enumerated at some ordinal of `M`. Otherwise the inverse of
the enumeration would map an element of `M`, a subset of `E`, onto all the ordinals of `M`. -/
private theorem exists_enum_toZFSet_eq
    (hcX : ∀ S ∈ M, S ⊆ E → S ≠ E → ∃ b, pair S b ∈ c) :
    ∃ o < rank M, enum E c o.toZFSet = E := by
  by_contra! h
  -- At each ordinal of `M`, the enumeration has not exhausted `E`, so `c` gives a new value.
  have hval (o : Ordinal.{u}) (ho : o < rank M) : ∃ b, pair (enum E c o.toZFSet) b ∈ c :=
    hcX _ (enum_mem hM hE hcM ((hM.toZFSet_mem_iff o).2 ho)) (enum_toZFSet_subset hc o) (h o ho)
  -- Replacement collects the indices of the elements of `E` into an element of `M` containing
  -- every ordinal of `M`.
  have hrange := hM.range_mem_of_definable (definable_eq_enumIndex hM hE hcM) hE
    fun b _ ↦ enumIndex_mem hM hc b
  have hsub : (rank M).toZFSet ⊆ range fun b : E ↦ enumIndex M E c b.val := fun t ht ↦ by
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.1 ht
    obtain ⟨b, hb⟩ := hval o ho
    exact mem_range.2 ⟨⟨b, (hc _ _ hb).1⟩, enumIndex_eq hM hc ho hb⟩
  have := (rank_mono hsub).trans_lt (rank_lt_of_mem hrange)
  rw [Ordinal.rank_toZFSet] at this
  exact this.false

end Model

/-! ### Selectors from injections into ordinals -/

/-- The selector of a family `F` by a function `f` with ordinal values: the elements `z` of the
union of `F` lying in a member `X` of `F` at whose elements `f` takes values no smaller than at
`z`. The quantifiers over elements and values range over `M`, which contains them when `M` is
transitive and contains `f`. -/
private noncomputable def leastSelector (M F f : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ F).sep fun z ↦ ∃ X ∈ F, z ∈ X ∧ ∀ z' : M, (z' : ZFSet.{u}) ∈ X → ∀ a a' : M,
    pair z (a : ZFSet.{u}) ∈ f → pair (z' : ZFSet.{u}) (a' : ZFSet.{u}) ∈ f →
      (a : ZFSet.{u}) ⊆ (a' : ZFSet.{u})

/-- Each nonempty member `X` of `F` contains an element of the selector: one at which `f` takes its
least value on `X`. -/
private theorem exists_mem_leastSelector {F f X : ZFSet.{u}} {o : Ordinal.{u}}
    (hf : IsFunc (⋃₀ F) o.toZFSet f) (hX : X ∈ F) (hne : X.Nonempty) :
    ∃ z ∈ X, z ∈ leastSelector M F f := by
  have hsub : X ⊆ ⋃₀ F := fun z hz ↦ mem_sUnion_of_mem hz hX
  obtain ⟨z, hz⟩ := hne
  obtain ⟨a₀, ⟨z₀, hz₀X, ha₀⟩, hmin⟩ := WellFounded.has_min wellFounded_lt
    {a : Ordinal.{u} | ∃ z ∈ X, pair z a.toZFSet ∈ f}
    (let ⟨a, _, ha⟩ := hf.exists_pair_toZFSet_mem (hsub hz); ⟨a, z, hz, ha⟩)
  refine ⟨z₀, hz₀X, mem_sep.2 ⟨hsub hz₀X, X, hX, hz₀X, fun z' hz' a a' h h' ↦ ?_⟩⟩
  obtain ⟨α', -, hα'⟩ := hf.exists_pair_toZFSet_mem (hsub hz')
  rw [hf.eq_of_pair_mem h ha₀, hf.eq_of_pair_mem h' hα']
  exact Ordinal.toZFSet_subset_toZFSet_iff.2 (not_lt.1 (hmin α' ⟨z', hz', hα'⟩))

/-! ### The well-ordering theorem -/

section WellOrdering

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- In a transitive model `M` of ZF satisfying Choice, an element `E` of `M` has a function
`c ∈ M` choosing, at each subset `S ∈ M` of `E` other than `E`, an element of `E` outside `S`. -/
private theorem exists_mem_choice (hC : M ⊨ set.choice) (hE : E ∈ M) :
    ∃ c ∈ M, (∀ S b, pair S b ∈ c → b ∈ E ∧ b ∉ S) ∧
      (∀ S b b', pair S b ∈ c → pair S b' ∈ c → b = b') ∧
      ∀ S ∈ M, S ⊆ E → S ≠ E → ∃ b, pair S b ∈ c := by
  -- The subsets in `M` of `E` other than `E`, and the relation between such a set and the
  -- elements of `E` outside it.
  set X := (M ∩ powerset E).sep fun S ↦ ∃ b ∈ E, b ∉ S
  set R := (prod X E).sep fun w ↦
    ∃ S b : M, w = pair (S : ZFSet.{u}) b ∧ (b : ZFSet.{u}) ∉ (S : ZFSet.{u})
  have hXM : X ∈ M := hM.sep_mem_of_definable
    (hM.definable_exists_mem hE (definable_mem _ _ _).compl) (hM.inter_powerset_mem hE)
  have hRM : R ∈ M := hM.sep_mem_of_definable
    (Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      (hM.definable_eq_pair _ _ _ _).inter (definable_mem _ _ _).compl) (hM.prod_mem hXM hE)
  have hmemR {S b : ZFSet.{u}} : pair S b ∈ R ↔ S ∈ X ∧ b ∈ E ∧ b ∉ S :=
    hM.pair_mem_sep_prod_iff (p := fun S b ↦ b ∉ S) hXM hE
  obtain ⟨c, hcM, hcf, hcR⟩ := hM.exists_mem_isFunc_subset hC hXM hE hRM fun S hS ↦ by
    obtain ⟨b, hb, hbS⟩ := (mem_sep.1 hS).2
    exact ⟨b, hb, hmemR.2 ⟨hS, hb, hbS⟩⟩
  refine ⟨c, hcM, fun S b h ↦ (hmemR.1 (hcR h)).2, fun S b b' ↦ hcf.eq_of_pair_mem,
    fun S hSM hSE hne ↦ ?_⟩
  have hS : S ∈ X := by
    refine mem_sep.2 ⟨mem_inter.2 ⟨hSM, mem_powerset.2 hSE⟩, ?_⟩
    by_contra! h
    exact hne (subset_antisymm hSE h)
  obtain ⟨b, -, hb⟩ := hcf.exists_mem hS
  exact ⟨b, hb⟩

/-- **The well-ordering theorem in a transitive model of ZFC.** Let `M` be a transitive model of
ZF satisfying the Axiom of Choice. Each element `E` of `M` injects into an ordinal of `M`, a von
Neumann ordinal smaller than the rank of `M`, by an injection whose graph belongs to `M`. -/
theorem IsTransitive.exists_mem_isInjFunc_toZFSet (hC : M ⊨ set.choice) (hE : E ∈ M) :
    ∃ o < rank M, ∃ f ∈ M, IsInjFunc E o.toZFSet f := by
  obtain ⟨c, hcM, hc, hcu, hcX⟩ := exists_mem_choice hM hC hE
  obtain ⟨o, ho, hoE⟩ := exists_enum_toZFSet_eq hM hE hcM hc hcX
  have hoM : o.toZFSet ∈ M := (hM.toZFSet_mem_iff o).2 ho
  -- The injection sends the value of `c` at the sets enumerated before `a` to `a`.
  set f := (prod E o.toZFSet).sep fun w ↦
    ∃ b a : M, w = pair (b : ZFSet.{u}) a ∧ pair (enum E c a) (b : ZFSet.{u}) ∈ c
  have hfM : f ∈ M := hM.sep_mem_of_definable
    (Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      (hM.definable_eq_pair _ _ _ _).inter (definable_pair_enum_mem hM hE hcM _ _))
    (hM.prod_mem hE hoM)
  have hmemf {b a : ZFSet.{u}} :
      pair b a ∈ f ↔ b ∈ E ∧ a ∈ o.toZFSet ∧ pair (enum E c a) b ∈ c :=
    hM.pair_mem_sep_prod_iff (p := fun b a ↦ pair (enum E c a) b ∈ c) hE hoM
  refine ⟨o, ho, f, hfM, isInjFunc_iff.2 ⟨isFunc_iff_forall_mem.2 ⟨sep_subset, fun b hb ↦ ?_, ?_⟩,
    ?_⟩⟩
  · -- Each element of `E` is enumerated before `o`, as the value of `c` at some stage.
    rw [← hoE] at hb
    obtain ⟨a, ha, hab⟩ := (mem_enum_toZFSet_iff hc).1 hb
    exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.2 ha,
      hmemf.2 ⟨hoE ▸ hb, Ordinal.toZFSet_mem_toZFSet_iff.2 ha, hab⟩⟩
  · -- It is enumerated at only one stage.
    intro b _ a ha a' ha' h h'
    obtain ⟨α, -, rfl⟩ := Ordinal.mem_toZFSet_iff.1 ha
    obtain ⟨α', -, rfl⟩ := Ordinal.mem_toZFSet_iff.1 ha'
    rw [eq_of_pair_enum_mem hc (hmemf.1 h).2.2 (hmemf.1 h').2.2]
  · -- At each stage `c` takes only one value.
    intro b b' a h h'
    exact hcu _ _ _ (hmemf.1 h).2.2 (hmemf.1 h').2.2

end WellOrdering

/-! ### Choice from well-orderings -/

section ChoiceOfWellOrdering

/-! The converse needs only Separation and Union in `M`. -/

variable (hM : M.IsTransitive)
  (hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)), M ⊨ set.separation φ)
  (hU : M ⊨ set.union)
include hM

include hsep hU in
/-- In a transitive set satisfying Separation and Union and containing `F` and `f`, the selector of
`F` by `f` is an element of the set. -/
private theorem leastSelector_mem {F f : ZFSet.{u}} (hF : F ∈ M) (hfM : f ∈ M) :
    leastSelector M F f ∈ M :=
  hM.sep_mem_of_definable_of_separation hsep
    (hM.definable_exists_mem hF <| (definable_mem _ _ _).inter <|
      Set.Definable.ofPred_forall <| (definable_mem _ _ _).ofPred_imp <|
        Set.Definable.ofPred_forall <| Set.Definable.ofPred_forall <|
          (hM.definable_pair_mem_const hfM _ _).ofPred_imp <|
            (hM.definable_pair_mem_const hfM _ _).ofPred_imp (hM.definable_subset _ _ _))
    (hM.sUnion_mem_of_union hsep hU hF)

/-- For a family `F` of pairwise disjoint sets, at an element `z` of the selector lying in a member
`X` of `F`, the value of `f` is at most its value at each element of `X`. -/
private theorem le_of_mem_leastSelector {F f X z z' : ZFSet.{u}} (hfM : f ∈ M)
    (hdisj : ∀ X ∈ F, ∀ Y ∈ F, (∃ z ∈ X, z ∈ Y) → X = Y) (hX : X ∈ F)
    (hz : z ∈ leastSelector M F f) (hzX : z ∈ X) (hz'X : z' ∈ X) {a a' : Ordinal.{u}}
    (ha : pair z a.toZFSet ∈ f) (ha' : pair z' a'.toZFSet ∈ f) : a ≤ a' := by
  obtain ⟨-, Y, hY, hzY, hmin⟩ := mem_sep.1 hz
  obtain rfl := hdisj X hX Y hY ⟨z, hzX, hzY⟩
  have hfa := hM.mem_trans ha hfM
  have hfa' := hM.mem_trans ha' hfM
  exact Ordinal.toZFSet_subset_toZFSet_iff.1 <| hmin ⟨z', hM.mem_of_pair_mem_left hfa'⟩ hz'X
    ⟨_, hM.mem_of_pair_mem_right hfa⟩ ⟨_, hM.mem_of_pair_mem_right hfa'⟩ ha ha'

include hsep in
/-- **Injections from injective relations.** In a transitive set `M` satisfying Separation, let
`R ∈ M` be a relation between a set `E` and a von Neumann ordinal `o`, that is a subset of
`E × o`, relating each element of `E` to some ordinal and each ordinal to at most one element of
`E`. Then `R` contains the graph of an injection of `E` into `o` belonging to `M`: the pairs
`⟨a, β⟩ ∈ R` at which `β` is the least ordinal related to `a`. -/
theorem IsTransitive.exists_mem_subset_isInjFunc {E R : ZFSet.{u}} {o : Ordinal.{u}} (hR : R ∈ M)
    (hRE : R ⊆ prod E o.toZFSet) (htot : ∀ a ∈ E, ∃ b, pair a b ∈ R)
    (hinj : ∀ a a' b, pair a b ∈ R → pair a' b ∈ R → a = a') :
    ∃ f ∈ M, f ⊆ R ∧ IsInjFunc E o.toZFSet f := by
  set f := R.sep fun w ↦ ∃ a b : M, w = pair (a : ZFSet.{u}) b ∧
    ∀ c : M, pair (a : ZFSet.{u}) c ∈ R → (b : ZFSet.{u}) ⊆ c
  have hfM : f ∈ M := hM.sep_mem_of_definable_of_separation hsep
    (Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      (hM.definable_eq_pair _ _ _ _).inter <| Set.Definable.ofPred_forall <|
        (hM.definable_pair_mem_const hR _ _).ofPred_imp (hM.definable_subset _ _ _)) hR
  have hmemf {a b : ZFSet.{u}} : pair a b ∈ f ↔ pair a b ∈ R ∧ ∀ c, pair a c ∈ R → b ⊆ c := by
    refine mem_sep.trans (and_congr_right fun h ↦ ⟨?_, fun hmin ↦ ?_⟩)
    · rintro ⟨a', b', he, hmin⟩ c hc
      obtain ⟨rfl, rfl⟩ := pair_inj.1 he
      exact hmin ⟨c, hM.mem_of_pair_mem_right (hM.mem_trans hc hR)⟩ hc
    · have habM := hM.mem_trans h hR
      exact ⟨⟨a, hM.mem_of_pair_mem_left habM⟩, ⟨b, hM.mem_of_pair_mem_right habM⟩, rfl,
        fun c hc ↦ hmin c hc⟩
  have hfR : f ⊆ R := sep_subset
  refine ⟨f, hfM, hfR, isInjFunc_iff.2 ⟨isFunc_iff_forall_mem.2 ⟨hfR.trans hRE,
    fun a ha ↦ ?_, fun a _ b _ b' _ h h' ↦ ?_⟩, fun a a' b h h' ↦ hinj a a' b (hfR h) (hfR h')⟩⟩
  · -- The least ordinal related to `a`.
    have hmemo {c : ZFSet.{u}} (hc : pair a c ∈ R) : ∃ γ < o, γ.toZFSet = c :=
      Ordinal.mem_toZFSet_iff.1 (pair_mem_prod.1 (hRE hc)).2
    obtain ⟨b, hb⟩ := htot a ha
    obtain ⟨β, -, rfl⟩ := hmemo hb
    obtain ⟨β, hβ, hmin⟩ := WellFounded.has_min wellFounded_lt
      {γ : Ordinal.{u} | pair a γ.toZFSet ∈ R} ⟨β, hb⟩
    refine ⟨_, (pair_mem_prod.1 (hRE hβ)).2, hmemf.2 ⟨hβ, fun c hc ↦ ?_⟩⟩
    obtain ⟨γ, -, rfl⟩ := hmemo hc
    exact Ordinal.toZFSet_subset_toZFSet_iff.2 (not_lt.1 (hmin γ hc))
  · -- Two least ordinals related to `a` are included in each other.
    exact subset_antisymm ((hmemf.1 h).2 b' (hfR h')) ((hmemf.1 h').2 b (hfR h))

include hsep hU in
/-- **Choice from well-orderings in a transitive set.** If each element of a transitive set `M`
satisfying Separation and Union injects into a von Neumann ordinal by an injection whose graph
belongs to `M`, then `M` satisfies the Axiom of Choice: from each member of a family of nonempty
pairwise disjoint sets, the injection on their union selects the element with the least value. -/
theorem IsTransitive.realize_choice_of_forall_exists_mem_isInjFunc
    (h : ∀ E ∈ M, ∃ o : Ordinal.{u}, ∃ f ∈ M, IsInjFunc E o.toZFSet f) : M ⊨ set.choice := by
  refine set.realize_choice.2 fun F hne hdisj ↦ ?_
  simp only [relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one] at hne hdisj ⊢
  obtain ⟨o, f, hfM, hf⟩ := h _ (hM.sUnion_mem_of_union hsep hU F.prop)
  have hdisj' : ∀ X ∈ (F : ZFSet.{u}), ∀ Y ∈ (F : ZFSet.{u}), (∃ z ∈ X, z ∈ Y) → X = Y :=
    fun X hX Y hY ⟨z, hzX, hzY⟩ ↦ Subtype.ext_iff.1 <| hdisj ⟨X, hM.mem_trans hX F.prop⟩
      ⟨Y, hM.mem_trans hY F.prop⟩ hX hY
        ⟨⟨z, hM.mem_trans hzX (hM.mem_trans hX F.prop)⟩, hzX, hzY⟩
  refine ⟨⟨_, leastSelector_mem hM hsep hU F.prop hfM⟩, fun X hX ↦ ?_⟩
  obtain ⟨y, hy⟩ := hne X hX
  obtain ⟨z₀, hz₀X, hz₀S⟩ := exists_mem_leastSelector hf.isFunc hX ⟨y, hy⟩
  refine ⟨⟨z₀, hM.mem_trans hz₀X X.prop⟩, ⟨hz₀S, hz₀X⟩, fun ⟨z', _⟩ ⟨hz'S, hz'X⟩ ↦ ?_⟩
  -- Two elements of the selector in `X` have the same value of `f`, so they are equal.
  have hsub : (X : ZFSet.{u}) ⊆ ⋃₀ (F : ZFSet.{u}) := fun z hz ↦ mem_sUnion_of_mem hz hX
  obtain ⟨a', -, ha'⟩ := hf.isFunc.exists_pair_toZFSet_mem (hsub hz'X)
  obtain ⟨a₀, -, ha₀⟩ := hf.isFunc.exists_pair_toZFSet_mem (hsub hz₀X)
  obtain rfl : a' = a₀ :=
    le_antisymm (le_of_mem_leastSelector hM hfM hdisj' hX hz'S hz'X hz₀X ha' ha₀)
      (le_of_mem_leastSelector hM hfM hdisj' hX hz₀S hz₀X hz'X ha₀ ha')
  exact Subtype.ext (hf.eq_of_pair_mem ha' ha₀)

end ChoiceOfWellOrdering

/-- **Choice in a transitive model of ZF.** A transitive model `M` of ZF satisfies the Axiom of
Choice exactly when each of its elements injects into an ordinal of `M` by an injection whose graph
belongs to `M`. -/
theorem IsTransitive.realize_choice_iff (hM : M.IsTransitive) [M ⊨ Theory.zf] :
    M ⊨ set.choice ↔ ∀ E ∈ M, ∃ o < rank M, ∃ f ∈ M, IsInjFunc E o.toZFSet f :=
  ⟨fun hC _ hE ↦ hM.exists_mem_isInjFunc_toZFSet hC hE,
    fun h ↦ hM.realize_choice_of_forall_exists_mem_isInjFunc
      (fun _ φ ↦ set.realize_separation_of_model_zf φ)
      (Theory.realize_sentence_of_mem Theory.zf (by simp)) fun E hE ↦
        let ⟨o, _, hf⟩ := h E hE; ⟨o, hf⟩⟩

end ZFSet
