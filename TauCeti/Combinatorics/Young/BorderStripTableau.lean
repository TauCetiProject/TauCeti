/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Basic

import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.StandardTableau.Skew.Chain

/-!
# Border-strip tableaux and skew characters

For a list `a = (a₀, …, a_(k-1))` of natural numbers, a **border-strip tableau** of skew shape
`outer / inner` and type `a` is a chain of Young diagrams
`inner = κ₀ ≤ κ₁ ≤ ⋯ ≤ κ_k = outer` in which `κ_(i+1) / κ_i` is a rim hook with `a_i` cells. Its
height is the sum of the heights of its rim hooks, and the **skew character**

`χ^(outer / inner)(a) = ∑_T (-1) ^ ht(T)`

is the signed count of the border-strip tableaux of type `a`. These are the coefficients of the
iterated Murnaghan–Nakayama rule: they expand `s_μ p_a` in Schur polynomials, and for `μ = ∅` they
are the values of the irreducible characters of the symmetric groups.

Rim hooks are nonempty, so there are no border-strip tableaux of a type containing `0`.

## Main definitions

* `TauCeti.BorderStripTableau`: border-strip tableaux of a skew shape and a type.
* `TauCeti.BorderStripTableau.height`: the sum of the heights of the rim hooks.
* `TauCeti.BorderStripTableau.consEquiv`: a border-strip tableau of type `x :: a` is a first rim
  hook with `x` cells followed by a border-strip tableau of type `a`.
* `TauCeti.BorderStripTableau.saturatedChainEquiv`: border-strip tableaux of type `(1, …, 1)` are
  saturated chains in Young's lattice.
* `TauCeti.skewCharacter`: the signed count of border-strip tableaux.

## Main statements

* `TauCeti.skewCharacter_cons`: the recursion on the first rim hook.
* `TauCeti.skewCharacter_replicate_one`: at the type `(1, …, 1)` the skew character is the number of
  standard tableaux of the skew shape.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Sections 3 and 7.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Section 7.17.
-/

public section

open Finset

namespace TauCeti

open YoungDiagram (ofPartition card_ofPartition)

/-- A **border-strip tableau** of skew shape `outer / inner` and type `a`: a chain of Young diagrams
from `inner` to `outer` whose `i`-th step adds a rim hook with `a[i]` cells. -/
@[ext]
structure BorderStripTableau (inner outer : YoungDiagram) (a : List ℕ) where
  /-- The diagrams of the chain. -/
  diagram : Fin (a.length + 1) → YoungDiagram
  /-- The chain starts at the inner diagram. -/
  diagram_zero : diagram 0 = inner
  /-- The chain ends at the outer diagram. -/
  diagram_last : diagram (Fin.last _) = outer
  /-- Step `i` adds a rim hook with `a[i]` cells. -/
  removesHook (i : Fin a.length) : (diagram i.succ).RemovesHook a[i] (diagram i.castSucc)

namespace BorderStripTableau

variable {inner outer κ : YoungDiagram} {a : List ℕ} {x : ℕ}

attribute [simp] diagram_zero diagram_last

/-- The diagrams of a border-strip tableau grow along the chain. -/
theorem monotone_diagram (T : BorderStripTableau inner outer a) : Monotone T.diagram :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ (T.removesHook i).isRimHook.le

/-- Every diagram of a border-strip tableau contains the inner diagram. -/
theorem le_diagram (T : BorderStripTableau inner outer a) (i : Fin (a.length + 1)) :
    inner ≤ T.diagram i :=
  T.diagram_zero.symm.trans_le (T.monotone_diagram (Fin.zero_le i))

/-- Every diagram of a border-strip tableau is contained in the outer diagram. -/
theorem diagram_le (T : BorderStripTableau inner outer a) (i : Fin (a.length + 1)) :
    T.diagram i ≤ outer :=
  (T.monotone_diagram (Fin.le_last i)).trans_eq T.diagram_last

/-- The shape of a border-strip tableau is a skew shape. -/
theorem inner_le_outer (T : BorderStripTableau inner outer a) : inner ≤ outer :=
  (T.le_diagram 0).trans (T.diagram_le 0)

/-- A border-strip tableau has only positive parts in its type, rim hooks being nonempty. -/
theorem pos_of_mem (T : BorderStripTableau inner outer a) (hx : x ∈ a) : 0 < x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact Nat.pos_of_ne_zero fun h ↦ YoungDiagram.not_removesHook_zero (h ▸ T.removesHook ⟨i, hi⟩)

/-- Border-strip tableaux of a given shape and type are finite in number. -/
instance : Finite (BorderStripTableau inner outer a) :=
  have := (YoungDiagram.finite_Iic outer).to_subtype
  Finite.of_injective
    (fun T i ↦ (⟨T.diagram i, T.diagram_le i⟩ : Set.Iic outer)) fun _ _ h ↦
      BorderStripTableau.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

noncomputable instance : Fintype (BorderStripTableau inner outer a) := Fintype.ofFinite _

/-- The **height** of a border-strip tableau: the sum of the heights of its rim hooks. -/
def height (T : BorderStripTableau inner outer a) : ℕ :=
  ∑ i : Fin a.length, (T.diagram i.succ).rimHookHeight (T.diagram i.castSucc)

theorem height_def (T : BorderStripTableau inner outer a) :
    T.height = ∑ i : Fin a.length, (T.diagram i.succ).rimHookHeight (T.diagram i.castSucc) :=
  (rfl)

/-! ### Tableaux of empty type -/

/-- There is a border-strip tableau of empty type only when the two diagrams agree. -/
theorem inner_eq_outer (T : BorderStripTableau inner outer []) : inner = outer :=
  T.diagram_zero.symm.trans T.diagram_last

instance : Subsingleton (BorderStripTableau inner outer []) where
  allEq T U := BorderStripTableau.ext <| funext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [T.diagram_zero, U.diagram_zero]

/-- The border-strip tableau of empty type: the chain consisting of one diagram. -/
def nil (inner : YoungDiagram) : BorderStripTableau inner inner [] where
  diagram _ := inner
  diagram_zero := rfl
  diagram_last := rfl
  removesHook i := i.elim0

@[simp]
theorem diagram_nil (inner : YoungDiagram) (i : Fin (([] : List ℕ).length + 1)) :
    (nil inner).diagram i = inner :=
  (rfl)

@[simp]
theorem height_eq_zero_of_nil (T : BorderStripTableau inner outer []) : T.height = 0 := by
  rw [height_def]
  -- `[].length` is `0` by definition.
  exact Fin.sum_univ_zero _

/-! ### Adding a first rim hook -/

/-- Put a first rim hook `κ / inner` in front of a border-strip tableau of shape `outer / κ`. -/
def cons (hκ : κ.RemovesHook x inner)
    (T : BorderStripTableau κ outer a) : BorderStripTableau inner outer (x :: a) where
  diagram := Fin.cons inner T.diagram
  diagram_zero := rfl
  diagram_last := T.diagram_last
  removesHook := Fin.cases (by simpa using hκ) T.removesHook

@[simp]
theorem diagram_cons_succ (hκ : κ.RemovesHook x inner)
    (T : BorderStripTableau κ outer a) (i : Fin (a.length + 1)) :
    (cons hκ T).diagram i.succ = T.diagram i :=
  (rfl)

@[simp]
theorem height_cons (hκ : κ.RemovesHook x inner)
    (T : BorderStripTableau κ outer a) :
    (cons hκ T).height = κ.rimHookHeight inner + T.height := by
  rw [height_def, height_def]
  -- `(x :: a).length` is `a.length + 1` by definition.
  refine (Fin.sum_univ_succ (n := a.length) _).trans ?_
  simp only [Fin.castSucc_zero, ← Fin.succ_castSucc, diagram_cons_succ, diagram_zero]

/-- Remove the first rim hook of a border-strip tableau. -/
private def tail (T : BorderStripTableau inner outer (x :: a)) :
    BorderStripTableau (T.diagram (Fin.succ 0)) outer a where
  diagram i := T.diagram i.succ
  diagram_zero := rfl
  diagram_last := T.diagram_last
  removesHook i := T.removesHook i.succ

/-- **Border-strip tableaux by their first rim hook**: a border-strip tableau of type `x :: a` is a
rim hook `κ / inner` with `x` cells followed by a border-strip tableau of shape `outer / κ` and
type `a`. -/
noncomputable def consEquiv (inner outer : YoungDiagram) (x : ℕ) (a : List ℕ) :
    (Σ κ : {κ : YoungDiagram // κ.RemovesHook x inner},
      BorderStripTableau κ.val outer a) ≃ BorderStripTableau inner outer (x :: a) :=
  Equiv.ofBijective (fun T ↦ cons T.1.property T.2) <| by
    refine ⟨?_, fun T ↦ ?_⟩
    · rintro ⟨⟨κ, hκ⟩, T⟩ ⟨⟨κ', hκ'⟩, T'⟩ h
      have hd (i : Fin (a.length + 1)) : T.diagram i = T'.diagram i := by
        simpa only [diagram_cons_succ] using
          congrArg (fun U : BorderStripTableau inner outer (x :: a) ↦ U.diagram i.succ) h
      obtain rfl : κ = κ' := T.diagram_zero.symm.trans ((hd 0).trans T'.diagram_zero)
      rw [BorderStripTableau.ext (funext hd)]
    · have h₀ : T.diagram (Fin.castSucc 0) = inner := T.diagram_zero
      refine ⟨⟨⟨_, h₀ ▸ T.removesHook 0⟩, T.tail⟩, ?_⟩
      exact BorderStripTableau.ext (funext (Fin.cases T.diagram_zero.symm fun _ ↦ rfl))

@[simp]
theorem consEquiv_apply
    (T : Σ κ : {κ : YoungDiagram // κ.RemovesHook x inner}, BorderStripTableau κ.val outer a) :
    consEquiv inner outer x a T = cons T.1.property T.2 :=
  (rfl)

/-- The chain left after taking off the first rim hook consists of the diagrams after the first. -/
@[simp]
theorem diagram_consEquiv_symm_apply_snd (T : BorderStripTableau inner outer (x :: a))
    (i : Fin (a.length + 1)) :
    ((consEquiv inner outer x a).symm T).2.diagram i = T.diagram i.succ := by
  conv_rhs => rw [← (consEquiv inner outer x a).apply_symm_apply T]
  rw [consEquiv_apply, diagram_cons_succ]

/-- The first rim hook of a border-strip tableau ends at the second diagram of the chain. -/
@[simp]
theorem coe_consEquiv_symm_apply_fst (T : BorderStripTableau inner outer (x :: a)) :
    ((consEquiv inner outer x a).symm T).1.val = T.diagram (Fin.succ 0) := by
  rw [← diagram_consEquiv_symm_apply_snd, diagram_zero]

/-- The number of cells of the skew shape of a border-strip tableau is the sum of its type. -/
theorem card_eq (T : BorderStripTableau inner outer a) :
    outer.card = inner.card + a.sum := by
  induction a generalizing inner with
  | nil => simp [T.inner_eq_outer]
  | cons x a ih =>
    obtain ⟨⟨⟨κ, hκ⟩, T⟩, rfl⟩ := (consEquiv inner outer x a).surjective T
    rw [ih T, hκ.card_eq, List.sum_cons, Nat.add_assoc]

/-! ### Rim hooks with one cell -/

/-- **Border-strip tableaux of type `(1, …, 1)` are saturated chains** in Young's lattice. -/
def saturatedChainEquiv (inner outer : YoungDiagram) (n : ℕ) :
    BorderStripTableau inner outer (List.replicate n 1) ≃
      {κ : Fin (n + 1) → YoungDiagram //
        κ 0 = inner ∧ κ (Fin.last _) = outer ∧ ∀ i : Fin n, κ i.castSucc ⋖ κ i.succ} where
  toFun T := ⟨fun i ↦ T.diagram (i.cast (by simp)), T.diagram_zero,
    (congrArg T.diagram (Fin.ext (by simp))).trans T.diagram_last, fun i ↦
    YoungDiagram.removesHook_one_iff_covBy.mp (by simpa using T.removesHook (i.cast (by simp)))⟩
  invFun κ :=
    { diagram := fun i ↦ κ.val (i.cast (by simp))
      diagram_zero := κ.property.1
      diagram_last := (congrArg κ.val (Fin.ext (by simp))).trans κ.property.2.1
      removesHook := fun i ↦ by
        simpa using YoungDiagram.removesHook_one_iff_covBy.mpr
          (κ.property.2.2 (i.cast (by simp))) }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_saturatedChainEquiv_apply {n : ℕ}
    (T : BorderStripTableau inner outer (List.replicate n 1)) (i : Fin (n + 1)) :
    (saturatedChainEquiv inner outer n T : Fin (n + 1) → YoungDiagram) i =
      T.diagram (i.cast (by simp)) :=
  (rfl)

@[simp]
theorem diagram_saturatedChainEquiv_symm_apply {n : ℕ} (κ)
    (i : Fin ((List.replicate n 1).length + 1)) :
    ((saturatedChainEquiv inner outer n).symm κ).diagram i = κ.val (i.cast (by simp)) :=
  (rfl)

/-- Rim hooks with one cell have height `0`, so a border-strip tableau of type `(1, …, 1)` has
height `0`. -/
@[simp]
theorem height_eq_zero_of_replicate_one {n : ℕ}
    (T : BorderStripTableau inner outer (List.replicate n 1)) : T.height = 0 := by
  refine sum_eq_zero fun i _ ↦ ?_
  have h₁ := (T.removesHook i).isRimHook.card_add_rimHookHeight_lt
  have h₂ := (T.removesHook i).card_eq
  simp only [Fin.getElem_fin, List.getElem_replicate] at h₂
  omega

end BorderStripTableau

/-! ### The skew characters -/

variable (inner outer : YoungDiagram)

/-- The **skew character** `χ^(outer / inner)(a)`: the signed count `∑_T (-1) ^ ht(T)` of the
border-strip tableaux of shape `outer / inner` and type `a`. -/
noncomputable def skewCharacter (a : List ℕ) : ℤ :=
  ∑ T : BorderStripTableau inner outer a, (-1) ^ T.height

theorem skewCharacter_def (a : List ℕ) :
    skewCharacter inner outer a = ∑ T : BorderStripTableau inner outer a, (-1) ^ T.height :=
  (rfl)

variable {inner outer}

/-- A skew character is zero unless the size of the shape is the sum of the type. -/
theorem skewCharacter_eq_zero_of_card_ne {a : List ℕ} (h : outer.card ≠ inner.card + a.sum) :
    skewCharacter inner outer a = 0 :=
  have : IsEmpty (BorderStripTableau inner outer a) := ⟨fun T ↦ h T.card_eq⟩
  Fintype.sum_empty _

/-- A skew character is zero unless the inner diagram is contained in the outer one. -/
theorem skewCharacter_eq_zero_of_not_le {a : List ℕ} (h : ¬ inner ≤ outer) :
    skewCharacter inner outer a = 0 :=
  have : IsEmpty (BorderStripTableau inner outer a) := ⟨fun T ↦ h T.inner_le_outer⟩
  Fintype.sum_empty _

/-- A skew character is zero at a type with a zero part, rim hooks being nonempty. -/
theorem skewCharacter_eq_zero_of_zero_mem {a : List ℕ} (h : 0 ∈ a) :
    skewCharacter inner outer a = 0 :=
  have : IsEmpty (BorderStripTableau inner outer a) := ⟨fun T ↦ (T.pos_of_mem h).false⟩
  Fintype.sum_empty _

variable (inner outer)

open scoped Classical in
/-- At the empty type the skew character is `1` for the empty skew shape and `0` for the others. -/
@[simp]
theorem skewCharacter_nil : skewCharacter inner outer [] = if inner = outer then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [skewCharacter_def, Fintype.sum_subsingleton _ (BorderStripTableau.nil inner)]
  · have : IsEmpty (BorderStripTableau inner outer []) := ⟨fun T ↦ h T.inner_eq_outer⟩
    exact Fintype.sum_empty _

open scoped Classical in
/-- **The recursion on the first rim hook**: the skew character at `x :: a` is the signed sum, over
the rim hooks `κ / inner` with `x` cells, of the skew characters of `outer / κ` at `a`. -/
theorem skewCharacter_cons (x : ℕ) (a : List ℕ) :
    skewCharacter inner outer (x :: a) =
      ∑ κ : (inner.card + x).Partition with (ofPartition κ).IsRimHook inner,
        (-1) ^ (ofPartition κ).rimHookHeight inner * skewCharacter (ofPartition κ) outer a := by
  let e : {κ : (inner.card + x).Partition // (ofPartition κ).IsRimHook inner} ≃
      {κ : YoungDiagram // κ.RemovesHook x inner} :=
    { toFun := fun κ ↦ ⟨ofPartition κ.val, κ.property, card_ofPartition κ.val⟩
      invFun := fun κ ↦ ⟨κ.val.toPartition κ.property.card_eq, by simpa using κ.property.isRimHook⟩
      left_inv := fun κ ↦ by simp
      right_inv := fun κ ↦ by simp }
  have he (κ) : (e κ).val = ofPartition κ.val := rfl
  have := Fintype.ofEquiv _ e
  rw [skewCharacter_def, ← (BorderStripTableau.consEquiv inner outer x a).sum_comp,
    Fintype.sum_sigma, ← e.sum_comp, ← sum_subtype_eq_sum_filter, subtype_univ]
  refine sum_congr rfl fun κ _ ↦ ?_
  simp only [BorderStripTableau.consEquiv_apply, BorderStripTableau.height_cons, pow_add,
    ← mul_sum, ← skewCharacter_def, he]

open scoped Classical in
/-- The skew character at a type with one part is the sign of the shape if this is a rim hook with
that number of cells, and `0` otherwise. -/
theorem skewCharacter_singleton (x : ℕ) :
    skewCharacter inner outer [x] =
      if outer.RemovesHook x inner then
        (-1) ^ outer.rimHookHeight inner else 0 := by
  rw [skewCharacter_cons]
  split_ifs with h
  · rw [sum_eq_single (outer.toPartition h.card_eq)]
    · simp
    · intro κ _ hκ
      rw [skewCharacter_nil, ite_eq_right, mul_zero]
      rintro rfl
      exact hκ (by simp)
    · simp [h.isRimHook]
  · refine sum_eq_zero fun κ hκ ↦ ?_
    rw [skewCharacter_nil, ite_eq_right, mul_zero]
    rintro rfl
    exact h ⟨(mem_filter.mp hκ).2, card_ofPartition κ⟩

/-- **The skew character at the type `(1, …, 1)`** is the number of standard tableaux of the skew
shape. -/
theorem skewCharacter_replicate_one :
    skewCharacter inner outer (List.replicate (outer.card - inner.card) 1) =
      Fintype.card (SkewStandardYoungTableau inner outer) := by
  simp only [skewCharacter_def, BorderStripTableau.height_eq_zero_of_replicate_one, pow_zero,
    sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_inj]
  exact Fintype.card_congr ((BorderStripTableau.saturatedChainEquiv inner outer _).trans
    (SkewStandardYoungTableau.chainEquiv inner outer).symm)

end TauCeti
