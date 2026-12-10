/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.GroupTheory.Coxeter.Graph

/-!
# The bipartite Coxeter element

Let `cs` be a Coxeter system with Coxeter matrix `M` on a finite index type `B`. Two simple
reflections commute when their entry of `M` is `2`, that is, when their indices are not adjacent in
the Coxeter graph `M.graph`. Suppose that the Coxeter graph is coloured by `Bool`, as every forest
can be, and in particular every finite Dynkin diagram. Then the simple reflections of one colour
pairwise commute, so their product `CoxeterSystem.colorClassProd` does not depend on the order of
its factors, and it is an involution. The product

`c = (∏ of the simple reflections coloured true) * (∏ of the simple reflections coloured false)`

is the **bipartite Coxeter element** `CoxeterSystem.bipartiteCoxeterElement`: it is the product of
every simple reflection exactly once, in an order in which one colour class precedes the other.
Every such word spells it, whatever the order of the letters within each class.

Exchanging the two colours replaces `c` by its inverse, which is conjugate to `c`. When the
Coxeter graph is connected, a colouring by `Bool` is unique up to exchanging the colours
(`SimpleGraph.Coloring.eq_or_eq_recolorOfEquiv_boolNot`), so the bipartite Coxeter element is
determined by the Coxeter system up to inversion, and in particular up to conjugacy.

A diagram automorphism `e` of `M` (`CoxeterSystem.diagramAut`) is an automorphism of the Coxeter
graph (`CoxeterMatrix.graphIso`), so it carries the bipartite Coxeter element of a colouring to that
of the colouring transported along `e`. Hence a colour-preserving diagram automorphism fixes the
bipartite Coxeter element, and a colour-exchanging one, which carries each colour class onto the
other, inverts it: it turns each word listing one colour class and then the other into a word
listing the classes in the opposite order. On a connected Coxeter graph every diagram automorphism
does one of the two (`SimpleGraph.Coloring.forall_apply_eq_or_forall_apply_eq_not`); on a
disconnected one it may preserve the colours on some components and exchange them on others.

The bipartite Coxeter element is the standard choice of Coxeter element in the study of the
eigenvalues of Coxeter elements of finite reflection groups, because it is a product of two
involutions.

## Main definitions

* `CoxeterSystem.colorClassProd`: the product of the simple reflections of one colour class.
* `CoxeterSystem.bipartiteCoxeterElement`: the product of the simple reflections coloured `true`,
  followed by those coloured `false`.

## Main results

* `CoxeterSystem.pairwise_commute_simple_colorClass`: the simple reflections of one colour class
  pairwise commute, by `CoxeterSystem.commute_simple_of_not_adj`.
* `CoxeterSystem.colorClassProd_mul_self`: the product over a colour class is an involution.
* `CoxeterSystem.wordProd_eq_colorClassProd`: every word listing a colour class once spells its
  product.
* `CoxeterSystem.wordProd_append_eq_bipartiteCoxeterElement` and
  `CoxeterSystem.exists_wordProd_eq_bipartiteCoxeterElement`: the bipartite Coxeter element is the
  product of every simple reflection exactly once, one colour class first.
* `CoxeterSystem.bipartiteCoxeterElement_recolorOfEquiv_boolNot` and
  `CoxeterSystem.isConj_bipartiteCoxeterElement_inv`: exchanging the colours inverts the bipartite
  Coxeter element, and the inverse is conjugate to it.
* `CoxeterSystem.isConj_bipartiteCoxeterElement`: on a connected Coxeter graph, the bipartite
  Coxeter elements of any two colourings are conjugate.
* `CoxeterSystem.diagramAut_colorClassProd`, `CoxeterSystem.diagramAut_bipartiteCoxeterElement`: a
  diagram automorphism carries the colour-class products and the bipartite Coxeter element of a
  colouring to those of the colouring transported along it.
* `CoxeterSystem.diagramAut_bipartiteCoxeterElement_of_forall_eq` and
  `CoxeterSystem.diagramAut_bipartiteCoxeterElement_of_forall_eq_not`: a colour-preserving diagram
  automorphism fixes the bipartite Coxeter element, and a colour-exchanging one inverts it.
* `CoxeterSystem.diagramAut_bipartiteCoxeterElement_eq_or_eq_inv`: on a connected Coxeter graph,
  every diagram automorphism fixes or inverts the bipartite Coxeter element.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. V, §6.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  §§ 3.16–3.17.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

variable (c : M.graph.Coloring Bool)

/-- The simple reflections of one colour class pairwise commute. -/
theorem pairwise_commute_simple_colorClass (x : Bool) :
    ({i | c i = x} : Set B).Pairwise fun i i' ↦ Commute (cs.simple i) (cs.simple i') :=
  fun _ hi _ hi' _ ↦ cs.commute_simple_of_not_adj fun h ↦ c.valid h (hi.trans hi'.symm)

variable [Fintype B]

/-- The product of the simple reflections whose indices have colour `x`. The factors pairwise
commute, so the product does not depend on their order. -/
noncomputable def colorClassProd (x : Bool) : W :=
  (Finset.univ.filter fun i ↦ c i = x).noncommProd cs.simple
    ((cs.pairwise_commute_simple_colorClass c x).mono fun _ hi ↦ (Finset.mem_filter.mp hi).2)

/-- The product over a colour class is the noncommutative product of the simple reflections over
the indices of that colour. -/
theorem colorClassProd_def (x : Bool) :
    cs.colorClassProd c x = (Finset.univ.filter fun i ↦ c i = x).noncommProd cs.simple
      ((cs.pairwise_commute_simple_colorClass c x).mono fun _ hi ↦ (Finset.mem_filter.mp hi).2) :=
  (rfl)

/-- Every word listing the indices of colour `x` once each, in any order, spells the product of
the corresponding simple reflections. -/
theorem wordProd_eq_colorClassProd {x : Bool} {l : List B} (hl : l.Nodup)
    (hmem : ∀ i, i ∈ l ↔ c i = x) : cs.wordProd l = cs.colorClassProd c x := by
  classical
  have hs : (Finset.univ.filter fun i ↦ c i = x) = l.toFinset := by
    ext i
    simp [hmem]
  rw [colorClassProd]
  exact ((Finset.noncommProd_congr hs (fun _ _ ↦ rfl) _).trans
    (Finset.noncommProd_toFinset _ _ _ hl)).symm

/-- The product of the simple reflections of a colour class is an involution. -/
@[simp]
theorem colorClassProd_mul_self (x : Bool) :
    cs.colorClassProd c x * cs.colorClassProd c x = 1 := by
  rw [colorClassProd, ← Finset.noncommProd_mul_distrib, Finset.noncommProd_eq_pow_card _
    (cs.simple * cs.simple) _ 1 (fun i _ ↦ cs.simple_mul_simple_self i), one_pow]
  exact (cs.pairwise_commute_simple_colorClass c x).mono fun _ hi ↦ (Finset.mem_filter.mp hi).2

/-- The product of the simple reflections of a colour class is its own inverse. -/
@[simp]
theorem colorClassProd_inv (x : Bool) : (cs.colorClassProd c x)⁻¹ = cs.colorClassProd c x :=
  inv_eq_of_mul_eq_one_right (cs.colorClassProd_mul_self c x)

/-- Exchanging the two colours exchanges the two colour-class products. -/
theorem colorClassProd_recolorOfEquiv_boolNot (x : Bool) :
    cs.colorClassProd (M.graph.recolorOfEquiv Equiv.boolNot c) x = cs.colorClassProd c !x := by
  rw [colorClassProd, colorClassProd]
  refine Finset.noncommProd_congr ?_ (fun _ _ ↦ rfl) _
  ext i
  simp [Bool.not_eq_eq_eq_not]

/-- The **bipartite Coxeter element** of a colouring of the Coxeter graph by `Bool`: the product
of the simple reflections coloured `true`, followed by the product of those coloured `false`. It
is the product of every simple reflection exactly once
(`CoxeterSystem.exists_wordProd_eq_bipartiteCoxeterElement`). -/
noncomputable def bipartiteCoxeterElement : W :=
  cs.colorClassProd c true * cs.colorClassProd c false

/-- The bipartite Coxeter element is the product over the colour class `true`, followed by the
product over the colour class `false`. -/
theorem bipartiteCoxeterElement_def :
    cs.bipartiteCoxeterElement c = cs.colorClassProd c true * cs.colorClassProd c false :=
  (rfl)

/-- The inverse bipartite Coxeter element has the two colour classes in reverse order. -/
theorem bipartiteCoxeterElement_inv :
    (cs.bipartiteCoxeterElement c)⁻¹ = cs.colorClassProd c false * cs.colorClassProd c true := by
  simp only [bipartiteCoxeterElement_def, mul_inv_rev, colorClassProd_inv]

/-- The first colour-class product cancels the leading factor of the Coxeter element. -/
theorem colorClassProd_true_mul_bipartiteCoxeterElement :
    cs.colorClassProd c true * cs.bipartiteCoxeterElement c = cs.colorClassProd c false := by
  rw [bipartiteCoxeterElement_def, ← mul_assoc, colorClassProd_mul_self, one_mul]

/-- The second colour-class product cancels the leading factor of the inverse Coxeter element. -/
theorem colorClassProd_false_mul_bipartiteCoxeterElement_inv :
    cs.colorClassProd c false * (cs.bipartiteCoxeterElement c)⁻¹ = cs.colorClassProd c true := by
  rw [bipartiteCoxeterElement_inv, ← mul_assoc, colorClassProd_mul_self, one_mul]

/-- The first colour-class product cancels the trailing factor of the inverse Coxeter element. -/
theorem bipartiteCoxeterElement_inv_mul_colorClassProd_true :
    (cs.bipartiteCoxeterElement c)⁻¹ * cs.colorClassProd c true = cs.colorClassProd c false := by
  rw [bipartiteCoxeterElement_inv, mul_assoc, colorClassProd_mul_self, mul_one]

/-- Every word listing first the indices coloured `true` and then those coloured `false`, each
once and in any order within its colour class, spells the bipartite Coxeter element. -/
theorem wordProd_append_eq_bipartiteCoxeterElement {l₁ l₂ : List B} (hl₁ : l₁.Nodup)
    (hmem₁ : ∀ i, i ∈ l₁ ↔ c i = true) (hl₂ : l₂.Nodup) (hmem₂ : ∀ i, i ∈ l₂ ↔ c i = false) :
    cs.wordProd (l₁ ++ l₂) = cs.bipartiteCoxeterElement c := by
  rw [wordProd_append, cs.wordProd_eq_colorClassProd c hl₁ hmem₁,
    cs.wordProd_eq_colorClassProd c hl₂ hmem₂, bipartiteCoxeterElement]

/-- **The bipartite Coxeter element is a Coxeter element**: it is spelled by a word containing
every index exactly once, in which the indices coloured `true` precede those coloured `false`. -/
theorem exists_wordProd_eq_bipartiteCoxeterElement :
    ∃ l₁ l₂ : List B, (∀ i ∈ l₁, c i = true) ∧ (∀ i ∈ l₂, c i = false) ∧
      (l₁ ++ l₂).Nodup ∧ (∀ i, i ∈ l₁ ++ l₂) ∧
      cs.wordProd (l₁ ++ l₂) = cs.bipartiteCoxeterElement c := by
  let s : Bool → Finset B := fun x ↦ Finset.univ.filter fun i ↦ c i = x
  have hmem (x : Bool) (i : B) : i ∈ (s x).toList ↔ c i = x := by simp [s]
  refine ⟨(s true).toList, (s false).toList, fun i hi ↦ (hmem true i).mp hi,
    fun i hi ↦ (hmem false i).mp hi, ?_, fun i ↦ ?_,
    cs.wordProd_append_eq_bipartiteCoxeterElement c (Finset.nodup_toList _) (hmem true)
      (Finset.nodup_toList _) (hmem false)⟩
  · refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro i hi i' hi' hii'
    rw [hmem] at hi hi'
    simp [← hii', hi] at hi'
  · rw [List.mem_append, hmem, hmem]
    cases c i <;> simp

/-- Each colour-class product semiconjugates the bipartite Coxeter element to its inverse. -/
theorem semiconjBy_colorClassProd_bipartiteCoxeterElement (x : Bool) :
    SemiconjBy (cs.colorClassProd c x) (cs.bipartiteCoxeterElement c)
      (cs.bipartiteCoxeterElement c)⁻¹ := by
  cases x
  · have h : SemiconjBy (cs.colorClassProd c false) (cs.bipartiteCoxeterElement c)⁻¹
        (cs.bipartiteCoxeterElement c) := by
      rw [SemiconjBy, colorClassProd_false_mul_bipartiteCoxeterElement_inv,
        bipartiteCoxeterElement_def, mul_assoc, colorClassProd_mul_self, mul_one]
    simpa only [inv_inv] using h.inv_right
  · rw [SemiconjBy, colorClassProd_true_mul_bipartiteCoxeterElement,
      bipartiteCoxeterElement_inv_mul_colorClassProd_true]

/-- **Exchanging the colours inverts the bipartite Coxeter element.** -/
theorem bipartiteCoxeterElement_recolorOfEquiv_boolNot :
    cs.bipartiteCoxeterElement (M.graph.recolorOfEquiv Equiv.boolNot c) =
      (cs.bipartiteCoxeterElement c)⁻¹ := by
  simp only [bipartiteCoxeterElement_def cs (M.graph.recolorOfEquiv Equiv.boolNot c),
    colorClassProd_recolorOfEquiv_boolNot, bipartiteCoxeterElement_inv,
    Bool.not_true, Bool.not_false]

/-- Exchanging the colours preserves the order of the bipartite Coxeter element. -/
theorem orderOf_bipartiteCoxeterElement_recolorOfEquiv_boolNot :
    orderOf (cs.bipartiteCoxeterElement (M.graph.recolorOfEquiv Equiv.boolNot c)) =
      orderOf (cs.bipartiteCoxeterElement c) := by
  rw [bipartiteCoxeterElement_recolorOfEquiv_boolNot, orderOf_inv]

/-- The bipartite Coxeter element is conjugate to its inverse, by the product over either colour
class; so exchanging the colours does not change its conjugacy class. -/
theorem isConj_bipartiteCoxeterElement_inv :
    IsConj (cs.bipartiteCoxeterElement c) (cs.bipartiteCoxeterElement c)⁻¹ := by
  refine isConj_iff.mpr ⟨cs.colorClassProd c false, ?_⟩
  simp [bipartiteCoxeterElement, mul_assoc]

/-- **On a connected Coxeter graph the bipartite Coxeter element is unique up to inversion**:
the bipartite Coxeter elements of two colourings agree or are mutually inverse. -/
theorem bipartiteCoxeterElement_eq_or_eq_inv (hM : M.graph.Preconnected)
    (c' : M.graph.Coloring Bool) :
    cs.bipartiteCoxeterElement c' = cs.bipartiteCoxeterElement c ∨
      cs.bipartiteCoxeterElement c' = (cs.bipartiteCoxeterElement c)⁻¹ := by
  rcases c.eq_or_eq_recolorOfEquiv_boolNot hM c' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (cs.bipartiteCoxeterElement_recolorOfEquiv_boolNot c)

/-- **On a connected Coxeter graph the bipartite Coxeter element is unique up to conjugacy**:
the bipartite Coxeter elements of any two colourings are conjugate. -/
theorem isConj_bipartiteCoxeterElement (hM : M.graph.Preconnected)
    (c' : M.graph.Coloring Bool) :
    IsConj (cs.bipartiteCoxeterElement c) (cs.bipartiteCoxeterElement c') := by
  rcases cs.bipartiteCoxeterElement_eq_or_eq_inv c hM c' with h | h
  · rw [h]
  · exact h ▸ cs.isConj_bipartiteCoxeterElement_inv c

section DiagramAut

variable (e : B ≃ B) (he : ∀ i i', M (e i) (e i') = M i i')

/-- **A diagram automorphism transports the colour-class products**: it carries the product of the
simple reflections of colour `x` to the product over the indices of colour `x` for the colouring
transported along `e`, which colours `e i` as `c` colours `i`. -/
theorem diagramAut_colorClassProd (x : Bool) :
    cs.diagramAut e he (cs.colorClassProd c x) =
      cs.colorClassProd (c.comp (M.graphIso e he).symm.toHom) x := by
  classical
  let l := (Finset.univ.filter fun i ↦ c i = x).toList
  have hmem (i : B) : i ∈ l ↔ c i = x := by simp [l]
  rw [← cs.wordProd_eq_colorClassProd c (Finset.nodup_toList _) hmem, diagramAut_wordProd]
  refine cs.wordProd_eq_colorClassProd _ ((Finset.nodup_toList _).map e.injective) fun j ↦ ?_
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using (hmem i).mp hi
  · intro hj
    exact ⟨e.symm j, (hmem _).mpr (by simpa using hj), e.apply_symm_apply j⟩

/-- **A diagram automorphism transports the bipartite Coxeter element**: it carries the bipartite
Coxeter element of `c` to that of the colouring transported along `e`. -/
theorem diagramAut_bipartiteCoxeterElement :
    cs.diagramAut e he (cs.bipartiteCoxeterElement c) =
      cs.bipartiteCoxeterElement (c.comp (M.graphIso e he).symm.toHom) := by
  rw [bipartiteCoxeterElement, bipartiteCoxeterElement, map_mul, diagramAut_colorClassProd,
    diagramAut_colorClassProd]

/-- **A colour-preserving diagram automorphism fixes the bipartite Coxeter element.** -/
theorem diagramAut_bipartiteCoxeterElement_of_forall_eq (h : ∀ i, c (e i) = c i) :
    cs.diagramAut e he (cs.bipartiteCoxeterElement c) = cs.bipartiteCoxeterElement c := by
  rw [diagramAut_bipartiteCoxeterElement]
  congr 1
  ext i
  simpa using (h (e.symm i)).symm

/-- **A colour-exchanging diagram automorphism inverts the bipartite Coxeter element**: it sends the
word listing the simple reflections coloured `true` and then those coloured `false` to a word
listing those coloured `false` first. -/
theorem diagramAut_bipartiteCoxeterElement_of_forall_eq_not (h : ∀ i, c (e i) = !c i) :
    cs.diagramAut e he (cs.bipartiteCoxeterElement c) = (cs.bipartiteCoxeterElement c)⁻¹ := by
  rw [diagramAut_bipartiteCoxeterElement, ← bipartiteCoxeterElement_recolorOfEquiv_boolNot]
  congr 1
  ext i
  have hi := h (e.symm i)
  simp only [Equiv.apply_symm_apply] at hi
  simp [hi]

/-- **On a connected Coxeter graph a diagram automorphism fixes or inverts the bipartite Coxeter
element**, according as it preserves or exchanges the two colours. -/
theorem diagramAut_bipartiteCoxeterElement_eq_or_eq_inv (hM : M.graph.Preconnected) :
    cs.diagramAut e he (cs.bipartiteCoxeterElement c) = cs.bipartiteCoxeterElement c ∨
      cs.diagramAut e he (cs.bipartiteCoxeterElement c) = (cs.bipartiteCoxeterElement c)⁻¹ := by
  rw [diagramAut_bipartiteCoxeterElement]
  exact cs.bipartiteCoxeterElement_eq_or_eq_inv c hM _

end DiagramAut

end CoxeterSystem
