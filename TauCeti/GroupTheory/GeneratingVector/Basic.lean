/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Signature
public import TauCeti.GroupTheory.BranchTuple.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.Data.ZMod.Two

/-!
# Generating vectors of a finite group action on a surface

For a hyperbolic signature `σ = (h; m₁, …, m_r)`, a finite group `G` acts on a compact Riemann
surface with signature `σ`, of genus `g ≥ 2` fixed by the Riemann–Hurwitz formula, exactly when
`G` has a *generating vector* of signature `σ`: elements
`a₁, b₁, …, a_h, b_h, c₁, …, c_r` of `G` that generate `G`, such that `c_j` has order exactly
`m_j`, and

`⁅a₁, b₁⁆ ⋯ ⁅a_h, b_h⁆ · c₁ ⋯ c_r = 1`.

The `a_i, b_i` are the images of the handle generators of the fundamental group of the quotient
surface and the `c_j` those of the loops around the branch points. This file defines the type
`TauCeti.GenVector G σ` of generating vectors, which is the purely combinatorial side of the
correspondence, and the two group actions on it along which the invariants of the action are
organised: the action of `MulAut G` entrywise, and the action of `G` by simultaneous conjugation.
The orbits of the latter are the generating vectors up to simultaneous conjugation.

The products, the commutator `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹` and the ordered product `c₁ ⋯ c_r`
(the product `TauCeti.BranchTuple.product` of the branch tuple `c`) are those of Mathlib.

## Main definitions

* `TauCeti.GenVector G σ`: the generating vectors of `G` with signature `σ`.
* `TauCeti.GenVector.map`, `TauCeti.GenVector.mapEquiv`: transport of generating vectors along a
  group isomorphism.
* The `MulAut G`-action on `GenVector G σ`, by applying an automorphism to every entry, and the
  `G`-action by simultaneous conjugation `g • v = MulAut.conj g • v`.
* `TauCeti.GenVector.innClass`: the class of a generating vector up to simultaneous conjugation.

## Main results

* `TauCeti.GenVector.ext`: a generating vector is determined by its three tuples; hence
  `GenVector G σ` is finite when `G` is.
* `TauCeti.GenVector.nonempty_iff_r_eq_zero`: the trivial group has a generating vector of
  signature `σ` exactly when `σ` has no branch points, and then exactly one.
* `TauCeti.GenVector.nonempty_iff_subsingleton`: a group has a generating vector of signature
  `(0; ∅)` exactly when it is trivial.
* `TauCeti.GenVector.m_dvd_natCard`, `TauCeti.GenVector.isEmpty_of_not_dvd`: every period
  divides the order of the group.
* `TauCeti.GenVector.m_le_natCard`: the periods of a generating vector of a finite group are at
  most its order.
* `TauCeti.GenVector.prod_c_eq_one_of_commGroup`: in a commutative group, the branch entries of
  a generating vector have product one.
* `TauCeti.GenVector.isEmpty_of_r_eq_one`,
  `TauCeti.GenVector.isEmpty_of_periods_eq_pair`: for quotient genus `0` there is no generating
  vector with one branch point, nor with two branch points of different periods.
* `TauCeti.GenVector.conjClassesMk_smul_c`: simultaneous conjugation preserves the conjugacy
  class of every branch entry.
* `TauCeti.GenVector.innClass_eq_innClass_iff`, `TauCeti.GenVector.innClass_injective`: two
  generating vectors have the same class when they are simultaneously conjugate, and in an abelian
  group the classes are the vectors themselves.

## References

* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, Theorem 3.2 and §3.3.
* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*, J. Pure Appl.
  Algebra 69 (1991), §§1–2.
-/

public section

open scoped commutatorElement

namespace TauCeti

/-- A **generating vector** of a group `G` with signature `σ = (h; m₁, …, m_r)`: handle entries
`a₁, b₁, …, a_h, b_h` and branch entries `c₁, …, c_r` of `G` that together generate `G`, such that
`c_j` has order exactly `m_j` and `⁅a₁, b₁⁆ ⋯ ⁅a_h, b_h⁆ · c₁ ⋯ c_r = 1`.

For finite `G` and hyperbolic `σ`, these are the data of the actions of `G` on compact Riemann
surfaces with signature `σ`, read through the monodromy of the quotient map. Tuples satisfying
the relation and the order conditions without generating `G` are not generating vectors. -/
@[ext]
structure GenVector (G : Type*) [Group G] (σ : Signature) where
  /-- The first entries `a_i` of the handle pairs. -/
  a : Fin σ.h → G
  /-- The second entries `b_i` of the handle pairs. -/
  b : Fin σ.h → G
  /-- The branch entries `c_j`, the monodromy around the branch points. -/
  c : Fin σ.r → G
  /-- The product relation `⁅a₁, b₁⁆ ⋯ ⁅a_h, b_h⁆ · c₁ ⋯ c_r = 1`. -/
  rel : (List.ofFn fun i => ⁅a i, b i⁆).prod * (List.ofFn c).prod = 1
  /-- The branch entry `c_j` has order exactly the period `m_j`. -/
  orderOf_c : ∀ j, orderOf (c j) = σ.m j
  /-- The entries generate the group. -/
  closure_eq_top : Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range c) = ⊤

namespace GenVector

variable {G H K : Type*} [Group G] [Group H] [Group K] {σ : Signature}

/-! ### The carrier -/

instance [Finite G] : Finite (GenVector G σ) :=
  Finite.of_injective (fun v : GenVector G σ => (v.a, v.b, v.c)) fun _ _ h => by
    simp only [Prod.mk.injEq] at h
    exact GenVector.ext h.1 h.2.1 h.2.2

instance [Subsingleton G] : Subsingleton (GenVector G σ) :=
  ⟨fun _ _ => GenVector.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)⟩

/-- The branch entries of a generating vector form a branch tuple whose ordered product is the
inverse of the product of the handle commutators. -/
theorem product_c (v : GenVector G σ) :
    BranchTuple.product v.c = (List.ofFn fun i => ⁅v.a i, v.b i⁆).prod⁻¹ := by
  rw [BranchTuple.product_def]
  exact eq_inv_of_mul_eq_one_right v.rel

/-- For quotient genus `0` the branch entries of a generating vector form a branch tuple with
product one. -/
theorem product_c_eq_one (v : GenVector G σ) (hh : σ.h = 0) : BranchTuple.product v.c = 1 := by
  rw [product_c, inv_eq_one, List.prod_eq_one]
  intro x hx
  obtain ⟨i, -⟩ := List.mem_ofFn.1 hx
  exact absurd i.isLt (by omega)

/-- In a commutative group, the branch entries of a generating vector have product one. -/
theorem prod_c_eq_one_of_commGroup {A : Type*} [CommGroup A] (v : GenVector A σ) :
    ∏ j, v.c j = 1 := by
  simpa [commutatorElement_def, List.prod_ofFn] using v.rel

/-- The orders of the branch entries, in order, are the periods of the signature. -/
theorem map_orderOf_ofFn_c (v : GenVector G σ) : (List.ofFn v.c).map orderOf = σ.periods := by
  rw [List.map_ofFn, Signature.periods_def]
  exact congrArg List.ofFn (funext v.orderOf_c)

/-! ### Emptiness criteria -/

/-- Every period of the signature of a generating vector divides the order of the group. For an
infinite group, `Nat.card G = 0` and this is vacuous. -/
theorem m_dvd_natCard (v : GenVector G σ) (j : Fin σ.r) : σ.m j ∣ Nat.card G :=
  v.orderOf_c j ▸ orderOf_dvd_natCard (v.c j)

/-- Every period of the signature of a generating vector of a finite group is at most the order of
the group, being the order of an element. -/
theorem m_le_natCard [Finite G] (v : GenVector G σ) (j : Fin σ.r) : σ.m j ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos (v.m_dvd_natCard j)

/-- A group has no generating vector of signature `σ` if some period of `σ` does not divide its
order. -/
theorem isEmpty_of_not_dvd (j : Fin σ.r) (hj : ¬σ.m j ∣ Nat.card G) : IsEmpty (GenVector G σ) :=
  ⟨fun v => hj (v.m_dvd_natCard j)⟩

/-- For quotient genus `0` there is no generating vector with a single branch point: its branch
entry would be `1`, of order `1`. -/
theorem isEmpty_of_r_eq_one (hh : σ.h = 0) (hr : σ.r = 1) : IsEmpty (GenVector G σ) := by
  refine ⟨fun v => ?_⟩
  have hprod := v.product_c_eq_one hh
  rw [BranchTuple.product_def] at hprod
  obtain ⟨x, hx⟩ : ∃ x, List.ofFn v.c = [x] :=
    List.length_eq_one_iff.1 (by rw [List.length_ofFn, hr])
  rw [hx, List.prod_singleton] at hprod
  have hord := v.map_orderOf_ofFn_c
  rw [hx, hprod, List.map_singleton, orderOf_one] at hord
  have := σ.two_le_of_mem_periods (by rw [← hord]; exact List.mem_singleton_self 1)
  omega

/-- For quotient genus `0` there is no generating vector with two branch points of different
periods: the two branch entries are mutually inverse, so they have the same order. -/
theorem isEmpty_of_periods_eq_pair {p q : ℕ} (hh : σ.h = 0) (hp : σ.periods = [p, q])
    (hpq : p ≠ q) : IsEmpty (GenVector G σ) := by
  refine ⟨fun v => hpq ?_⟩
  have hord := v.map_orderOf_ofFn_c
  have hprod := v.product_c_eq_one hh
  rw [BranchTuple.product_def] at hprod
  obtain ⟨x, y, hxy⟩ : ∃ x y, List.ofFn v.c = [x, y] :=
    List.length_eq_two.1 (by rw [List.length_ofFn, ← σ.length_periods, hp]; rfl)
  rw [hxy, List.prod_cons, List.prod_singleton] at hprod
  rw [hxy, hp, eq_inv_of_mul_eq_one_right hprod] at hord
  simp only [List.map_cons, orderOf_inv, List.map_nil, List.cons.injEq, and_true] at hord
  rw [← hord.1, hord.2]

/-! ### Small groups and the empty signature -/

/-- The trivial group has a generating vector of signature `σ` exactly when `σ` has no branch
points. Such a vector is unique, as `GenVector G σ` is a subsingleton for a trivial group. -/
theorem nonempty_iff_r_eq_zero [Subsingleton G] : Nonempty (GenVector G σ) ↔ σ.r = 0 := by
  refine ⟨fun ⟨v⟩ => Nat.eq_zero_of_not_pos fun hr => ?_, fun hr => ⟨?_⟩⟩
  · have := v.orderOf_c ⟨0, hr⟩
    have := σ.two_le ⟨0, hr⟩
    rw [Subsingleton.orderOf_eq] at *
    omega
  · exact
      { a := 1
        b := 1
        c := 1
        rel := Subsingleton.elim _ _
        orderOf_c := fun j => absurd j.isLt (by omega)
        closure_eq_top := Subsingleton.elim _ _ }

/-- A group has a generating vector of signature `(0; ∅)` exactly when it is trivial: the empty
vector generates the trivial subgroup. This signature is not hyperbolic. -/
theorem nonempty_iff_subsingleton (hh : σ.h = 0) (hr : σ.r = 0) :
    Nonempty (GenVector G σ) ↔ Subsingleton G := by
  refine ⟨fun ⟨v⟩ => ?_, fun _ => nonempty_iff_r_eq_zero.2 hr⟩
  have hempty : Set.range v.a ∪ Set.range v.b ∪ Set.range v.c = ∅ := by
    simp [Set.range_eq_empty_iff, hh, hr]
  have htop := v.closure_eq_top
  rw [hempty, Subgroup.closure_empty] at htop
  exact Subgroup.subsingleton_iff.1 (subsingleton_iff_bot_eq_top.1 htop)

/-! ### Transport along isomorphisms -/

/-- The generating vector obtained by applying a group isomorphism `e : G ≃* H` to every entry. -/
def map (e : G ≃* H) (v : GenVector G σ) : GenVector H σ where
  a := e ∘ v.a
  b := e ∘ v.b
  c := e ∘ v.c
  rel := by
    simpa [map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement] using
      congrArg e v.rel
  orderOf_c j := by rw [Function.comp_apply, MulEquiv.orderOf_eq, v.orderOf_c]
  closure_eq_top := by
    have := Subgroup.map_top_of_surjective (e : G →* H) e.surjective
    rw [← v.closure_eq_top, MonoidHom.map_closure] at this
    simpa [Set.range_comp, Set.image_union] using this

@[simp]
theorem map_a (e : G ≃* H) (v : GenVector G σ) (i : Fin σ.h) : (v.map e).a i = e (v.a i) := (rfl)

@[simp]
theorem map_b (e : G ≃* H) (v : GenVector G σ) (i : Fin σ.h) : (v.map e).b i = e (v.b i) := (rfl)

@[simp]
theorem map_c (e : G ≃* H) (v : GenVector G σ) (j : Fin σ.r) : (v.map e).c j = e (v.c j) := (rfl)

/-- The handle entries of `v.map e` are the images under `e` of those of `v`. -/
theorem map_a_eq_comp (e : G ≃* H) (v : GenVector G σ) : (v.map e).a = (e : G →* H) ∘ v.a :=
  funext (map_a e v)

/-- The handle entries of `v.map e` are the images under `e` of those of `v`. -/
theorem map_b_eq_comp (e : G ≃* H) (v : GenVector G σ) : (v.map e).b = (e : G →* H) ∘ v.b :=
  funext (map_b e v)

/-- The branch entries of `v.map e` are the images under `e` of those of `v`. -/
theorem map_c_eq_comp (e : G ≃* H) (v : GenVector G σ) : (v.map e).c = (e : G →* H) ∘ v.c :=
  funext (map_c e v)

@[simp]
theorem map_refl (v : GenVector G σ) : v.map (MulEquiv.refl G) = v := by
  ext <;> simp

@[simp]
theorem map_map (e : G ≃* H) (f : H ≃* K) (v : GenVector G σ) :
    (v.map e).map f = v.map (e.trans f) := by
  ext <;> simp

/-- Transport along a group isomorphism is an equivalence of the types of generating vectors. -/
def mapEquiv (e : G ≃* H) : GenVector G σ ≃ GenVector H σ where
  toFun := map e
  invFun := map e.symm
  left_inv v := by simp
  right_inv v := by simp

@[simp]
theorem mapEquiv_apply (e : G ≃* H) (v : GenVector G σ) : mapEquiv e v = v.map e := (rfl)

@[simp]
theorem mapEquiv_symm (e : G ≃* H) : (mapEquiv e).symm = (mapEquiv e.symm : GenVector H σ ≃ _) :=
  (rfl)

/-! ### The action of the automorphism group -/

/-- `MulAut G` acts on the generating vectors of `G` by applying an automorphism to every
entry. -/
instance : MulAction (MulAut G) (GenVector G σ) where
  smul α v := v.map α
  one_smul _ := map_refl _
  mul_smul _ _ _ := (map_map _ _ _).symm

theorem mulAut_smul_def (α : MulAut G) (v : GenVector G σ) : α • v = v.map α := (rfl)

@[simp]
theorem mulAut_smul_a (α : MulAut G) (v : GenVector G σ) (i : Fin σ.h) :
    (α • v).a i = α (v.a i) := (rfl)

@[simp]
theorem mulAut_smul_b (α : MulAut G) (v : GenVector G σ) (i : Fin σ.h) :
    (α • v).b i = α (v.b i) := (rfl)

@[simp]
theorem mulAut_smul_c (α : MulAut G) (v : GenVector G σ) (j : Fin σ.r) :
    (α • v).c j = α (v.c j) := (rfl)

/-! ### Simultaneous conjugation -/

/-- `G` acts on its generating vectors by simultaneous conjugation, through the inner
automorphisms: `g • v = MulAut.conj g • v`. -/
instance : MulAction G (GenVector G σ) := MulAction.compHom _ MulAut.conj

@[simp]
theorem mulAut_conj_smul (g : G) (v : GenVector G σ) : MulAut.conj g • v = g • v := (rfl)

@[simp]
theorem smul_a (g : G) (v : GenVector G σ) (i : Fin σ.h) : (g • v).a i = g * v.a i * g⁻¹ :=
  (rfl)

@[simp]
theorem smul_b (g : G) (v : GenVector G σ) (i : Fin σ.h) : (g • v).b i = g * v.b i * g⁻¹ :=
  (rfl)

@[simp]
theorem smul_c (g : G) (v : GenVector G σ) (j : Fin σ.r) : (g • v).c j = g * v.c j * g⁻¹ :=
  (rfl)

/-- The handle entries of `g • v` are those of `v` conjugated by `g`. -/
theorem smul_a_eq_conj_smul (g : G) (v : GenVector G σ) : (g • v).a = MulAut.conj g • v.a :=
  funext fun _ ↦ by simp [MulAut.conj_apply]

/-- The handle entries of `g • v` are those of `v` conjugated by `g`. -/
theorem smul_b_eq_conj_smul (g : G) (v : GenVector G σ) : (g • v).b = MulAut.conj g • v.b :=
  funext fun _ ↦ by simp [MulAut.conj_apply]

/-- The branch entries of `g • v` are those of `v` conjugated by `g`. -/
theorem smul_c_eq_conj_smul (g : G) (v : GenVector G σ) : (g • v).c = MulAut.conj g • v.c :=
  funext fun _ ↦ by simp [MulAut.conj_apply]

/-- Simultaneous conjugation does not change the conjugacy class of a branch entry. -/
theorem conjClassesMk_smul_c (g : G) (v : GenVector G σ) (j : Fin σ.r) :
    ConjClasses.mk ((g • v).c j) = ConjClasses.mk (v.c j) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, smul_c]
  exact (isConj_iff.2 ⟨g, rfl⟩).symm

/-- Transport along an isomorphism `e` intertwines conjugation by `g` and by `e g`. -/
@[simp]
theorem map_smul (e : G ≃* H) (g : G) (v : GenVector G σ) : (g • v).map e = e g • v.map e := by
  ext <;> simp

/-- In an abelian group simultaneous conjugation is trivial. -/
@[simp]
theorem smul_eq_self {G : Type*} [CommGroup G] (g : G) (v : GenVector G σ) : g • v = v := by
  ext <;> simp

/-! ### Generating vectors up to simultaneous conjugation -/

/-- The class of a generating vector up to simultaneous conjugation, its orbit under the action
of `G`. As `GenVector G σ` is finite for finite `G`, so is the type of these classes. -/
def innClass (v : GenVector G σ) : MulAction.orbitRel.Quotient G (GenVector G σ) :=
  Quotient.mk _ v

/-- The class of `v` is its image in Mathlib's orbit quotient, so the
`MulAction.orbitRel.Quotient` API applies to it. -/
theorem innClass_def (v : GenVector G σ) : v.innClass = Quotient.mk _ v := (rfl)

/-- Two generating vectors have the same class exactly when they are simultaneously conjugate. -/
theorem innClass_eq_innClass_iff {v w : GenVector G σ} :
    v.innClass = w.innClass ↔ ∃ g : G, g • v = w := by
  rw [innClass, innClass, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩

theorem innClass_surjective : Function.Surjective (innClass : GenVector G σ → _) :=
  Quotient.mk_surjective

/-- Simultaneously conjugate generating vectors have the same class. -/
@[simp]
theorem innClass_smul (g : G) (v : GenVector G σ) : (g • v).innClass = v.innClass :=
  (innClass_eq_innClass_iff.2 ⟨g, rfl⟩).symm

/-- In an abelian group, distinct generating vectors have distinct classes. -/
theorem innClass_injective {G : Type*} [CommGroup G] :
    Function.Injective (innClass : GenVector G σ → _) := fun v w h => by
  obtain ⟨g, rfl⟩ := innClass_eq_innClass_iff.1 h
  exact (smul_eq_self g v).symm

/-! ### Examples -/

/-- The trivial group has exactly one generating vector of signature `(0; ∅)`, while the group of
order `2` has none. -/
example : Nat.card (GenVector Unit (Signature.ofList 0 [] (by simp))) = 1 ∧
    IsEmpty (GenVector (Multiplicative (ZMod 2)) (Signature.ofList 0 [] (by simp))) := by
  refine ⟨Nat.card_eq_one_iff_unique.2 ⟨inferInstance, nonempty_iff_r_eq_zero.2 (by simp)⟩,
    not_nonempty_iff.1 fun hne => ?_⟩
  have := (nonempty_iff_subsingleton (by simp) (by simp)).1 hne
  exact absurd (Subsingleton.elim (1 : Multiplicative (ZMod 2)) (.ofAdd 1)) (by decide)

/-- At the hyperbolic signature `(2; ∅)` the trivial group again has exactly one generating
vector. -/
example : Nat.card (GenVector Unit (Signature.ofList 2 [] (by simp))) = 1 ∧
    (Signature.ofList 2 [] (by simp)).IsHyperbolic :=
  ⟨Nat.card_eq_one_iff_unique.2 ⟨inferInstance, nonempty_iff_r_eq_zero.2 (by simp)⟩,
    Signature.isHyperbolic_of_two_le_h (by simp)⟩

/-- In the group of order `2`, every branch entry of a generating vector is the involution. -/
private theorem c_eq_ofAdd_one (v : GenVector (Multiplicative (ZMod 2)) σ) (j : Fin σ.r) :
    v.c j = .ofAdd 1 := by
  have h := v.orderOf_c j
  have := σ.two_le j
  refine (Multiplicative.eq_one_or_eq_ofAdd_one (v.c j)).resolve_left fun h1 => ?_
  rw [h1, orderOf_one] at h
  omega

/-- The group of order `2` has exactly one generating vector of signature `(0; 2, 2, 2, 2, 2, 2)`,
sending every branch point to the involution. -/
example : Nat.card (GenVector (Multiplicative (ZMod 2))
    (Signature.ofList 0 (List.replicate 6 2) (by simp))) = 1 := by
  set σ := Signature.ofList 0 (List.replicate 6 2) (by simp)
  have hh : σ.h = 0 := Signature.h_ofList
  have hm (j : Fin σ.r) : σ.m j = 2 := by
    have := σ.mem_periods.2 ⟨j, rfl⟩
    simp only [σ, Signature.periods_ofList, List.mem_mergeSort, List.mem_replicate] at this
    exact this.2
  have h0 (f : Fin σ.h → Multiplicative (ZMod 2)) : f = 1 :=
    funext fun i => absurd i.isLt (by omega)
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun v w => GenVector.ext (by rw [h0 v.a, h0 w.a])
    (by rw [h0 v.b, h0 w.b]) (funext fun j => by rw [c_eq_ofAdd_one, c_eq_ofAdd_one])⟩, ⟨?_⟩⟩
  exact
    { a := 1
      b := 1
      c := fun _ => .ofAdd 1
      rel := by
        simp only [Pi.one_apply, commutatorElement_one_left, List.ofFn_const, List.prod_replicate,
          one_pow, one_mul, show σ.r = 6 by simp [σ]]
        decide
      orderOf_c := fun j => by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, hm]
      closure_eq_top := by
        rw [eq_top_iff]
        rintro x -
        obtain rfl | rfl := Multiplicative.eq_one_or_eq_ofAdd_one x
        · exact Subgroup.one_mem _
        · exact Subgroup.subset_closure (Or.inr ⟨⟨0, by simp [σ]⟩, rfl⟩) }

/-- The group of order `2` has no generating vector of signature `(0; 2, 2, 2)`: the product of
three involutions is the involution. -/
example : IsEmpty (GenVector (Multiplicative (ZMod 2))
    (Signature.ofList 0 [2, 2, 2] (by simp))) := by
  refine ⟨fun v => ?_⟩
  have h := v.product_c_eq_one Signature.h_ofList
  rw [BranchTuple.product_def, funext (c_eq_ofAdd_one v), List.ofFn_const, List.prod_replicate,
    Signature.r_ofList] at h
  exact absurd h (by decide)

end GenVector

end TauCeti
