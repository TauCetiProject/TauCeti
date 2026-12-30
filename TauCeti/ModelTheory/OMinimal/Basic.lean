/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.WithBot
import Mathlib.Data.Set.Piecewise
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Data.Set.Card

/-!
# O-minimal structures

An *o-minimal structure* on a linearly ordered type `R` singles out, for every `n`, a family of
*definable* subsets of `Rⁿ = Fin n → R`: each family is an algebra of sets, the families are
closed under cylinders and under forgetting the coordinate `0`, they contain the diagonals and the
strict order, and the definable subsets of `R¹` are exactly the finite unions of points and open
intervals. These are the tame sets of o-minimal geometry: cell decomposition, dimension theory and
definable choice are developed on top of them, and the semialgebraic sets over a real closed field
are the basic example.

Coordinate `0` is the fibre coordinate of a cylinder: the point of `Rⁿ⁺¹` at height `t` over
`x : Rⁿ` is `Fin.cons t x`, and `Fin.tail` forgets the height. Products, graphs and fibres over a
first factor are read in `Fin.append` coordinates.

## Main definitions

* `TauCeti.OMinimalStructure R`: an o-minimal structure on `R`.
* `TauCeti.OMinimalStructure.DefinableMapOn`: a map `Rᵐ → Rᵏ` is definable on `A` when its graph
  over `A`, read in `Fin.append` coordinates, is definable.
* `TauCeti.OMinimalStructure.DefinableFunOn`: the same for an `R`-valued function, read as a map
  into `R¹`.

## Main results

* `TauCeti.OMinimalStructure.Definable.preimage_comp`,
  `TauCeti.OMinimalStructure.Definable.image_comp`: definable sets are closed under preimages and
  images by every coordinate map `x ↦ x ∘ ι`, for `ι : Fin m → Fin n`. These maps include the
  permutations of coordinates, the coordinate projections and the diagonal embeddings.
* `TauCeti.OMinimalStructure.Definable.image_appendEquiv_prod`: products of definable sets are
  definable.
* `TauCeti.OMinimalStructure.Definable.exists_append`: existential quantification over the final
  block of coordinates preserves definability.
* `TauCeti.OMinimalStructure.Definable.exists_cons`,
  `TauCeti.OMinimalStructure.Definable.forall_cons`: quantification over one variable, placed in
  coordinate `0`, preserves definability.
* `TauCeti.OMinimalStructure.Definable.preimage_append`: the fibre `{y | Fin.append x y ∈ A}` of a
  definable set over a point `x` is definable.
* `TauCeti.OMinimalStructure.Definable.setOf_cons_mem`: the vertical fibre `{t | Fin.cons t y ∈ A}`
  of a definable set over a point `y` is definable.
* `TauCeti.OMinimalStructure.Definable.setOf_le_encard`: the points over which the vertical fibre of
  a definable set has at least `k` elements form a definable set, and
  (`TauCeti.OMinimalStructure.Definable.setOf_encard_eq`) so do those over which it has exactly `k`.
* `TauCeti.OMinimalStructure.definable_singleton`, `TauCeti.OMinimalStructure.definable_of_finite`:
  points, hence finite sets, are definable, so definability allows parameters from `R`.
* `TauCeti.OMinimalStructure.DefinableMapOn.definable_image`,
  `TauCeti.OMinimalStructure.DefinableMapOn.definable_inter_preimage`,
  `TauCeti.OMinimalStructure.DefinableMapOn.comp`: for a map `f` definable on `A`, the image
  `f '' A` and, for definable `B`, the preimage `A ∩ f ⁻¹' B` taken within `A` are definable, and
  definable maps compose.
* `TauCeti.OMinimalStructure.DefinableMapOn.exists_leftInvOn`: a definable map that is injective on
  `A` has a definable left inverse on `A`.
* `TauCeti.OMinimalStructure.definableMapOn_iff_forall_definableFunOn`: on a definable set, a map
  into `Rᵏ` is definable exactly when each of its coordinates is.
* `TauCeti.OMinimalStructure.DefinableMapOn.append`: two definable maps are the blocks of a
  definable map.
* `TauCeti.OMinimalStructure.DefinableFunOn.definable_inter_setOf_lt`,
  `TauCeti.OMinimalStructure.DefinableFunOn.definable_inter_setOf_eq`: the part of `A` where one
  function definable on `A` is smaller than another, or equal to it, is definable.
* `TauCeti.OMinimalStructure.DefinableFunOn.definable_setOf_map_lt_map`: for `f : R → R` definable
  on the line, `f x < f y` is a definable condition on `(x, y)`.
* `TauCeti.OMinimalStructure.DefinableFunOn.exists_eqOn_univ`,
  `TauCeti.OMinimalStructure.DefinableFunOn.exists_eqOn_univ_one`: a function definable on `A`
  agrees on `A` with a function definable on the whole space, for functions of several variables and
  for functions `R → R`.
* `TauCeti.OMinimalStructure.Definable.exists_isLeast_fiber`: the least elements of the vertical
  fibres of a definable set, where they exist, are the values of a definable function.
* `TauCeti.OMinimalStructure.definable_setOf_mem_Icc`,
  `TauCeti.OMinimalStructure.definable_setOf_mem_Ioc`: sets where a coordinate lies in a closed or
  half-open interval are definable.
* `TauCeti.OMinimalStructure.DefinableFunOn.comp₂`: a binary operation with definable graph
  preserves definable functions; in particular (`TauCeti.OMinimalStructure.DefinableFunOn.add`,
  `TauCeti.OMinimalStructure.DefinableFunOn.mul`) sums and products of definable functions are
  definable once the graphs of addition and multiplication are, and affine functions of a
  coordinate are definable once addition and scaling by the coefficient are
  (`TauCeti.OMinimalStructure.definableFunOn_affine`).

## Implementation notes

The definable sets are stored as the field `Definable'` and read through the definition
`TauCeti.OMinimalStructure.Definable`, so that dot notation such as `hs.inter ht` works on proofs
of definability. The other fields are restated as theorems about `Definable`.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 1, §§2–3.
-/

public section

open Set

namespace TauCeti

/-- An **o-minimal structure** on a linearly ordered type `R` (van den Dries, *Tame Topology and
o-minimal Structures*, Chapter 1, §§2–3). For each `n` it singles out the definable subsets of
`Fin n → R`; coordinate `0` is the fibre coordinate of a cylinder. The one-variable condition makes
every point definable, so definability is definability with parameters from `R`. -/
structure OMinimalStructure (R : Type*) [LinearOrder R] where
  /-- The definable subsets of `Fin n → R`. Use `TauCeti.OMinimalStructure.Definable` instead. -/
  Definable' : (n : ℕ) → Set (Fin n → R) → Prop
  /-- The definable subsets of each `Fin n → R` form an algebra of sets. -/
  isSetAlgebra' (n : ℕ) : MeasureTheory.IsSetAlgebra {s | Definable' n s}
  /-- The cylinder `R × A`, with the new coordinate `0`, over a definable `A` is definable. -/
  definable_setOf_tail_mem' {n : ℕ} {s : Set (Fin n → R)} :
    Definable' n s → Definable' (n + 1) {x | Fin.tail x ∈ s}
  /-- The cylinder `A × R`, with the new last coordinate, over a definable `A` is definable. -/
  definable_setOf_init_mem' {n : ℕ} {s : Set (Fin n → R)} :
    Definable' n s → Definable' (n + 1) {x | Fin.init x ∈ s}
  /-- Every diagonal is definable. -/
  definable_setOf_eq' (n : ℕ) (i j : Fin n) : Definable' n {x | x i = x j}
  /-- The strict order is definable. -/
  definable_setOf_lt' : Definable' 2 {x | x 0 < x 1}
  /-- Forgetting coordinate `0` maps definable sets to definable sets. -/
  definable_image_tail' {n : ℕ} {s : Set (Fin (n + 1) → R)} :
    Definable' (n + 1) s → Definable' n (Fin.tail '' s)
  /-- The definable subsets of `Fin 1 → R` are exactly the finite unions of points and open
  intervals with endpoints in `R ∪ {−∞}` and `R ∪ {+∞}`. -/
  definable_one_iff' {s : Set (Fin 1 → R)} :
    Definable' 1 s ↔ ∃ (F : Finset R) (J : Finset (WithBot R × WithTop R)),
      s = {x | x 0 ∈ F ∨ ∃ p ∈ J, p.1 < (x 0 : WithBot R) ∧ (x 0 : WithTop R) < p.2}

namespace OMinimalStructure

variable {R : Type*} [LinearOrder R] (S : OMinimalStructure R) {m n k : ℕ}

/-- A subset of `Fin n → R` is **definable** in the o-minimal structure `S`. -/
def Definable (n : ℕ) (s : Set (Fin n → R)) : Prop :=
  S.Definable' n s

/-- Definability in `S` is the field `Definable'` of `S`; use this to build or unfold a concrete
o-minimal structure. -/
theorem definable_def {s : Set (Fin n → R)} : S.Definable n s ↔ S.Definable' n s :=
  Iff.rfl

/-- Two o-minimal structures with the same definable sets are equal. -/
@[ext]
theorem ext {S T : OMinimalStructure R} (h : ∀ n s, S.Definable n s ↔ T.Definable n s) :
    S = T := by
  cases S
  cases T
  congr
  funext n s
  exact propext (h n s)

/-! ### The axioms -/

/-- The definable subsets of each `Fin n → R` form an algebra of sets. -/
theorem isSetAlgebra (n : ℕ) : MeasureTheory.IsSetAlgebra {s | S.Definable n s} :=
  S.isSetAlgebra' n

variable {S} in
/-- The cylinder `R × A`, with the new coordinate `0`, over a definable `A` is definable. -/
theorem Definable.setOf_tail_mem {s : Set (Fin n → R)} (hs : S.Definable n s) :
    S.Definable (n + 1) {x | Fin.tail x ∈ s} :=
  S.definable_setOf_tail_mem' hs

variable {S} in
/-- The cylinder `A × R`, with the new last coordinate, over a definable `A` is definable. -/
theorem Definable.setOf_init_mem {s : Set (Fin n → R)} (hs : S.Definable n s) :
    S.Definable (n + 1) {x | Fin.init x ∈ s} :=
  S.definable_setOf_init_mem' hs

/-- Every diagonal is definable. -/
@[simp]
theorem definable_setOf_eq (n : ℕ) (i j : Fin n) : S.Definable n {x | x i = x j} :=
  S.definable_setOf_eq' n i j

variable {S} in
/-- Forgetting coordinate `0` maps definable sets to definable sets. -/
theorem Definable.image_tail {s : Set (Fin (n + 1) → R)} (hs : S.Definable (n + 1) s) :
    S.Definable n (Fin.tail '' s) :=
  S.definable_image_tail' hs

/-- The definable subsets of `Fin 1 → R` are exactly the finite unions of points and open
intervals with endpoints in `R ∪ {−∞}` and `R ∪ {+∞}`. -/
theorem definable_one_iff {s : Set (Fin 1 → R)} :
    S.Definable 1 s ↔ ∃ (F : Finset R) (J : Finset (WithBot R × WithTop R)),
      s = {x | x 0 ∈ F ∨ ∃ p ∈ J, p.1 < (x 0 : WithBot R) ∧ (x 0 : WithTop R) < p.2} :=
  S.definable_one_iff'

/-! ### Boolean operations -/

section Boolean

variable {S} {s t : Set (Fin n → R)}

variable (S n) in
/-- The empty set is definable. -/
@[simp]
theorem definable_empty : S.Definable n ∅ :=
  (S.isSetAlgebra n).empty_mem

variable (S n) in
/-- The whole space is definable. -/
@[simp]
theorem definable_univ : S.Definable n univ :=
  (S.isSetAlgebra n).univ_mem

/-- The complement of a definable set is definable. -/
theorem Definable.compl (hs : S.Definable n s) : S.Definable n sᶜ :=
  (S.isSetAlgebra n).compl_mem hs

/-- A set whose complement is definable is definable. -/
theorem Definable.of_compl (hs : S.Definable n sᶜ) : S.Definable n s :=
  compl_compl s ▸ hs.compl

/-- The complement of a set is definable if and only if the set is. -/
@[simp]
theorem definable_compl_iff : S.Definable n sᶜ ↔ S.Definable n s :=
  ⟨.of_compl, .compl⟩

/-- The union of two definable sets is definable. -/
theorem Definable.union (hs : S.Definable n s) (ht : S.Definable n t) :
    S.Definable n (s ∪ t) :=
  (S.isSetAlgebra n).union_mem hs ht

/-- The intersection of two definable sets is definable. -/
theorem Definable.inter (hs : S.Definable n s) (ht : S.Definable n t) :
    S.Definable n (s ∩ t) :=
  (S.isSetAlgebra n).inter_mem hs ht

/-- The difference of two definable sets is definable. -/
theorem Definable.diff (hs : S.Definable n s) (ht : S.Definable n t) :
    S.Definable n (s \ t) :=
  (S.isSetAlgebra n).sdiff_mem hs ht

/-- Implication between definable conditions is definable. -/
theorem Definable.setOf_imp {p q : (Fin n → R) → Prop} (hp : S.Definable n {x | p x})
    (hq : S.Definable n {x | q x}) : S.Definable n {x | p x → q x} := by
  simpa only [imp_iff_not_or, ofPred_or, ← compl_ofPred] using hp.compl.union hq

/-- A finite union of definable sets is definable. -/
theorem Definable.biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set (Fin n → R)}
    (hs : ∀ i ∈ I, S.Definable n (s i)) : S.Definable n (⋃ i ∈ I, s i) := by
  simpa using (S.isSetAlgebra n).biUnion_mem hI.toFinset (by simpa using hs)

/-- A finite intersection of definable sets is definable. -/
theorem Definable.biInter {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set (Fin n → R)}
    (hs : ∀ i ∈ I, S.Definable n (s i)) : S.Definable n (⋂ i ∈ I, s i) := by
  simpa using (S.isSetAlgebra n).biInter_mem hI.toFinset (by simpa using hs)

/-- A union of finitely many definable sets is definable. -/
theorem Definable.iUnion {ι : Type*} [Finite ι] {s : ι → Set (Fin n → R)}
    (hs : ∀ i, S.Definable n (s i)) : S.Definable n (⋃ i, s i) := by
  simpa using Definable.biUnion finite_univ fun i _ => hs i

/-- An intersection of finitely many definable sets is definable. -/
theorem Definable.iInter {ι : Type*} [Finite ι] {s : ι → Set (Fin n → R)}
    (hs : ∀ i, S.Definable n (s i)) : S.Definable n (⋂ i, s i) := by
  simpa using Definable.biInter finite_univ fun i _ => hs i

end Boolean

/-! ### Coordinate maps -/

section Coordinate

variable {S}

/-- Cylinders over the first `n` coordinates of `Fin N → R`, `n ≤ N`, are definable. -/
private theorem Definable.preimage_comp_castLE {s : Set (Fin n → R)} (hs : S.Definable n s) :
    ∀ {N : ℕ} (h : n ≤ N), S.Definable N ((· ∘ Fin.castLE h) ⁻¹' s) := by
  intro N h
  induction N, h using Nat.le_induction with
  | base => simpa [preimage] using hs
  | succ N hN ih =>
    have : ((· ∘ Fin.castLE (hN.trans N.le_succ)) ⁻¹' s : Set (Fin (N + 1) → R)) =
        {x : Fin (N + 1) → R | Fin.init x ∈ (· ∘ Fin.castLE hN) ⁻¹' s} := by
      ext x
      simp [Fin.init_def, Function.comp_def]
    exact this ▸ ih.setOf_init_mem

/-- Cylinders over the last `n` coordinates of `Fin (n + k) → R` are definable. -/
private theorem Definable.preimage_comp_addNat {s : Set (Fin n → R)} (hs : S.Definable n s) :
    ∀ k : ℕ, S.Definable (n + k) ((· ∘ (Fin.addNat · k)) ⁻¹' s)
  | 0 => hs
  | k + 1 => (hs.preimage_comp_addNat k).setOf_tail_mem

/-- Forgetting the first `k` coordinates of `Fin (n + k) → R` maps definable sets to definable
sets. -/
private theorem Definable.image_comp_addNat :
    ∀ {k : ℕ} {s : Set (Fin (n + k) → R)}, S.Definable (n + k) s →
      S.Definable n ((· ∘ (Fin.addNat · k)) '' s)
  | 0, s, hs => by simpa [Function.comp_def] using hs
  | k + 1, s, hs => by
    have : ((· ∘ (Fin.addNat · (k + 1))) '' s : Set (Fin n → R)) =
        (· ∘ (Fin.addNat · k)) '' (Fin.tail '' s) := by
      rw [image_image]
      exact image_congr fun x _ => funext fun i => congrArg x (Fin.ext (by simp; omega))
    exact this ▸ hs.image_tail.image_comp_addNat

omit [LinearOrder R] in
/-- A point of `Fin n → R` and a point of `Fin m → R` are the two blocks of a point of
`Fin (m + n) → R`: the first `n` coordinates and the last `m` coordinates. -/
private theorem exists_comp_castLE_eq_and_comp_addNat_eq (x : Fin n → R) (y : Fin m → R) :
    ∃ z : Fin (m + n) → R, z ∘ Fin.castLE (n.le_add_left m) = x ∧
      z ∘ (Fin.addNat · n) = y := by
  refine ⟨fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else y ⟨i - n, by omega⟩, ?_, ?_⟩
  · funext i
    simp
  · funext j
    simp

/-- The preimage of a definable set under a coordinate map `x ↦ x ∘ ι` is definable. -/
theorem Definable.preimage_comp {s : Set (Fin n → R)} (hs : S.Definable n s)
    (ι : Fin n → Fin m) : S.Definable m ((· ∘ ι) ⁻¹' s) := by
  have h : n ≤ m + n := n.le_add_left m
  have : ((· ∘ ι) ⁻¹' s : Set (Fin m → R)) = (· ∘ (Fin.addNat · n)) ''
      ((· ∘ Fin.castLE h) ⁻¹' s ∩ ⋂ i, {z | z (Fin.castLE h i) = z ((ι i).addNat n)}) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hzx, hzy⟩ := exists_comp_castLE_eq_and_comp_addNat_eq (y ∘ ι) y
      refine ⟨z, ⟨by simpa [preimage, hzx] using hy, mem_iInter.2 fun i => ?_⟩, hzy⟩
      simpa using (congrFun hzx i).trans (congrFun hzy (ι i)).symm
    · rintro ⟨z, ⟨hz, hzι⟩, rfl⟩
      have : (z ∘ Fin.castLE h) = (z ∘ (Fin.addNat · n)) ∘ ι :=
        funext fun i => mem_iInter.1 hzι i
      simpa [preimage, this] using hz
  rw [this]
  exact ((hs.preimage_comp_castLE h).inter
    (Definable.iInter fun i => S.definable_setOf_eq _ _ _)).image_comp_addNat

/-- The image of a definable set under a coordinate map `x ↦ x ∘ ι` is definable. -/
theorem Definable.image_comp {s : Set (Fin n → R)} (hs : S.Definable n s)
    (ι : Fin m → Fin n) : S.Definable m ((· ∘ ι) '' s) := by
  have h : n ≤ m + n := n.le_add_left m
  have : ((· ∘ ι) '' s : Set (Fin m → R)) = (· ∘ (Fin.addNat · n)) ''
      ((· ∘ Fin.castLE h) ⁻¹' s ∩ ⋂ j, {z | z (j.addNat n) = z (Fin.castLE h (ι j))}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hzx, hzy⟩ := exists_comp_castLE_eq_and_comp_addNat_eq x (x ∘ ι)
      refine ⟨z, ⟨by simpa [preimage, hzx] using hx, mem_iInter.2 fun j => ?_⟩, hzy⟩
      simpa using (congrFun hzy j).trans (congrFun hzx (ι j)).symm
    · rintro ⟨z, ⟨hz, hzι⟩, rfl⟩
      exact ⟨_, hz, funext fun j => (mem_iInter.1 hzι j).symm⟩
  rw [this]
  exact ((hs.preimage_comp_castLE h).inter
    (Definable.iInter fun j => S.definable_setOf_eq _ _ _)).image_comp_addNat

/-- For a definable `s`, the condition `Fin.cons (x i) (x ∘ ι) ∈ s` on `x` is definable: coordinate
`i` of `x` is used as the height and the coordinates `ι` as the point of the base. -/
theorem Definable.setOf_cons_comp_mem {s : Set (Fin (n + 1) → R)} (hs : S.Definable (n + 1) s)
    (i : Fin m) (ι : Fin n → Fin m) :
    S.Definable m {x | (Fin.cons (x i) (x ∘ ι) : Fin (n + 1) → R) ∈ s} := by
  simpa only [preimage, Fin.comp_cons] using hs.preimage_comp (Fin.cons i ι)

/-- A set is definable if and only if its preimage under a permutation of coordinates is. -/
theorem definable_preimage_comp_equiv_iff {s : Set (Fin n → R)} (e : Fin n ≃ Fin m) :
    S.Definable m ((· ∘ e) ⁻¹' s) ↔ S.Definable n s := by
  refine ⟨fun hs => ?_, fun hs => hs.preimage_comp e⟩
  convert hs.preimage_comp e.symm using 1
  ext x
  simp [Function.comp_assoc]

/-- The product of definable sets, read in `Fin.append` coordinates, is definable. -/
theorem Definable.image_appendEquiv_prod {s : Set (Fin m → R)} {t : Set (Fin n → R)}
    (hs : S.Definable m s) (ht : S.Definable n t) :
    S.Definable (m + n) (Fin.appendEquiv m n '' s ×ˢ t) := by
  rw [Equiv.image_eq_preimage_symm]
  exact (hs.preimage_comp (Fin.castAdd n)).inter (ht.preimage_comp (Fin.natAdd m))

/-- Existential quantification over the final block of coordinates preserves definability,
by `Definable.image_comp` along `Fin.castAdd`. -/
theorem Definable.exists_append {p : (Fin (m + n) → R) → Prop}
    (hp : S.Definable (m + n) {z | p z}) :
    S.Definable m {x | ∃ y : Fin n → R, p (Fin.append x y)} := by
  convert hp.image_comp (Fin.castAdd n) using 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨Fin.append x y, hy, funext (Fin.append_left x y)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z ∘ Fin.natAdd m, by
      simpa only [Function.comp_def, Fin.append_castAdd_natAdd] using hz⟩

/-- Existential quantification over one variable, placed in coordinate `0`, preserves
definability. -/
theorem Definable.exists_cons {p : (Fin (n + 1) → R) → Prop} (hp : S.Definable (n + 1) {z | p z}) :
    S.Definable n {x | ∃ t : R, p (Fin.cons t x)} := by
  convert hp.image_tail using 1
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨Fin.cons t x, ht, Fin.tail_cons (α := fun _ => R) t x⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z 0, by rwa [Fin.cons_self_tail]⟩

/-- Universal quantification over one variable, placed in coordinate `0`, preserves
definability. -/
theorem Definable.forall_cons {p : (Fin (n + 1) → R) → Prop} (hp : S.Definable (n + 1) {z | p z}) :
    S.Definable n {x | ∀ t : R, p (Fin.cons t x)} := by
  have h : S.Definable (n + 1) {z | ¬ p z} := by simpa only [← compl_ofPred] using hp.compl
  simpa only [compl_ofPred, not_exists, not_not] using h.exists_cons.compl

end Coordinate

/-! ### Points, order and fibres -/

section Points

variable {S}

variable (S) in
/-- The set where a coordinate takes a prescribed value is definable. -/
@[simp]
theorem definable_setOf_eq_const (i : Fin n) (c : R) : S.Definable n {x | x i = c} := by
  have h : S.Definable 1 {y | y 0 = c} := S.definable_one_iff.2 ⟨{c}, ∅, by ext; simp⟩
  simpa [preimage] using h.preimage_comp fun _ => i

variable (S) in
/-- The set where one coordinate is smaller than another is definable. -/
@[simp]
theorem definable_setOf_lt (i j : Fin n) : S.Definable n {x | x i < x j} := by
  have h : S.Definable 2 {x | x 0 < x 1} := S.definable_def.2 S.definable_setOf_lt'
  simpa [preimage] using h.preimage_comp ![i, j]

variable (S) in
/-- The set where one coordinate is at most another is definable. -/
@[simp]
theorem definable_setOf_le (i j : Fin n) : S.Definable n {x | x i ≤ x j} := by
  simpa [le_iff_lt_or_eq, ofPred_or] using
    (S.definable_setOf_lt i j).union (S.definable_setOf_eq n i j)

variable (S) in
/-- The set where a coordinate is smaller than a given element is definable. -/
@[simp]
theorem definable_setOf_lt_const (i : Fin n) (c : R) : S.Definable n {x | x i < c} := by
  have h : S.Definable 1 {y | y 0 < c} := S.definable_one_iff.2 ⟨∅, {(⊥, (c : WithTop R))}, by
    ext; simp⟩
  simpa [preimage] using h.preimage_comp fun _ => i

variable (S) in
/-- The set where a coordinate is larger than a given element is definable. -/
@[simp]
theorem definable_setOf_const_lt (i : Fin n) (c : R) : S.Definable n {x | c < x i} := by
  have h : S.Definable 1 {y | c < y 0} := S.definable_one_iff.2 ⟨∅, {((c : WithBot R), ⊤)}, by
    ext; simp⟩
  simpa [preimage] using h.preimage_comp fun _ => i

variable (S) in
/-- The set where a coordinate lies in a closed interval `[a, b]` is definable. -/
@[simp↓]
theorem definable_setOf_mem_Icc (i : Fin n) (a b : R) : S.Definable n {x | x i ∈ Icc a b} := by
  convert (S.definable_setOf_lt_const i a).compl.inter
    (S.definable_setOf_const_lt i b).compl using 1
  ext x
  simp [mem_Icc, not_lt]

variable (S) in
/-- The set where a coordinate lies in a half-open interval `(a, b]` is definable. -/
@[simp↓]
theorem definable_setOf_mem_Ioc (i : Fin n) (a b : R) : S.Definable n {x | x i ∈ Ioc a b} := by
  convert (S.definable_setOf_const_lt i a).inter
    (S.definable_setOf_const_lt i b).compl using 1
  ext x
  simp [mem_Ioc, not_lt]

variable (S) in
/-- A point is definable. -/
@[simp]
theorem definable_singleton (a : Fin n → R) : S.Definable n {a} := by
  have : ({a} : Set (Fin n → R)) = ⋂ i, {x | x i = a i} := by
    ext x
    simp [funext_iff]
  exact this ▸ Definable.iInter fun i => S.definable_setOf_eq_const i (a i)

variable (S) in
/-- A finite set is definable. -/
theorem definable_of_finite {s : Set (Fin n → R)} (hs : s.Finite) : S.Definable n s := by
  simpa using Definable.biUnion hs fun a _ => S.definable_singleton a

/-- The fibre `{y | Fin.append x y ∈ s}` of a definable set over a point `x` is definable. -/
theorem Definable.preimage_append {s : Set (Fin (m + n) → R)} (hs : S.Definable (m + n) s)
    (x : Fin m → R) : S.Definable n {y | Fin.append x y ∈ s} := by
  have : {y | Fin.append x y ∈ s} = (· ∘ Fin.natAdd m) '' (s ∩ (· ∘ Fin.castAdd n) ⁻¹' {x}) := by
    ext y
    constructor
    · intro hy
      exact ⟨_, ⟨hy, by simp [Function.comp_def]⟩, by simp [Function.comp_def]⟩
    · rintro ⟨z, ⟨hz, rfl : z ∘ Fin.castAdd n = x⟩, rfl⟩
      simpa [Function.comp_def, Fin.append_castAdd_natAdd] using hz
  exact this ▸ (hs.inter ((S.definable_singleton x).preimage_comp _)).image_comp _

/-- Fixing the value of coordinate `0` preserves definability. -/
theorem Definable.setOf_cons_const {p : (Fin (n + 1) → R) → Prop}
    (hp : S.Definable (n + 1) {z | p z}) (c : R) : S.Definable n {x | p (Fin.cons c x)} := by
  simpa using ((S.definable_setOf_eq_const 0 c).inter hp).exists_cons (p := fun z => z 0 = c ∧ p z)

/-- For a definable `s`, the points `x` whose vertical fibre `{t | Fin.cons t x ∈ s}` has at least
`k` elements form a definable set. -/
theorem Definable.setOf_le_encard {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) (k : ℕ) :
    S.Definable n {x | (k : ℕ∞) ≤ {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s}.encard} := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h := (hs.inter (ih ((hs.setOf_cons_comp_mem 0 fun j => j.succ.succ).inter
      (S.definable_setOf_lt 1 0)))).exists_cons
    convert h using 1
    ext x
    simp only [natCast_add_one_le_encard_iff_exists_mem, mem_ofPred_eq, Function.comp_def,
      Fin.cons_zero, Fin.cons_one, Fin.cons_succ, inter_def, mem_Ioi]

/-- For a definable `s`, the points `x` whose vertical fibre `{t | Fin.cons t x ∈ s}` has exactly
`k` elements form a definable set. -/
theorem Definable.setOf_encard_eq {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) (k : ℕ) :
    S.Definable n {x | {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s}.encard = k} := by
  convert (hs.setOf_le_encard k).diff (hs.setOf_le_encard (k + 1)) using 1
  ext x
  rw [Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, Nat.cast_add_one,
    ENat.add_one_le_iff (ENat.natCast_ne_top k), not_lt, and_comm, ← le_antisymm_iff]

end Points

/-! ### Definable maps -/

/-- A map `f : Rᵐ → Rᵏ` is **definable on** `A` when its graph `{Fin.append x (f x) | x ∈ A}` is a
definable subset of `Rᵐ⁺ᵏ`. -/
def DefinableMapOn (f : (Fin m → R) → Fin k → R) (A : Set (Fin m → R)) : Prop :=
  S.Definable (m + k) ((fun x => Fin.append x (f x)) '' A)

namespace DefinableMapOn

variable {S} {f g : (Fin m → R) → Fin k → R} {A B : Set (Fin m → R)}

/-- A map is definable on `A` exactly when its graph over `A` is definable. -/
theorem _root_.TauCeti.OMinimalStructure.definableMapOn_def :
    S.DefinableMapOn f A ↔ S.Definable (m + k) ((fun x => Fin.append x (f x)) '' A) :=
  Iff.rfl

/-- The graph of a map definable on `A` is definable. -/
theorem definable_graph (hf : S.DefinableMapOn f A) :
    S.Definable (m + k) ((fun x => Fin.append x (f x)) '' A) :=
  hf

/-- Maps that agree on `A` are definable on `A` together. -/
theorem congr (hf : S.DefinableMapOn f A) (hfg : EqOn f g A) : S.DefinableMapOn g A := by
  rw [definableMapOn_def, ← image_congr fun x hx => congrArg (Fin.append x) (hfg hx)]
  exact hf.definable_graph

/-- The domain of a definable map is definable. -/
theorem definable (hf : S.DefinableMapOn f A) : S.Definable m A := by
  convert hf.definable_graph.image_comp (Fin.castAdd k) using 1
  rw [image_image]
  simp [Function.comp_def]

/-- The image of the domain of a definable map is definable. -/
theorem definable_image (hf : S.DefinableMapOn f A) : S.Definable k (f '' A) := by
  convert hf.definable_graph.image_comp (Fin.natAdd m) using 1
  rw [image_image]
  simp [Function.comp_def]

/-- The preimage of a definable set under a map definable on `A`, taken within `A`, is
definable. -/
theorem definable_inter_preimage (hf : S.DefinableMapOn f A) {B : Set (Fin k → R)}
    (hB : S.Definable k B) : S.Definable m (A ∩ f ⁻¹' B) := by
  convert (hf.definable_graph.inter (hB.preimage_comp (Fin.natAdd m))).image_comp
    (Fin.castAdd k) using 1
  ext x
  simp [Function.comp_def, and_comm]

/-- A map definable on `A` is definable on every definable subset of `A`. -/
theorem mono (hf : S.DefinableMapOn f A) (hB : S.Definable m B) (hBA : B ⊆ A) :
    S.DefinableMapOn f B := by
  rw [definableMapOn_def]
  convert hf.definable_graph.inter (hB.preimage_comp (Fin.castAdd k)) using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hBA hx, rfl⟩, by simpa [Function.comp_def] using hx⟩
  · rintro ⟨⟨x, -, rfl⟩, hx⟩
    exact ⟨x, by simpa [Function.comp_def] using hx, rfl⟩

/-- A map definable on two sets is definable on their union. -/
theorem union (hA : S.DefinableMapOn f A) (hB : S.DefinableMapOn f B) :
    S.DefinableMapOn f (A ∪ B) := by
  rw [definableMapOn_def, image_union]
  exact hA.definable_graph.union hB.definable_graph

/-- A map definable and injective on `A` has a left inverse on `A` that is definable on the image
of `A`. -/
theorem exists_leftInvOn [Nonempty R] (hf : S.DefinableMapOn f A) (hinj : InjOn f A) :
    ∃ g : (Fin k → R) → Fin m → R, S.DefinableMapOn g (f '' A) ∧ LeftInvOn g f A := by
  have hg := hinj.leftInvOn_invFunOn
  refine ⟨Function.invFunOn f A, ?_, hg⟩
  -- The graph of the left inverse is the graph of `f` with the two blocks exchanged.
  rw [definableMapOn_def, image_image]
  convert hf.definable_graph.preimage_comp (finAddFlip (m := m) (n := k)) using 1
  have hflip (x : Fin m → R) (y : Fin k → R) (z : Fin (k + m) → R) :
      Fin.append x y = z ∘ finAddFlip ↔ Fin.append y x = z := by
    simp [funext_iff, Fin.forall_fin_add, and_comm]
  ext z
  simp only [mem_image, mem_preimage, hflip]
  exact exists_congr fun x => and_congr_right fun hx => by rw [hg hx]

end DefinableMapOn

section Maps

variable {S} {A : Set (Fin m → R)}

/-- Every map is definable on the empty set. -/
@[simp]
theorem definableMapOn_empty (f : (Fin m → R) → Fin k → R) : S.DefinableMapOn f ∅ := by
  simp [definableMapOn_def]

/-- A coordinate map `x ↦ x ∘ ι` is definable on every definable set. This includes the identity,
the coordinate projections and the diagonal embeddings. -/
theorem definableMapOn_precomp (hA : S.Definable m A) (ι : Fin k → Fin m) :
    S.DefinableMapOn (· ∘ ι) A := by
  rw [definableMapOn_def]
  convert (hA.preimage_comp (Fin.castAdd k)).inter
    (Definable.iInter fun j => S.definable_setOf_eq _ (Fin.natAdd m j) (Fin.castAdd k (ι j)))
    using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa [Function.comp_def] using hx, mem_iInter.2 fun j => by simp⟩
  · rintro ⟨hz, hzι⟩
    refine ⟨_, hz, funext fun j => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · simp
    · simpa using (mem_iInter.1 hzι j).symm

/-- A constant map is definable on every definable set. -/
theorem definableMapOn_const (hA : S.Definable m A) (c : Fin k → R) :
    S.DefinableMapOn (fun _ => c) A := by
  rw [definableMapOn_def]
  convert hA.image_appendEquiv_prod (S.definable_singleton c) using 1
  rw [prod_singleton, image_image]
  simp [Fin.appendEquiv]

end Maps

/-- The composite of definable maps is definable. -/
theorem DefinableMapOn.comp {l : ℕ} {S : OMinimalStructure R} {g : (Fin k → R) → Fin l → R}
    {f : (Fin m → R) → Fin k → R} {A : Set (Fin m → R)} {B : Set (Fin k → R)}
    (hg : S.DefinableMapOn g B) (hf : S.DefinableMapOn f A) (hfA : MapsTo f A B) :
    S.DefinableMapOn (g ∘ f) A := by
  -- The graph of `g ∘ f` is the image of `{(x, y, w) | (x, y) ∈ Γ f, (y, w) ∈ Γ g}` under the
  -- coordinate map forgetting the middle block `y`.
  let ι₁₂ : Fin (m + k) → Fin (m + k + l) := Fin.castAdd l
  let ι₂₃ : Fin (k + l) → Fin (m + k + l) := Fin.append (fun j => ι₁₂ (Fin.natAdd m j))
    (Fin.natAdd (m + k))
  let ι₁₃ : Fin (m + l) → Fin (m + k + l) := Fin.append (fun i => ι₁₂ (Fin.castAdd k i))
    (Fin.natAdd (m + k))
  rw [definableMapOn_def]
  convert ((hf.definable_graph.preimage_comp ι₁₂).inter
    (hg.definable_graph.preimage_comp ι₂₃)).image_comp ι₁₃ using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Fin.append (Fin.append x (f x)) (g (f x)), ⟨?_, ?_⟩, ?_⟩
    · exact ⟨x, hx, by funext i; simp [ι₁₂]⟩
    · refine ⟨f x, hfA hx, funext fun j => ?_⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [ι₂₃, ι₁₂]
    · funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [ι₁₃, ι₁₂]
  · rintro ⟨w, ⟨⟨x, hx, hw₁⟩, ⟨y, -, hw₂⟩⟩, rfl⟩
    have hx' : ∀ i, w (ι₁₂ (Fin.castAdd k i)) = x i := fun i => by
      simpa using (congrFun hw₁ (Fin.castAdd k i)).symm
    have hfx : ∀ j, w (ι₁₂ (Fin.natAdd m j)) = f x j := fun j => by
      simpa using (congrFun hw₁ (Fin.natAdd m j)).symm
    have hy' : ∀ j, w (ι₁₂ (Fin.natAdd m j)) = y j := fun j => by
      simpa [ι₂₃] using (congrFun hw₂ (Fin.castAdd l j)).symm
    have hgy : ∀ j, w (Fin.natAdd (m + k) j) = g y j := fun j => by
      simpa [ι₂₃] using (congrFun hw₂ (Fin.natAdd k j)).symm
    have hxy : f x = y := funext fun j => (hfx j).symm.trans (hy' j)
    refine ⟨x, hx, funext fun j => ?_⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [ι₁₃, hx']
    · simp [ι₁₃, hgy, hxy]

/-- A map definable on `A`, read as a map on the cylinder over `A` that does not depend on
coordinate `0`, is definable on that cylinder. -/
theorem DefinableMapOn.comp_tail {S : OMinimalStructure R} {f : (Fin m → R) → Fin k → R}
    {A : Set (Fin m → R)} (hf : S.DefinableMapOn f A) :
    S.DefinableMapOn (fun x => f (Fin.tail x)) {x : Fin (m + 1) → R | Fin.tail x ∈ A} := by
  simpa only [Function.comp_def, Fin.tail_def] using
    hf.comp (definableMapOn_precomp hf.definable.setOf_tail_mem Fin.succ) fun _ hx => hx

/-! ### Definable functions -/

section Functions

variable {S} {A : Set (Fin m → R)}

variable (S) in
/-- An `R`-valued function `f` on `Rᵐ` is **definable on** `A` when its graph
`{Fin.append x (fun _ => f x) | x ∈ A}` is a definable subset of `Rᵐ⁺¹`, that is, when the map
`Rᵐ → R¹` it defines is definable on `A`. -/
def DefinableFunOn (f : (Fin m → R) → R) (A : Set (Fin m → R)) : Prop :=
  S.DefinableMapOn (fun x (_ : Fin 1) => f x) A

/-- A function is definable on `A` exactly when the map into `R¹` it defines is. -/
theorem definableFunOn_def {f : (Fin m → R) → R} :
    S.DefinableFunOn f A ↔ S.DefinableMapOn (fun x (_ : Fin 1) => f x) A :=
  Iff.rfl

/-- A function is definable on `A` exactly when its graph, read with the value as the last
coordinate, is definable. -/
theorem definableFunOn_iff {f : (Fin m → R) → R} :
    S.DefinableFunOn f A ↔
      S.Definable (m + 1) {z | Fin.init z ∈ A ∧ z (Fin.last m) = f (Fin.init z)} := by
  rw [definableFunOn_def, definableMapOn_def]
  convert Iff.rfl using 2
  ext z
  simp only [Fin.append_right_eq_snoc, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hzf⟩
    exact ⟨Fin.init z, hz, by rw [← hzf, Fin.snoc_init_self]⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

/-- A function is definable on `A` exactly when its graph, read with the value as coordinate `0`, is
definable. -/
theorem definableFunOn_iff_tail {f : (Fin m → R) → R} {A : Set (Fin m → R)} :
    S.DefinableFunOn f A ↔
      S.Definable (m + 1) {z | Fin.tail z ∈ A ∧ z 0 = f (Fin.tail z)} := by
  rw [definableFunOn_iff, ← definable_preimage_comp_equiv_iff (finRotate (m + 1))]
  have h (z : Fin (m + 1) → R) : Fin.init (z ∘ finRotate (m + 1)) = Fin.tail z := by
    ext i
    simp [Fin.init, Fin.tail]
  simp [preimage, h]

/-- Every function is definable on the empty set. -/
@[simp]
theorem definableFunOn_empty (f : (Fin m → R) → R) : S.DefinableFunOn f ∅ :=
  definableFunOn_def.mpr <| definableMapOn_empty _

namespace DefinableFunOn

variable {f g : (Fin m → R) → R} {B : Set (Fin m → R)}

/-- The domain of a definable function is definable. -/
theorem definable (hf : S.DefinableFunOn f A) : S.Definable m A :=
  (definableFunOn_def.mp hf).definable

/-- Functions that agree on `A` are definable on `A` together. -/
theorem congr (hf : S.DefinableFunOn f A) (hfg : EqOn f g A) : S.DefinableFunOn g A :=
  definableFunOn_def.mpr <| (definableFunOn_def.mp hf).congr fun _ hx => funext fun _ => hfg hx

/-- A function definable on `A` is definable on every definable subset of `A`. -/
theorem mono (hf : S.DefinableFunOn f A) (hB : S.Definable m B) (hBA : B ⊆ A) :
    S.DefinableFunOn f B :=
  definableFunOn_def.mpr <| (definableFunOn_def.mp hf).mono hB hBA

/-- A function definable on two sets is definable on their union. -/
theorem union (hA : S.DefinableFunOn f A) (hB : S.DefinableFunOn f B) :
    S.DefinableFunOn f (A ∪ B) :=
  definableFunOn_def.mpr <| (definableFunOn_def.mp hA).union (definableFunOn_def.mp hB)

/-- The image of the domain of a definable function, read as a subset of `R¹`, is definable. -/
theorem definable_image (hf : S.DefinableFunOn f A) : S.Definable 1 {y | y 0 ∈ f '' A} := by
  convert (definableFunOn_def.mp hf).definable_image using 1
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, funext fun i => by rw [Subsingleton.elim i 0]; exact hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- The preimage of a definable subset of `R` under a function definable on `A`, taken within
`A`, is definable. -/
theorem definable_inter_preimage (hf : S.DefinableFunOn f A) {B : Set R}
    (hB : S.Definable 1 {y | y 0 ∈ B}) : S.Definable m (A ∩ f ⁻¹' B) :=
  (definableFunOn_def.mp hf).definable_inter_preimage hB

/-- The composite of a definable function with a definable map is definable. -/
theorem comp {g : (Fin k → R) → R} {f : (Fin m → R) → Fin k → R} {B : Set (Fin k → R)}
    (hg : S.DefinableFunOn g B) (hf : S.DefinableMapOn f A) (hfA : MapsTo f A B) :
    S.DefinableFunOn (g ∘ f) A :=
  definableFunOn_def.mpr <| (definableFunOn_def.mp hg).comp hf hfA

/-- A function definable on `A`, read as a function on the cylinder over `A` that does not depend on
coordinate `0`, is definable on that cylinder. -/
theorem comp_tail (hf : S.DefinableFunOn f A) :
    S.DefinableFunOn (fun x => f (Fin.tail x)) {x : Fin (m + 1) → R | Fin.tail x ∈ A} :=
  definableFunOn_def.mpr (definableFunOn_def.mp hf).comp_tail

/-- A function definable on `A`, applied to a selection `z ∘ ι` of coordinates of `z`, is definable
on the set of `z` with `z ∘ ι ∈ A`. -/
theorem comp_reindex {l : ℕ} (hf : S.DefinableFunOn f A) (ι : Fin m → Fin l) :
    S.DefinableFunOn (fun z => f (z ∘ ι)) {z | z ∘ ι ∈ A} :=
  hf.comp (definableMapOn_precomp (hf.definable.preimage_comp ι) ι) fun _ hz => hz

end DefinableFunOn

/-- A coordinate function `x ↦ x i` is definable on every definable set. -/
theorem definableFunOn_apply (hA : S.Definable m A) (i : Fin m) :
    S.DefinableFunOn (fun x => x i) A :=
  definableFunOn_def.mpr <| (definableMapOn_precomp hA fun _ => i).congr fun _ _ => rfl

/-- A constant function is definable on every definable set. -/
theorem definableFunOn_const (hA : S.Definable m A) (c : R) :
    S.DefinableFunOn (fun _ => c) A :=
  definableFunOn_def.mpr <| definableMapOn_const hA fun _ => c

/-- A function definable on `A` agrees on `A` with a function definable on the whole space, namely
its extension by a constant. -/
theorem DefinableFunOn.exists_eqOn_univ {f : (Fin m → R) → R} (hf : S.DefinableFunOn f A) :
    ∃ g, S.DefinableFunOn g univ ∧ EqOn g f A := by
  classical
  obtain h | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty (Fin m → R)
  · exact ⟨f, by simp [univ_eq_empty_iff.2 h], eqOn_refl f A⟩
  refine ⟨A.piecewise f fun _ => f x₀, ?_, piecewise_eqOn A f _⟩
  rw [← union_compl_self A]
  exact (hf.congr (piecewise_eqOn A f _).symm).union
    ((definableFunOn_const hf.definable.compl (f x₀)).congr (piecewise_eqOn_compl A f _).symm)

/-- A function `R → R` definable on a subset `A` of the line agrees on `A` with a function definable
on the whole line. This is the form of `DefinableFunOn.exists_eqOn_univ` for functions of one
variable. -/
theorem DefinableFunOn.exists_eqOn_univ_one {A : Set R} {f : R → R}
    (hf : S.DefinableFunOn (fun x : Fin 1 → R => f (x 0)) {x | x 0 ∈ A}) :
    ∃ g : R → R, S.DefinableFunOn (fun x : Fin 1 → R => g (x 0)) univ ∧ EqOn g f A := by
  obtain ⟨g, hg, hgf⟩ := hf.exists_eqOn_univ
  have hx (x : Fin 1 → R) : (fun _ => x 0) = x := funext fun i => by rw [Subsingleton.elim i 0]
  exact ⟨fun t => g fun _ => t, by simpa only [hx] using hg, fun t ht => hgf (x := fun _ => t) ht⟩

/-- For a definable `s` there is a definable function whose value at `x` is the least element of the
vertical fibre `{t | Fin.cons t x ∈ s}` whenever this fibre has a least element. -/
theorem Definable.exists_isLeast_fiber [Nonempty R] {s : Set (Fin (n + 1) → R)}
    (hs : S.Definable (n + 1) s) :
    ∃ f : (Fin n → R) → R, S.DefinableFunOn f univ ∧
      ∀ x : Fin n → R, (∃ t, IsLeast {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} t) →
        IsLeast {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} (f x) := by
  choose! f hf using fun (x : Fin n → R)
    (h : ∃ t, IsLeast {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} t) => h
  have hdef : S.DefinableFunOn f
      {x | ∃ t, IsLeast {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} t} := by
    rw [definableFunOn_iff_tail]
    convert hs.inter (((hs.setOf_cons_comp_mem 0 fun j => j.succ.succ).setOf_imp
      (S.definable_setOf_le 1 0)).forall_cons) using 1
    ext z
    obtain ⟨t, x, rfl⟩ : ∃ t x, z = Fin.cons t x := ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩
    simp only [mem_ofPred_eq, mem_inter_iff, Fin.tail_cons, Fin.cons_zero, Fin.cons_one,
      Function.comp_def, Fin.cons_succ]
    refine ⟨fun ⟨hx, ht⟩ => ht ▸ hf x hx, fun h => ?_⟩
    have ht : IsLeast {t : R | (Fin.cons t x : Fin (n + 1) → R) ∈ s} t := ⟨h.1, fun r => h.2 r⟩
    exact ⟨⟨t, ht⟩, ht.unique (hf x ⟨t, ht⟩)⟩
  obtain ⟨g, hg, hgf⟩ := hdef.exists_eqOn_univ
  exact ⟨g, hg, fun x hx => hgf hx ▸ hf x hx⟩

/-- Each coordinate of a map definable on `A` is definable on `A`. -/
theorem DefinableMapOn.definableFunOn_apply {f : (Fin m → R) → Fin k → R}
    (hf : S.DefinableMapOn f A) (i : Fin k) : S.DefinableFunOn (fun x => f x i) A :=
  definableFunOn_def.mpr <|
    ((definableMapOn_precomp (S.definable_univ k) fun _ => i).comp hf (mapsTo_univ _ _)).congr
      fun _ _ => rfl

/-- On a definable set, a map into `Rᵏ` is definable exactly when each of its coordinates is.
The definability of `A` is needed only for `k = 0`, where the coordinate condition is empty. -/
theorem definableMapOn_iff_forall_definableFunOn {f : (Fin m → R) → Fin k → R}
    (hA : S.Definable m A) :
    S.DefinableMapOn f A ↔ ∀ i, S.DefinableFunOn (fun x => f x i) A := by
  refine ⟨fun hf i => hf.definableFunOn_apply i, fun hf => ?_⟩
  -- The graph of `f` lies over `A`, and its part over the coordinates of `A` and the `i`-th
  -- value coordinate is the graph of the `i`-th coordinate function.
  let ι (i : Fin k) : Fin (m + 1) → Fin (m + k) :=
    Fin.append (Fin.castAdd k) fun _ => Fin.natAdd m i
  rw [definableMapOn_def]
  convert (hA.preimage_comp (Fin.castAdd k)).inter
    (Definable.iInter fun i => (definableFunOn_def.mp (hf i)).preimage_comp (ι i)) using 1
  ext z
  simp only [mem_image, mem_inter_iff, mem_preimage, mem_iInter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simpa [Function.comp_def] using hx, fun i => ⟨x, hx, funext fun j => ?_⟩⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [ι]
  · rintro ⟨hz, hzf⟩
    refine ⟨z ∘ Fin.castAdd k, hz, funext fun j => ?_⟩
    refine Fin.addCases (fun j => by simp) (fun i => ?_) j
    obtain ⟨x, -, hx⟩ := hzf i
    have hxz : x = z ∘ Fin.castAdd k := funext fun j => by
      simpa [ι] using congrFun hx (Fin.castAdd 1 j)
    simpa [ι, hxz] using congrFun hx (Fin.natAdd m 0)

/-- Two functions definable on `A` are the coordinates of a map into `R²` definable on `A`. -/
theorem DefinableFunOn.definableMapOn_vecCons {f₁ f₂ : (Fin m → R) → R}
    (hf₁ : S.DefinableFunOn f₁ A) (hf₂ : S.DefinableFunOn f₂ A) :
    S.DefinableMapOn (fun x => ![f₁ x, f₂ x]) A :=
  (definableMapOn_iff_forall_definableFunOn hf₁.definable).mpr fun i => by fin_cases i <;> simpa

/-- Adjoining a function definable on `A`, as the new coordinate `0`, to a map definable on `A`
gives a map definable on `A`. -/
theorem DefinableFunOn.definableMapOn_finCons {f : (Fin m → R) → R} {g : (Fin m → R) → Fin k → R}
    (hf : S.DefinableFunOn f A) (hg : S.DefinableMapOn g A) :
    S.DefinableMapOn (fun x => (Fin.cons (f x) (g x) : Fin (k + 1) → R)) A :=
  (definableMapOn_iff_forall_definableFunOn hf.definable).mpr <|
    Fin.cases (by simpa using hf) fun i => by simpa using hg.definableFunOn_apply i

/-- Two maps definable on `A` are the blocks of a map definable on `A`, read in `Fin.append`
coordinates. -/
theorem DefinableMapOn.append {l : ℕ} {f : (Fin m → R) → Fin k → R} {g : (Fin m → R) → Fin l → R}
    (hf : S.DefinableMapOn f A) (hg : S.DefinableMapOn g A) :
    S.DefinableMapOn (fun x => Fin.append (f x) (g x)) A :=
  (definableMapOn_iff_forall_definableFunOn hf.definable).mpr <| Fin.addCases
    (fun i => by simpa using hf.definableFunOn_apply i)
    fun i => by simpa using hg.definableFunOn_apply i

/-- The vertical fibre `{t | Fin.cons t y ∈ s}` of a definable set over a point `y`, read as a
subset of `R¹`, is definable. -/
theorem Definable.setOf_cons_mem {s : Set (Fin (n + 1) → R)} (hs : S.Definable (n + 1) s)
    (y : Fin n → R) : S.Definable 1 {x | (Fin.cons (x 0) y : Fin (n + 1) → R) ∈ s} := by
  have huniv := S.definable_univ 1
  simpa [preimage] using ((definableFunOn_apply huniv 0).definableMapOn_finCons
    (definableMapOn_const huniv y)).definable_inter_preimage hs

/-- The part of `A` where one function definable on `A` is smaller than another is definable. -/
theorem DefinableFunOn.definable_inter_setOf_lt {f₁ f₂ : (Fin m → R) → R}
    (hf₁ : S.DefinableFunOn f₁ A) (hf₂ : S.DefinableFunOn f₂ A) :
    S.Definable m (A ∩ {x | f₁ x < f₂ x}) := by
  simpa [preimage] using
    (hf₁.definableMapOn_vecCons hf₂).definable_inter_preimage (S.definable_setOf_lt 0 1)

/-- The part of `A` where two functions definable on `A` agree is definable. -/
theorem DefinableFunOn.definable_inter_setOf_eq {f₁ f₂ : (Fin m → R) → R}
    (hf₁ : S.DefinableFunOn f₁ A) (hf₂ : S.DefinableFunOn f₂ A) :
    S.Definable m (A ∩ {x | f₁ x = f₂ x}) := by
  simpa [preimage] using
    (hf₁.definableMapOn_vecCons hf₂).definable_inter_preimage (S.definable_setOf_eq 2 0 1)

/-- For a function `f` definable on the line, `f x < f y` is a definable condition on `(x, y)`. -/
theorem DefinableFunOn.definable_setOf_map_lt_map {f : R → R}
    (hf : S.DefinableFunOn (fun x : Fin 1 → R => f (x 0)) univ) :
    S.Definable 2 {x | f (x 0) < f (x 1)} := by
  have hcoord (i : Fin 2) : S.DefinableFunOn (fun x : Fin 2 → R => f (x i)) univ :=
    hf.comp (definableMapOn_precomp (S.definable_univ 2) fun _ => i) (mapsTo_univ _ _)
  simpa using (hcoord 0).definable_inter_setOf_lt (hcoord 1)

/-- A binary operation on `R` is definable on `R²` exactly when its graph
`{x ∈ R³ | x 2 = g (x 0) (x 1)}`, with the value in coordinate `2`, is definable. -/
theorem definableFunOn_univ_iff_definable_graph {g : R → R → R} :
    S.DefinableFunOn (fun y : Fin 2 → R => g (y 0) (y 1)) univ ↔
      S.Definable 3 {x | x 2 = g (x 0) (x 1)} := by
  rw [definableFunOn_iff]
  convert Iff.rfl using 2
  simp [Fin.init]

/-- A binary operation whose graph is definable, applied to two functions definable on `A`,
gives a function definable on `A`. -/
theorem DefinableFunOn.comp₂ {g : R → R → R} {f₁ f₂ : (Fin m → R) → R}
    (hg : S.DefinableFunOn (fun y : Fin 2 → R => g (y 0) (y 1)) univ)
    (hf₁ : S.DefinableFunOn f₁ A) (hf₂ : S.DefinableFunOn f₂ A) :
    S.DefinableFunOn (fun x => g (f₁ x) (f₂ x)) A :=
  (hg.comp (hf₁.definableMapOn_vecCons hf₂) (mapsTo_univ _ _)).congr fun _ _ => by simp

/-- The sum of two functions definable on `A` is definable on `A`, provided the graph of addition
is definable. -/
theorem DefinableFunOn.add [Add R] (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {f g : (Fin m → R) → R} (hf : S.DefinableFunOn f A) (hg : S.DefinableFunOn g A) :
    S.DefinableFunOn (fun x => f x + g x) A :=
  (definableFunOn_univ_iff_definable_graph.mpr hadd).comp₂ hf hg

/-- The multiples `k • f` of a function `f` definable on `A` are definable on `A`, provided the
graph of addition is definable. -/
theorem DefinableFunOn.nsmul [AddMonoid R] (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {f : (Fin m → R) → R} (hf : S.DefinableFunOn f A) (k : ℕ) :
    S.DefinableFunOn (fun x => k • f x) A := by
  induction k with
  | zero => simpa using definableFunOn_const hf.definable 0
  | succ k ih => simpa only [succ_nsmul] using ih.add hadd hf

/-- The product of two functions definable on `A` is definable on `A`, provided the graph of
multiplication is definable. -/
theorem DefinableFunOn.mul [Mul R] (hmul : S.Definable 3 {x | x 2 = x 0 * x 1})
    {f g : (Fin m → R) → R} (hf : S.DefinableFunOn f A) (hg : S.DefinableFunOn g A) :
    S.DefinableFunOn (fun x => f x * g x) A :=
  (definableFunOn_univ_iff_definable_graph.mpr hmul).comp₂ hf hg

/-- An affine function `x ↦ c + s * x i` of a coordinate is definable on every definable set,
provided addition and multiplication by the scalar `s` are definable. -/
theorem definableFunOn_affine [Add R] [Mul R] (hadd : S.Definable 3 {x | x 2 = x 0 + x 1})
    {s : R} (hsmul : S.DefinableFunOn (fun x : Fin 1 → R => s * x 0) univ)
    (hA : S.Definable m A) (i : Fin m) (c : R) :
    S.DefinableFunOn (fun x => c + s * x i) A :=
  (definableFunOn_const hA c).add hadd <|
    hsmul.comp (definableMapOn_precomp hA fun _ => i) (mapsTo_univ _ _)

end Functions

end OMinimalStructure

end TauCeti
