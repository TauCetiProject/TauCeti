/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum

/-!
# Unlabelled combinatorial classes and their ordinary generating functions

A *combinatorial class* is a type of objects with a size function `size : Carrier → ℕ`. Its
counting sequence `count n` is the number of objects of size `n`, and its ordinary generating
function is `∑ count(n) xⁿ`, a power series over any semiring.

## Main definitions

* `TauCeti.CombinatorialClass`: a type of objects with a size function.
* `TauCeti.CombinatorialClass.count A n`: the number of objects of size `n`, `Nat.card` of the
  objects of that size (so `0` when there are infinitely many).
* `TauCeti.CombinatorialClass.FiniteSizes A`: every size class is finite.
* `TauCeti.CombinatorialClass.ogf A R`: the ordinary generating function `∑ count(n) xⁿ` over a
  semiring `R`.
* `TauCeti.CombinatorialClass.atom`: one object, of size `1`.
* `TauCeti.CombinatorialClass.sum A B`: the disjoint union of `A` and `B`.
* `TauCeti.CombinatorialClass.prod A B`: the Cartesian product, sizes added.
* `TauCeti.CombinatorialClass.sigma X`: the class whose objects of size `n` are the elements of
  `X n`, for a family of types `X`.
* `TauCeti.CombinatorialClass.seq A`: the sequence construction `SEQ(A)`, finite lists of
  objects, sizes added.

## Main results

* `TauCeti.CombinatorialClass.count_sigma`: the class `sigma X` has `Nat.card (X n)` objects of
  size `n`.
* `TauCeti.CombinatorialClass.ogf_eq_X_pow_mul`: an equivalence that raises every size by `m`
  multiplies the ordinary generating function by `x ^ m`;
  `TauCeti.CombinatorialClass.powerSeriesMk_natCard_eq_X_pow_mul` is the same rule for two types
  with size functions that are not bundled as classes.
* `TauCeti.CombinatorialClass.ogf_eq_sum_X_pow`: the ordinary generating function of a class with
  finitely many objects is the sum of the powers `x ^ size` over the objects;
  `TauCeti.CombinatorialClass.powerSeriesMk_natCard_and_eq_sum_X_pow` is the same rule for the
  elements of a type with a given property, parametrized by a finite type.
* `TauCeti.CombinatorialClass.ogf_sum_and_ogf_prod`: for classes with finite sizes, the sum and
  the product have finite sizes, and `(A + B)(x) = A(x) + B(x)`, `(A × B)(x) = A(x) B(x)`.
* `TauCeti.CombinatorialClass.finite_and_coeff_pow_powerSeriesMk_natCard`: for a weight with
  finitely many elements of each weight, the lists of `k` elements are finite in each total weight
  and counted by the `k`-th power of the series counting the elements by weight.
  For a class this is `TauCeti.CombinatorialClass.coeff_ogf_pow`: the sequences of `k` objects have
  the series `A(x)ᵏ`.
* `TauCeti.CombinatorialClass.ogf_seq`: if `A` has finite sizes and no object of size `0`, then
  `SEQ(A)` has finite sizes and `(1 - A(x)) · SEQ(A)(x) = 1` over every ring; over a semiring
  this is `SEQ(A)(x) = 1 + A(x) · SEQ(A)(x)` (`TauCeti.CombinatorialClass.ogf_seq_eq`).

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem I.1, p. 27.

The definitions and the sequence construction are adapted from B. Braams, `lean-COMB`,
`COMB/GeneratingFunctions/Unlabelled.lean` (<https://github.com/bjbraams/lean-COMB>).

The rule `TauCeti.CombinatorialClass.ogf_eq_X_pow_mul` generalizes the argument of
`X_pow_rowIndexSum_mul_weakRPPGenFun` in C. Defant (AxiomProver),
`EnumerativeCombinatorics/PlanePartition/ReversePlanePartition.lean`, repository
AxiomMath/EnumerativeCombinatorics, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`
(Apache 2.0).
-/

public section

open Finset PowerSeries

universe u v

namespace TauCeti

/-- A **combinatorial class**: a type of objects together with a size function. -/
structure CombinatorialClass : Type (u + 1) where
  /-- The objects of the class. -/
  Carrier : Type u
  /-- The size of an object. -/
  size : Carrier → ℕ

namespace CombinatorialClass

variable (A B : CombinatorialClass.{u})

/-- The number of objects of size `n`: `Nat.card` of the objects of that size, so `0` when there
are infinitely many. -/
noncomputable def count (n : ℕ) : ℕ :=
  Nat.card {a : A.Carrier // A.size a = n}

/-- A class has **finite sizes** when it has finitely many objects of each size. -/
def FiniteSizes : Prop :=
  ∀ n, Finite {a : A.Carrier // A.size a = n}

/-- The **ordinary generating function** `∑ count(n) xⁿ` of a class, over a semiring `R`. -/
noncomputable def ogf (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n => (A.count n : R)

/-- The **atomic class**: one object, of size `1`. -/
@[expose] def atom : CombinatorialClass.{u} :=
  ⟨PUnit, fun _ => 1⟩

/-- The **disjoint union** of two classes. -/
@[expose] def sum : CombinatorialClass.{u} :=
  ⟨A.Carrier ⊕ B.Carrier, Sum.elim A.size B.size⟩

/-- The **Cartesian product** of two classes; the size of a pair is the sum of the sizes. -/
@[expose] def prod : CombinatorialClass.{u} :=
  ⟨A.Carrier × B.Carrier, fun p => A.size p.1 + B.size p.2⟩

/-- The class whose objects of size `n` are the elements of `X n`, for a family of types `X`. -/
@[expose] def sigma (X : ℕ → Type u) : CombinatorialClass.{u} :=
  ⟨Σ n, X n, fun t => t.1⟩

/-- The **sequence construction** `SEQ(A)`: finite lists of objects; the size of a list is the
sum of the sizes of its entries. -/
@[expose] def seq : CombinatorialClass.{u} :=
  ⟨List A.Carrier, fun l => (l.map A.size).sum⟩

/-- Unfolding `count`. -/
theorem count_def (n : ℕ) : A.count n = Nat.card {a : A.Carrier // A.size a = n} := by
  rw [count]

/-- Unfolding `FiniteSizes`. -/
theorem finiteSizes_iff : A.FiniteSizes ↔ ∀ n, Finite {a : A.Carrier // A.size a = n} :=
  Iff.rfl

/-- The coefficient of `xⁿ` in the ordinary generating function is the number of objects of
size `n`. -/
@[simp]
theorem coeff_ogf (R : Type*) [Semiring R] (n : ℕ) : coeff n (A.ogf R) = A.count n := by
  rw [ogf, coeff_mk]

/-- The constant coefficient of the ordinary generating function is the number of objects of
size `0`. -/
@[simp]
theorem constantCoeff_ogf (R : Type*) [Semiring R] : constantCoeff (A.ogf R) = A.count 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ogf]

/-- Unfolding `ogf`. -/
theorem ogf_def (R : Type*) [Semiring R] : A.ogf R = PowerSeries.mk fun n => (A.count n : R) := by
  rw [ogf]

/-- A ring homomorphism maps the ordinary generating function over `R` to the one over `S`. -/
@[simp]
theorem map_ogf {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (A.ogf R) = A.ogf S := by
  ext n
  simp

/-- The size of the object of `atom` is `1`. -/
@[simp]
theorem size_atom (a : atom.{u}.Carrier) : atom.size a = 1 :=
  rfl

/-- The size of an object of `A.sum B` coming from `A`. -/
@[simp]
theorem size_sum_inl (a : A.Carrier) : (A.sum B).size (Sum.inl a) = A.size a :=
  rfl

/-- The size of an object of `A.sum B` coming from `B`. -/
@[simp]
theorem size_sum_inr (b : B.Carrier) : (A.sum B).size (Sum.inr b) = B.size b :=
  rfl

/-- The size of a pair in `A.prod B` is the sum of the sizes. -/
@[simp]
theorem size_prod (p : A.Carrier × B.Carrier) : (A.prod B).size p = A.size p.1 + B.size p.2 :=
  rfl

/-- The size of an element of `X n`, as an object of `sigma X`, is `n`. -/
@[simp]
theorem size_sigma (X : ℕ → Type u) (t : Σ n, X n) : (sigma X).size t = t.1 :=
  rfl

/-- The size of a list in `SEQ(A)` is the sum of the sizes of its entries. -/
@[simp]
theorem size_seq (l : List A.Carrier) : A.seq.size l = (l.map A.size).sum :=
  rfl

variable {A B}

section Congr

variable {B : CombinatorialClass.{v}}

/-- A size-preserving equivalence preserves the counting sequence, even for infinite size
classes. -/
theorem count_congr (e : A.Carrier ≃ B.Carrier) (he : ∀ a, B.size (e a) = A.size a) :
    A.count = B.count := by
  funext n
  exact Nat.card_congr (e.subtypeEquiv fun a => by rw [he a])

/-- A size-preserving equivalence transports finiteness of every size class. -/
theorem FiniteSizes.congr (hA : A.FiniteSizes) (e : A.Carrier ≃ B.Carrier)
    (he : ∀ a, B.size (e a) = A.size a) : B.FiniteSizes := by
  intro n
  have := hA n
  exact Finite.of_equiv _ (e.subtypeEquiv fun a => by rw [he a])

/-- A size-preserving equivalence preserves ordinary generating functions over any semiring. -/
theorem ogf_congr (e : A.Carrier ≃ B.Carrier) (he : ∀ a, B.size (e a) = A.size a)
    (R : Type*) [Semiring R] : A.ogf R = B.ogf R := by
  simp only [ogf_def, count_congr e he]

/-- An equivalence that raises every size by `m` multiplies the ordinary generating function by
`x ^ m`, over any semiring and even for infinite size classes. -/
theorem ogf_eq_X_pow_mul (e : A.Carrier ≃ B.Carrier) (m : ℕ)
    (he : ∀ a, B.size (e a) = A.size a + m) (R : Type*) [Semiring R] :
    B.ogf R = X ^ m * A.ogf R := by
  ext n
  rw [coeff_X_pow_mul', coeff_ogf, coeff_ogf, count_def, count_def]
  split_ifs with h
  · exact congrArg Nat.cast (Nat.card_congr
      (e.subtypeEquiv fun a => by rw [he, eq_tsub_iff_add_eq_of_le h])).symm
  · have : IsEmpty {b : B.Carrier // B.size b = n} := ⟨fun b => h <| by
      rw [← b.property, ← e.apply_symm_apply b.val, he]
      exact Nat.le_add_left m _⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- The rule `ogf_eq_X_pow_mul` for unbundled size functions `f` and `g`: if an equivalence `e`
satisfies `g (e a) = f a + m` for all `a`, then the power series counting by `g` is `x ^ m` times
the power series counting by `f`. -/
theorem powerSeriesMk_natCard_eq_X_pow_mul {α : Type u} {β : Type v} {f : α → ℕ} {g : β → ℕ}
    (e : α ≃ β) (m : ℕ) (he : ∀ a, g (e a) = f a + m) (R : Type*) [Semiring R] :
    PowerSeries.mk (fun n => (Nat.card {b // g b = n} : R)) =
      X ^ m * PowerSeries.mk fun n => (Nat.card {a // f a = n} : R) := by
  simpa only [ogf_def, count_def] using ogf_eq_X_pow_mul (A := ⟨α, f⟩) (B := ⟨β, g⟩) e m he R

/-- The ordinary generating function of a class with finitely many objects is the sum of the powers
`x ^ size` over the objects. -/
theorem ogf_eq_sum_X_pow [Fintype A.Carrier] (R : Type*) [Semiring R] :
    A.ogf R = ∑ a, X ^ A.size a := by
  ext n
  simp only [coeff_ogf, count_def, map_sum, coeff_X_pow, sum_boole, @eq_comm _ n]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The rule `ogf_eq_sum_X_pow` for an unbundled size function `g` on the elements of `β` with the
property `P`: if a finite type `α` parametrizes them through an equivalence `e`, then the power
series that counts them by `g` is the sum of the powers `x ^ g (e a)` over the elements `a` of
`α`. -/
theorem powerSeriesMk_natCard_and_eq_sum_X_pow {α : Type u} {β : Type v} [Fintype α]
    {P : β → Prop} (e : α ≃ {b // P b}) (g : β → ℕ) (R : Type*) [Semiring R] :
    PowerSeries.mk (fun n => (Nat.card {b // P b ∧ g b = n} : R)) = ∑ a, X ^ g (e a) := by
  rw [← ogf_eq_sum_X_pow (A := ⟨α, fun a => g (e a)⟩) R, ogf_def]
  refine congrArg PowerSeries.mk (funext fun n => congrArg Nat.cast ?_)
  rw [count_def]
  exact Nat.card_congr <| (Equiv.subtypeSubtypeEquivSubtypeInter P (g · = n)).symm.trans
    (e.subtypeEquiv fun _ => Iff.rfl).symm

end Congr

/-- In a class with finite sizes, `count 0 = 0` means that no object has size `0`. -/
theorem FiniteSizes.size_ne_zero (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (a : A.Carrier) :
    A.size a ≠ 0 := by
  have := hA 0
  intro ha
  rw [count_def, Nat.card_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact h0.false ⟨a, ha⟩
  · exact not_finite {a : A.Carrier // A.size a = 0}

/-- In a class with finite sizes, finitely many objects have size `n`. -/
theorem FiniteSizes.finite_setOf_size_eq (hA : A.FiniteSizes) (n : ℕ) :
    {a : A.Carrier | A.size a = n}.Finite :=
  Set.finite_coe_iff.1 ((finiteSizes_iff A).1 hA n)

/-- In a class with finite sizes, finitely many objects have size at most `n`. -/
theorem FiniteSizes.finite_setOf_size_le (hA : A.FiniteSizes) (n : ℕ) :
    {a : A.Carrier | A.size a ≤ n}.Finite :=
  (Set.finite_le_nat n).preimage' fun k _ => hA.finite_setOf_size_eq k

/-! ### Classes given by their objects of each size -/

/-- The class `sigma X` has `Nat.card (X n)` objects of size `n`. -/
@[simp]
theorem count_sigma (X : ℕ → Type u) (n : ℕ) : (sigma X).count n = Nat.card (X n) := by
  rw [count_def]
  exact Nat.card_congr (Equiv.sigmaSubtype (β := X) n)

/-- The class `sigma X` has finite sizes exactly when every `X n` is finite. -/
@[simp]
theorem finiteSizes_sigma_iff {X : ℕ → Type u} : (sigma X).FiniteSizes ↔ ∀ n, Finite (X n) :=
  (finiteSizes_iff _).trans (forall_congr' fun n => (Equiv.sigmaSubtype (β := X) n).finite_iff)

/-! ### The atomic class -/

/-- The atomic class has one object of size `1` and none of any other size. -/
@[simp]
theorem count_atom (n : ℕ) : atom.{u}.count n = if n = 1 then 1 else 0 := by
  rw [count_def]
  split_ifs with h
  · subst h
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun a : atom.{u}.Carrier => atom.size a = 1)
      size_atom)]
    exact Nat.card_unique (α := PUnit.{u + 1})
  · have : IsEmpty {a : atom.{u}.Carrier // atom.size a = n} :=
      ⟨fun a => h (a.property.symm.trans (size_atom a.val))⟩
    exact Nat.card_of_isEmpty

/-- The atomic class has finite sizes. -/
theorem finiteSizes_atom : atom.{u}.FiniteSizes :=
  fun _ => have : Finite atom.{u}.Carrier := inferInstanceAs (Finite PUnit); Subtype.finite

/-- The ordinary generating function of the atomic class is `x`. -/
@[simp]
theorem ogf_atom (R : Type*) [Semiring R] : atom.{u}.ogf R = X := by
  ext n
  simp [coeff_X]

/-! ### Sums -/

/-- The objects of size `n` of `A.sum B` are those of `A` and those of `B`. -/
private def sumSizeEquiv (n : ℕ) : {x : (A.sum B).Carrier // (A.sum B).size x = n} ≃
    {a : A.Carrier // A.size a = n} ⊕ {b : B.Carrier // B.size b = n} :=
  Equiv.subtypeSum

/-- The sum of two classes with finite sizes has finite sizes. -/
theorem FiniteSizes.sum (hA : A.FiniteSizes) (hB : B.FiniteSizes) : (A.sum B).FiniteSizes :=
  fun n => have := hA n; have := hB n; Finite.of_equiv _ (sumSizeEquiv n).symm

/-- **Sum rule** for counts: the objects of `A.sum B` of size `n` are counted by
`A.count n + B.count n`, when `A` and `B` have finite sizes. -/
theorem count_sum (hA : A.FiniteSizes) (hB : B.FiniteSizes) (n : ℕ) :
    (A.sum B).count n = A.count n + B.count n := by
  have := hA n
  have := hB n
  rw [count_def, Nat.card_congr (sumSizeEquiv n), Nat.card_sum, count_def, count_def]

/-- **Sum rule**: `(A + B)(x) = A(x) + B(x)` for classes with finite sizes. -/
theorem ogf_sum (R : Type*) [Semiring R] (hA : A.FiniteSizes) (hB : B.FiniteSizes) :
    (A.sum B).ogf R = A.ogf R + B.ogf R := by
  ext n
  simp [count_sum hA hB]

/-! ### Products -/

/-- The objects of size `n` of `A.prod B` whose first component has size `j`. -/
private def prodSizeEquiv (n : ℕ) (j : antidiagonal n) :
    {x : {p : (A.prod B).Carrier // (A.prod B).size p = n} //
        (A.size x.val.1, B.size x.val.2) = j.val} ≃
      {a : A.Carrier // A.size a = j.val.1} × {b : B.Carrier // B.size b = j.val.2} where
  toFun x :=
    (⟨x.val.val.1, congrArg Prod.fst x.property⟩, ⟨x.val.val.2, congrArg Prod.snd x.property⟩)
  invFun y := ⟨⟨(y.1.val, y.2.val), by
      rw [size_prod, y.1.property, y.2.property]; exact mem_antidiagonal.1 j.property⟩,
    by simp only [y.1.property, y.2.property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The objects of size `n` of `A.prod B`, split by the sizes of the two components. -/
private def prodSizeSigmaEquiv (n : ℕ) : {p : (A.prod B).Carrier // (A.prod B).size p = n} ≃
    Σ j : antidiagonal n,
      {a : A.Carrier // A.size a = j.val.1} × {b : B.Carrier // B.size b = j.val.2} :=
  (Equiv.sigmaFiberEquiv fun x : {p : (A.prod B).Carrier // (A.prod B).size p = n} =>
      (⟨(A.size x.val.1, B.size x.val.2), mem_antidiagonal.2 x.property⟩ :
        antidiagonal n)).symm.trans
    (Equiv.sigmaCongrRight fun j => (Equiv.subtypeEquivRight fun x => by
      rw [Subtype.ext_iff]).trans (prodSizeEquiv n j))

/-- If, for every split `i + j = n`, the objects of `A` of size `i` paired with those of `B` of
size `j` are finitely many, then `A.prod B` has finitely many objects of size `n`, counted by the
convolution `∑_{i + j = n} A.count i * B.count j`. -/
theorem finite_and_count_prod (n : ℕ)
    (h : ∀ p ∈ antidiagonal n,
      Finite ({a : A.Carrier // A.size a = p.1} × {b : B.Carrier // B.size b = p.2})) :
    Finite {x : (A.prod B).Carrier // (A.prod B).size x = n} ∧
      (A.prod B).count n = ∑ p ∈ antidiagonal n, A.count p.1 * B.count p.2 := by
  have : ∀ j : antidiagonal n,
      Finite ({a : A.Carrier // A.size a = j.val.1} × {b : B.Carrier // B.size b = j.val.2}) :=
    fun j => h j.val j.property
  refine ⟨Finite.of_equiv _ (prodSizeSigmaEquiv n).symm, ?_⟩
  rw [count_def, Nat.card_congr (prodSizeSigmaEquiv n), Nat.card_sigma]
  simp only [Nat.card_prod, ← count_def]
  exact sum_coe_sort (antidiagonal n) fun p => A.count p.1 * B.count p.2

/-- The product of two classes with finite sizes has finite sizes. -/
theorem FiniteSizes.prod (hA : A.FiniteSizes) (hB : B.FiniteSizes) : (A.prod B).FiniteSizes :=
  fun n => (finite_and_count_prod n fun p _ => have := hA p.1; have := hB p.2; inferInstance).1

/-- **Product rule** for counts: the objects of `A.prod B` of size `n` are counted by
`∑_{i + j = n} A.count i * B.count j`, when `A` and `B` have finite sizes. -/
theorem count_prod (hA : A.FiniteSizes) (hB : B.FiniteSizes) (n : ℕ) :
    (A.prod B).count n = ∑ p ∈ antidiagonal n, A.count p.1 * B.count p.2 :=
  (finite_and_count_prod n fun p _ => have := hA p.1; have := hB p.2; inferInstance).2

/-- **Product rule**: `(A × B)(x) = A(x) B(x)` for classes with finite sizes. -/
theorem ogf_prod (R : Type*) [Semiring R] (hA : A.FiniteSizes) (hB : B.FiniteSizes) :
    (A.prod B).ogf R = A.ogf R * B.ogf R := by
  ext n
  simp [count_prod hA hB, coeff_mul]

/-- **Sum and product rules** (Flajolet–Sedgewick, Theorem I.1): for classes with finite sizes,
the sum and the product have finite sizes, and `(A + B)(x) = A(x) + B(x)`,
`(A × B)(x) = A(x) B(x)`. -/
theorem ogf_sum_and_ogf_prod (R : Type*) [Semiring R] (hA : A.FiniteSizes)
    (hB : B.FiniteSizes) :
    (A.sum B).FiniteSizes ∧ (A.sum B).ogf R = A.ogf R + B.ogf R ∧
      (A.prod B).FiniteSizes ∧ (A.prod B).ogf R = A.ogf R * B.ogf R :=
  ⟨hA.sum hB, ogf_sum R hA hB, hA.prod hB, ogf_prod R hA hB⟩

/-! ### Sequences -/

variable (A) in
/-- A list of size `n` is either empty, with `n = 0`, or a first entry followed by a list, the
pair having size `n` in `A.prod A.seq`. -/
private def seqSizeEquiv (n : ℕ) :
    {l : A.seq.Carrier // A.seq.size l = n} ≃
      {_u : Unit // n = 0} ⊕ {p : (A.prod A.seq).Carrier // (A.prod A.seq).size p = n} where
  toFun l := match l with
    | ⟨[], h⟩ => Sum.inl ⟨(), by simpa using h.symm⟩
    | ⟨a :: l, h⟩ => Sum.inr ⟨(a, l), by simpa using h⟩
  invFun x := match x with
    | Sum.inl ⟨_, h⟩ => ⟨[], by simp [h]⟩
    -- the size of `a :: l` is `A.size a + A.seq.size l` by definition of `List.sum`
    | Sum.inr ⟨(a, l), h⟩ => ⟨a :: l, h⟩
  left_inv := by rintro ⟨_ | ⟨a, l⟩, h⟩ <;> rfl
  right_inv := by rintro (⟨⟨⟩, h⟩ | ⟨⟨a, l⟩, h⟩) <;> rfl

/-- For a class with finite sizes and no object of size `0`, `SEQ(A)` has finitely many objects
of size `n`, and their number satisfies `sₙ = [n = 0] + ∑_{i + j = n} aᵢ sⱼ`. -/
theorem finite_and_count_seq (hA : A.FiniteSizes) (h0 : A.count 0 = 0) (n : ℕ) :
    Finite {l : A.seq.Carrier // A.seq.size l = n} ∧
      A.seq.count n = (if n = 0 then 1 else 0) +
        ∑ p ∈ antidiagonal n, A.count p.1 * A.seq.count p.2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hprod : ∀ p ∈ antidiagonal n, Finite ({a : A.Carrier // A.size a = p.1} ×
        {l : A.seq.Carrier // A.seq.size l = p.2}) := fun p hp => by
      rcases Nat.eq_zero_or_pos p.1 with hp0 | hp0
      · have : IsEmpty {a : A.Carrier // A.size a = p.1} :=
          ⟨fun a => hA.size_ne_zero h0 a.val (a.property.trans hp0)⟩
        infer_instance
      · have := hA p.1
        have := (ih p.2 (by have := mem_antidiagonal.1 hp; omega)).1
        infer_instance
    obtain ⟨hfin, hcard⟩ := finite_and_count_prod n hprod
    refine ⟨Finite.of_equiv _ (seqSizeEquiv A n).symm, ?_⟩
    rw [count_def, Nat.card_congr (seqSizeEquiv A n), Nat.card_sum, ← count_def, hcard]
    congr 1
    split_ifs with h <;> simp [h]

/-- The sequence construction of a class with finite sizes and no object of size `0` has finite
sizes. -/
theorem FiniteSizes.seq (hA : A.FiniteSizes) (h0 : A.count 0 = 0) : A.seq.FiniteSizes :=
  fun n => (finite_and_count_seq hA h0 n).1

/-- **The sequence construction** over a semiring: if `A` has finite sizes and no object of size
`0`, then `SEQ(A)(x) = 1 + A(x) · SEQ(A)(x)`. -/
theorem ogf_seq_eq (R : Type*) [Semiring R] (hA : A.FiniteSizes) (h0 : A.count 0 = 0) :
    A.seq.ogf R = 1 + A.ogf R * A.seq.ogf R := by
  ext n
  rw [coeff_ogf, (finite_and_count_seq hA h0 n).2, map_add, coeff_one, coeff_mul]
  push_cast
  simp only [coeff_ogf]

/-- **The sequence construction** (Flajolet–Sedgewick, Theorem I.1): if `A` has finite sizes
and no object of size `0`, then `SEQ(A)` has finite sizes and `(1 - A(x)) · SEQ(A)(x) = 1`. -/
theorem ogf_seq (R : Type*) [Ring R] (hA : A.FiniteSizes) (h0 : A.count 0 = 0) :
    A.seq.FiniteSizes ∧ (1 - A.ogf R) * A.seq.ogf R = 1 := by
  refine ⟨hA.seq h0, ?_⟩
  rw [sub_mul, one_mul, sub_eq_iff_eq_add, ← ogf_seq_eq R hA h0]

/-! ### Lists of a fixed length -/

section ListPow

variable {α : Type u} (p : α → Prop) (w : α → ℕ)

/-- The lists of `k + 1` elements satisfying `p` with total weight `n` are the pairs, of size `n`,
of such an element and such a list of `k` elements, an element weighing `w` and a list the sum of
the weights of its entries. -/
private def listSuccEquiv (k n : ℕ) :
    {l : List α // l.length = k + 1 ∧ (∀ a ∈ l, p a) ∧ (l.map w).sum = n} ≃
      {x : ((CombinatorialClass.mk {a // p a} fun a => w a).prod
          (CombinatorialClass.mk {l : List α // l.length = k ∧ ∀ a ∈ l, p a}
            fun l => (l.val.map w).sum)).Carrier //
        CombinatorialClass.size _ x = n} where
  toFun
    | ⟨[], h⟩ => absurd h.1 (by simp)
    | ⟨a :: l, h⟩ => ⟨(⟨a, h.2.1 a List.mem_cons_self⟩,
        ⟨l, by simpa using h.1, fun b hb => h.2.1 b (List.mem_cons_of_mem a hb)⟩),
        by rw [size_prod]; simpa using h.2.2⟩
  invFun x := ⟨x.val.1.val :: x.val.2.val, by simp [x.val.2.property.1],
    List.forall_mem_cons.2 ⟨x.val.1.property, x.val.2.property.2⟩,
    by simpa using (size_prod _ _ x.val).symm.trans x.property⟩
  left_inv := by
    rintro ⟨_ | ⟨a, l⟩, h⟩
    · simp at h
    · rfl
  right_inv _ := rfl

/-- **Lists of a fixed length.** If finitely many elements satisfying `p` have each weight, then
finitely many lists of `k` such elements have total weight `n`, and they are counted by the
coefficient of `xⁿ` in the `k`-th power of the series `∑ᵢ #{a | p a ∧ w a = i} xⁱ`. -/
theorem finite_and_coeff_pow_powerSeriesMk_natCard (h : ∀ i, Finite {a // p a ∧ w a = i})
    (R : Type*) [Semiring R] (k n : ℕ) :
    Finite {l : List α // l.length = k ∧ (∀ a ∈ l, p a) ∧ (l.map w).sum = n} ∧
      coeff n ((PowerSeries.mk fun i => (Nat.card {a // p a ∧ w a = i} : R)) ^ k) =
        Nat.card {l : List α // l.length = k ∧ (∀ a ∈ l, p a) ∧ (l.map w).sum = n} := by
  induction k generalizing n with
  | zero =>
    let e : {l : List α // l.length = 0 ∧ (∀ a ∈ l, p a) ∧ (l.map w).sum = n} ≃
        {_u : Unit // n = 0} :=
      { toFun l := ⟨(), by obtain ⟨l, hl, -, rfl⟩ := l; simp [List.length_eq_zero_iff.1 hl]⟩
        invFun u := ⟨[], by simp [u.property]⟩
        left_inv := by rintro ⟨l, hl, -⟩; simp [List.length_eq_zero_iff.1 hl]
        right_inv _ := rfl }
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, pow_zero, coeff_one]
    split_ifs with hn <;> simp [hn]
  | succ k ih =>
    let eA (i : ℕ) : {a : {a // p a} // w a = i} ≃ {a // p a ∧ w a = i} :=
      Equiv.subtypeSubtypeEquivSubtypeInter p (w · = i)
    let eB (j : ℕ) :
        {l : {l : List α // l.length = k ∧ ∀ a ∈ l, p a} // (l.val.map w).sum = j} ≃
          {l : List α // l.length = k ∧ (∀ a ∈ l, p a) ∧ (l.map w).sum = j} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun l : List α => (l.map w).sum = j)).trans
        (Equiv.subtypeEquivRight fun _ => and_assoc)
    obtain ⟨hfin, hcard⟩ := finite_and_count_prod
      (A := CombinatorialClass.mk {a // p a} fun a => w a)
      (B := CombinatorialClass.mk {l : List α // l.length = k ∧ ∀ a ∈ l, p a}
        fun l => (l.val.map w).sum) n fun q _ =>
      have := h q.1
      have := (ih q.2).1
      have := Finite.of_equiv _ (eA q.1).symm
      have := Finite.of_equiv _ (eB q.2).symm
      inferInstance
    refine ⟨Finite.of_equiv _ (listSuccEquiv p w k n).symm, ?_⟩
    rw [Nat.card_congr (listSuccEquiv p w k n), ← count_def, hcard, pow_succ', coeff_mul]
    push_cast
    refine sum_congr rfl fun q _ => ?_
    rw [coeff_mk, (ih q.2).2, count_def, count_def, Nat.card_congr (eA q.1),
      Nat.card_congr (eB q.2)]

end ListPow

/-- **Sequences of a fixed length.** If `A` has finite sizes, the lists of `k` objects of total size
`n` are counted by the coefficient of `xⁿ` in `A(x)ᵏ`. -/
theorem coeff_ogf_pow (R : Type*) [Semiring R] (hA : A.FiniteSizes) (k n : ℕ) :
    coeff n (A.ogf R ^ k) =
      Nat.card {l : List A.Carrier // l.length = k ∧ (l.map A.size).sum = n} := by
  have h := (finite_and_coeff_pow_powerSeriesMk_natCard (fun _ : A.Carrier => True) A.size
    (by simpa using (finiteSizes_iff A).1 hA) R k n).2
  simpa [ogf_def, count_def] using h

end CombinatorialClass

end TauCeti
