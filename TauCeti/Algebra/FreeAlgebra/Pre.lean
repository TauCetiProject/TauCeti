/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Order.Sum.Order
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.Algebra.MvPolynomial.Support

/-!
# Algebraic operations and commutative normalization on `FreeAlgebra.Pre`

Mathlib's `FreeAlgebra.Pre R α` is the four-constructor syntax tree (scalar constants, variables,
addition, and multiplication) underlying `FreeAlgebra R α`, and `FreeAlgebra.liftFun R α` is its
structural evaluator into any `R`-algebra. This file adds:

* derived syntactic operations `FreeAlgebra.Pre.neg`, `FreeAlgebra.Pre.sub`, and variable renaming
  `FreeAlgebra.Pre.map`;
* `@[simp]` equations and transport lemmas for `FreeAlgebra.liftFun` (`FreeAlgebra.map_liftFun`,
  `FreeAlgebra.liftFun_map`), its comparison with `MvPolynomial.aeval`, `MvPolynomial.eval`, and
  `MvPolynomial.rename`, and classical representation existence (`MvPolynomial.exists_liftFun_X`);
* monomial and term-list builders `FreeAlgebra.Pre.ofMono` and `FreeAlgebra.Pre.ofTerms` together
  with their evaluation and injectivity lemmas;
* commutative canonical normalization `FreeAlgebra.Pre.commNormalize` (and
  `FreeAlgebra.Pre.commNormalizeSum` on `α ⊕ β`, keeping `Sum.inl` and `Sum.inr` variable blocks
  ordered and separated) into sorted sums of monomials with nonzero coefficients.

Commutative normalization normalizes modulo commutative polynomial relations
(`MvPolynomial α R`), not modulo the noncommutative relations of `FreeAlgebra R α`: two
expressions have the same `commNormalize` normal form if and only if they have the same image under
`FreeAlgebra.liftFun R α MvPolynomial.X`.
-/

public section

namespace FreeAlgebra.Pre

variable {R α β γ : Type*}

/-- Syntactic negation of a free-algebra pre-term. -/
def neg [One R] [Neg R] (e : Pre R α) : Pre R α :=
  mul (ofScalar (-1)) e

/-- Syntactic subtraction of free-algebra pre-terms. -/
def sub [One R] [Neg R] (p q : Pre R α) : Pre R α :=
  add p (neg q)

/-- Unfolding equation for syntactic negation `FreeAlgebra.Pre.neg`. -/
theorem neg_def [One R] [Neg R] (e : Pre R α) : e.neg = mul (ofScalar (-1)) e := (rfl)

/-- Unfolding equation for syntactic subtraction `FreeAlgebra.Pre.sub`. -/
theorem sub_def [One R] [Neg R] (p q : Pre R α) : sub p q = add p (neg q) := (rfl)

/-- Rename variables in a free-algebra pre-term. -/
def map (f : α → β) : Pre R α → Pre R β
  | of i => of (f i)
  | ofScalar c => ofScalar c
  | add p q => add (p.map f) (q.map f)
  | mul p q => mul (p.map f) (q.map f)

@[simp] theorem map_of (f : α → β) (i : α) : (of i : Pre R α).map f = of (f i) := (rfl)
@[simp] theorem map_ofScalar (f : α → β) (c : R) :
    (ofScalar c : Pre R α).map f = ofScalar c := (rfl)
@[simp] theorem map_add (f : α → β) (p q : Pre R α) :
    (add p q).map f = add (p.map f) (q.map f) := (rfl)
@[simp] theorem map_mul (f : α → β) (p q : Pre R α) :
    (mul p q).map f = mul (p.map f) (q.map f) := (rfl)
@[simp] theorem map_neg [One R] [Neg R] (f : α → β) (e : Pre R α) :
    e.neg.map f = (e.map f).neg := (rfl)
@[simp] theorem map_sub [One R] [Neg R] (f : α → β) (p q : Pre R α) :
    (sub p q).map f = sub (p.map f) (q.map f) := (rfl)

@[simp]
theorem map_id (e : Pre R α) : e.map id = e := by
  induction e <;> simp [*]

@[simp]
theorem map_comp (g : β → γ) (f : α → β) (e : Pre R α) :
    (e.map f).map g = e.map (g ∘ f) := by
  induction e <;> simp [*]

end FreeAlgebra.Pre

namespace FreeAlgebra

variable {R α β A B : Type*}

section LiftFun

variable [CommSemiring R] [Semiring A] [Algebra R A]

@[simp] theorem liftFun_of (f : α → A) (i : α) :
    liftFun R α f (.of i) = f i := (rfl)
@[simp] theorem liftFun_ofScalar (f : α → A) (c : R) :
    liftFun R α f (.ofScalar c) = algebraMap R A c := (rfl)
@[simp] theorem liftFun_add (f : α → A) (p q : Pre R α) :
    liftFun R α f (.add p q) = liftFun R α f p + liftFun R α f q := (rfl)
@[simp] theorem liftFun_mul (f : α → A) (p q : Pre R α) :
    liftFun R α f (.mul p q) = liftFun R α f p * liftFun R α f q := (rfl)

@[simp]
theorem liftFun_map (f : α → β) (g : β → A) (e : Pre R α) :
    liftFun R β g (e.map f) = liftFun R α (g ∘ f) e := by
  induction e <;> simp [*]

/-- Applying an `R`-algebra homomorphism commutes with `FreeAlgebra.liftFun`. -/
theorem map_liftFun [Semiring B] [Algebra R B] (φ : A →ₐ[R] B) (f : α → A) (e : Pre R α) :
    φ (liftFun R α f e) = liftFun R α (φ ∘ f) e := by
  induction e <;> simp [*]

end LiftFun

section LiftFunRing

variable [CommRing R] [Ring A] [Algebra R A]

@[simp]
theorem liftFun_neg (f : α → A) (e : Pre R α) :
    liftFun R α f e.neg = -liftFun R α f e := by
  simp [Pre.neg]

@[simp]
theorem liftFun_sub (f : α → A) (p q : Pre R α) :
    liftFun R α f (Pre.sub p q) = liftFun R α f p - liftFun R α f q := by
  simp [Pre.sub, sub_eq_add_neg]

end LiftFunRing

section LiftFunMvPolynomial

variable [CommSemiring R]

/-- Evaluating the multivariate polynomial decoded by `liftFun R α MvPolynomial.X` via
`MvPolynomial.aeval v` agrees with `liftFun R α v`. -/
@[simp]
theorem aeval_liftFun_X [CommSemiring A] [Algebra R A] (v : α → A) (e : Pre R α) :
    MvPolynomial.aeval v (liftFun R α (MvPolynomial.X (R := R)) e) = liftFun R α v e := by
  rw [map_liftFun]
  congr 1
  ext i
  simp

/-- Evaluating the multivariate polynomial decoded by `liftFun R α MvPolynomial.X` via
`MvPolynomial.eval v` agrees with `liftFun R α v`. -/
@[simp]
theorem eval_liftFun_X (v : α → R) (e : Pre R α) :
    MvPolynomial.eval v (liftFun R α (MvPolynomial.X (R := R)) e) = liftFun R α v e := by
  simpa only [MvPolynomial.aeval_eq_eval] using aeval_liftFun_X (R := R) (A := R) v e

/-- Renaming variables commutes with decoding into `MvPolynomial α R`. -/
@[simp]
theorem rename_liftFun_X (f : α → β) (e : Pre R α) :
    MvPolynomial.rename f (liftFun R α (MvPolynomial.X (R := R)) e) =
      liftFun R β (MvPolynomial.X (R := R)) (e.map f) := by
  rw [map_liftFun, liftFun_map]
  congr 1
  ext i
  simp

end LiftFunMvPolynomial

end FreeAlgebra

/-- Every multivariate polynomial over a commutative semiring is represented by some
`FreeAlgebra.Pre R α` under `FreeAlgebra.liftFun R α MvPolynomial.X`. This is an existence
statement, not a computable reification algorithm. -/
theorem MvPolynomial.exists_liftFun_X {R α : Type*} [CommSemiring R] (p : MvPolynomial α R) :
    ∃ e : FreeAlgebra.Pre R α, FreeAlgebra.liftFun R α MvPolynomial.X e = p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨.ofScalar c, rfl⟩
  | add p q hp hq =>
    obtain ⟨ep, rfl⟩ := hp
    obtain ⟨eq, rfl⟩ := hq
    exact ⟨.add ep eq, rfl⟩
  | mul_X p i hp =>
    obtain ⟨ep, rfl⟩ := hp
    exact ⟨.mul ep (.of i), rfl⟩

namespace FreeAlgebra.Pre

variable {R α β : Type*}

section OfTerms

/-- Build a monomial pre-term as a right-associated product of variables ending in `ofScalar 1`. -/
def ofMono [One R] (m : List α) : Pre R α :=
  m.foldr (fun a acc => mul (of a) acc) (ofScalar 1)

@[simp] theorem ofMono_nil [One R] : ofMono ([] : List α) = (ofScalar 1 : Pre R α) := (rfl)

@[simp] theorem ofMono_cons [One R] (a : α) (m : List α) :
    ofMono (a :: m) = (mul (of a) (ofMono m) : Pre R α) := (rfl)

@[simp]
theorem ofMono_map [One R] (f : α → β) (m : List α) :
    (ofMono m : Pre R α).map f = ofMono (m.map f) := by
  induction m <;> simp [*]

/-- Evaluating `ofMono m` gives the product of the assigned values of its variables. -/
@[simp]
theorem liftFun_ofMono [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (v : α → A) (m : List α) :
    liftFun R α v (ofMono m) = (m.map v).prod := by
  induction m <;> simp [*]

/-- `ofMono` is injective on variable lists. -/
theorem ofMono_injective [One R] : Function.Injective (ofMono (R := R) (α := α)) := by
  intro m₁ m₂ h
  induction m₁ generalizing m₂ with
  | nil => cases m₂ with | nil => rfl | cons b m₂ => simp [ofMono_nil, ofMono_cons] at h
  | cons a m₁ ih =>
    cases m₂ with
    | nil => simp [ofMono_nil, ofMono_cons] at h
    | cons b m₂ =>
      simp only [ofMono_cons, mul.injEq, of.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

/-- Build a pre-term as a right-associated sum of scalar multiples of monomials ending in
`ofScalar 0`. -/
def ofTerms [Zero R] [One R] (l : List (R × List α)) : Pre R α :=
  l.foldr (fun t acc => add (mul (ofScalar t.1) (ofMono t.2)) acc) (ofScalar 0)

@[simp] theorem ofTerms_nil [Zero R] [One R] :
    ofTerms ([] : List (R × List α)) = (ofScalar 0 : Pre R α) := (rfl)

@[simp] theorem ofTerms_cons [Zero R] [One R] (t : R × List α) (l : List (R × List α)) :
    ofTerms (t :: l) = add (mul (ofScalar t.1) (ofMono t.2)) (ofTerms l) := (rfl)

@[simp]
theorem ofTerms_map [Zero R] [One R] (f : α → β) (l : List (R × List α)) :
    (ofTerms l).map f = ofTerms (l.map (Prod.map id (List.map f))) := by
  induction l <;> simp [*]

/-- Evaluating `ofTerms l` gives the sum of each scalar times the product of its monomial
variables. -/
@[simp]
theorem liftFun_ofTerms [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
    (v : α → A) (l : List (R × List α)) :
    liftFun R α v (ofTerms l) =
      (l.map fun t => algebraMap R A t.1 * (t.2.map v).prod).sum := by
  induction l <;> simp [*]

/-- `ofTerms` is injective on term lists. -/
theorem ofTerms_injective [Zero R] [One R] : Function.Injective (ofTerms (R := R) (α := α)) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons s l₂ => simp [ofTerms_nil, ofTerms_cons] at h
  | cons t l₁ ih =>
    cases l₂ with
    | nil => simp [ofTerms_nil, ofTerms_cons] at h
    | cons s l₂ =>
      simp only [ofTerms_cons, add.injEq, mul.injEq, ofScalar.injEq] at h
      exact congrArg₂ List.cons (Prod.ext h.1.1 (ofMono_injective h.1.2)) (ih h.2)

end OfTerms

section CommNormalize

/-- A term list is canonical if its monomials are strictly increasing in the lexicographic list
order, every coefficient is nonzero, and every monomial variable list is sorted. -/
def IsCanonical [Zero R] [LinearOrder α] (l : List (R × List α)) : Prop :=
  l.Pairwise (fun t₁ t₂ => t₁.2 < t₂.2) ∧ ∀ t ∈ l, t.1 ≠ 0 ∧ t.2.Pairwise (· ≤ ·)

/-- Unfolding characterization of `IsCanonical`. -/
theorem isCanonical_iff [Zero R] [LinearOrder α] {l : List (R × List α)} :
    IsCanonical l ↔
      l.Pairwise (fun t₁ t₂ => t₁.2 < t₂.2) ∧ ∀ t ∈ l, t.1 ≠ 0 ∧ t.2.Pairwise (· ≤ ·) :=
  Iff.rfl

/-- The empty term list is canonical. -/
@[simp]
theorem isCanonical_nil [Zero R] [LinearOrder α] : IsCanonical ([] : List (R × List α)) :=
  ⟨.nil, by simp⟩

/-- Insert a term `(c, m)` into a canonical list of terms, combining equal monomials and dropping
zero coefficients. -/
def commInsertTerm [AddCommMonoid R] [DecidableEq R] [LinearOrder α]
    (t : R × List α) : List (R × List α) → List (R × List α)
  | [] => if t.1 = 0 then [] else [t]
  | s :: l =>
    if t.1 = 0 then s :: l
    else if t.2 < s.2 then t :: s :: l
    else if t.2 = s.2 then
      if t.1 + s.1 = 0 then l else (t.1 + s.1, s.2) :: l
    else s :: commInsertTerm t l

@[simp]
theorem commInsertTerm_nil [AddCommMonoid R] [DecidableEq R] [LinearOrder α]
    (t : R × List α) : commInsertTerm t [] = if t.1 = 0 then [] else [t] := (rfl)

@[simp]
theorem commInsertTerm_cons [AddCommMonoid R] [DecidableEq R] [LinearOrder α]
    (t s : R × List α) (l : List (R × List α)) :
    commInsertTerm t (s :: l) =
      if t.1 = 0 then s :: l
      else if t.2 < s.2 then t :: s :: l
      else if t.2 = s.2 then
        if t.1 + s.1 = 0 then l else (t.1 + s.1, s.2) :: l
      else s :: commInsertTerm t l := (rfl)

private theorem snd_mem_commInsertTerm_subset [AddCommMonoid R] [DecidableEq R] [LinearOrder α]
    {t : R × List α} {l : List (R × List α)} {v : R × List α}
    (hv : v ∈ commInsertTerm t l) : v.2 = t.2 ∨ v ∈ l := by
  induction l with
  | nil =>
    rw [commInsertTerm_nil] at hv
    split_ifs at hv <;> simp_all
  | cons r l ih =>
    rw [commInsertTerm_cons] at hv
    split_ifs at hv with h0 hlt heq hsum
    · exact Or.inr hv
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl rfl
      · exact Or.inr hv
    · exact Or.inr (List.mem_cons_of_mem _ hv)
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl heq.symm
      · exact Or.inr (List.mem_cons_of_mem _ hv)
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr (List.mem_cons_self ..)
      · exact (ih hv).imp_right (List.mem_cons_of_mem _)

/-- Inserting a term with a sorted monomial into a canonical term list preserves canonicality. -/
theorem isCanonical_commInsertTerm [AddCommMonoid R] [DecidableEq R] [LinearOrder α]
    {t : R × List α} (ht : t.2.Pairwise (· ≤ ·))
    {l : List (R × List α)} (hl : IsCanonical l) : IsCanonical (commInsertTerm t l) := by
  induction l with
  | nil =>
    rw [commInsertTerm_nil]
    split_ifs with h
    · exact isCanonical_nil
    · exact ⟨List.pairwise_singleton _ _, by simpa [h] using ht⟩
  | cons s l ih =>
    obtain ⟨hpair, hmem⟩ := hl
    obtain ⟨hslt, hpair'⟩ := List.pairwise_cons.1 hpair
    have hs := hmem s (List.mem_cons_self ..)
    have hmem' : ∀ u ∈ l, u.1 ≠ 0 ∧ u.2.Pairwise (· ≤ ·) :=
      fun u hu => hmem u (List.mem_cons_of_mem _ hu)
    rw [commInsertTerm_cons]
    split_ifs with h0 hlt heq hsum
    · exact ⟨hpair, hmem⟩
    · refine ⟨List.pairwise_cons.2 ⟨fun u hu => ?_, hpair⟩, ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact hlt
        · exact hlt.trans (hslt u hu)
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨h0, ht⟩
        · exact hmem u hu
    · exact ⟨hpair', hmem'⟩
    · refine ⟨List.pairwise_cons.2 ⟨hslt, hpair'⟩, ?_⟩
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨hsum, hs.2⟩
      · exact hmem' u hu
    · have hih := ih ⟨hpair', hmem'⟩
      have hsgt : s.2 < t.2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      refine ⟨List.pairwise_cons.2 ⟨fun u hu => ?_, hih.1⟩, ?_⟩
      · rcases snd_mem_commInsertTerm_subset hu with heq' | hu
        · rw [heq']; exact hsgt
        · exact hslt u hu
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hs
        · exact hih.2 u hu

/-- Add two term lists by inserting all terms of the first into the second via
`commInsertTerm`. -/
def addTerms [AddCommMonoid R] [DecidableEq R] [LinearOrder α]
    (l₁ l₂ : List (R × List α)) : List (R × List α) :=
  l₁.foldr commInsertTerm l₂

@[simp]
theorem addTerms_nil [AddCommMonoid R] [DecidableEq R] [LinearOrder α]
    (l₂ : List (R × List α)) : addTerms ([] : List (R × List α)) l₂ = l₂ := (rfl)

@[simp]
theorem addTerms_cons [AddCommMonoid R] [DecidableEq R] [LinearOrder α]
    (t : R × List α) (l₁ l₂ : List (R × List α)) :
    addTerms (t :: l₁) l₂ = commInsertTerm t (addTerms l₁ l₂) := (rfl)

/-- Unfolding equation for `addTerms`. -/
theorem addTerms_def [AddCommMonoid R] [DecidableEq R] [LinearOrder α]
    (l₁ l₂ : List (R × List α)) : addTerms l₁ l₂ = l₁.foldr commInsertTerm l₂ := (rfl)

/-- Adding a list of terms with sorted monomials into a canonical term list preserves
canonicality. -/
theorem isCanonical_addTerms [AddCommMonoid R] [DecidableEq R] [LinearOrder α]
    {l₁ l₂ : List (R × List α)}
    (h₁ : ∀ t ∈ l₁, t.2.Pairwise (· ≤ ·)) (h₂ : IsCanonical l₂) :
    IsCanonical (addTerms l₁ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons t l₁ ih =>
    exact isCanonical_commInsertTerm (h₁ t (List.mem_cons_self ..))
      (ih fun u hu => h₁ u (List.mem_cons_of_mem _ hu))

/-- Multiply two term lists distributively, sorting each product monomial and combining
like terms via `commInsertTerm`. -/
def mulTerms [AddCommMonoid R] [Mul R] [DecidableEq R] [LinearOrder α]
    (l₁ l₂ : List (R × List α)) : List (R × List α) :=
  l₁.foldr (fun t₁ acc =>
    l₂.foldr (fun t₂ acc' =>
      commInsertTerm (t₁.1 * t₂.1, (t₁.2 ++ t₂.2).insertionSort (· ≤ ·)) acc') acc) []

@[simp]
theorem mulTerms_nil [AddCommMonoid R] [Mul R] [DecidableEq R] [LinearOrder α]
    (l₂ : List (R × List α)) : mulTerms ([] : List (R × List α)) l₂ = [] := (rfl)

/-- Unfolding equation for `mulTerms`. -/
theorem mulTerms_def [AddCommMonoid R] [Mul R] [DecidableEq R] [LinearOrder α]
    (l₁ l₂ : List (R × List α)) :
    mulTerms l₁ l₂ = l₁.foldr (fun t₁ acc =>
      l₂.foldr (fun t₂ acc' =>
        commInsertTerm (t₁.1 * t₂.1, (t₁.2 ++ t₂.2).insertionSort (· ≤ ·)) acc') acc) [] := (rfl)

/-- Multiplying any two term lists produces a canonical term list. -/
theorem isCanonical_mulTerms [AddCommMonoid R] [Mul R] [DecidableEq R] [LinearOrder α]
    (l₁ l₂ : List (R × List α)) : IsCanonical (mulTerms l₁ l₂) := by
  have inner (t₁ : R × List α) (l : List (R × List α))
      (acc : List (R × List α)) (hacc : IsCanonical acc) :
      IsCanonical (l.foldr (fun t₂ acc' =>
        commInsertTerm (t₁.1 * t₂.1, (t₁.2 ++ t₂.2).insertionSort (· ≤ ·)) acc') acc) := by
    induction l with
    | nil => exact hacc
    | cons t₂ l ih =>
      exact isCanonical_commInsertTerm (List.pairwise_insertionSort (· ≤ ·) (t₁.2 ++ t₂.2)) ih
  induction l₁ with
  | nil => exact isCanonical_nil
  | cons t₁ l₁ ih => exact inner t₁ l₂ _ ih

private noncomputable def evalTerms [CommSemiring R] [LinearOrder α]
    (l : List (R × List α)) : MvPolynomial α R :=
  (l.map fun t => MvPolynomial.monomial (Multiset.toFinsupp (t.2 : Multiset α)) t.1).sum

private theorem evalTerms_nil [CommSemiring R] [LinearOrder α] :
    evalTerms ([] : List (R × List α)) = 0 := by
  simp [evalTerms]

private theorem evalTerms_cons [CommSemiring R] [LinearOrder α]
    (t : R × List α) (l : List (R × List α)) :
    evalTerms (t :: l) =
      MvPolynomial.monomial (Multiset.toFinsupp (t.2 : Multiset α)) t.1 + evalTerms l := by
  simp [evalTerms]

private theorem liftFun_X_ofTerms_eq_evalTerms [CommSemiring R] [LinearOrder α]
    (l : List (R × List α)) :
    liftFun R α (MvPolynomial.X (R := R)) (ofTerms l) = evalTerms l := by
  rw [liftFun_ofTerms, evalTerms]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [← Multiset.prod_coe, ← Multiset.map_coe, TauCeti.prod_map_X_eq_monomial,
    MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]

variable [CommSemiring R] [DecidableEq R] [LinearOrder α]

private theorem evalTerms_commInsertTerm (t : R × List α) (l : List (R × List α)) :
    evalTerms (commInsertTerm t l) =
      MvPolynomial.monomial (Multiset.toFinsupp (t.2 : Multiset α)) t.1 + evalTerms l := by
  induction l with
  | nil =>
    rw [commInsertTerm_nil]
    split_ifs with h <;> simp [evalTerms_nil, evalTerms_cons, h]
  | cons s l ih =>
    rw [commInsertTerm_cons]
    split_ifs with h0 hlt heq hsum
    · simp [h0]
    · simp [evalTerms_cons]
    · simp only [evalTerms_cons, ← add_assoc, heq]
      rw [← _root_.map_add, hsum, map_zero, zero_add]
    · simp only [evalTerms_cons, ← add_assoc, heq]
      rw [← _root_.map_add]
    · simp only [evalTerms_cons, ih, add_left_comm]

private theorem evalTerms_addTerms (l₁ l₂ : List (R × List α)) :
    evalTerms (addTerms l₁ l₂) = evalTerms l₁ + evalTerms l₂ := by
  induction l₁ with
  | nil => simp [evalTerms_nil]
  | cons t l₁ ih =>
    rw [addTerms_cons, evalTerms_commInsertTerm, ih, evalTerms_cons, add_assoc]

private theorem evalTerms_mulTerms (l₁ l₂ : List (R × List α)) :
    evalTerms (mulTerms l₁ l₂) = evalTerms l₁ * evalTerms l₂ := by
  have inner (t₁ : R × List α) (l : List (R × List α)) (acc : List (R × List α)) :
      evalTerms (l.foldr (fun t₂ acc' =>
        commInsertTerm (t₁.1 * t₂.1, (t₁.2 ++ t₂.2).insertionSort (· ≤ ·)) acc') acc) =
      MvPolynomial.monomial (Multiset.toFinsupp (t₁.2 : Multiset α)) t₁.1 * evalTerms l +
        evalTerms acc := by
    induction l with
    | nil => simp [evalTerms_nil]
    | cons t₂ l ih =>
      have hmerge :
          Multiset.toFinsupp (((t₁.2 ++ t₂.2).insertionSort (· ≤ ·)) : Multiset α) =
          Multiset.toFinsupp (t₁.2 : Multiset α) + Multiset.toFinsupp (t₂.2 : Multiset α) := by
        rw [Multiset.coe_eq_coe.2 (List.perm_insertionSort (· ≤ ·) (t₁.2 ++ t₂.2)),
          ← Multiset.coe_add, Multiset.toFinsupp_add]
      rw [List.foldr_cons, evalTerms_commInsertTerm, ih, evalTerms_cons, hmerge,
        mul_add, MvPolynomial.monomial_mul_monomial]
      simp only [add_assoc, add_left_comm]
  induction l₁ with
  | nil => simp [evalTerms_nil]
  | cons t₁ l₁ ih =>
    rw [mulTerms_def, List.foldr_cons, inner, ← mulTerms_def, ih, evalTerms_cons, add_mul]

/-- Compute the canonical sorted term list of a pre-term modulo commutative polynomial
relations. -/
def commTerms : Pre R α → List (R × List α)
  | ofScalar c => if c = 0 then [] else [(c, [])]
  | of i => if (1 : R) = 0 then [] else [(1, [i])]
  | add p q => addTerms (commTerms p) (commTerms q)
  | mul p q => mulTerms (commTerms p) (commTerms q)

@[simp] theorem commTerms_ofScalar (c : R) :
    commTerms (ofScalar c : Pre R α) = if c = 0 then [] else [(c, [])] := (rfl)
@[simp] theorem commTerms_of (i : α) :
    commTerms (of i : Pre R α) = if (1 : R) = 0 then [] else [(1, [i])] := (rfl)
@[simp] theorem commTerms_add (p q : Pre R α) :
    commTerms (add p q) = addTerms (commTerms p) (commTerms q) := (rfl)
@[simp] theorem commTerms_mul (p q : Pre R α) :
    commTerms (mul p q) = mulTerms (commTerms p) (commTerms q) := (rfl)

private theorem evalTerms_commTerms (e : Pre R α) :
    evalTerms (commTerms e) = liftFun R α (MvPolynomial.X (R := R)) e := by
  induction e with
  | ofScalar c =>
    rw [commTerms_ofScalar]
    split_ifs with h <;> simp [evalTerms_nil, evalTerms_cons, h]
  | of i =>
    rw [commTerms_of]
    split_ifs with h
    · simp only [evalTerms_nil, liftFun_of]
      have : Subsingleton R := subsingleton_of_zero_eq_one h.symm
      exact Subsingleton.elim _ _
    · simp [evalTerms_nil, evalTerms_cons, MvPolynomial.X]
  | add p q hp hq =>
    rw [commTerms_add, evalTerms_addTerms, hp, hq, liftFun_add]
  | mul p q hp hq =>
    rw [commTerms_mul, evalTerms_mulTerms, hp, hq, liftFun_mul]

/-- `commTerms e` is always a canonical term list. -/
theorem isCanonical_commTerms (e : Pre R α) : IsCanonical (commTerms e) := by
  induction e with
  | ofScalar c =>
    rw [commTerms_ofScalar]
    split_ifs with h
    · exact isCanonical_nil
    · exact ⟨List.pairwise_singleton _ _, by simp [h]⟩
  | of i =>
    rw [commTerms_of]
    split_ifs with h
    · exact isCanonical_nil
    · exact ⟨List.pairwise_singleton _ _, by simp [h]⟩
  | add p q hp hq =>
    rw [commTerms_add]
    exact isCanonical_addTerms (fun t ht => (hp.2 t ht).2) hq
  | mul _ _ _ _ =>
    rw [commTerms_mul]
    exact isCanonical_mulTerms _ _

omit [DecidableEq R] in
private theorem coeff_evalTerms_eq_iff_mem {l : List (R × List α)} (hl : IsCanonical l)
    {c : R} {m : List α} (hm : m.Pairwise (· ≤ ·)) (hc : c ≠ 0) :
    (evalTerms l).coeff (Multiset.toFinsupp (m : Multiset α)) = c ↔ (c, m) ∈ l := by
  classical
  let exp : R × List α → α →₀ ℕ := fun t => Multiset.toFinsupp (t.2 : Multiset α)
  have hnodup : l.Nodup := hl.1.imp fun h heq => ne_of_lt h (congrArg Prod.snd heq)
  have hnodup_snd : (l.map Prod.snd).Nodup := (hl.1.map Prod.snd fun _ _ h => h).nodup
  have heval : evalTerms l = ∑ t ∈ l.toFinset, MvPolynomial.monomial (exp t) t.1 :=
    (List.sum_toFinset _ hnodup).symm
  have hinj : Set.InjOn exp (l.toFinset : Set (R × List α)) := by
    intro t₁ ht₁ t₂ ht₂ h
    have ht₁' : t₁ ∈ l := List.mem_toFinset.1 (Finset.mem_coe.1 ht₁)
    have ht₂' : t₂ ∈ l := List.mem_toFinset.1 (Finset.mem_coe.1 ht₂)
    have hsnd : t₁.2 = t₂.2 :=
      (Multiset.coe_eq_coe.1 (Multiset.toFinsupp.injective h)).eq_of_pairwise'
        (hl.2 t₁ ht₁').2 (hl.2 t₂ ht₂').2
    exact List.inj_on_of_nodup_map hnodup_snd ht₁' ht₂' hsnd
  rw [heval]
  constructor
  · intro hcoeff
    have hmem_supp :
        Multiset.toFinsupp (m : Multiset α) ∈
          (∑ t ∈ l.toFinset, MvPolynomial.monomial (exp t) t.1).support :=
      MvPolynomial.mem_support_iff.2 (hcoeff.symm ▸ hc)
    obtain ⟨u, hu', huexp⟩ := Finset.mem_image.1
      (MvPolynomial.support_sum_monomial_subset l.toFinset exp Prod.fst hmem_supp)
    have hu : u ∈ l := List.mem_toFinset.1 hu'
    have hum : u.2 = m :=
      (Multiset.coe_eq_coe.1 (Multiset.toFinsupp.injective huexp)).eq_of_pairwise'
        (hl.2 u hu).2 hm
    have huc : u.1 = c := by
      have h1 := MvPolynomial.coeff_sum_monomial_of_injOn (w := Prod.fst) hinj hu'
      rw [huexp, hcoeff] at h1
      exact h1.symm
    exact (Prod.ext huc hum : u = (c, m)) ▸ hu
  · intro hmem
    exact MvPolynomial.coeff_sum_monomial_of_injOn hinj (List.mem_toFinset.2 hmem)

omit [DecidableEq R] in
private theorem mem_of_isCanonical_of_evalTerms_eq {l l' : List (R × List α)}
    (hl : IsCanonical l) (hl' : IsCanonical l') (h : evalTerms l = evalTerms l')
    {t : R × List α} (ht : t ∈ l) : t ∈ l' := by
  obtain ⟨hc, hm⟩ := hl.2 t ht
  exact (coeff_evalTerms_eq_iff_mem hl' hm hc).1 <|
    h ▸ (coeff_evalTerms_eq_iff_mem hl hm hc).2 ht

omit [DecidableEq R] in
private theorem eq_of_isCanonical_of_evalTerms_eq {l₁ l₂ : List (R × List α)}
    (h₁ : IsCanonical l₁) (h₂ : IsCanonical l₂) (he : evalTerms l₁ = evalTerms l₂) : l₁ = l₂ := by
  let r : (R × List α) → (R × List α) → Prop := fun x y => x.2 < y.2
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm r := ⟨fun _ _ h h' => (lt_asymm h h').elim⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) h₁.1 h₂.1 fun _ =>
    ⟨mem_of_isCanonical_of_evalTerms_eq h₁ h₂ he, mem_of_isCanonical_of_evalTerms_eq h₂ h₁ he.symm⟩

/-- Recursively normalize a pre-term into a canonical sorted sum of monomials modulo commutative
polynomial relations, combining like terms and dropping zero terms. -/
def commNormalize (e : Pre R α) : Pre R α :=
  ofTerms (commTerms e)

/-- Unfolding equation for `commNormalize`. -/
theorem commNormalize_eq (e : Pre R α) : e.commNormalize = ofTerms (commTerms e) := (rfl)

/-- Commutative normalization preserves the decoded multivariate polynomial. -/
theorem liftFun_X_commNormalize (e : Pre R α) :
    liftFun R α (MvPolynomial.X (R := R)) e.commNormalize =
      liftFun R α (MvPolynomial.X (R := R)) e := by
  rw [commNormalize_eq, liftFun_X_ofTerms_eq_evalTerms, evalTerms_commTerms]

/-- Commutative normalization preserves evaluation in every commutative `R`-algebra. -/
@[simp]
theorem liftFun_commNormalize {A : Type*} [CommSemiring A] [Algebra R A]
    (v : α → A) (e : Pre R α) :
    liftFun R α v e.commNormalize = liftFun R α v e := by
  rw [← aeval_liftFun_X v e.commNormalize, liftFun_X_commNormalize, aeval_liftFun_X]

/-- Every `commNormalize`-normalized pre-term is `ofTerms l` for some canonical term list `l`. -/
theorem exists_isCanonical_commNormalize (e : Pre R α) :
    ∃ l : List (R × List α), IsCanonical l ∧ e.commNormalize = ofTerms l :=
  ⟨commTerms e, isCanonical_commTerms e, rfl⟩

/-- Two pre-terms have the same `commNormalize` normal form if and only if they denote the same
multivariate polynomial. -/
theorem commNormalize_eq_iff (e₁ e₂ : Pre R α) :
    e₁.commNormalize = e₂.commNormalize ↔
      liftFun R α (MvPolynomial.X (R := R)) e₁ = liftFun R α (MvPolynomial.X (R := R)) e₂ := by
  constructor
  · intro h
    rw [← liftFun_X_commNormalize e₁, ← liftFun_X_commNormalize e₂, h]
  · intro h
    have he : evalTerms (commTerms e₁) = evalTerms (commTerms e₂) := by
      rwa [evalTerms_commTerms, evalTerms_commTerms]
    exact congrArg ofTerms (eq_of_isCanonical_of_evalTerms_eq
      (isCanonical_commTerms e₁) (isCanonical_commTerms e₂) he)

/-- `commNormalize` leaves `ofTerms l` unchanged whenever `l` is canonical. -/
theorem commNormalize_ofTerms {l : List (R × List α)} (hl : IsCanonical l) :
    (ofTerms l).commNormalize = ofTerms l := by
  have he : evalTerms (commTerms (ofTerms l)) = evalTerms l := by
    rw [evalTerms_commTerms, liftFun_X_ofTerms_eq_evalTerms]
  exact congrArg ofTerms
    (eq_of_isCanonical_of_evalTerms_eq (isCanonical_commTerms (ofTerms l)) hl he)

/-- `commNormalize` is idempotent. -/
@[simp]
theorem commNormalize_commNormalize (e : Pre R α) :
    e.commNormalize.commNormalize = e.commNormalize :=
  (commNormalize_eq_iff _ _).2 (liftFun_X_commNormalize e)

/-- Normalizing the zero scalar yields the zero scalar. -/
@[simp]
theorem commNormalize_ofScalar_zero : (ofScalar 0 : Pre R α).commNormalize = ofScalar 0 := by
  simpa only [ofTerms_nil] using commNormalize_ofTerms (isCanonical_nil (R := R) (α := α))

end CommNormalize

section CommNormalizeSum

variable [CommSemiring R] [DecidableEq R] [LinearOrder α] [LinearOrder β]

/-- Commutative canonical normalization on a sum variable type `α ⊕ β`, using the lexicographic
sum order so that `Sum.inl` and `Sum.inr` variable blocks remain separated and ordered. -/
def commNormalizeSum (e : Pre R (α ⊕ β)) : Pre R (α ⊕ β) :=
  (e.map toLex).commNormalize.map ofLex

/-- `commNormalizeSum` is `commNormalize` transported across the lexicographic sum order. -/
theorem commNormalizeSum_eq (e : Pre R (α ⊕ β)) :
    e.commNormalizeSum = (e.map toLex).commNormalize.map ofLex := (rfl)

/-- `commNormalizeSum` preserves the decoded multivariate polynomial. -/
theorem liftFun_X_commNormalizeSum (e : Pre R (α ⊕ β)) :
    liftFun R (α ⊕ β) (MvPolynomial.X (R := R)) e.commNormalizeSum =
      liftFun R (α ⊕ β) (MvPolynomial.X (R := R)) e := by
  rw [commNormalizeSum_eq, ← rename_liftFun_X, liftFun_X_commNormalize, ← rename_liftFun_X,
    MvPolynomial.rename_rename]
  have hid : (ofLex : α ⊕ₗ β → α ⊕ β) ∘ toLex = id := funext ofLex_toLex
  rw [hid, MvPolynomial.rename_id_apply]

/-- `commNormalizeSum` preserves evaluation in every commutative `R`-algebra. -/
@[simp]
theorem liftFun_commNormalizeSum {A : Type*} [CommSemiring A] [Algebra R A]
    (v : α ⊕ β → A) (e : Pre R (α ⊕ β)) :
    liftFun R (α ⊕ β) v e.commNormalizeSum = liftFun R (α ⊕ β) v e := by
  rw [← aeval_liftFun_X v e.commNormalizeSum, liftFun_X_commNormalizeSum, aeval_liftFun_X]

omit [CommSemiring R] [DecidableEq R] in
private theorem isCanonical_map_toLex_iff [Zero R] (l : List (R × List (α ⊕ β))) :
    IsCanonical (l.map (Prod.map id (List.map toLex))) ↔
      l.Pairwise (fun t₁ t₂ => List.Lex (Sum.Lex (· < ·) (· < ·)) t₁.2 t₂.2) ∧
        ∀ t ∈ l, t.1 ≠ 0 ∧ t.2.Pairwise (Sum.Lex (· ≤ ·) (· ≤ ·)) := by
  have hlt (m₁ m₂ : List (α ⊕ β)) :
      m₁.map toLex < m₂.map toLex ↔ List.Lex (Sum.Lex (· < ·) (· < ·)) m₁ m₂ :=
    (@List.map_lt_map_iff_of_injective _ _ ⟨Sum.Lex (· < ·) (· < ·)⟩ _
      toLex (fun _ _ => Sum.Lex.toLex_lt_toLex) toLex.injective).trans
      (@List.lt_iff_lex_lt (α ⊕ β) ⟨Sum.Lex (· < ·) (· < ·)⟩ m₁ m₂)
  simp only [IsCanonical, List.pairwise_map, List.forall_mem_map, Prod.map_fst, Prod.map_snd, id_eq,
    hlt, Sum.Lex.toLex_le_toLex]

/-- Every `commNormalizeSum`-normalized pre-term is `ofTerms l` for a term list whose monomials
are strictly increasing in the lexicographic sum order, have nonzero coefficients, and list all
`Sum.inl` variables in order before all `Sum.inr` variables. -/
theorem exists_commNormalizeSum_eq_ofTerms (e : Pre R (α ⊕ β)) :
    ∃ l : List (R × List (α ⊕ β)),
      l.Pairwise (fun t₁ t₂ => List.Lex (Sum.Lex (· < ·) (· < ·)) t₁.2 t₂.2) ∧
        (∀ t ∈ l, t.1 ≠ 0 ∧ t.2.Pairwise (Sum.Lex (· ≤ ·) (· ≤ ·))) ∧
        e.commNormalizeSum = ofTerms l := by
  obtain ⟨l, hl, he⟩ := exists_isCanonical_commNormalize (e.map toLex)
  let l' : List (R × List (α ⊕ β)) := l.map (Prod.map id (List.map ofLex))
  have hback : l'.map (Prod.map id (List.map toLex)) = l := by
    simp [l', List.map_map, Function.comp_def, Prod.map]
  obtain ⟨hpair, hmem⟩ := (isCanonical_map_toLex_iff l').1 (hback.symm ▸ hl)
  refine ⟨l', hpair, hmem, ?_⟩
  rw [commNormalizeSum_eq, he, ofTerms_map]

/-- `commNormalizeSum` leaves `ofTerms l` unchanged whenever `l` is canonical for the lexicographic
sum order (with `Sum.inl` variables ordered before `Sum.inr` variables). -/
theorem commNormalizeSum_ofTerms {l : List (R × List (α ⊕ β))}
    (hpair : l.Pairwise (fun t₁ t₂ => List.Lex (Sum.Lex (· < ·) (· < ·)) t₁.2 t₂.2))
    (hmem : ∀ t ∈ l, t.1 ≠ 0 ∧ t.2.Pairwise (Sum.Lex (· ≤ ·) (· ≤ ·))) :
    (ofTerms l).commNormalizeSum = ofTerms l := by
  have hcan := (isCanonical_map_toLex_iff l).2 ⟨hpair, hmem⟩
  rw [commNormalizeSum_eq, ofTerms_map, commNormalize_ofTerms hcan, ofTerms_map]
  simp [List.map_map, Function.comp_def, Prod.map]

/-- Two pre-terms on `α ⊕ β` have the same `commNormalizeSum` normal form if and only if they
denote the same multivariate polynomial. -/
theorem commNormalizeSum_eq_iff (e₁ e₂ : Pre R (α ⊕ β)) :
    e₁.commNormalizeSum = e₂.commNormalizeSum ↔
      liftFun R (α ⊕ β) (MvPolynomial.X (R := R)) e₁ =
        liftFun R (α ⊕ β) (MvPolynomial.X (R := R)) e₂ := by
  constructor
  · intro h
    rw [← liftFun_X_commNormalizeSum e₁, ← liftFun_X_commNormalizeSum e₂, h]
  · intro h
    have hlex : liftFun R (α ⊕ₗ β) (MvPolynomial.X (R := R)) (e₁.map toLex) =
        liftFun R (α ⊕ₗ β) (MvPolynomial.X (R := R)) (e₂.map toLex) := by
      rw [← rename_liftFun_X, ← rename_liftFun_X, h]
    exact congrArg (map ofLex) ((commNormalize_eq_iff _ _).2 hlex)

/-- `commNormalizeSum` is idempotent. -/
@[simp]
theorem commNormalizeSum_commNormalizeSum (e : Pre R (α ⊕ β)) :
    e.commNormalizeSum.commNormalizeSum = e.commNormalizeSum :=
  (commNormalizeSum_eq_iff _ _).2 (liftFun_X_commNormalizeSum e)

end CommNormalizeSum

end FreeAlgebra.Pre
