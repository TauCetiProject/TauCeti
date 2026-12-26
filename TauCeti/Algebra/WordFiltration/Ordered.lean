/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Generators

/-!
# Straightening weighted words

A word in weighted elements of an `R`-algebra has weight the sum of its letters' weights,
including weight zero for the empty word. If exchanging an inverted pair changes its product
by an `R`-linear combination of words of strictly smaller weight, sorting a word preserves
its product modulo lower weight; so does any permutation when all pairs can be exchanged in this
way. Consequently nondecreasing words span every bounded word span.

The argument uses stable insertion sort. When the sorting keys are equal, no exchange is
needed. For a finite family `g i n` with `g i 0 = 1`, a bounded single-index multiplication law
compresses consecutive equal indices. The resulting increasing products, indexed by exponent
vectors, span the same bounded filtration and, without a bound, the generated `R`-subalgebra.
At `R = ℤ` this gives the integral module of the generated subring. The exhaustivity argument
reuses `TauCeti.GradedAlgebra.iSup_wordSpan` for the exact-weight word spans.
-/

public section

namespace TauCeti

variable (R : Type*) {A α : Type*} [CommSemiring R]

section Weighted

variable [Semiring A] [Algebra R A] (e : α → A) (wt : α → ℕ)

/-- The `R`-span of words of weight at most `d`. -/
def weightedWordSpan (d : ℕ) : Submodule R A :=
  Submodule.span R {x | ∃ l : List α, (l.map wt).sum ≤ d ∧ (l.map e).prod = x}

/-- The `R`-span of words of weight strictly below `d`; it is zero for `d = 0`. -/
def weightedWordSpanLT (d : ℕ) : Submodule R A :=
  Submodule.span R {x | ∃ l : List α, (l.map wt).sum < d ∧ (l.map e).prod = x}

/-- The defining bounded-word span formula. -/
theorem weightedWordSpan_def (d : ℕ) :
    weightedWordSpan R e wt d =
      Submodule.span R {x | ∃ l : List α, (l.map wt).sum ≤ d ∧ (l.map e).prod = x} :=
  (rfl)

/-- The defining strict-word span formula. -/
theorem weightedWordSpanLT_def (d : ℕ) :
    weightedWordSpanLT R e wt d =
      Submodule.span R {x | ∃ l : List α, (l.map wt).sum < d ∧ (l.map e).prod = x} :=
  (rfl)

/-- A word belongs to its bounded word span. -/
theorem prod_mem_weightedWordSpan (l : List α) {d : ℕ} (h : (l.map wt).sum ≤ d) :
    (l.map e).prod ∈ weightedWordSpan R e wt d :=
  Submodule.subset_span ⟨l, h, rfl⟩

/-- Each letter belongs to the bounded span at its own weight. -/
theorem mem_weightedWordSpan_self (a : α) : e a ∈ weightedWordSpan R e wt (wt a) := by
  simpa using prod_mem_weightedWordSpan R e wt [a] le_rfl

/-- The empty word puts the identity in every bounded word span. -/
theorem one_mem_weightedWordSpan (d : ℕ) : (1 : A) ∈ weightedWordSpan R e wt d := by
  simpa using prod_mem_weightedWordSpan R e wt [] (Nat.zero_le d)

/-- A word of strictly smaller weight belongs to the strict word span. -/
theorem prod_mem_weightedWordSpanLT (l : List α) {d : ℕ} (h : (l.map wt).sum < d) :
    (l.map e).prod ∈ weightedWordSpanLT R e wt d :=
  Submodule.subset_span ⟨l, h, rfl⟩

/-- To contain a bounded word span it suffices, and is necessary, to contain its words. -/
theorem weightedWordSpan_le_iff {d : ℕ} {p : Submodule R A} :
    weightedWordSpan R e wt d ≤ p ↔
      ∀ l : List α, (l.map wt).sum ≤ d → (l.map e).prod ∈ p := by
  rw [weightedWordSpan, Submodule.span_le]
  exact ⟨fun h l hl => h ⟨l, hl, rfl⟩, by rintro h _ ⟨l, hl, rfl⟩; exact h l hl⟩

/-- To contain a strict word span it suffices, and is necessary, to contain its words. -/
theorem weightedWordSpanLT_le_iff {d : ℕ} {p : Submodule R A} :
    weightedWordSpanLT R e wt d ≤ p ↔
      ∀ l : List α, (l.map wt).sum < d → (l.map e).prod ∈ p := by
  rw [weightedWordSpanLT, Submodule.span_le]
  exact ⟨fun h l hl => h ⟨l, hl, rfl⟩, by rintro h _ ⟨l, hl, rfl⟩; exact h l hl⟩

/-- No word has weight strictly below zero. -/
@[simp]
theorem weightedWordSpanLT_zero : weightedWordSpanLT R e wt 0 = ⊥ := by
  simp [weightedWordSpanLT]

/-- A strict bound at a successor is the bounded span at its predecessor. -/
@[simp]
theorem weightedWordSpanLT_succ (d : ℕ) :
    weightedWordSpanLT R e wt (d + 1) = weightedWordSpan R e wt d := by
  simp only [weightedWordSpanLT_def, weightedWordSpan_def, Nat.lt_succ_iff]

/-- Every strict word span lies in the bounded word span with the same bound. -/
theorem weightedWordSpanLT_le (d : ℕ) :
    weightedWordSpanLT R e wt d ≤ weightedWordSpan R e wt d :=
  (weightedWordSpanLT_le_iff R e wt).2 fun l hl => prod_mem_weightedWordSpan R e wt l hl.le

/-- The bounded word spans increase with the bound. -/
theorem weightedWordSpan_mono : Monotone (weightedWordSpan R e wt) := by
  intro i j hij
  exact (weightedWordSpan_le_iff R e wt).2 fun l hl =>
    prod_mem_weightedWordSpan R e wt l (hl.trans hij)

/-- The strict word spans increase with the bound. -/
theorem weightedWordSpanLT_mono : Monotone (weightedWordSpanLT R e wt) := by
  intro i j hij
  exact (weightedWordSpanLT_le_iff R e wt).2 fun l hl =>
    prod_mem_weightedWordSpanLT R e wt l (hl.trans_le hij)

/-- Renaming the letters along a surjection does not change the bounded word spans. -/
theorem weightedWordSpan_comp_of_surjective {β : Type*} {f : β → α} (hf : f.Surjective) (d : ℕ) :
    weightedWordSpan R (e ∘ f) (wt ∘ f) d = weightedWordSpan R e wt d := by
  rw [weightedWordSpan, weightedWordSpan]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, (List.map_surjective_iff.mpr hf).exists, List.map_map]

/-- Renaming the letters along a surjection does not change the strict word spans. -/
theorem weightedWordSpanLT_comp_of_surjective {β : Type*} {f : β → α} (hf : f.Surjective)
    (d : ℕ) : weightedWordSpanLT R (e ∘ f) (wt ∘ f) d = weightedWordSpanLT R e wt d := by
  cases d with
  | zero => simp only [weightedWordSpanLT_zero]
  | succ d => simp only [weightedWordSpanLT_succ, weightedWordSpan_comp_of_surjective R e wt hf]

/-- Multiplication adds the bounds on word weights. -/
theorem mul_mem_weightedWordSpan {i j : ℕ} {x y : A}
    (hx : x ∈ weightedWordSpan R e wt i) (hy : y ∈ weightedWordSpan R e wt j) :
    x * y ∈ weightedWordSpan R e wt (i + j) := by
  have h : weightedWordSpan R e wt i * weightedWordSpan R e wt j ≤
      weightedWordSpan R e wt (i + j) := by
    rw [weightedWordSpan, weightedWordSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    simpa only [SetLike.mem_coe, List.map_append, List.prod_append] using
      prod_mem_weightedWordSpan R e wt (l ++ t) (by
        simp only [List.map_append, List.sum_append]
        omega)
  exact h (Submodule.mul_mem_mul hx hy)

/-- A strict weight bound remains strict after multiplication on the right. -/
theorem mul_mem_weightedWordSpanLT_of_left {i j : ℕ} {x y : A}
    (hx : x ∈ weightedWordSpanLT R e wt i) (hy : y ∈ weightedWordSpan R e wt j) :
    x * y ∈ weightedWordSpanLT R e wt (i + j) := by
  cases i with
  | zero => simp_all
  | succ i =>
    rw [weightedWordSpanLT_succ] at hx
    rw [Nat.succ_add, weightedWordSpanLT_succ]
    exact mul_mem_weightedWordSpan R e wt hx hy

/-- A strict weight bound remains strict after multiplication on the left. -/
theorem mul_mem_weightedWordSpanLT_of_right {i j : ℕ} {x y : A}
    (hx : x ∈ weightedWordSpan R e wt i) (hy : y ∈ weightedWordSpanLT R e wt j) :
    x * y ∈ weightedWordSpanLT R e wt (i + j) := by
  cases j with
  | zero => simp_all
  | succ j =>
    rw [weightedWordSpanLT_succ] at hy
    rw [Nat.add_succ, weightedWordSpanLT_succ]
    exact mul_mem_weightedWordSpan R e wt hx hy

/-- All bounded word spans together give the underlying submodule of the generated subalgebra. -/
theorem iSup_weightedWordSpan :
    ⨆ d, weightedWordSpan R e wt d = (Algebra.adjoin R (Set.range e)).toSubmodule := by
  rw [← GradedAlgebra.iSup_wordSpan e wt]
  apply le_antisymm
  · refine iSup_le fun d => (weightedWordSpan_le_iff R e wt).2 fun l _ => ?_
    exact Submodule.mem_iSup_of_mem _ (GradedAlgebra.prod_mem_wordSpan e wt l)
  · refine iSup_le fun d => (GradedAlgebra.wordSpan_le_iff d _).2 fun l hl => ?_
    exact Submodule.mem_iSup_of_mem d (prod_mem_weightedWordSpan R e wt l hl.le)

end Weighted

section Sorting

variable [Ring A] [Algebra R A] (e : α → A) (wt : α → ℕ)

/-- Under lower-weight exchange relations, permuting the letters of a word changes its product only
by an `R`-linear combination of lower-weight words. -/
theorem prod_sub_prod_mem_weightedWordSpanLT_of_perm
    (hswap : ∀ a b, e a * e b - e b * e a ∈ weightedWordSpanLT R e wt (wt a + wt b))
    {l l' : List α} (h : l.Perm l') :
    (l.map e).prod - (l'.map e).prod ∈ weightedWordSpanLT R e wt (l.map wt).sum := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    simpa only [List.map_cons, List.prod_cons, List.sum_cons, mul_sub] using
      mul_mem_weightedWordSpanLT_of_right R e wt (mem_weightedWordSpan_self R e wt a) ih
  | swap a b l =>
    simpa only [List.map_cons, List.prod_cons, List.sum_cons, sub_mul, mul_assoc,
      Nat.add_assoc] using mul_mem_weightedWordSpanLT_of_left R e wt (hswap b a)
        (prod_mem_weightedWordSpan R e wt l le_rfl)
  | trans h₁ _ ih₁ ih₂ =>
    rw [← (h₁.map wt).sum_eq] at ih₂
    simpa only [sub_add_sub_cancel] using add_mem ih₁ ih₂

variable (rel : α → α → Prop) [DecidableRel rel]

private theorem prod_sub_orderedInsert (a : α)
    (hswap : ∀ b, ¬ rel a b →
      e a * e b - e b * e a ∈ weightedWordSpanLT R e wt (wt a + wt b)) (l : List α) :
    e a * (l.map e).prod - ((l.orderedInsert rel a).map e).prod ∈
      weightedWordSpanLT R e wt (wt a + (l.map wt).sum) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases hab : rel a b
    · simp [List.orderedInsert_cons, hab]
    · rw [List.orderedInsert_cons, ite_eq_right hab]
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have h₁ := mul_mem_weightedWordSpanLT_of_left R e wt
        (hswap b hab) (prod_mem_weightedWordSpan R e wt l le_rfl)
      rw [Nat.add_assoc] at h₁
      have h₂ := mul_mem_weightedWordSpanLT_of_right R e wt (mem_weightedWordSpan_self R e wt b) ih
      rw [← Nat.add_assoc, Nat.add_comm (wt b) (wt a), Nat.add_assoc] at h₂
      simpa only [sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel] using
        (weightedWordSpanLT R e wt (wt a + (wt b + (l.map wt).sum))).add_mem h₁ h₂

variable (hswap : ∀ a b, ¬ rel a b →
  e a * e b - e b * e a ∈ weightedWordSpanLT R e wt (wt a + wt b))

include hswap in
/-- Stable sorting changes a word only by an `R`-linear combination of lower-weight words. -/
theorem prod_sub_insertionSort_mem_weightedWordSpanLT (l : List α) :
    (l.map e).prod - ((l.insertionSort rel).map e).prod ∈
      weightedWordSpanLT R e wt (l.map wt).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.insertionSort_cons, List.map_cons, List.prod_cons, List.sum_cons]
    have h₁ := mul_mem_weightedWordSpanLT_of_right R e wt (mem_weightedWordSpan_self R e wt a) ih
    have h₂ := prod_sub_orderedInsert R e wt rel a (hswap a) (l.insertionSort rel)
    rw [((List.perm_insertionSort rel l).map wt).sum_eq] at h₂
    simpa only [mul_sub, sub_add_sub_cancel] using
      (weightedWordSpanLT R e wt _).add_mem h₁ h₂

variable [Std.Total rel] [IsTrans α rel]

omit [DecidableRel rel] in
include hswap in
/-- Under lower-weight exchange relations, nondecreasing words span every bounded word span. -/
theorem weightedWordSpan_eq_span_sorted (d : ℕ) :
    weightedWordSpan R e wt d = Submodule.span R
      {x | ∃ l : List α, l.Pairwise rel ∧
        (l.map wt).sum ≤ d ∧ (l.map e).prod = x} := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    refine le_antisymm ((weightedWordSpan_le_iff R e wt).2 fun l hl => ?_)
      (Submodule.span_le.2 ?_)
    · let s := l.insertionSort rel
      have hw : (s.map wt).sum = (l.map wt).sum :=
        ((List.perm_insertionSort _ l).map wt).sum_eq
      have hs : (s.map e).prod ∈ Submodule.span R
          {x | ∃ t : List α, t.Pairwise rel ∧
            (t.map wt).sum ≤ d ∧ (t.map e).prod = x} :=
        Submodule.subset_span ⟨s, List.pairwise_insertionSort _ _, hw.trans_le hl, rfl⟩
      have hlow : weightedWordSpanLT R e wt (l.map wt).sum ≤ Submodule.span R
          {x | ∃ t : List α, t.Pairwise rel ∧
            (t.map wt).sum ≤ d ∧ (t.map e).prod = x} := by
        refine (weightedWordSpanLT_le_iff R e wt).2 fun t ht => ?_
        have hm := prod_mem_weightedWordSpan R e wt t le_rfl
        rw [ih _ (ht.trans_le hl)] at hm
        exact Submodule.span_mono (by
          rintro x ⟨u, hu, hwu, rfl⟩
          exact ⟨u, hu, hwu.trans (ht.le.trans hl), rfl⟩) hm
      have hdiff := hlow (prod_sub_insertionSort_mem_weightedWordSpanLT R e wt rel hswap l)
      simpa only [s, sub_add_cancel] using Submodule.add_mem _ hdiff hs
    · rintro x ⟨l, _, hl, rfl⟩
      exact prod_mem_weightedWordSpan R e wt l hl

end Sorting

section FiniteFamily

variable [Semiring A] [Algebra R A] {r : ℕ} (g : Fin r → ℕ → A)

/-- Increasing products in the factors `g`, with bounded total exponent. -/
def orderedFactorSpan (d : ℕ) : Submodule R A :=
  Submodule.span R {x | ∃ a : Fin r → ℕ, ∑ i, a i ≤ d ∧
    (List.ofFn fun i => g i (a i)).prod = x}

/-- The defining span formula for increasing products of bounded total exponent. -/
theorem orderedFactorSpan_def (d : ℕ) :
    orderedFactorSpan R g d = Submodule.span R {x | ∃ a : Fin r → ℕ, ∑ i, a i ≤ d ∧
      (List.ofFn fun i => g i (a i)).prod = x} :=
  (rfl)

/-- An increasing product belongs to the ordered span with its total exponent bound. -/
theorem prod_mem_orderedFactorSpan (a : Fin r → ℕ) {d : ℕ} (h : ∑ i, a i ≤ d) :
    (List.ofFn fun i => g i (a i)).prod ∈ orderedFactorSpan R g d :=
  Submodule.subset_span ⟨a, h, rfl⟩

/-- A submodule contains the bounded ordered span exactly when it contains all its
increasing products with the stated total-exponent bound. -/
theorem orderedFactorSpan_le_iff {d : ℕ} {p : Submodule R A} :
    orderedFactorSpan R g d ≤ p ↔ ∀ a : Fin r → ℕ, ∑ i, a i ≤ d →
      (List.ofFn fun i => g i (a i)).prod ∈ p := by
  rw [orderedFactorSpan, Submodule.span_le]
  exact ⟨fun h a ha => h ⟨a, ha, rfl⟩, by rintro h _ ⟨a, ha, rfl⟩; exact h a ha⟩

/-- Increasing the total-exponent bound enlarges the ordered span. -/
theorem orderedFactorSpan_mono : Monotone (orderedFactorSpan R g) := by
  intro i j hij
  apply Submodule.span_mono
  rintro x ⟨a, ha, rfl⟩
  exact ⟨a, ha.trans hij, rfl⟩

private theorem mul_first_mem_orderedFactorSpan {s : ℕ} (g : Fin (s + 1) → ℕ → A) (m : ℕ)
    (hsame : ∀ n, g 0 m * g 0 n ∈
      Submodule.span R {x | ∃ k ≤ m + n, g 0 k = x})
    (d : ℕ) {x : A} (hx : x ∈ orderedFactorSpan R g d) :
    g 0 m * x ∈ orderedFactorSpan R g (m + d) := by
  have h : orderedFactorSpan R g d ≤
      (orderedFactorSpan R g (m + d)).comap (LinearMap.mulLeft R (g 0 m)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have hk : Submodule.span R {x | ∃ k ≤ m + a 0, g 0 k = x} ≤
        (orderedFactorSpan R g (m + d)).comap
          (LinearMap.mulRight R (List.ofFn fun i => g i.succ (a i.succ)).prod) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, hk, rfl⟩
      have hdeg : ∑ i, Fin.cons k (fun i => a i.succ) i ≤ m + d := by
        rw [Fin.sum_univ_succ] at ha ⊢
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      simpa only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply, List.ofFn_succ,
        Fin.cons_zero, Fin.cons_succ, List.prod_cons] using
        prod_mem_orderedFactorSpan R g (Fin.cons k (fun i => a i.succ)) hdeg
    simpa only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, List.ofFn_succ, List.prod_cons, mul_assoc] using hk (hsame (a 0))
  exact h hx

/-- Compressing a nondecreasing word uses only the single-index product laws and never
increases its weight. No exchange relations between distinct indices are needed here. -/
theorem prod_mem_orderedFactorSpan_of_pairwise
    (hzero : ∀ i, g i 0 = 1)
    (hsame : ∀ i m n, g i m * g i n ∈
      Submodule.span R {x | ∃ k ≤ m + n, g i k = x})
    (l : List (Fin r × ℕ)) (hl : l.Pairwise (fun a b => a.1 ≤ b.1)) :
    (l.map fun p => g p.1 p.2).prod ∈ orderedFactorSpan R g (l.map Prod.snd).sum := by
  induction r with
  | zero =>
    have he : l = [] := List.eq_nil_iff_forall_not_mem.2 fun p _ => Fin.elim0 p.1
    subst l
    simpa using prod_mem_orderedFactorSpan R g (fun i => Fin.elim0 i) (by simp)
  | succ s ihr =>
    induction l with
    | nil => simpa [hzero] using prod_mem_orderedFactorSpan R g 0 (by simp)
    | cons p l ihl =>
      by_cases hp : p.1 = 0
      · simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [hp]
        exact mul_first_mem_orderedFactorSpan R g p.2 (hsame 0 p.2) _ (ihl hl.tail)
      · have hnz : ∀ q ∈ p :: l, q.1 ≠ 0 := by
          intro q hq hq0
          have hpq : p.1 ≤ q.1 := by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact le_rfl
            · exact (List.pairwise_cons.1 hl).1 q hq
          exact hp (le_antisymm (hq0 ▸ hpq) (Fin.zero_le _))
        let t := (p :: l).pmap (fun q hq => (q.1.pred hq, q.2)) hnz
        have ht : t.map (fun q => (q.1.succ, q.2)) = p :: l := by
          rw [List.map_pmap]
          apply List.pmap_eq_self.2
          intro q _
          simp only [Fin.succ_pred]
        have hsorted : t.Pairwise (fun a b => a.1 ≤ b.1) := by
          rw [← ht, List.pairwise_map] at hl
          simpa only [Fin.succ_le_succ_iff] using hl
        have hm := ihr (fun i n => g i.succ n) (fun i => hzero i.succ)
          (fun i => hsame i.succ) t hsorted
        have h : orderedFactorSpan R (fun i n => g i.succ n) (t.map Prod.snd).sum ≤
            orderedFactorSpan R g (t.map Prod.snd).sum := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨a, ha, rfl⟩
          simpa only [SetLike.mem_coe, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hzero,
            one_mul, List.prod_cons] using prod_mem_orderedFactorSpan R g (Fin.cons 0 a)
              (by simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add] using ha)
        simpa only [← ht, List.map_map, Function.comp_def] using h hm

/-- Forgetting the bound gives precisely the span of all increasing products. -/
theorem iSup_orderedFactorSpan :
    ⨆ d, orderedFactorSpan R g d = Submodule.span R
      (Set.range fun a : Fin r → ℕ => (List.ofFn fun i => g i (a i)).prod) := by
  refine le_antisymm (iSup_le fun d => Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨a, _, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self a)
  · rintro _ ⟨a, rfl⟩
    exact Submodule.mem_iSup_of_mem (∑ i, a i) (prod_mem_orderedFactorSpan R g a le_rfl)

/-- With no coordinates, the empty product still contributes the scalar line. -/
@[simp]
theorem orderedFactorSpan_empty (g : Fin 0 → ℕ → A) (d : ℕ) :
    orderedFactorSpan R g d = Submodule.span R {(1 : A)} := by
  unfold orderedFactorSpan
  congr 1
  ext x
  simp

end FiniteFamily

section Straightening

variable [Ring A] [Algebra R A] {r : ℕ} (g : Fin r → ℕ → A)

/-- Under the stated straightening relations, bounded words and increasing products of bounded
total exponent have the same `R`-span. -/
theorem weightedWordSpan_eq_orderedFactorSpan
    (hzero : ∀ i, g i 0 = 1)
    (hswap : ∀ i j, i < j → ∀ m n,
      g j m * g i n - g i n * g j m ∈
        weightedWordSpanLT R (fun p : Fin r × ℕ => g p.1 p.2) Prod.snd (m + n))
    (hsame : ∀ i m n, g i m * g i n ∈
      Submodule.span R {x | ∃ k ≤ m + n, g i k = x}) (d : ℕ) :
    weightedWordSpan R (fun p : Fin r × ℕ => g p.1 p.2) Prod.snd d =
      orderedFactorSpan R g d := by
  rw [weightedWordSpan_eq_span_sorted R _ _ (fun a b : Fin r × ℕ => a.1 ≤ b.1)
    (fun a b hab => hswap b.1 a.1 (lt_of_not_ge hab) a.2 b.2)]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, hl, hd, rfl⟩
    exact orderedFactorSpan_mono R g hd
      (prod_mem_orderedFactorSpan_of_pairwise R g hzero hsame l hl)
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.subset_span ⟨List.ofFn (fun i => (i, a i)), ?_, ?_, ?_⟩
    · rw [List.pairwise_ofFn]
      intro i j hij
      exact hij.le
    · simpa only [List.map_ofFn, Function.comp_def, Fin.sum_ofFn] using ha
    · simp only [List.map_ofFn, Function.comp_def]

/-- Under the stated straightening relations, multiplication adds the ordered-span bounds. -/
theorem mul_mem_orderedFactorSpan
    (hzero : ∀ i, g i 0 = 1)
    (hswap : ∀ i j, i < j → ∀ m n,
      g j m * g i n - g i n * g j m ∈
        weightedWordSpanLT R (fun p : Fin r × ℕ => g p.1 p.2) Prod.snd (m + n))
    (hsame : ∀ i m n, g i m * g i n ∈
      Submodule.span R {x | ∃ k ≤ m + n, g i k = x})
    {i j : ℕ} {x y : A} (hx : x ∈ orderedFactorSpan R g i)
    (hy : y ∈ orderedFactorSpan R g j) : x * y ∈ orderedFactorSpan R g (i + j) := by
  simp_rw [← weightedWordSpan_eq_orderedFactorSpan R g hzero hswap hsame] at hx hy ⊢
  exact mul_mem_weightedWordSpan R _ _ hx hy

/-- Under the straightening hypotheses of `weightedWordSpan_eq_orderedFactorSpan`,
the span of the increasing products is the underlying submodule of the subalgebra
generated by all factors. -/
theorem span_orderedFactor_eq_adjoin
    (hzero : ∀ i, g i 0 = 1)
    (hswap : ∀ i j, i < j → ∀ m n,
      g j m * g i n - g i n * g j m ∈
        weightedWordSpanLT R (fun p : Fin r × ℕ => g p.1 p.2) Prod.snd (m + n))
    (hsame : ∀ i m n, g i m * g i n ∈
      Submodule.span R {x | ∃ k ≤ m + n, g i k = x}) :
    Submodule.span R (Set.range fun a : Fin r → ℕ => (List.ofFn fun i => g i (a i)).prod) =
      (Algebra.adjoin R (Set.range fun p : Fin r × ℕ => g p.1 p.2)).toSubmodule := by
  rw [← iSup_orderedFactorSpan]
  simp_rw [← weightedWordSpan_eq_orderedFactorSpan R g hzero hswap hsame]
  exact iSup_weightedWordSpan R _ _

example (g : Fin 0 → ℕ → A) (d : ℕ) :
    weightedWordSpan R (fun p : Fin 0 × ℕ => g p.1 p.2) Prod.snd d =
      Submodule.span R {(1 : A)} := by
  rw [weightedWordSpan_eq_orderedFactorSpan R g (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i), orderedFactorSpan_empty]

end Straightening

section Integral

variable [Ring A] {r : ℕ} (g : Fin r → ℕ → A)

/-- Under integral straightening, the unbounded ordered span is the integral module of the
subring generated by all factors. The hypotheses are those of
`weightedWordSpan_eq_orderedFactorSpan`: each `g i 0` is `1` (`hzero`); factors of different
indices commute up to integral combinations of words of strictly lower weight (`hswap`); and a
product of two factors of one index lies in the integral span of that index's factors of at most
the total weight (`hsame`). -/
theorem span_orderedFactor_eq_subringClosure
    (hzero : ∀ i, g i 0 = 1)
    (hswap : ∀ i j, i < j → ∀ m n,
      g j m * g i n - g i n * g j m ∈
        weightedWordSpanLT ℤ (fun p : Fin r × ℕ => g p.1 p.2) Prod.snd (m + n))
    (hsame : ∀ i m n, g i m * g i n ∈
      Submodule.span ℤ {x | ∃ k ≤ m + n, g i k = x}) :
    Submodule.span ℤ (Set.range fun a : Fin r → ℕ => (List.ofFn fun i => g i (a i)).prod) =
      (Subring.closure (Set.range fun p : Fin r × ℕ => g p.1 p.2)).toAddSubgroup.toIntSubmodule :=
    by
  rw [span_orderedFactor_eq_adjoin ℤ g hzero hswap hsame, Algebra.adjoin_int]
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_subalgebraOfSubring]
  simp only [← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, Subring.coe_toAddSubgroup]

end Integral

end TauCeti
