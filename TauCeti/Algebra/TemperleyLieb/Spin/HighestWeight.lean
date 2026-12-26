/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.Algebra.BigOperators.Fin
import Mathlib.Data.Bool.Count
import Mathlib.Tactic.Abel

/-!
# Highest weight vectors in tensor powers of the plane

Let `R` be a commutative ring. A vector of the `n`-th tensor power of `R²` is a function on the
words of length `n` in two letters, where `false` is the letter of `e₀` and `true` that of `e₁`.
Its weight is `a` if it is supported on the words with `a` letters `true`; for `SL₂` this is the
weight `n - 2 * a`. A vector of weight `a` fixed by the `n`-th Kronecker power of `!![1, 1; 0, 1]`
is determined by its values at the words all of whose suffixes contain at least as many `false` as
`true` (`TauCeti.TemperleyLieb.eq_zero_of_unipotent_mulVec_eq`). It is zero if `n < 2 * a`
(`TauCeti.TemperleyLieb.eq_zero_of_unipotent_mulVec_eq_of_lt`). For `n = 2 * a` the words in
question with `a` letters `true` are the Dyck words with `true` as the opening letter, whose number
is a Catalan number. This holds in every characteristic, and the proof does not use filtrations by
Weyl modules.

The proofs use functions on all words, with values in an additive commutative group, and recursion
on the first letter. The matrix acts by
`TauCeti.TemperleyLieb.raise`, the sum over the words obtained by changing some letters `false` to
`true`. The vanishing for `n < 2 * a` is an inclusion-exclusion over the letters `false` of a word.
The general statement follows by induction on `n`, splitting off the first letter.

## Main definitions

* `TauCeti.TemperleyLieb.unipotent`: the matrix `!![1, 1; 0, 1]`, indexed by booleans. Over a
  commutative ring it is a transvection (`TauCeti.TemperleyLieb.unipotent_eq_transvection`).
* `TauCeti.TemperleyLieb.raise`: its action on the functions of words.
* `TauCeti.TemperleyLieb.IsHighest`: highest weight vectors, as functions of words.

## Main results

* `TauCeti.TemperleyLieb.raise_ofFn`: comparison of `raise` with the Kronecker power.
* `TauCeti.TemperleyLieb.eq_zero_of_unipotent_mulVec_eq_of_lt`: there are no highest weight vectors
  of negative weight.
* `TauCeti.TemperleyLieb.eq_zero_of_unipotent_mulVec_eq`: a highest weight vector is determined by
  its values at the words all of whose suffixes contain at least as many `false` as `true`.
-/

public section

namespace TauCeti.TemperleyLieb

variable {R : Type*}

section Unipotent

/-- The upper unipotent matrix `!![1, 1; 0, 1]`, with `false` the first index. -/
def unipotent [Zero R] [One R] : Matrix Bool Bool R :=
  Matrix.of fun x y ↦ if x = true ∧ y = false then 0 else 1

/-- The entries of the unipotent matrix. -/
theorem unipotent_apply [Zero R] [One R] (x y : Bool) :
    (unipotent : Matrix Bool Bool R) x y = if x = true ∧ y = false then 0 else 1 := (rfl)

@[simp]
theorem unipotent_false_false [Zero R] [One R] :
    (unipotent : Matrix Bool Bool R) false false = 1 := by
  simp [unipotent_apply]

@[simp]
theorem unipotent_false_true [Zero R] [One R] :
    (unipotent : Matrix Bool Bool R) false true = 1 := by
  simp [unipotent_apply]

@[simp]
theorem unipotent_true_false [Zero R] [One R] :
    (unipotent : Matrix Bool Bool R) true false = 0 := by
  simp [unipotent_apply]

@[simp]
theorem unipotent_true_true [Zero R] [One R] :
    (unipotent : Matrix Bool Bool R) true true = 1 := by
  simp [unipotent_apply]

/-- Over a commutative ring, the unipotent matrix is a transvection. -/
theorem unipotent_eq_transvection [CommRing R] :
    (unipotent : Matrix Bool Bool R) = Matrix.transvection false true 1 := by
  ext x y
  cases x <;> cases y <;> simp [Matrix.transvection]

/-- The unipotent matrix has determinant one. -/
@[simp]
theorem det_unipotent [CommRing R] : (unipotent : Matrix Bool Bool R).det = 1 := by
  rw [unipotent_eq_transvection, Matrix.det_transvection_of_ne _ _ (by simp)]

end Unipotent

section Raise

variable [Add R]

/-- The action of `!![1, 1; 0, 1]` on each letter of a word. -/
def raise : (List Bool → R) → List Bool → R
  | x, [] => x []
  | x, false :: l => raise (fun r ↦ x (false :: r)) l + raise (fun r ↦ x (true :: r)) l
  | x, true :: l => raise (fun r ↦ x (true :: r)) l

@[simp]
theorem raise_nil (x : List Bool → R) : raise x [] = x [] := (rfl)

/-- The recursion of `raise` at the letter `false`. It is not a `simp` lemma, because it doubles the
number of terms. -/
theorem raise_cons_false (x : List Bool → R) (l : List Bool) :
    raise x (false :: l) = raise (fun r ↦ x (false :: r)) l + raise (fun r ↦ x (true :: r)) l :=
  (rfl)

@[simp]
theorem raise_cons_true (x : List Bool → R) (l : List Bool) :
    raise x (true :: l) = raise (fun r ↦ x (true :: r)) l := (rfl)

end Raise

/-- A function on words of length `m` supported on the words with `a` letters `true`, and fixed by
the unipotent matrix. -/
structure IsHighest [Add R] [Zero R] (m a : ℕ) (x : List Bool → R) : Prop where
  /-- The support condition. -/
  eq_zero : ∀ l : List Bool, l.length = m → l.count true ≠ a → x l = 0
  /-- Invariance under the unipotent matrix. -/
  raise_eq : ∀ l : List Bool, l.length = m → raise x l = x l

section AddCommGroup

variable [AddCommGroup R]

/-- The sum over the words obtained from a word by replacing some letters `true` by `false`. -/
private def lowerSum : (List Bool → R) → List Bool → R
  | x, [] => x []
  | x, true :: l => lowerSum (fun r ↦ x (false :: r)) l + lowerSum (fun r ↦ x (true :: r)) l
  | x, false :: l => lowerSum (fun r ↦ x (false :: r)) l

/-- The alternating sum that expresses `lowerSum` through `raise`. -/
private def altSum : (List Bool → R) → List Bool → R
  | x, [] => x []
  | x, true :: l => altSum (fun r ↦ x (false :: r)) l
  | x, false :: l => altSum (fun r ↦ x (false :: r)) l - altSum (fun r ↦ x (true :: r)) l

private theorem altSum_add (x y : List Bool → R) (l : List Bool) :
    altSum (fun r ↦ x r + y r) l = altSum x l + altSum y l := by
  induction l generalizing x y with
  | nil => simp only [altSum]
  | cons b l ih => cases b <;> simp only [altSum, ih]; abel

private theorem altSum_congr {x y : List Bool → R} {l : List Bool}
    (h : ∀ r, r.length = l.length → x r = y r) : altSum x l = altSum y l := by
  induction l generalizing x y with
  | nil => rw [altSum, altSum, h [] rfl]
  | cons b l ih =>
    have h' (c : Bool) : altSum (fun r ↦ x (c :: r)) l = altSum (fun r ↦ y (c :: r)) l :=
      ih fun r hr ↦ h _ (by simp [hr])
    cases b <;> simp only [altSum, h']

private theorem altSum_raise (x : List Bool → R) (l : List Bool) :
    altSum (raise x) l = lowerSum x l := by
  induction l generalizing x with
  | nil => simp only [altSum, raise, lowerSum]
  | cons b l ih => cases b <;> simp only [altSum, lowerSum, raise, altSum_add, ih]; abel

private theorem altSum_eq_zero {x : List Bool → R} {l : List Bool}
    (h : ∀ r, r.length = l.length → r.count true ≤ l.count false → x r = 0) :
    altSum x l = 0 := by
  induction l generalizing x with
  | nil => rw [altSum, h [] rfl le_rfl]
  | cons b l ih =>
    cases b with
    | true => rw [altSum, ih fun r hr hc ↦ h _ (by simp [hr]) (by simpa using hc)]
    | false =>
      rw [altSum, ih fun r hr hc ↦ h _ (by simp [hr]) (by simp; omega),
        ih fun r hr hc ↦ h _ (by simp [hr]) (by simpa using hc), sub_zero]

private theorem lowerSum_eq {x : List Bool → R} {l : List Bool}
    (h : ∀ r, r.length = l.length → r.count true < l.count true → x r = 0) :
    lowerSum x l = x l := by
  induction l generalizing x with
  | nil => rw [lowerSum]
  | cons b l ih =>
    cases b with
    | false => rw [lowerSum, ih fun r hr hc ↦ h _ (by simp [hr]) (by simpa using hc)]
    | true =>
      rw [lowerSum, ih fun r hr hc ↦ h _ (by simp [hr]) (by simp; omega),
        ih fun r hr hc ↦ h _ (by simp [hr]) (by simpa using hc),
        h (false :: l) (by simp) (by simp), zero_add]

/-- There are no highest weight vectors of negative weight. -/
theorem IsHighest.eq_zero_of_lt {m a : ℕ} {x : List Bool → R} (h : IsHighest m a x)
    (hm : m < 2 * a) {l : List Bool} (hl : l.length = m) : x l = 0 := by
  by_cases hc : l.count true = a
  swap; · exact h.eq_zero l hl hc
  have hlen := List.count_false_add_count_true l
  rw [← lowerSum_eq fun r hr hlt ↦ h.eq_zero r (hr.trans hl) (by omega), ← altSum_raise,
    altSum_congr fun r hr ↦ h.raise_eq r (hr.trans hl)]
  exact altSum_eq_zero fun r hr hle ↦ h.eq_zero r (hr.trans hl) (by omega)

/-- A highest weight vector that vanishes at the words all of whose suffixes contain at least as
many `false` as `true` is zero. -/
theorem IsHighest.eq_zero_of_suffix {m a : ℕ} {x : List Bool → R} (h : IsHighest m a x)
    (hx : ∀ l : List Bool, l.length = m → (∀ r, r <:+ l → r.count true ≤ r.count false) → x l = 0)
    {l : List Bool} (hl : l.length = m) : x l = 0 := by
  induction m generalizing a x l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hl
    exact hx [] rfl fun r hr ↦ by simp [List.suffix_nil.1 hr]
  | succ m ih =>
    by_cases hm : m + 1 < 2 * a
    · exact h.eq_zero_of_lt hm hl
    have htrue {l : List Bool} (hl : l.length = m) : x (true :: l) = 0 := by
      cases a with
      | zero => exact h.eq_zero _ (by simp [hl]) (by simp)
      | succ a =>
        refine ih (a := a) (x := fun r ↦ x (true :: r))
          ⟨fun r hr hc ↦ h.eq_zero _ (by simp [hr]) (by simpa using hc),
            fun r hr ↦ (raise_cons_true x r).symm.trans (h.raise_eq _ (by simp [hr]))⟩
          (fun r hr hs ↦ ?_) hl
        by_cases hc : r.count true = a
        · refine hx _ (by simp [hr]) fun r' hr' ↦ ?_
          rcases List.suffix_cons_iff.1 hr' with rfl | hr'
          · have := List.count_false_add_count_true r
            simp
            omega
          · exact hs r' hr'
        · exact h.eq_zero _ (by simp [hr]) (by simpa using hc)
    have hraise {l : List Bool} (hl : l.length = m) : raise (fun r ↦ x (true :: r)) l = 0 :=
      (raise_cons_true x l).symm.trans ((h.raise_eq _ (by simp [hl])).trans (htrue hl))
    match l, hl with
    | true :: l, hl => exact htrue (by simpa using hl)
    | false :: l, hl =>
      refine ih (a := a) (x := fun r ↦ x (false :: r))
        ⟨fun r hr hc ↦ h.eq_zero _ (by simp [hr]) (by simpa using hc), fun r hr ↦ ?_⟩
        (fun r hr hs ↦ hx _ (by simp [hr]) fun r' hr' ↦ ?_) (by simpa using hl)
      · have := h.raise_eq (false :: r) (by simp [hr])
        rwa [raise_cons_false, hraise hr, add_zero] at this
      · rcases List.suffix_cons_iff.1 hr' with rfl | hr'
        · have := hs r List.suffix_rfl
          simp
          omega
        · exact hs r' hr'

end AddCommGroup

/-! ### Highest weight vectors as functions on configurations -/

variable {n : ℕ}

/-- A list of length `n` is the list of the values of a function on `Fin n`. -/
private theorem exists_ofFn_eq {l : List Bool} (hl : l.length = n) :
    ∃ s : Fin n → Bool, List.ofFn s = l := by
  subst hl
  exact ⟨l.get, List.ofFn_get l⟩

section CommSemiring

variable [CommSemiring R]

/-- On the words of length `n`, the operator `raise` is the `n`-th Kronecker power of the unipotent
matrix. -/
theorem raise_ofFn (x : List Bool → R) (s : Fin n → Bool) :
    raise x (List.ofFn s) =
      ((unipotent.kroneckerPower (Fin n)).mulVec fun t ↦ x (List.ofFn t)) s := by
  induction n generalizing x with
  | zero => simp [Matrix.mulVec, dotProduct, Matrix.kroneckerPower_apply]
  | succ n ih =>
    have h (b : Bool) := ih (fun r ↦ x (b :: r)) (Fin.tail s)
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerPower_apply] at h ⊢
    have hs : List.ofFn s = s 0 :: List.ofFn (Fin.tail s) := List.ofFn_succ
    rw [hs, Fintype.sum_piFinSucc, Fintype.sum_bool]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, mul_assoc, ← Finset.mul_sum]
    cases s 0
    · rw [raise_cons_false, h, h]
      simp [Fin.tail, add_comm]
    · rw [raise_cons_true, h]
      simp [Fin.tail]

/-- A vector fixed by the unipotent matrix and supported on the words with `a` letters `true`, as a
function on all words. -/
private theorem exists_isHighest {a : ℕ} {v : (Fin n → Bool) → R}
    (hu : (unipotent.kroneckerPower (Fin n)).mulVec v = v)
    (ha : ∀ s, (List.ofFn s).count true ≠ a → v s = 0) :
    ∃ x : List Bool → R, IsHighest n a x ∧ ∀ s, x (List.ofFn s) = v s := by
  obtain ⟨x, he⟩ := List.ofFn_injective.surjective_comp_right v
  have hx (s : Fin n → Bool) : x (List.ofFn s) = v s := congrFun he s
  refine ⟨x, ⟨fun l hl hc ↦ ?_, fun l hl ↦ ?_⟩, hx⟩
  · obtain ⟨s, rfl⟩ := exists_ofFn_eq hl
    rw [hx, ha s hc]
  · obtain ⟨s, rfl⟩ := exists_ofFn_eq hl
    simp only [raise_ofFn, hx, hu]

end CommSemiring

section CommRing

variable [CommRing R]

/-- **There are no highest weight vectors of negative weight** in the tensor powers of `R²`: a
vector supported on the words with `a` letters `true` and fixed by the unipotent matrix is zero if
`n < 2 * a`. -/
theorem eq_zero_of_unipotent_mulVec_eq_of_lt {a : ℕ} {v : (Fin n → Bool) → R}
    (hu : (unipotent.kroneckerPower (Fin n)).mulVec v = v)
    (ha : ∀ s, (List.ofFn s).count true ≠ a → v s = 0) (hn : n < 2 * a) : v = 0 := by
  obtain ⟨x, h, hx⟩ := exists_isHighest hu ha
  funext s
  rw [← hx, h.eq_zero_of_lt hn List.length_ofFn, Pi.zero_apply]

/-- **A highest weight vector in a tensor power of `R²` is determined by its values at the words all
of whose suffixes contain at least as many `false` as `true`**, over every commutative ring. -/
theorem eq_zero_of_unipotent_mulVec_eq {a : ℕ} {v : (Fin n → Bool) → R}
    (hu : (unipotent.kroneckerPower (Fin n)).mulVec v = v)
    (ha : ∀ s, (List.ofFn s).count true ≠ a → v s = 0)
    (hv : ∀ s, (∀ r, r <:+ List.ofFn s → r.count true ≤ r.count false) → v s = 0) : v = 0 := by
  obtain ⟨x, h, hx⟩ := exists_isHighest hu ha
  funext s
  rw [← hx, Pi.zero_apply]
  refine h.eq_zero_of_suffix (fun l hl hs ↦ ?_) List.length_ofFn
  obtain ⟨t, rfl⟩ := exists_ofFn_eq hl
  rw [hx, hv t hs]

end CommRing

end TauCeti.TemperleyLieb
