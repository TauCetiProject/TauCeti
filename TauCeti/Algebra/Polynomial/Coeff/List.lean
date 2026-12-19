/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Induction
public import Mathlib.Tactic.NoncommRing

/-!
# Polynomials from a list of coefficients, and division by a monic polynomial

`Polynomial` is a `Finsupp`, so none of its arithmetic reduces in the kernel.  A polynomial
presented instead by the list of its coefficients does compute, and this file sets up the
translation, together with the one algorithm a computation on such lists needs: division by a
monic polynomial.

The algorithms use descending coefficient lists. Mathlib's `Polynomial.ofCoeffList` instead
reads the constant coefficient first, so a descending list `l` represents
`Polynomial.ofCoeffList l.reverse`. This inverts `Polynomial.coeffList` via
`Polynomial.ofCoeffList_reverse_coeffList`; the converse for normalized lists is
`TauCeti.Polynomial.coeffList_ofCoeffList_reverse`, and `TauCeti.Polynomial.getElem_coeffList`
reads the coefficients off `Polynomial.coeffList`. Appending a coefficient to a descending list
is Horner's recursion (`TauCeti.Polynomial.ofCoeffList_reverse_concat`). The polynomial is a
`noncomputable` specification: the *lists* are what compute.

`Polynomial.reverse_coeffList` describes the trailing end of the coefficient list: read from
the constant term up, it consists of `natTrailingDegree` zeros followed by the coefficient list
of the reversed polynomial, whose leading coefficient is `trailingCoeff`.

`TauCeti.Polynomial.mulCoeffList` multiplies two such lists by convolving their coefficients, and
`TauCeti.Polynomial.ofCoeffList_reverse_mulCoeffList` identifies the result with the product
polynomial.

`TauCeti.Polynomial.divModByMonicList t l` is long division of `Polynomial.ofCoeffList l.reverse`
by the monic polynomial `X ^ t.length + Polynomial.ofCoeffList t.reverse`. Synthetic division
carries a window of `t.length` remainder coefficients along the dividend. The coefficient shifted
out of the window is the next quotient coefficient and is used to clear the window against
the divisor.  Presenting the divisor by the list `t` of the coefficients *below* its leading one
makes it monic by construction, so `TauCeti.Polynomial.ofCoeffList_reverse_divByMonicList` and
`TauCeti.Polynomial.ofCoeffList_reverse_modByMonicList`, which identify the two outputs with
Mathlib's `/ₘ` and `%ₘ`, need no hypotheses at all. Like Mathlib's `/ₘ` and `%ₘ`, division needs no
commutativity: the window is cleared by `x - y * c`, with the quotient coefficient `c` on the
right, which is what matches Mathlib's convention `f = g * q + r` with the divisor on the left.

The division definitions are `@[expose]`d, since a consumer computing with them in another module
reduces them in the kernel.
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- Multiplying a nonzero polynomial by `X ^ k` appends `k` zeros to its list of coefficients,
which runs from the leading coefficient down to the constant term. -/
theorem coeffList_mul_X_pow {p : R[X]} (hp : p ≠ 0) (k : ℕ) :
    (p * X ^ k).coeffList = p.coeffList ++ List.replicate k 0 := by
  have : Nontrivial R := nontrivial_iff.mp (nontrivial_of_ne p 0 hp)
  have hpk : p * X ^ k ≠ 0 := by
    rw [Ne, ← leadingCoeff_eq_zero, leadingCoeff_mul_X_pow, leadingCoeff_eq_zero]
    exact hp
  rw [coeffList_of_ne_zero hpk, coeffList_of_ne_zero hp, natDegree_mul_X_pow k hp]
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
    List.getElem_append, List.length_map, List.length_reverse, List.getElem_replicate,
    coeff_mul_X_pow']
  simp only [List.length_append, List.length_map, List.length_reverse, List.length_range,
    List.length_replicate] at h₁ h₂
  split_ifs with hk hi hi
  · congr 1
    omega
  · omega
  · omega
  · rfl

/-- Read from the constant term upwards, the coefficients of a polynomial `p` are
`natTrailingDegree p` zeros followed by the coefficients of `p.reverse` read from its leading
term downwards. -/
theorem reverse_coeffList (p : R[X]) :
    p.coeffList.reverse = List.replicate p.natTrailingDegree 0 ++ p.reverse.coeffList := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hrev : p.reverse ≠ 0 := mt reverse_eq_zero.mp hp
  have ht : p.natTrailingDegree ≤ p.natDegree := natTrailingDegree_le_natDegree p
  rw [coeffList_of_ne_zero hp, coeffList_of_ne_zero hrev, reverse_natDegree]
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
  simp only [List.length_reverse, List.length_map, List.length_range] at h₁
  simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
    List.length_reverse, List.length_range, List.getElem_append, List.length_replicate,
    List.getElem_replicate, coeff_reverse]
  split_ifs with hi
  · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  · rw [revAt_le (by omega)]
    congr 1
    omega

end Polynomial

open Polynomial

namespace TauCeti.Polynomial

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- Concatenating constant-first coefficient lists shifts the second polynomial by the length
of the first list. This also simplifies reversed descending lists after `List.reverse_cons`. -/
@[simp]
theorem ofCoeffList_append (p q : List R) :
    ofCoeffList (p ++ q) = ofCoeffList p + X ^ p.length * ofCoeffList q := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp [ofCoeffList_cons, ih, mul_add, pow_succ', mul_assoc, add_assoc]

/-- Horner recursion for descending lists: appending the coefficient `a`
at the bottom multiplies the polynomial so far by `X` and adds the constant `C a`. -/
theorem ofCoeffList_reverse_concat (l : List R) (a : R) :
    ofCoeffList (l ++ [a]).reverse = ofCoeffList l.reverse * X + C a := by
  rw [List.reverse_append, ofCoeffList_append]
  simp [ofCoeffList_cons, X_mul, add_comm]

/-- Evaluating `ofCoeffList l.reverse` is Horner's rule run directly on the list. -/
theorem eval₂_ofCoeffList_reverse {S : Type*} [Semiring S] (f : R →+* S) (r : S) (l : List R) :
    (ofCoeffList l.reverse).eval₂ f r = l.foldl (fun y a => y * r + f a) 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [ofCoeffList_reverse_concat, eval₂_add, eval₂_mul_X, eval₂_C, List.foldl_append, ih]
    rfl

/-- A list of `n` coefficients defines a polynomial of degree less than `n`. -/
theorem degree_ofCoeffList_reverse_lt (l : List R) : (ofCoeffList l.reverse).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_ofCoeffList, List.getD_eq_default _ _ (by simpa using hm)]

/-- Splitting off the leading coefficient of a list of coefficients. -/
theorem ofCoeffList_reverse_cons (a : R) (l : List R) :
    ofCoeffList (a :: l).reverse = C a * X ^ l.length + ofCoeffList l.reverse := by
  simp [ofCoeffList_cons, X_pow_mul_C, add_comm]

/-- A leading zero coefficient in a descending list may be dropped. -/
theorem ofCoeffList_reverse_zero_cons (l : List R) :
    ofCoeffList ((0 : R) :: l).reverse = ofCoeffList l.reverse := by
  rw [ofCoeffList_reverse_cons, map_zero, zero_mul, zero_add]

/-- Dropping leading zeros from a descending coefficient list does not change the polynomial. -/
theorem ofCoeffList_reverse_dropWhile_beq_zero [BEq R] [LawfulBEq R] (l : List R) :
    ofCoeffList (l.dropWhile (· == 0)).reverse = ofCoeffList l.reverse := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha
      rw [ofCoeffList_reverse_zero_cons]
      simpa [List.dropWhile_cons] using ih
    · simp [ha]

/-- A list of zeros defines the zero polynomial. -/
@[simp]
theorem ofCoeffList_replicate_zero (n : ℕ) :
    ofCoeffList (List.replicate n (0 : R)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ofCoeffList_cons, ih]

/-- Splitting off the leading coefficient of a nonempty list of coefficients. -/
theorem ofCoeffList_reverse_eq_headD_add_tail {l : List R} (hl : l ≠ []) :
    ofCoeffList l.reverse = C (l.headD 0) * X ^ l.tail.length + ofCoeffList l.tail.reverse := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => exact ofCoeffList_reverse_cons a l

/-- The top coefficient of `ofCoeffList l.reverse` is the head of `l`. -/
theorem coeff_ofCoeffList_reverse_length_sub_one (l : List R) :
    (ofCoeffList l.reverse).coeff (l.length - 1) = l.headD 0 := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [coeff_ofCoeffList, List.reverse_cons, List.headD_cons,
      List.getD_append_right _ _ _ _ (by simp)]
    simp

/-- A list of `n` coefficients defines a polynomial of natural degree at most `n - 1`. -/
theorem natDegree_ofCoeffList_reverse_le (l : List R) :
    (ofCoeffList l.reverse).natDegree ≤ l.length - 1 := by
  by_cases hp : ofCoeffList l.reverse = 0
  · simp [hp]
  have := (natDegree_lt_iff_degree_lt hp).2 (degree_ofCoeffList_reverse_lt l)
  omega

/-- A list with no leading zero has exactly one more entry than the degree of the polynomial it
defines. The empty list is allowed: it defines `0`, of natural degree `0`. -/
theorem natDegree_ofCoeffList_reverse {l : List R} (h : l = [] ∨ l.headD 0 ≠ 0) :
    (ofCoeffList l.reverse).natDegree = l.length - 1 := by
  rcases h with rfl | h
  · simp
  exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_ofCoeffList_reverse_le l)
    (by rwa [coeff_ofCoeffList_reverse_length_sub_one])

/-- A list with no leading zero has its head as the leading coefficient of the polynomial it
defines.  The empty list is allowed: it defines `0`, whose leading coefficient is `0`. -/
theorem leadingCoeff_ofCoeffList_reverse {l : List R} (h : l = [] ∨ l.headD 0 ≠ 0) :
    (ofCoeffList l.reverse).leadingCoeff = l.headD 0 := by
  rw [leadingCoeff, natDegree_ofCoeffList_reverse h, coeff_ofCoeffList_reverse_length_sub_one]

/-- Two constant-first coefficient lists of the same length define the same polynomial if and only
if they are equal.  This is not injectivity on arbitrary lists, since trailing zeros are
discarded. -/
theorem ofCoeffList_inj {l l' : List R} (hlen : l.length = l'.length) :
    ofCoeffList l = ofCoeffList l' ↔ l = l' := by
  refine ⟨fun h => List.ext_getElem hlen fun i hi hi' => ?_, fun h => h ▸ rfl⟩
  have hc := congr(($h).coeff i)
  rwa [coeff_ofCoeffList, coeff_ofCoeffList, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hi'] at hc

/-- Two descending lists of the same length define the same polynomial if and only if they are
equal.  This is not injectivity on arbitrary descending lists, since leading zeros are
discarded. -/
theorem ofCoeffList_reverse_inj {l l' : List R} (hlen : l.length = l'.length) :
    ofCoeffList l.reverse = ofCoeffList l'.reverse ↔ l = l' :=
  (ofCoeffList_inj (by simpa using hlen)).trans List.reverse_inj

/-- Recovering a descending list with no leading zero from its polynomial.  The hypothesis
`l.head? ≠ some 0` says that `l` is empty or has a nonzero head, as the hypothesis
`l = [] ∨ l.headD 0 ≠ 0` of `TauCeti.Polynomial.natDegree_ofCoeffList_reverse` does; it is stated
through `List.head?` because that form is in simp normal form, so `simp` can discharge it. -/
@[simp]
theorem coeffList_ofCoeffList_reverse {l : List R} (h : l.head? ≠ some 0) :
    (ofCoeffList l.reverse).coeffList = l := by
  classical
  -- both lists define the same polynomial, so it suffices to compare their lengths
  refine (ofCoeffList_reverse_inj ?_).1 (ofCoeffList_reverse_coeffList _)
  rcases l with _ | ⟨a, l⟩
  · simp
  replace h : (a :: l).headD 0 ≠ 0 := by simpa using h
  have hne : ofCoeffList (a :: l).reverse ≠ 0 := by
    rw [← leadingCoeff_ne_zero, leadingCoeff_ofCoeffList_reverse (.inr h)]
    exact h
  rw [length_coeffList_eq_ite, ite_eq_right hne, natDegree_ofCoeffList_reverse (.inr h),
    List.length_cons, Nat.add_sub_cancel]

/-- The entry of `coeffList P` at position `k` is the coefficient of `X ^ (P.natDegree - k)`:
the list descends from the leading coefficient. -/
@[simp]
theorem getElem_coeffList {P : R[X]} {k : ℕ} (hk : k < P.coeffList.length) :
    P.coeffList[k] = P.coeff (P.natDegree - k) := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hk
  simp [List.getElem_of_eq (coeffList_of_ne_zero hP)]

/-- Multiplication of descending coefficient lists, by convolving them in ascending degree order.
The output has the usual `l.length + m.length - 1` slots; if either input is empty, all of those
slots are zero.  This is `@[expose]`d, since a consumer computing with it in another module
reduces it in the kernel. -/
@[expose] def mulCoeffList (l m : List R) : List R :=
  (List.ofFn fun i : Fin (l.length + m.length - 1) =>
    ∑ jk ∈ Finset.antidiagonal (i : ℕ),
      l.reverse.getD jk.1 0 * m.reverse.getD jk.2 0).reverse

/-- `TauCeti.Polynomial.mulCoeffList` lists the coefficients of a product of polynomials. -/
theorem ofCoeffList_reverse_mulCoeffList (l m : List R) :
    ofCoeffList (mulCoeffList l m).reverse = ofCoeffList l.reverse * ofCoeffList m.reverse := by
  ext n
  rw [coeff_ofCoeffList, coeff_mul]
  by_cases hn : n < l.length + m.length - 1
  · rw [mulCoeffList, List.reverse_reverse, List.getD_eq_getElem]
    · simp
    · simpa using hn
  · rw [List.getD_eq_default _ _ (by simp [mulCoeffList]; omega), ← coeff_mul]
    by_cases hl : l = []
    · simp [hl]
    by_cases hm : m = []
    · simp [hm]
    -- both lists are nonempty, so `n` exceeds the bound on the natural degree of the product
    have := List.length_pos_iff.2 hl
    have := List.length_pos_iff.2 hm
    have := natDegree_ofCoeffList_reverse_le l
    have := natDegree_ofCoeffList_reverse_le m
    exact (coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))).symm

/-- The divisor `X ^ t.length + ofCoeffList t.reverse` of `TauCeti.Polynomial.divModByMonicList` is
monic. -/
theorem monic_X_pow_add_ofCoeffList_reverse (t : List R) :
    (X ^ t.length + ofCoeffList t.reverse).Monic :=
  monic_X_pow_add (degree_ofCoeffList_reverse_lt t)

/-- The divisor `X ^ t.length + ofCoeffList t.reverse` has degree exactly `t.length`. -/
theorem degree_X_pow_add_ofCoeffList_reverse [Nontrivial R] (t : List R) :
    (X ^ t.length + ofCoeffList t.reverse).degree = (t.length : WithBot ℕ) := by
  rw [degree_add_eq_left_of_degree_lt (by simpa using degree_ofCoeffList_reverse_lt t),
    degree_X_pow]

/-- A monic polynomial is `X ^ n` plus the polynomial of its remaining coefficients.  This is how
a computed coefficient list is recognized as a divisor for `TauCeti.Polynomial.divByMonicList`. -/
theorem X_pow_add_ofCoeffList_reverse_tail {l : List R} (hhead : l.headD 0 ≠ 0)
    (hmonic : (ofCoeffList l.reverse).Monic) :
    X ^ l.tail.length + ofCoeffList l.tail.reverse = ofCoeffList l.reverse := by
  have hl : l ≠ [] := by rintro rfl; exact hhead rfl
  have ha : l.headD 0 = 1 := by
    rw [← leadingCoeff_ofCoeffList_reverse (Or.inr hhead), hmonic.leadingCoeff]
  rw [ofCoeffList_reverse_eq_headD_add_tail hl, ha, map_one, one_mul]

end Semiring

section Ring

variable [Ring R]

/-- Subtracting a right multiple of one list of coefficients from another, entrywise. -/
theorem ofCoeffList_reverse_zipWith_sub (c : R) {l l' : List R} (h : l.length = l'.length) :
    ofCoeffList (List.zipWith (fun x y => x - y * c) l l').reverse
      = ofCoeffList l.reverse - ofCoeffList l'.reverse * C c := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all
  | cons a l ih =>
    cases l' with
    | nil => simp at h
    | cons b l' =>
      have hlen : l.length = l'.length := by simpa using h
      simp only [List.zipWith_cons_cons, ofCoeffList_reverse_cons, ih hlen, List.length_zipWith,
        hlen, min_self, C_sub, C_mul, sub_mul, add_mul, X_pow_mul_assoc_C]
      abel

/-- One step of synthetic division by the monic polynomial `X ^ t.length + ofCoeffList t.reverse`.
The pair `qr` holds the quotient coefficients found so far together with a window of `t.length`
remainder coefficients, and `a` is the next coefficient of the dividend. -/
@[expose] def divModByMonicStep (t : List R) (qr : List R × List R) (a : R) :
    List R × List R :=
  let w := qr.2 ++ [a]
  let c := w.headD 0
  (qr.1 ++ [c], List.zipWith (fun x y => x - y * c) w.tail t)

/-- One step of synthetic division appends the coefficient shifted out of the remainder window to
the quotient. -/
@[simp]
theorem divModByMonicStep_fst (t : List R) (qr : List R × List R) (a : R) :
    (divModByMonicStep t qr a).1 = qr.1 ++ [(qr.2 ++ [a]).headD 0] :=
  rfl

/-- One step of synthetic division clears the remaining window against the divisor. -/
@[simp]
theorem divModByMonicStep_snd (t : List R) (qr : List R × List R) (a : R) :
    (divModByMonicStep t qr a).2
      = List.zipWith (fun x y => x - y * (qr.2 ++ [a]).headD 0) (qr.2 ++ [a]).tail t :=
  rfl

/-- Long division of the polynomial with coefficient list `l` by the monic polynomial
`X ^ t.length + ofCoeffList t.reverse`, by synthetic division. The first component is the
coefficient list of the quotient, the second that of the remainder. -/
@[expose] def divModByMonicList (t l : List R) : List R × List R :=
  l.foldl (divModByMonicStep t) ([], List.replicate t.length 0)

/-- The quotient of `ofCoeffList l.reverse` by the monic polynomial
`X ^ t.length + ofCoeffList t.reverse`, as a descending coefficient list. -/
@[expose] def divByMonicList (t l : List R) : List R := (divModByMonicList t l).1

/-- The remainder of `ofCoeffList l.reverse` on division by the monic polynomial
`X ^ t.length + ofCoeffList t.reverse`, as a coefficient list. -/
@[expose] def modByMonicList (t l : List R) : List R := (divModByMonicList t l).2

/-- Dividing the zero polynomial leaves the empty quotient and the zero remainder window. -/
@[simp]
theorem divModByMonicList_nil (t : List R) :
    divModByMonicList t ([] : List R) = ([], List.replicate t.length 0) := rfl

/-- The division sweeps the dividend from the top coefficient down, one step per coefficient. -/
@[simp]
theorem divModByMonicList_concat (t l : List R) (a : R) :
    divModByMonicList t (l ++ [a]) = divModByMonicStep t (divModByMonicList t l) a := by
  simp [divModByMonicList]

/-- The remainder window keeps the length of the divisor's degree throughout the division. -/
theorem length_divModByMonicList_snd (t l : List R) :
    (divModByMonicList t l).2.length = t.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih => simp [divModByMonicList_concat, ih]

/-- The computed remainder has the length of the divisor's degree. -/
@[simp]
theorem length_modByMonicList (t l : List R) : (modByMonicList t l).length = t.length :=
  length_divModByMonicList_snd t l

/-- **The division identity for synthetic division**: at every stage of the sweep, the part of the
dividend read so far is the divisor times the quotient found so far, plus the remainder window. -/
theorem ofCoeffList_reverse_divModByMonicList (t l : List R) :
    ofCoeffList l.reverse =
      (X ^ t.length + ofCoeffList t.reverse) * ofCoeffList (divModByMonicList t l).1.reverse
      + ofCoeffList (divModByMonicList t l).2.reverse := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have hwlen : ((divModByMonicList t l).2 ++ [a]).tail.length = t.length := by
      simp [length_divModByMonicList_snd]
    -- the window, with its top coefficient split off and the quotient coefficient moved to the
    -- right of `X ^ t.length`, which is where the divisor puts it
    have hw : ofCoeffList (((divModByMonicList t l).2 ++ [a]).tail).reverse
        = ofCoeffList (divModByMonicList t l).2.reverse * X + C a
          - X ^ t.length * C (((divModByMonicList t l).2 ++ [a]).headD 0) := by
      rw [eq_sub_iff_add_eq, X_pow_mul_C, add_comm, ← hwlen,
        ← ofCoeffList_reverse_eq_headD_add_tail (by simp), ofCoeffList_reverse_concat]
    simp only [ofCoeffList_reverse_concat, ih, divModByMonicList_concat, divModByMonicStep_fst,
      divModByMonicStep_snd, ofCoeffList_reverse_zipWith_sub _ hwlen, hw]
    noncomm_ring

/-- **Synthetic division computes the quotient**: the first output of
`TauCeti.Polynomial.divModByMonicList` is Mathlib's `/ₘ` by the monic divisor. -/
@[simp]
theorem ofCoeffList_reverse_divByMonicList (t l : List R) :
    ofCoeffList (divByMonicList t l).reverse =
      ofCoeffList l.reverse /ₘ (X ^ t.length + ofCoeffList t.reverse) := by
  nontriviality R
  refine ((div_modByMonic_unique (ofCoeffList (divByMonicList t l).reverse)
    (ofCoeffList (modByMonicList t l).reverse)
    (monic_X_pow_add_ofCoeffList_reverse t) ⟨?_, ?_⟩).1).symm
  · rw [add_comm]; exact (ofCoeffList_reverse_divModByMonicList t l).symm
  · rw [degree_X_pow_add_ofCoeffList_reverse]
    exact lt_of_lt_of_le (degree_ofCoeffList_reverse_lt _) (by rw [length_modByMonicList])

/-- **Synthetic division computes the remainder**: the second output of
`TauCeti.Polynomial.divModByMonicList` is Mathlib's `%ₘ` by the monic divisor. -/
@[simp]
theorem ofCoeffList_reverse_modByMonicList (t l : List R) :
    ofCoeffList (modByMonicList t l).reverse =
      ofCoeffList l.reverse %ₘ (X ^ t.length + ofCoeffList t.reverse) := by
  rw [modByMonic_eq_sub_mul_div, ← ofCoeffList_reverse_divByMonicList, eq_sub_iff_add_eq',
    divByMonicList, modByMonicList]
  exact (ofCoeffList_reverse_divModByMonicList t l).symm

end Ring

end TauCeti.Polynomial

namespace Polynomial

/-- Every entry of the coefficient list of `P` is a coefficient of `P`. -/
theorem exists_eq_coeff_of_mem_coeffList {R : Type*} [Semiring R] {P : R[X]} {x : R}
    (hx : x ∈ P.coeffList) :
    ∃ i, P.coeff i = x := by
  by_cases hP : P = 0
  · simp [hP] at hx
  rw [coeffList_of_ne_zero hP] at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨i, rfl⟩

end Polynomial
