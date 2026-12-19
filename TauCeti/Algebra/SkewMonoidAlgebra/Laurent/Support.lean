/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
public import TauCeti.Algebra.SkewMonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Support bounds and width of skew Laurent operators

The support width `SkewMonoidAlgebra.supportWidth P` of a skew Laurent operator `P` is the
difference between the greatest and least exponents of its support in `ℤ`; it vanishes on zero
and on monomials. An operator supported in `[0, n)` is the sum of its monomials in that range
(`SkewMonoidAlgebra.sum_single_coeff_of_window`).

For skew Laurent operators over a semiring without zero divisors, the least and greatest
exponents of a product of two nonzero operators are the sums of those of the factors
(extracted via `SkewMonoidAlgebra.coeff_mul_ofAdd_add_of_unique`), so support
width is additive on products of two nonzero operators (`SkewMonoidAlgebra.supportWidth_mul`),
and units have support width zero (`SkewMonoidAlgebra.supportWidth_eq_zero_of_isUnit`).
Over a division semiring the units are exactly the nonzero operators of support width zero
(`SkewMonoidAlgebra.isUnit_iff_ne_zero_and_supportWidth_eq_zero`).

The integer-indexed coefficient formulas for multiplication by a monomial are
`SkewMonoidAlgebra.coeff_single_mul_ofAdd` and `SkewMonoidAlgebra.coeff_mul_single_ofAdd`.
The support bound for a product of operators supported in given intervals is
`SkewMonoidAlgebra.coeff_mul_eq_zero_outside`.

## References

* J. Sauloy, *La filtration canonique par les pentes d'un module aux q-différences et le gradué
  associé*, Ann. Inst. Fourier (Grenoble) **54** (2004), no. 1, 181–210, p. 185: the absolute
  degree of a q-difference operator, which is its support width.
-/

public noncomputable section

open Multiplicative

namespace SkewMonoidAlgebra

section MonomialProducts

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℤ) R]

/-- The integer-indexed coefficient of a left monomial product `single a c * P`. -/
theorem coeff_single_mul_ofAdd (a : Multiplicative ℤ) (c : R)
    (P : SkewMonoidAlgebra R (Multiplicative ℤ)) (i : ℤ) :
    (single a c * P).coeff (ofAdd i) = c * (a • P.coeff (ofAdd (i - a.toAdd))) := by
  rw [coeff_single_mul, inv_mul_eq_div, ofAdd_sub, ofAdd_toAdd]

/-- The integer-indexed coefficient of a right monomial product `P * single a c`. -/
theorem coeff_mul_single_ofAdd (P : SkewMonoidAlgebra R (Multiplicative ℤ))
    (a : Multiplicative ℤ) (c : R) (i : ℤ) :
    (P * single a c).coeff (ofAdd i) =
      P.coeff (ofAdd (i - a.toAdd)) * (ofAdd (i - a.toAdd) • c) := by
  rw [coeff_mul_single, ← div_eq_mul_inv, ofAdd_sub, ofAdd_toAdd]

/-- If `f` vanishes outside `[a₁, b₁]` and `g` vanishes outside `[a₂, b₂]`, then `f * g`
vanishes outside `[a₁ + a₂, b₁ + b₂]`. -/
theorem coeff_mul_eq_zero_outside
    {f g : SkewMonoidAlgebra R (Multiplicative ℤ)} {a₁ b₁ a₂ b₂ : ℤ}
    (hf : ∀ i : ℤ, i < a₁ ∨ b₁ < i → f.coeff (ofAdd i) = 0)
    (hg : ∀ i : ℤ, i < a₂ ∨ b₂ < i → g.coeff (ofAdd i) = 0)
    {i : ℤ} (hi : i < a₁ + a₂ ∨ b₁ + b₂ < i) : (f * g).coeff (ofAdd i) = 0 := by
  classical
  by_contra h0
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_mul.mp (support_mul f g (mem_support_iff.mpr h0))
  have hx' : a₁ ≤ x.toAdd ∧ x.toAdd ≤ b₁ :=
    by_contra fun h ↦ mem_support_iff.mp hx (hf x.toAdd (by omega))
  have hy' : a₂ ≤ y.toAdd ∧ y.toAdd ≤ b₂ :=
    by_contra fun h ↦ mem_support_iff.mp hy (hg y.toAdd (by omega))
  have hsum : x.toAdd + y.toAdd = i := by
    simpa [toAdd_mul] using congrArg toAdd hxy
  omega

end MonomialProducts

section AddMonoid

variable {R : Type*} [AddMonoid R]

/-- The lowest exponent of the operator, with value zero for the zero operator. -/
def infDegree (P : SkewMonoidAlgebra R (Multiplicative ℤ)) : ℤ :=
  sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))

/-- The highest exponent of the operator, with value zero for the zero operator. -/
def supDegree (P : SkewMonoidAlgebra R (Multiplicative ℤ)) : ℤ :=
  sSup (toAdd '' (P.support : Set (Multiplicative ℤ)))

/-- The least exponent of the zero operator defaults to zero. -/
@[simp]
theorem infDegree_zero :
    (0 : SkewMonoidAlgebra R (Multiplicative ℤ)).infDegree = 0 := by
  simp [infDegree, Int.csInf_empty]

/-- The least exponent of a nonzero monomial is its exponent. -/
@[simp]
theorem infDegree_single (a : Multiplicative ℤ) {c : R} (hc : c ≠ 0) :
    (single a c : SkewMonoidAlgebra R (Multiplicative ℤ)).infDegree = a.toAdd := by
  simp [infDegree, support, Finsupp.support_single _ hc]

/-- The greatest exponent of the zero operator defaults to zero. -/
@[simp]
theorem supDegree_zero :
    (0 : SkewMonoidAlgebra R (Multiplicative ℤ)).supDegree = 0 := by
  simp [supDegree, Int.csSup_empty]

/-- The greatest exponent of a nonzero monomial is its exponent. -/
@[simp]
theorem supDegree_single (a : Multiplicative ℤ) {c : R} (hc : c ≠ 0) :
    (single a c : SkewMonoidAlgebra R (Multiplicative ℤ)).supDegree = a.toAdd := by
  simp [supDegree, support, Finsupp.support_single _ hc]

/-- The horizontal span `max supp - min supp` of the support of a skew Laurent operator in `ℤ`.
For zero or a nonzero monomial, this width is zero. -/
def supportWidth (P : SkewMonoidAlgebra R (Multiplicative ℤ)) : ℕ :=
  (P.supDegree -
    P.infDegree).toNat

/-- The support width is the difference between the supremum and infimum of the support
exponents, converted to a natural number. -/
theorem supportWidth_eq_toNat_sub (P : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    P.supportWidth = (P.supDegree -
      P.infDegree).toNat := (rfl)

/-- The zero operator has support width zero. -/
@[simp]
theorem supportWidth_zero : (0 : SkewMonoidAlgebra R (Multiplicative ℤ)).supportWidth = 0 := by
  simp [supportWidth]

/-- A Laurent monomial has support width zero. -/
@[simp]
theorem supportWidth_single (a : Multiplicative ℤ) (c : R) :
    (single a c : SkewMonoidAlgebra R (Multiplicative ℤ)).supportWidth = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [supportWidth, hc]

/-- The identity operator has support width zero. -/
@[simp]
theorem supportWidth_one {S : Type*} [AddMonoidWithOne S] :
    (1 : SkewMonoidAlgebra S (Multiplicative ℤ)).supportWidth = 0 := by
  rw [one_def, supportWidth_single]

/-- An integer is a support exponent exactly when the corresponding coefficient is nonzero. -/
-- Keep this for explicit rewrites. Set.mem_image_equiv and mem_support_iff already simplify it.
theorem mem_toAdd_image_support_iff {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {k : ℤ} :
    k ∈ toAdd '' (P.support : Set (Multiplicative ℤ)) ↔ P.coeff (ofAdd k) ≠ 0 :=
  by simp

/-- For a nonzero operator, the infimum and supremum of its support exponents are its least and
greatest exponents. -/
theorem isLeast_infDegree_and_isGreatest_supDegree
    {P : SkewMonoidAlgebra R (Multiplicative ℤ)} (hP : P ≠ 0) :
    IsLeast (toAdd '' (P.support : Set (Multiplicative ℤ)))
        (P.infDegree) ∧
      IsGreatest (toAdd '' (P.support : Set (Multiplicative ℤ)))
        (P.supDegree) := by
  have hs : (toAdd '' (P.support : Set (Multiplicative ℤ))).Nonempty := by
    rw [Set.image_nonempty]
    by_contra! h
    exact hP (support_eq_empty.mp (Finset.coe_eq_empty.mp h))
  have hf := (P.support.finite_toSet.image toAdd)
  exact ⟨hs.isLeast_csInf hf, hs.isGreatest_csSup hf⟩


/-- The least support exponent determines the least degree. -/
theorem infDegree_eq_of_isLeast {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {l : ℤ}
    (h : IsLeast (toAdd '' (P.support : Set (Multiplicative ℤ))) l) :
    P.infDegree = l := h.csInf_eq

/-- The greatest support exponent determines the greatest degree. -/
theorem supDegree_eq_of_isGreatest {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {u : ℤ}
    (h : IsGreatest (toAdd '' (P.support : Set (Multiplicative ℤ))) u) :
    P.supDegree = u := h.csSup_eq

/-- The least degree never exceeds the greatest degree. -/
theorem infDegree_le_supDegree (P : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    P.infDegree ≤ P.supDegree := by
  by_cases h : P = 0
  · simp [h]
  obtain ⟨hl, hu⟩ := isLeast_infDegree_and_isGreatest_supDegree h
  exact hl.2 hu.1

/-- The coefficient at the least exponent of a nonzero operator is nonzero. -/
theorem coeff_infDegree_ne_zero {P : SkewMonoidAlgebra R (Multiplicative ℤ)} (hP : P ≠ 0) :
    P.coeff (ofAdd P.infDegree) ≠ 0 :=
  mem_toAdd_image_support_iff.mp (isLeast_infDegree_and_isGreatest_supDegree hP).1.1

/-- The coefficient at the greatest exponent of a nonzero operator is nonzero. -/
theorem coeff_supDegree_ne_zero {P : SkewMonoidAlgebra R (Multiplicative ℤ)} (hP : P ≠ 0) :
    P.coeff (ofAdd P.supDegree) ≠ 0 :=
  mem_toAdd_image_support_iff.mp (isLeast_infDegree_and_isGreatest_supDegree hP).2.1
/-- The exponent of a nonzero coefficient lies between the infimum and supremum of the
support exponents. -/
theorem infDegree_le_and_le_supDegree_of_coeff_ne_zero
    {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {n : ℤ} (hn : P.coeff (ofAdd n) ≠ 0) :
    P.infDegree ≤ n ∧
      n ≤ P.supDegree :=
  let hm := mem_toAdd_image_support_iff.mpr hn
  let hf := P.support.finite_toSet.image toAdd
  ⟨csInf_le hf.bddBelow hm, le_csSup hf.bddAbove hm⟩

/-- Any coefficient of a skew Laurent operator at an exponent outside `[sInf supp, sSup supp]`
vanishes. -/
theorem coeff_eq_zero_of_outside_exponents {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {n : ℤ}
    (hn : n < P.infDegree ∨
      P.supDegree < n) :
    P.coeff (ofAdd n) = 0 := by
  by_contra hne
  obtain ⟨hl, hu⟩ := infDegree_le_and_le_supDegree_of_coeff_ne_zero hne
  omega

/-- The support width is computed by the least and greatest exponents of the support. -/
theorem supportWidth_eq_of_isLeast_of_isGreatest
    {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {l u : ℤ}
    (hl : IsLeast (toAdd '' (P.support : Set (Multiplicative ℤ))) l)
    (hu : IsGreatest (toAdd '' (P.support : Set (Multiplicative ℤ))) u) :
    P.supportWidth = (u - l).toNat := by
  rw [supportWidth_eq_toNat_sub, supDegree_eq_of_isGreatest hu,
    infDegree_eq_of_isLeast hl]

/-- Two nonzero coefficients at exponents `a` and `b` bound the support width below by
`(b - a).toNat`. -/
theorem toNat_sub_le_supportWidth {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {a b : ℤ}
    (ha : P.coeff (ofAdd a) ≠ 0) (hb : P.coeff (ofAdd b) ≠ 0) :
    (b - a).toNat ≤ P.supportWidth := by
  rw [supportWidth_eq_toNat_sub]
  have hl := (infDegree_le_and_le_supDegree_of_coeff_ne_zero ha).1
  have hu := (infDegree_le_and_le_supDegree_of_coeff_ne_zero hb).2
  omega

/-- A support exponent lies in any window outside which the coefficients vanish. -/
theorem le_and_le_of_mem_support_of_window {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {l u k : ℤ} (hP : ∀ i : ℤ, i < l ∨ u < i → P.coeff (ofAdd i) = 0)
    (hk : k ∈ toAdd '' (P.support : Set (Multiplicative ℤ))) : l ≤ k ∧ k ≤ u := by
  by_contra h
  exact mem_toAdd_image_support_iff.mp hk (hP k (by omega))

/-- An operator supported in `[l, u]` has support width at most `(u - l).toNat`. -/
theorem supportWidth_le_of_window {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {l u : ℤ}
    (hP : ∀ i : ℤ, i < l ∨ u < i → P.coeff (ofAdd i) = 0) :
    P.supportWidth ≤ (u - l).toNat := by
  by_cases h0 : P = 0
  · simp [h0]
  obtain ⟨hl, hu⟩ := isLeast_infDegree_and_isGreatest_supDegree h0
  rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu]
  have hl' := le_and_le_of_mem_support_of_window hP hl.1
  have hu' := le_and_le_of_mem_support_of_window hP hu.1
  omega

/-- For `0 < n`, any operator supported in `[0, n)` has support width less than `n`. -/
theorem supportWidth_lt_of_window_zero {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {n : ℕ}
    (hn : 0 < n) (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → P.coeff (ofAdd i) = 0) :
    P.supportWidth < n := by
  have hle := supportWidth_le_of_window (P := P) (l := 0) (u := n - 1)
    (fun i hi ↦ hP i (by omega))
  omega

/-- An operator supported in `[0, n)` is either zero or has support width less than `n`. -/
theorem eq_zero_or_supportWidth_lt_of_window_zero {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {n : ℕ} (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → P.coeff (ofAdd i) = 0) :
    P = 0 ∨ P.supportWidth < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    ext a
    simpa using hP a.toAdd (lt_or_ge a.toAdd 0)
  · exact .inr (supportWidth_lt_of_window_zero hn hP)

/-- A nonzero operator has support width zero exactly when it is a nonzero monomial. -/
theorem supportWidth_eq_zero_iff_exists_single {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : P ≠ 0) : P.supportWidth = 0 ↔ ∃ a c, c ≠ 0 ∧ P = single a c := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨hl, hu⟩ := isLeast_infDegree_and_isGreatest_supDegree hP
    set l := P.infDegree
    rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu] at hw
    have hsub : P.coeff.support ⊆ {ofAdd l} := fun a ha ↦ by
      have hm : a.toAdd ∈ toAdd '' (P.support : Set (Multiplicative ℤ)) :=
        ⟨a, by rw [← support_coeff]; exact ha, rfl⟩
      have h₁ := hl.2 hm
      have h₂ := hu.2 hm
      exact Finset.mem_singleton.mpr (toAdd.injective (by rw [toAdd_ofAdd]; omega))
    exact ⟨ofAdd l, P.coeff (ofAdd l), mem_toAdd_image_support_iff.mp hl.1,
      coeff_inj.mp (by rw [coeff_single]; exact Finsupp.support_subset_singleton.mp hsub)⟩
  · rintro ⟨a, c, _, rfl⟩
    exact supportWidth_single a c

end AddMonoid

section AddCommMonoid

variable {R : Type*} [AddCommMonoid R]

/-- A Laurent operator supported in `[0, n)` is the sum of its monomials in that range. -/
theorem sum_single_coeff_of_window {n : ℕ} (r : SkewMonoidAlgebra R (Multiplicative ℤ))
    (hr : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0) :
    (∑ i : Fin n, single (ofAdd (i.val : ℤ)) (r.coeff (ofAdd (i.val : ℤ)))) = r := by
  classical
  let e : Fin n ↪ Multiplicative ℤ :=
    ⟨fun i ↦ ofAdd (i.val : ℤ), fun _ _ h ↦ Fin.ext (by exact_mod_cast ofAdd.injective h)⟩
  have hs : r.coeff.support ⊆ Finset.univ.map e := by
    intro j hj
    obtain ⟨j, rfl⟩ := ofAdd.surjective j
    have hj' : ¬ (j < 0 ∨ (n : ℤ) ≤ j) := fun h ↦ Finsupp.mem_support_iff.mp hj (hr j h)
    exact Finset.mem_map.mpr ⟨⟨j.toNat, by omega⟩, Finset.mem_univ _,
      congrArg ofAdd (Int.toNat_of_nonneg (by omega))⟩
  calc
    _ = ∑ j ∈ Finset.univ.map e, single j (r.coeff j) := (Finset.sum_map _ _ _).symm
    _ = r.coeff.sum single := (Finsupp.sum_of_support_subset _ hs _ (fun j _ ↦ single_zero j)).symm
    _ = r := sum_coeff_single r

end AddCommMonoid

section Semiring

variable {R : Type*} [Semiring R] [SMulZeroClass (Multiplicative ℤ) R]

/-- If `l₁ + l₂` is attained uniquely among sums of support exponents of `P` and `Q` by
`(l₁, l₂)`, then the `(l₁ + l₂)`-coefficient of `P * Q` is the twisted product of the
`l₁`-coefficient of `P` and the `l₂`-coefficient of `Q`. -/
theorem coeff_mul_ofAdd_add_of_unique {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {l₁ l₂ : ℤ}
    (huniq : ∀ k ∈ toAdd '' (P.support : Set (Multiplicative ℤ)),
      ∀ m ∈ toAdd '' (Q.support : Set (Multiplicative ℤ)), k + m = l₁ + l₂ → k = l₁) :
    (P * Q).coeff (ofAdd (l₁ + l₂)) = P.coeff (ofAdd l₁) * ofAdd l₁ • Q.coeff (ofAdd l₂) := by
  have h : UniqueMul P.support Q.support (ofAdd l₁) (ofAdd l₂) := by
    intro a b ha hb hab
    have hsum : a.toAdd + b.toAdd = l₁ + l₂ := by
      simpa [toAdd_mul] using congrArg toAdd hab
    have ha' : a.toAdd = l₁ := huniq _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hsum
    have hb' : b.toAdd = l₂ := by omega
    exact ⟨toAdd.injective (ha'.trans (toAdd_ofAdd l₁).symm),
      toAdd.injective (hb'.trans (toAdd_ofAdd l₂).symm)⟩
  rw [ofAdd_add, coeff_mul_mul_of_uniqueMul h]

/-- The two extreme coefficients of a product with a factor supported in `[l,u]`.
The formula permits zero divisors and vanishing coefficients at either boundary. -/
theorem coeff_mul_extremes_of_window {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {l u : ℤ} (hP : ∀ i : ℤ, i < l ∨ u < i → P.coeff (ofAdd i) = 0) :
    (Q * P).coeff (ofAdd (Q.infDegree + l)) =
      Q.coeff (ofAdd Q.infDegree) * ofAdd Q.infDegree • P.coeff (ofAdd l) ∧
    (Q * P).coeff (ofAdd (Q.supDegree + u)) =
      Q.coeff (ofAdd Q.supDegree) * ofAdd Q.supDegree • P.coeff (ofAdd u) := by
  constructor <;> apply coeff_mul_ofAdd_add_of_unique <;> intro k hk m hm hsum <;>
    have := infDegree_le_and_le_supDegree_of_coeff_ne_zero
      (mem_toAdd_image_support_iff.mp hk) <;>
    have := le_and_le_of_mem_support_of_window hP hm <;> omega

end Semiring

section NoZeroDivisors

variable {R : Type*} [Semiring R] [NoZeroDivisors R] [MulSemiringAction (Multiplicative ℤ) R]

/-- The least and greatest exponents of a product of nonzero skew Laurent operators over a
semiring without zero divisors are the sums of those of the factors. -/
theorem isLeast_add_and_isGreatest_add_support_mul
    {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)} {lP uP lQ uQ : ℤ}
    (hlP : IsLeast (toAdd '' (P.support : Set (Multiplicative ℤ))) lP)
    (huP : IsGreatest (toAdd '' (P.support : Set (Multiplicative ℤ))) uP)
    (hlQ : IsLeast (toAdd '' (Q.support : Set (Multiplicative ℤ))) lQ)
    (huQ : IsGreatest (toAdd '' (Q.support : Set (Multiplicative ℤ))) uQ) :
    IsLeast (toAdd '' ((P * Q).support : Set (Multiplicative ℤ))) (lP + lQ) ∧
      IsGreatest (toAdd '' ((P * Q).support : Set (Multiplicative ℤ))) (uP + uQ) := by
  classical
  have hbound : ∀ k ∈ toAdd '' ((P * Q).support : Set (Multiplicative ℤ)),
      lP + lQ ≤ k ∧ k ≤ uP + uQ := by
    have : P.infDegree = lP := infDegree_eq_of_isLeast hlP
    have : P.supDegree = uP := supDegree_eq_of_isGreatest huP
    have : Q.infDegree = lQ := infDegree_eq_of_isLeast hlQ
    have : Q.supDegree = uQ := supDegree_eq_of_isGreatest huQ
    intro k hk
    by_contra h
    exact mem_toAdd_image_support_iff.mp hk (coeff_mul_eq_zero_outside
      (fun _ ↦ coeff_eq_zero_of_outside_exponents (P := P))
      (fun _ ↦ coeff_eq_zero_of_outside_exponents (P := Q)) (by omega))
  have hext {l₁ l₂ : ℤ} (h₁ : l₁ ∈ toAdd '' (P.support : Set (Multiplicative ℤ)))
      (h₂ : l₂ ∈ toAdd '' (Q.support : Set (Multiplicative ℤ)))
      (hle : ∀ k ∈ toAdd '' (P.support : Set (Multiplicative ℤ)),
        ∀ m ∈ toAdd '' (Q.support : Set (Multiplicative ℤ)), k + m = l₁ + l₂ → k = l₁) :
      l₁ + l₂ ∈ toAdd '' ((P * Q).support : Set (Multiplicative ℤ)) := by
    rw [mem_toAdd_image_support_iff, coeff_mul_ofAdd_add_of_unique hle]
    exact mul_ne_zero (mem_toAdd_image_support_iff.mp h₁)
      ((smul_ne_zero_iff_ne _).mpr (mem_toAdd_image_support_iff.mp h₂))
  refine ⟨⟨hext hlP.1 hlQ.1 fun k hk m hm h ↦ ?_, fun k hk ↦ (hbound k hk).1⟩,
    ⟨hext huP.1 huQ.1 fun k hk m hm h ↦ ?_, fun k hk ↦ (hbound k hk).2⟩⟩
  · have := hlP.2 hk
    have := hlQ.2 hm
    omega
  · have := huP.2 hk
    have := huQ.2 hm
    omega

/-- Over a semiring without zero divisors, the least exponent of a product of nonzero
operators is the sum of their least exponents. -/
theorem infDegree_mul {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).infDegree = P.infDegree + Q.infDegree := by
  obtain ⟨hlP, huP⟩ := isLeast_infDegree_and_isGreatest_supDegree hP
  obtain ⟨hlQ, huQ⟩ := isLeast_infDegree_and_isGreatest_supDegree hQ
  exact infDegree_eq_of_isLeast
    (isLeast_add_and_isGreatest_add_support_mul hlP huP hlQ huQ).1

/-- Over a semiring without zero divisors, the greatest exponent of a product of nonzero
operators is the sum of their greatest exponents. -/
theorem supDegree_mul {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).supDegree = P.supDegree + Q.supDegree := by
  obtain ⟨hlP, huP⟩ := isLeast_infDegree_and_isGreatest_supDegree hP
  obtain ⟨hlQ, huQ⟩ := isLeast_infDegree_and_isGreatest_supDegree hQ
  exact supDegree_eq_of_isGreatest
    (isLeast_add_and_isGreatest_add_support_mul hlP huP hlQ huQ).2

/-- Support width is additive under multiplication of nonzero skew Laurent operators. -/
theorem supportWidth_mul {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).supportWidth = P.supportWidth + Q.supportWidth := by
  obtain ⟨hlP, huP⟩ := isLeast_infDegree_and_isGreatest_supDegree hP
  obtain ⟨hlQ, huQ⟩ := isLeast_infDegree_and_isGreatest_supDegree hQ
  obtain ⟨hl, hu⟩ := isLeast_add_and_isGreatest_add_support_mul hlP huP hlQ huQ
  rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu,
    supportWidth_eq_of_isLeast_of_isGreatest hlP huP,
    supportWidth_eq_of_isLeast_of_isGreatest hlQ huQ]
  have := P.infDegree_le_supDegree
  have := Q.infDegree_le_supDegree
  omega

/-- A unit of a skew Laurent operator ring over a semiring without zero divisors has support
width zero. -/
theorem supportWidth_eq_zero_of_isUnit {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : IsUnit P) : P.supportWidth = 0 := by
  by_cases h0 : P = 0
  · simp [h0]
  have := nontrivial_of_ne _ _ h0
  obtain ⟨u, rfl⟩ := hP
  have hmul := supportWidth_mul h0 (Units.ne_zero u⁻¹)
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, supportWidth_one] at hmul
  exact Nat.eq_zero_of_add_eq_zero_right hmul.symm

end NoZeroDivisors

section DivisionSemiring

variable {L : Type*} [DivisionSemiring L] [MulSemiringAction (Multiplicative ℤ) L]

/-- A skew Laurent operator over a division semiring is a unit exactly when it is nonzero of
support width zero. -/
theorem isUnit_iff_ne_zero_and_supportWidth_eq_zero {P : SkewMonoidAlgebra L (Multiplicative ℤ)} :
    IsUnit P ↔ P ≠ 0 ∧ P.supportWidth = 0 := by
  refine ⟨fun hP ↦ ⟨hP.ne_zero, supportWidth_eq_zero_of_isUnit hP⟩, fun ⟨hP, hw⟩ ↦ ?_⟩
  obtain ⟨a, c, hc, rfl⟩ := (supportWidth_eq_zero_iff_exists_single hP).mp hw
  exact isUnit_single (Group.isUnit a) hc.isUnit

end DivisionSemiring

end SkewMonoidAlgebra
