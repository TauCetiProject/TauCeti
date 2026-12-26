/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Algebra.CharP.Interval
import TauCeti.Data.ZMod.Basic

/-!
# Exponent data of the Dwork pencil and their index sets

Let `N ≥ 3` be odd. The Dwork pencil `X₁ᴺ + ⋯ + X_Nᴺ = N t X₁⋯X_N` carries the action of the
diagonal group `{(ξ₁, …, ξ_N) : ξᵢᴺ = 1, ∏ ξᵢ = 1} / μ_N`, whose characters are recorded by
*exponent vectors* `a ∈ (ℤ/Nℤ)^N` with `∑ a_j = 0`, the character being `ξ ↦ ∏ ξ_j ^ a_j`. The
middle cohomology of the pencil splits into eigen-local-systems for these characters. The one
attached to `a` has rank the number of elements of the *index set*
`B(a) = {b ∈ ℤ/Nℤ : b + a_j ≠ 0 for every j}`. The pencil is smooth at the Fermat fibre `t = 0`,
so its own local monodromy there is trivial; the base change `t ↦ t′ = t^N` relates it to a
quotient family over the line with coordinate `t′`, and, when that family is formed by rescaling
a coordinate of exponent zero, `B(a)` records the eigenvalues, powers of a primitive `N`-th root of
unity, of the local monodromy of the descended eigen-local-system around `t′ = 0`.

This file develops the combinatorics of exponent vectors and index sets, with no geometry. For
any vector `a`, `B(a)` is the complement of the negatives of the values of `a`, so it has
`N - #values` elements, and, `N` being odd, its elements add up to the sum of the distinct values
of `a`. A *zero-shaped* datum of rank `n` is a vector with sum zero in which `0` occurs exactly
`n + 1` times and every nonzero residue at most once. Its index set has `n` elements, does not
contain `0`, and sums to zero, so the characters of `μ_N` it indexes have trivial product.

Two zero-shaped families are used in the switching arguments for potential automorphy:

* the self-dual data of Barnet-Lamb–Geraghty–Harris–Taylor, of even rank `n < N`, with index set
  the interval `{(N + 1 - n)/2, …, (N - 1 + n)/2}`, which is stable under `b ↦ -b`;
* Qian's asymmetric data of rank `n > 2`, with index set `{1, 2, -3}` (for `n` odd) or
  `{1, 2, 3, -6}` (for `n` even) together with a middle interval of the same shape as a self-dual
  index set.

## Main definitions

* `TauCeti.Dwork.indexSet`: the index set `B(a)` of a vector `a` of residues modulo `N`.
* `TauCeti.Dwork.ZeroShapedDatum`: a zero-shaped exponent datum of rank `n`, with its
  `ZeroShapedDatum.indexSet`.
* `TauCeti.Dwork.selfDualIndexSet`, `TauCeti.Dwork.selfDualExponent`,
  `TauCeti.Dwork.selfDualDatum`: the self-dual index set, exponent vector and datum.
* `TauCeti.Dwork.qianIndexSet`, `TauCeti.Dwork.qianExponent`, `TauCeti.Dwork.qianDatum`: Qian's
  index set, exponent vector and datum.

## Main results

* `TauCeti.Dwork.card_indexSet`: `#B(a) = N - #{a_j}`.
* `TauCeti.Dwork.sum_indexSet`: for odd `N`, `∑ B(a)` is the sum of the distinct values of `a`.
* `TauCeti.Dwork.prod_image_add_mul_prod_indexSet_sub`: for every `b`, the residues `b - b'`,
  `b' ∈ B(a)`, and `b + v`, `v` a value of `a`, run once through `ℤ/Nℤ`.
* `TauCeti.Dwork.ZeroShapedDatum.card_image`: a zero-shaped datum of rank `n` takes `N - n`
  distinct values.
* `TauCeti.Dwork.ZeroShapedDatum.prod_apply_eq_pow_mul_prod_image`,
  `ZeroShapedDatum.prod_add_mul_prod_indexSet_sub`: for a zero-shaped datum of rank `n`,
  `∏_j f(a_j) = f(0)^n ∏_v f(v)` over the distinct values `v`, and
  `∏_j f(a_j + b) · ∏_{b' ∈ B(a)} f(b - b') = f(b)^n ∏_u f(u)`; these compute products of Gauss sums
  over the eigenlines of a Dwork motive.
* `TauCeti.Dwork.ZeroShapedDatum.card_indexSet`, `ZeroShapedDatum.zero_notMem_indexSet`,
  `ZeroShapedDatum.sum_indexSet`: its index set has `n` elements, avoids `0`, and sums to zero.
* `TauCeti.Dwork.card_selfDualIndexSet`, `TauCeti.Dwork.neg_mem_selfDualIndexSet`,
  `TauCeti.Dwork.sum_selfDualIndexSet`, `TauCeti.Dwork.indexSet_selfDualExponent`.
* `TauCeti.Dwork.mem_qianIndexSet`, `TauCeti.Dwork.card_qianIndexSet`,
  `TauCeti.Dwork.sum_qianIndexSet`, `TauCeti.Dwork.indexSet_qianExponent`.
* `TauCeti.Dwork.selfDualExponent_apply`, `TauCeti.Dwork.qianExponent_apply`: the entries of the
  two explicit exponent vectors.

## References

* L. Qian, *Potential automorphy for GL_n*, arXiv:2104.09761, §3.
* T. Barnet-Lamb, D. Geraghty, M. Harris and R. Taylor, *A family of Calabi–Yau varieties and
  potential automorphy II*, Publ. RIMS 47 (2011), §4 and Lemma 4.1.
* G. Boxer, F. Calegari, T. Gee, J. Newton and J. Thorne, *The Ramanujan and Sato–Tate
  conjectures for Bianchi modular forms*, §4.1.
-/

public section

open Finset

namespace TauCeti.Dwork

variable {N : ℕ}

/-! ### Index sets of arbitrary vectors -/

section IndexSet

variable {ι : Type*} [Fintype ι] [NeZero N]

/-- The index set `B(a) = {b ∈ ℤ/Nℤ : b + a_j ≠ 0 for every j}` of a vector `a` of residues
modulo `N`. For an exponent vector of the Dwork pencil, its size is the rank of the corresponding
eigen-local-system. -/
def indexSet (a : ι → ZMod N) : Finset (ZMod N) :=
  {b | ∀ j, b + a j ≠ 0}

variable {a : ι → ZMod N} {b : ZMod N}

@[simp]
theorem mem_indexSet : b ∈ indexSet a ↔ ∀ j, b + a j ≠ 0 := by
  simp [indexSet]

theorem notMem_indexSet : b ∉ indexSet a ↔ ∃ j, a j = -b := by
  simp [eq_neg_iff_add_eq_zero, add_comm]

/-- If `0` is one of the entries of `a`, then `0 ∉ B(a)`. -/
theorem zero_notMem_indexSet {j : ι} (h : a j = 0) : (0 : ZMod N) ∉ indexSet a :=
  notMem_indexSet.2 ⟨j, by simp [h]⟩

/-- `B(a)` is the complement of the set of negatives of the entries of `a`. -/
theorem indexSet_eq_compl (a : ι → ZMod N) :
    indexSet a = ((univ.image a).image fun v ↦ -v)ᶜ := by
  ext b
  simp [image_image, neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero, add_comm]

/-- `B(a)` has `N - #{a_j}` elements: `b ∉ B(a)` exactly when `-b` is one of the values of `a`. -/
theorem card_indexSet (a : ι → ZMod N) : #(indexSet a) = N - #(univ.image a) := by
  rw [indexSet_eq_compl, card_compl, ZMod.card, card_image_of_injective _ neg_injective]

/-- For odd `N`, the elements of `B(a)` add up to the sum of the distinct values of `a`: the
residues modulo an odd number add up to zero. -/
theorem sum_indexSet (hN : Odd N) (a : ι → ZMod N) :
    ∑ b ∈ indexSet a, b = ∑ v ∈ univ.image a, v := by
  have h0 : ∑ x : ZMod N, x = 0 := ZMod.sum_eq_zero_of_forall_neg_mem hN (by simp)
  have h := sum_compl_add_sum ((univ.image a).image fun v ↦ -v) fun x ↦ x
  rwa [h0, sum_image fun x _ y _ h ↦ neg_injective h, ← indexSet_eq_compl, sum_neg_distrib,
    add_neg_eq_zero] at h

/-- For odd `N`, if the nonzero entries of `a` are pairwise distinct, then `∑ B(a) = ∑ a_j`. -/
theorem sum_indexSet_eq_sum (hN : Odd N) (h : Set.InjOn a {j | a j ≠ 0}) :
    ∑ b ∈ indexSet a, b = ∑ j, a j := by
  rw [sum_indexSet hN]
  exact sum_image_of_pairwise_eq_zero fun i _ j _ hij he ↦
    by_contra fun h0 ↦ hij (h h0 (fun h' ↦ h0 (he.trans h')) he)

/-- **Splitting `ℤ/Nℤ` along an index set.** For every `b`, the residues `b - b'` with
`b' ∈ B(a)` and `b + v` with `v` a value of `a` run once through `ℤ/Nℤ`, since the complement of
`B(a)` is the set of negatives of the values of `a`. -/
theorem prod_image_add_mul_prod_indexSet_sub {M : Type*} [CommMonoid M] (f : ZMod N → M)
    (a : ι → ZMod N) (b : ZMod N) :
    (∏ v ∈ univ.image a, f (v + b)) * ∏ b' ∈ indexSet a, f (b - b') = ∏ u, f u := by
  rw [← (Equiv.subLeft b).prod_comp, ← prod_compl_mul_prod (indexSet a), indexSet_eq_compl,
    compl_compl, prod_image fun x _ y _ h ↦ neg_injective h]
  simp [sub_neg_eq_add, add_comm]

end IndexSet

/-! ### Zero-shaped data -/

/-- A zero-shaped exponent datum of rank `n` for `ℤ/Nℤ`: a vector `a ∈ (ℤ/Nℤ)^N` with
`∑ a_j = 0` in which `0` occurs exactly `n + 1` times and every nonzero residue at most once.
Such a datum takes `N - n` distinct values (`ZeroShapedDatum.card_image`), and its index set has
`n` elements (`ZeroShapedDatum.card_indexSet`). -/
@[ext]
structure ZeroShapedDatum (N n : ℕ) where
  /-- The exponent vector `(a₁, …, a_N)`. -/
  a : Fin N → ZMod N
  /-- The exponents sum to zero. -/
  sum_eq_zero : ∑ j, a j = 0
  /-- The residue `0` occurs exactly `n + 1` times. -/
  card_zero : #{j | a j = 0} = n + 1
  /-- Every nonzero residue occurs at most once. -/
  injOn_nonzero : Set.InjOn a {j | a j ≠ 0}

namespace ZeroShapedDatum

variable {n : ℕ} (D : ZeroShapedDatum N n)

/-- A zero-shaped datum of rank `n` has length at least `n + 1`. -/
theorem succ_le (D : ZeroShapedDatum N n) : n + 1 ≤ N := by
  simpa [D.card_zero] using card_filter_le (univ : Finset (Fin N)) (fun j ↦ D.a j = 0)

theorem exists_eq_zero : ∃ j, D.a j = 0 := by
  obtain ⟨j, hj⟩ := card_pos.1 (by rw [D.card_zero]; omega)
  exact ⟨j, (mem_filter.1 hj).2⟩

/-- A zero-shaped datum of rank `n` takes exactly `N - n` distinct values. -/
theorem card_image : #(univ.image D.a) = N - n := by
  have himg : univ.image D.a = insert 0 (({j | D.a j ≠ 0} : Finset (Fin N)).image D.a) := by
    ext v
    obtain ⟨j₀, hj₀⟩ := D.exists_eq_zero
    by_cases hv : v = 0
    · simpa [hv] using ⟨j₀, hj₀⟩
    · simp only [mem_image, mem_univ, true_and, mem_insert, hv, false_or, mem_filter]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj ▸ hv, hj⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
    (fun j ↦ D.a j = 0)
  rw [D.card_zero, card_univ, Fintype.card_fin] at hsplit
  rw [himg, card_insert_of_notMem (by simp), card_image_of_injOn fun i hi j hj ↦
    D.injOn_nonzero (by simpa using hi) (by simpa using hj)]
  have := D.succ_le
  simp only [ne_eq] at hsplit ⊢
  omega

/-- **Products over the entries of a zero-shaped datum.** For a zero-shaped datum of rank `n`,
`∏_j f(a_j) = f(0)^n · ∏_v f(v)`, the last product running over the distinct values `v` of `a`:
the value `0` occurs `n + 1` times and every other value once. -/
theorem prod_apply_eq_pow_mul_prod_image {M : Type*} [CommMonoid M] (f : ZMod N → M) :
    ∏ j, f (D.a j) = f 0 ^ n * ∏ v ∈ univ.image D.a, f v := by
  have h0 : (0 : ZMod N) ∈ univ.image D.a :=
    let ⟨j₀, hj₀⟩ := D.exists_eq_zero
    hj₀ ▸ mem_image_of_mem D.a (mem_univ j₀)
  have hcard : ∀ v ∈ univ.image D.a, #{j | D.a j = v} = if v = 0 then n + 1 else 1 := by
    intro v hv
    split_ifs with h
    · exact h ▸ D.card_zero
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hv
      refine card_eq_one.2 ⟨j, eq_singleton_iff_unique_mem.2 ⟨by simp, fun i hi ↦ ?_⟩⟩
      have hi : D.a i = D.a j := (mem_filter.1 hi).2
      exact D.injOn_nonzero (by simpa [hi] using h) h hi
  have hpow : ∀ v ∈ univ.image D.a,
      f v ^ #{j | D.a j = v} = (if v = 0 then f v ^ n else 1) * f v := by
    intro v hv
    rw [hcard v hv]
    split_ifs <;> simp [pow_succ]
  rw [prod_comp, prod_congr rfl hpow, prod_mul_distrib, prod_ite_eq', ite_eq_left h0]

variable [NeZero N]

/-- The index set `B(a) = {b : b + a_j ≠ 0 for every j}` of a zero-shaped datum. -/
def indexSet : Finset (ZMod N) :=
  Dwork.indexSet D.a

theorem indexSet_def : D.indexSet = Dwork.indexSet D.a := (rfl)

@[simp]
theorem mem_indexSet {b : ZMod N} : b ∈ D.indexSet ↔ ∀ j, b + D.a j ≠ 0 := by
  rw [indexSet_def, Dwork.mem_indexSet]

/-- The index set of a zero-shaped datum of rank `n` has `n` elements. -/
theorem card_indexSet : #D.indexSet = n := by
  rw [indexSet_def, Dwork.card_indexSet, D.card_image]
  have := D.succ_le
  omega

theorem zero_notMem_indexSet : (0 : ZMod N) ∉ D.indexSet := by
  obtain ⟨j, hj⟩ := D.exists_eq_zero
  rw [indexSet_def]
  exact Dwork.zero_notMem_indexSet hj

/-- **The index-set product identity of a zero-shaped datum.** For a zero-shaped datum of rank `n`
with index set `B` and every `b ∈ ℤ/Nℤ`,
`∏_j f(a_j + b) · ∏_{b' ∈ B} f(b - b') = f(b)^n · ∏_u f(u)`. Multiplied over `b ∈ B`, with `f`
Qian's normalised Gauss sum, this gives `TauCeti.Dwork.zeroShaped_gauss_product`. -/
theorem prod_add_mul_prod_indexSet_sub {M : Type*} [CommMonoid M] (f : ZMod N → M)
    (b : ZMod N) :
    (∏ j, f (D.a j + b)) * ∏ b' ∈ D.indexSet, f (b - b') = f b ^ n * ∏ u, f u := by
  rw [D.prod_apply_eq_pow_mul_prod_image fun v ↦ f (v + b), zero_add, mul_assoc,
    D.indexSet_def, prod_image_add_mul_prod_indexSet_sub]

/-- For odd `N`, the index set of a zero-shaped datum sums to zero. -/
theorem sum_indexSet (hN : Odd N) : ∑ b ∈ D.indexSet, b = 0 := by
  rw [indexSet_def, sum_indexSet_eq_sum hN D.injOn_nonzero, D.sum_eq_zero]

end ZeroShapedDatum

/-! ### Computing index sets through representatives

The explicit exponent vectors below are casts of natural numbers `w j < N`. Membership of a
residue `x < N` in their index set then reduces to arithmetic on `x` and on the set `P` of values
taken by `w`. -/

section Representatives

private theorem natCast_mem_indexSet_iff [NeZero N] {w : Fin N → ℕ} (P : ℕ → Prop)
    (hw : ∀ j, w j < N) (hP : ∀ v, P v ↔ ∃ j, w j = v) {x : ℕ} (hx : x < N) :
    (x : ZMod N) ∈ indexSet (fun j ↦ (w j : ZMod N)) ↔ (x = 0 → ¬ P 0) ∧ (0 < x → ¬ P (N - x)) := by
  have key : ∀ j, (x : ZMod N) + (w j : ZMod N) = 0 ↔ x + w j = 0 ∨ x + w j = N := by
    intro j
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨c, hc⟩
      rcases c with _ | _ | c
      · simp_all
      · simp_all
      · have : N * 2 ≤ N * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        have := hw j
        omega
    · rintro (h | h) <;> simp [h]
  simp only [mem_indexSet, ne_eq, key, hP]
  constructor
  · intro h
    exact ⟨fun hx0 ⟨j, hj⟩ ↦ h j (Or.inl (by omega)), fun _ ⟨j, hj⟩ ↦ h j (Or.inr (by omega))⟩
  · rintro ⟨h0, hpos⟩ j (hj | hj)
    · exact h0 (by omega) ⟨j, by omega⟩
    · have := hw j
      exact hpos (by omega) ⟨j, by omega⟩

/-- A family `w : Fin N → ℕ` that vanishes exactly on the indices `k, …, k'` vanishes on
`k' + 1 - k` indices. -/
private theorem card_filter_eq_zero_of_iff {w : Fin N → ℕ} {k k' : ℕ} (hkk' : k ≤ k')
    (hk' : k' < N) (hzero : ∀ j : Fin N, w j = 0 ↔ k ≤ (j : ℕ) ∧ (j : ℕ) ≤ k') :
    #{j | w j = 0} = k' + 1 - k := by
  have : ({j | w j = 0} : Finset (Fin N)) = Finset.Icc ⟨k, by omega⟩ ⟨k', hk'⟩ := by
    ext j
    simp [hzero, Fin.le_def]
  rw [this, Fin.card_Icc]

end Representatives

/-! ### The self-dual data -/

/-- The index set `{(N + 1 - n)/2, …, (N - 1 + n)/2}` of the self-dual datum of even rank `n`
(Barnet-Lamb–Geraghty–Harris–Taylor, §4), an interval of `n` consecutive residues centred at
`N / 2`. -/
def selfDualIndexSet (N n : ℕ) : Finset (ZMod N) :=
  (range n).image fun i ↦ (((N + 1 - n) / 2 + i : ℕ) : ZMod N)

theorem mem_selfDualIndexSet [NeZero N] {n : ℕ} {b : ZMod N} :
    b ∈ selfDualIndexSet N n ↔ (N + 1 - n) / 2 ≤ b.val ∧ b.val < (N + 1 - n) / 2 + n := by
  simp only [selfDualIndexSet, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases le_or_gt n N with h | h
    · rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    · -- For `n > N` the interval starts at `0` and contains every residue.
      have := (((N + 1 - n) / 2 + i : ℕ) : ZMod N).val_lt
      omega
  · rintro ⟨h₁, h₂⟩
    exact ⟨b.val - (N + 1 - n) / 2, by omega, by
      rw [Nat.add_sub_cancel' h₁, ZMod.natCast_zmod_val]⟩

/-- The self-dual index set of rank `n ≤ N` has `n` elements. -/
theorem card_selfDualIndexSet {n : ℕ} (h : n ≤ N) : #(selfDualIndexSet N n) = n := by
  rw [selfDualIndexSet, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  have := CharP.natCast_injOn_Iio (ZMod N) N (by simp; omega) (by simp; omega) hij
  omega

/-- For odd `N` and even `n`, the self-dual index set is stable under `b ↦ -b`. -/
theorem neg_mem_selfDualIndexSet (hN : Odd N) {n : ℕ} (hn : Even n) {b : ZMod N}
    (hb : b ∈ selfDualIndexSet N n) : -b ∈ selfDualIndexSet N n := by
  have : NeZero N := ⟨hN.pos.ne'⟩
  rw [mem_selfDualIndexSet] at hb ⊢
  rw [ZMod.neg_val]
  have := b.val_lt
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨m, rfl⟩ := hN
  split_ifs with hb0
  · simp only [hb0, ZMod.val_zero] at hb
    omega
  · omega

/-- For odd `N` and even `n`, the self-dual index set sums to zero. -/
theorem sum_selfDualIndexSet (hN : Odd N) {n : ℕ} (hn : Even n) :
    ∑ b ∈ selfDualIndexSet N n, b = 0 :=
  ZMod.sum_eq_zero_of_forall_neg_mem hN fun _ ↦ neg_mem_selfDualIndexSet hN hn

/-- The natural-number representatives in `[0, N)` of the entries of the self-dual exponent
vector. -/
private def selfDualRep (N n j : ℕ) : ℕ :=
  if j < (N - n - 1) / 2 then j + 1 else if j ≤ (N - n - 1) / 2 + n then 0 else j

/-- The self-dual exponent vector of rank `n`,
`(1, 2, …, (N - n - 1)/2, 0, …, 0, (N + n + 1)/2, …, N - 1)` with `n + 1` zeros
(Barnet-Lamb–Geraghty–Harris–Taylor, §4). For odd `N` and even `n < N` its values are the residues
`-c, …, c` with `c = (N - n - 1)/2`, and its index set is `selfDualIndexSet N n`
(`indexSet_selfDualExponent`). -/
def selfDualExponent (N n : ℕ) (j : Fin N) : ZMod N :=
  (selfDualRep N n j : ZMod N)

/-- The entries of the self-dual exponent vector: `j + 1` for `j < (N - n - 1)/2`, then `0` up to
`j = (N - n - 1)/2 + n`, then `j`. -/
theorem selfDualExponent_apply (N n : ℕ) (j : Fin N) :
    selfDualExponent N n j =
      if (j : ℕ) < (N - n - 1) / 2 then ((j : ℕ) : ZMod N) + 1
      else if (j : ℕ) ≤ (N - n - 1) / 2 + n then 0 else ((j : ℕ) : ZMod N) := by
  unfold selfDualExponent selfDualRep
  split_ifs <;> simp

section SelfDual

variable {n : ℕ}

private theorem selfDualRep_lt (j : Fin N) : selfDualRep N n j < N := by
  have := j.isLt
  unfold selfDualRep
  split_ifs <;> omega

private theorem selfDualRep_range (hN : Odd N) (hn : Even n) (h : n < N) (v : ℕ) :
    (v ≤ (N - n - 1) / 2 ∨ (N - (N - n - 1) / 2 ≤ v ∧ v < N)) ↔
      ∃ j : Fin N, selfDualRep N n j = v := by
  obtain ⟨m, rfl⟩ := hN
  obtain ⟨k, rfl⟩ := hn
  constructor
  · rintro (hv | ⟨hv₁, hv₂⟩)
    · rcases Nat.eq_zero_or_pos v with rfl | hv0
      · exact ⟨⟨(2 * m + 1 - (k + k) - 1) / 2, by omega⟩, by
          unfold selfDualRep; dsimp only; split_ifs <;> omega⟩
      · exact ⟨⟨v - 1, by omega⟩, by unfold selfDualRep; dsimp only; split_ifs <;> omega⟩
    · exact ⟨⟨v, hv₂⟩, by unfold selfDualRep; dsimp only; split_ifs <;> omega⟩
  · rintro ⟨j, rfl⟩
    have := j.isLt
    unfold selfDualRep
    split_ifs <;> omega

/-- The index set of the self-dual exponent vector of even rank `n < N` is the self-dual index
set. -/
theorem indexSet_selfDualExponent [NeZero N] (hN : Odd N) (hn : Even n) (h : n < N) :
    indexSet (selfDualExponent N n) = selfDualIndexSet N n := by
  ext b
  unfold selfDualExponent
  rw [← ZMod.natCast_zmod_val b, natCast_mem_indexSet_iff _ selfDualRep_lt
    (selfDualRep_range hN hn h) b.val_lt, ZMod.natCast_zmod_val, mem_selfDualIndexSet]
  have := b.val_lt
  obtain ⟨m, rfl⟩ := hN
  obtain ⟨k, rfl⟩ := hn
  omega

private theorem injOn_selfDualExponent (hN : Odd N) (hn : Even n) (h : n < N) :
    Set.InjOn (selfDualExponent N n) {j | selfDualExponent N n j ≠ 0} := by
  unfold selfDualExponent
  refine CharP.injOn_natCast_of_lt selfDualRep_lt fun i hi j _ hij ↦ Fin.ext ?_
  rw [Set.mem_ofPred_eq] at hi
  obtain ⟨m, rfl⟩ := hN
  obtain ⟨k, rfl⟩ := hn
  have := i.isLt
  have := j.isLt
  unfold selfDualRep at hij hi
  split_ifs at hij hi <;> omega

/-- The self-dual zero-shaped datum of even rank `n < N` (Barnet-Lamb–Geraghty–Harris–Taylor,
§4), with exponent vector `selfDualExponent N n`. -/
def selfDualDatum (hN : Odd N) (hn : Even n) (h : n < N) : ZeroShapedDatum N n where
  a := selfDualExponent N n
  sum_eq_zero := by
    have : NeZero N := ⟨hN.pos.ne'⟩
    rw [← sum_indexSet_eq_sum hN (injOn_selfDualExponent hN hn h),
      indexSet_selfDualExponent hN hn h, sum_selfDualIndexSet hN hn]
  card_zero := by
    unfold selfDualExponent
    rw [CharP.card_filter_natCast_eq_zero selfDualRep_lt,
      card_filter_eq_zero_of_iff (k := (N - n - 1) / 2) (k' := (N - n - 1) / 2 + n) (by omega)
        (by obtain ⟨m, rfl⟩ := hN; omega) fun j ↦ by
          unfold selfDualRep
          split_ifs <;> (try simp only [false_iff, true_iff, not_and, not_le]) <;> omega]
    omega
  injOn_nonzero := injOn_selfDualExponent hN hn h

@[simp]
theorem selfDualDatum_a (hN : Odd N) (hn : Even n) (h : n < N) :
    (selfDualDatum hN hn h).a = selfDualExponent N n := (rfl)

/-- The index set of the self-dual datum is the self-dual index set. -/
theorem indexSet_selfDualDatum [NeZero N] (hN : Odd N) (hn : Even n) (h : n < N) :
    (selfDualDatum hN hn h).indexSet = selfDualIndexSet N n := by
  rw [ZeroShapedDatum.indexSet_def, selfDualDatum_a, indexSet_selfDualExponent hN hn h]

end SelfDual

/-! ### Qian's data -/

/-- Qian's index set of rank `n > 2` (Qian, §3): `{1, 2, -3} ∪ {(N - n + 4)/2, …, (N + n - 4)/2}`
for `n` odd and `{1, 2, 3, -6} ∪ {(N - n + 5)/2, …, (N + n - 5)/2}` for `n` even. The middle
intervals are the self-dual index sets of ranks `n - 3` and `n - 4`. -/
def qianIndexSet (N n : ℕ) : Finset (ZMod N) :=
  if n % 2 = 1 then {1, 2, -3} ∪ selfDualIndexSet N (n - 3)
  else {1, 2, 3, -6} ∪ selfDualIndexSet N (n - 4)

/-- The natural-number representatives in `[0, N)` of the entries of Qian's exponent vector. -/
private def qianRep (N n j : ℕ) : ℕ :=
  if n % 2 = 1 then
    if j < 2 then j + 1 else if j < (N - n) / 2 then j + 2 else if j < N - n - 1 then j + n - 1
    else 0
  else
    if j < 5 then j + 1 else if j < (N - n + 1) / 2 then j + 2 else if j < N - n - 1 then j + n - 2
    else 0

/-- Qian's exponent vector of rank `n > 2` (Qian, §3): for `n` odd it is
`(1, 2, 4, 5, …, (N - n + 2)/2, (N + n - 2)/2, …, N - 4, N - 3, 0, …, 0)` and for `n` even it is
`(1, 2, 3, 4, 5, 7, 8, …, (N - n + 3)/2, (N + n - 3)/2, (N + n - 1)/2, …, N - 4, 0, …, 0)`, in both
cases with `n + 1` zeros. Its index set is `qianIndexSet N n` (`indexSet_qianExponent`). -/
def qianExponent (N n : ℕ) (j : Fin N) : ZMod N :=
  (qianRep N n j : ZMod N)

/-- The entries of Qian's exponent vector: for `n` odd, `j + 1` for `j < 2`, `j + 2` for
`j < (N - n)/2`, `j + n - 1` for `j < N - n - 1`, then `0`; for `n` even, `j + 1` for `j < 5`,
`j + 2` for `j < (N - n + 1)/2`, `j + n - 2` for `j < N - n - 1`, then `0`. -/
theorem qianExponent_apply (N n : ℕ) (j : Fin N) :
    qianExponent N n j =
      if n % 2 = 1 then
        if (j : ℕ) < 2 then ((j : ℕ) : ZMod N) + 1
        else if (j : ℕ) < (N - n) / 2 then ((j : ℕ) : ZMod N) + 2
        else if (j : ℕ) < N - n - 1 then ((j : ℕ) : ZMod N) + n - 1 else 0
      else
        if (j : ℕ) < 5 then ((j : ℕ) : ZMod N) + 1
        else if (j : ℕ) < (N - n + 1) / 2 then ((j : ℕ) : ZMod N) + 2
        else if (j : ℕ) < N - n - 1 then ((j : ℕ) : ZMod N) + n - 2 else 0 := by
  unfold qianExponent qianRep
  split_ifs <;> simp (disch := omega) [Nat.cast_sub]

section Qian

variable {n : ℕ}

private theorem qianRep_lt (hNn : n + 7 < N) (j : Fin N) : qianRep N n j < N := by
  have := j.isLt
  unfold qianRep
  split_ifs <;> omega

private theorem qianRep_range (hN : Odd N) (hn : 2 < n) (hNn : n + 7 < N) (v : ℕ) :
    (n % 2 = 1 ∧ (v ≤ 2 ∨ (4 ≤ v ∧ v ≤ (N - n + 2) / 2) ∨ ((N + n - 2) / 2 ≤ v ∧ v ≤ N - 3)) ∨
      n % 2 = 0 ∧ (v ≤ 5 ∨ (7 ≤ v ∧ v ≤ (N - n + 3) / 2) ∨ ((N + n - 3) / 2 ≤ v ∧ v ≤ N - 4))) ↔
      ∃ j : Fin N, qianRep N n j = v := by
  have := Nat.odd_iff.1 hN
  constructor
  · rintro (⟨hp, hv | ⟨hv₁, hv₂⟩ | ⟨hv₁, hv₂⟩⟩ | ⟨hp, hv | ⟨hv₁, hv₂⟩ | ⟨hv₁, hv₂⟩⟩)
    · rcases Nat.eq_zero_or_pos v with rfl | hv0
      · exact ⟨⟨N - 1, by omega⟩, by unfold qianRep; dsimp only; split_ifs <;> omega⟩
      · exact ⟨⟨v - 1, by omega⟩, by unfold qianRep; dsimp only; split_ifs <;> omega⟩
    · exact ⟨⟨v - 2, by omega⟩, by unfold qianRep; dsimp only; split_ifs <;> omega⟩
    · exact ⟨⟨v + 1 - n, by omega⟩, by unfold qianRep; dsimp only; split_ifs <;> omega⟩
    · rcases Nat.eq_zero_or_pos v with rfl | hv0
      · exact ⟨⟨N - 1, by omega⟩, by unfold qianRep; dsimp only; split_ifs <;> omega⟩
      · exact ⟨⟨v - 1, by omega⟩, by unfold qianRep; dsimp only; split_ifs <;> omega⟩
    · exact ⟨⟨v - 2, by omega⟩, by unfold qianRep; dsimp only; split_ifs <;> omega⟩
    · exact ⟨⟨v + 2 - n, by omega⟩, by unfold qianRep; dsimp only; split_ifs <;> omega⟩
  · rintro ⟨j, rfl⟩
    have := j.isLt
    unfold qianRep
    split_ifs <;> omega

private theorem injOn_qianExponent (hn : 2 < n) (hNn : n + 7 < N) :
    Set.InjOn (qianExponent N n) {j | qianExponent N n j ≠ 0} := by
  unfold qianExponent
  refine CharP.injOn_natCast_of_lt (qianRep_lt hNn) fun i hi j _ hij ↦ Fin.ext ?_
  rw [Set.mem_ofPred_eq] at hi
  have := i.isLt
  have := j.isLt
  unfold qianRep at hij hi
  split_ifs at hij hi <;> omega

private theorem natCast_mem_selfDualIndexSet {m x : ℕ} (hx : x < N) :
    (x : ZMod N) ∈ selfDualIndexSet N m ↔ (N + 1 - m) / 2 ≤ x ∧ x < (N + 1 - m) / 2 + m := by
  have : NeZero N := ⟨by omega⟩
  rw [mem_selfDualIndexSet, ZMod.val_natCast_of_lt hx]

/-- Qian's index set, with its three or four isolated elements written as casts of their
representatives in `[0, N)` and inserted one by one into the middle interval. -/
private theorem qianIndexSet_eq (hNn : n + 7 < N) :
    qianIndexSet N n = if n % 2 = 1 then
      insert ((1 : ℕ) : ZMod N) (insert ((2 : ℕ) : ZMod N) (insert ((N - 3 : ℕ) : ZMod N)
        (selfDualIndexSet N (n - 3))))
    else insert ((1 : ℕ) : ZMod N) (insert ((2 : ℕ) : ZMod N) (insert ((3 : ℕ) : ZMod N)
        (insert ((N - 6 : ℕ) : ZMod N) (selfDualIndexSet N (n - 4))))) := by
  have h3 : (-3 : ZMod N) = ((N - 3 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
  have h6 : (-6 : ZMod N) = ((N - 6 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
  rw [qianIndexSet, h3, h6, Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat]
  simp only [insert_union, singleton_union]

/-- The isolated elements of Qian's index set of odd rank are distinct and lie outside the middle
interval. -/
private theorem qianIndexSet_odd_notMem (hn : 2 < n) (hNn : n + 7 < N) :
    ((1 : ℕ) : ZMod N) ∉ insert ((2 : ℕ) : ZMod N) (insert ((N - 3 : ℕ) : ZMod N)
      (selfDualIndexSet N (n - 3))) ∧
    ((2 : ℕ) : ZMod N) ∉ insert ((N - 3 : ℕ) : ZMod N) (selfDualIndexSet N (n - 3)) ∧
    ((N - 3 : ℕ) : ZMod N) ∉ selfDualIndexSet N (n - 3) := by
  simp (disch := omega) only [CharP.natCast_mem_insert_natCast, natCast_mem_selfDualIndexSet]
  omega

/-- The isolated elements of Qian's index set of even rank are distinct and lie outside the middle
interval. -/
private theorem qianIndexSet_even_notMem (hn : 2 < n) (hNn : n + 7 < N) :
    ((1 : ℕ) : ZMod N) ∉ insert ((2 : ℕ) : ZMod N) (insert ((3 : ℕ) : ZMod N)
      (insert ((N - 6 : ℕ) : ZMod N) (selfDualIndexSet N (n - 4)))) ∧
    ((2 : ℕ) : ZMod N) ∉ insert ((3 : ℕ) : ZMod N) (insert ((N - 6 : ℕ) : ZMod N)
      (selfDualIndexSet N (n - 4))) ∧
    ((3 : ℕ) : ZMod N) ∉ insert ((N - 6 : ℕ) : ZMod N) (selfDualIndexSet N (n - 4)) ∧
    ((N - 6 : ℕ) : ZMod N) ∉ selfDualIndexSet N (n - 4) := by
  simp (disch := omega) only [CharP.natCast_mem_insert_natCast, natCast_mem_selfDualIndexSet]
  omega

/-- Qian's index set of rank `n > 2` has `n` elements once `N > n + 7`. -/
theorem card_qianIndexSet (hn : 2 < n) (hNn : n + 7 < N) : #(qianIndexSet N n) = n := by
  rw [qianIndexSet_eq hNn]
  split_ifs with hp
  · obtain ⟨h₁, h₂, h₃⟩ := qianIndexSet_odd_notMem hn hNn
    rw [card_insert_of_notMem h₁, card_insert_of_notMem h₂, card_insert_of_notMem h₃,
      card_selfDualIndexSet (by omega)]
    omega
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := qianIndexSet_even_notMem hn hNn
    rw [card_insert_of_notMem h₁, card_insert_of_notMem h₂, card_insert_of_notMem h₃,
      card_insert_of_notMem h₄, card_selfDualIndexSet (by omega)]
    omega

/-- For odd `N > n + 7`, Qian's index set of rank `n > 2` sums to zero: its isolated elements add
up to `1 + 2 - 3 = 0` or `1 + 2 + 3 - 6 = 0`, and its middle interval is stable under negation. -/
theorem sum_qianIndexSet (hN : Odd N) (hn : 2 < n) (hNn : n + 7 < N) :
    ∑ b ∈ qianIndexSet N n, b = 0 := by
  rw [qianIndexSet_eq hNn]
  split_ifs with hp
  · obtain ⟨h₁, h₂, h₃⟩ := qianIndexSet_odd_notMem hn hNn
    rw [sum_insert h₁, sum_insert h₂, sum_insert h₃,
      sum_selfDualIndexSet hN (Nat.even_iff.2 (by omega)), Nat.cast_sub (by omega),
      ZMod.natCast_self]
    push_cast
    ring
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := qianIndexSet_even_notMem hn hNn
    rw [sum_insert h₁, sum_insert h₂, sum_insert h₃, sum_insert h₄,
      sum_selfDualIndexSet hN (Nat.even_iff.2 (by omega)), Nat.cast_sub (by omega),
      ZMod.natCast_self]
    push_cast
    ring

/-- Membership in Qian's index set of rank `n > 2`, read on the representative `b.val ∈ [0, N)`:
`b` is `1`, `2` or `-3` (for `n` odd), or `1`, `2`, `3` or `-6` (for `n` even), or lies in the
middle interval, the self-dual index set of rank `n - 3` or `n - 4`. -/
theorem mem_qianIndexSet (hn : 2 < n) (hNn : n + 7 < N) {b : ZMod N} :
    b ∈ qianIndexSet N n ↔
      (n % 2 = 1 ∧ (b.val = 1 ∨ b.val = 2 ∨ b.val = N - 3 ∨
        ((N + 1 - (n - 3)) / 2 ≤ b.val ∧ b.val < (N + 1 - (n - 3)) / 2 + (n - 3)))) ∨
      (n % 2 = 0 ∧ (b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = N - 6 ∨
        ((N + 1 - (n - 4)) / 2 ≤ b.val ∧ b.val < (N + 1 - (n - 4)) / 2 + (n - 4)))) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x < N, (x : ZMod N) = b := ⟨b.val, b.val_lt, ZMod.natCast_zmod_val b⟩
  rw [ZMod.val_natCast_of_lt hx, qianIndexSet_eq hNn]
  split_ifs with hp <;>
  simp (disch := omega) only [CharP.natCast_mem_insert_natCast, natCast_mem_selfDualIndexSet] <;>
  omega

/-- The index set of Qian's exponent vector of rank `n > 2` is Qian's index set, for odd
`N > n + 7`. -/
theorem indexSet_qianExponent [NeZero N] (hN : Odd N) (hn : 2 < n) (hNn : n + 7 < N) :
    indexSet (qianExponent N n) = qianIndexSet N n := by
  ext b
  unfold qianExponent
  rw [← ZMod.natCast_zmod_val b, natCast_mem_indexSet_iff _ (qianRep_lt hNn)
    (qianRep_range hN hn hNn) b.val_lt, ZMod.natCast_zmod_val, mem_qianIndexSet hn hNn]
  have := b.val_lt
  have := Nat.odd_iff.1 hN
  omega

/-- Qian's zero-shaped datum of rank `n > 2` (Qian, §3), with exponent vector
`qianExponent N n`, for odd `N > n + 7`. -/
def qianDatum (hN : Odd N) (hn : 2 < n) (hNn : n + 7 < N) : ZeroShapedDatum N n where
  a := qianExponent N n
  sum_eq_zero := by
    have : NeZero N := ⟨by omega⟩
    rw [← sum_indexSet_eq_sum hN (injOn_qianExponent hn hNn), indexSet_qianExponent hN hn hNn,
      sum_qianIndexSet hN hn hNn]
  card_zero := by
    unfold qianExponent
    rw [CharP.card_filter_natCast_eq_zero (qianRep_lt hNn),
      card_filter_eq_zero_of_iff (k := N - n - 1) (k' := N - 1) (by omega) (by omega) fun j ↦ by
        have := j.isLt
        unfold qianRep
        split_ifs <;> (try simp only [false_iff, true_iff, not_and, not_le]) <;> omega]
    omega
  injOn_nonzero := injOn_qianExponent hn hNn

@[simp]
theorem qianDatum_a (hN : Odd N) (hn : 2 < n) (hNn : n + 7 < N) :
    (qianDatum hN hn hNn).a = qianExponent N n := (rfl)

/-- The index set of Qian's datum is Qian's index set. -/
theorem indexSet_qianDatum [NeZero N] (hN : Odd N) (hn : 2 < n) (hNn : n + 7 < N) :
    (qianDatum hN hn hNn).indexSet = qianIndexSet N n := by
  rw [ZeroShapedDatum.indexSet_def, qianDatum_a, indexSet_qianExponent hN hn hNn]

end Qian

end TauCeti.Dwork
