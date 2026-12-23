/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.SteinbergPairing
public import TauCeti.Data.Finset.Inversions

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Logic.Equiv.Basic

/-!
# The diagonal cocycle of the symbol group

Matsumoto's theorem compares `K₂` of a field `F` with the symbol group of `F`, by constructing a
central extension of the general linear group by the symbol group. Over the group of diagonal
matrices this extension is described by the bimultiplicative cocycle
`σ(u, v) = ∑_{i < j} {u i, v j}` (`TauCeti.Matsumoto.cocycle`). This file studies `σ` and the two
functions on permutations that extend it to monomial matrices:

* the correction term `twist p e`, minus a sum of symbols over the inversions of `p`, which accounts
  for moving a diagonal matrix past the permutation `p`;
* the signs `titsSign p` of Tits' lift of `p` to a signed permutation matrix. The
  permutation matrices without signs do not lift to a subgroup of the extension in general.

## Main definitions

* `TauCeti.Matsumoto.cocycle`: the diagonal cocycle.
* `TauCeti.Matsumoto.coroot`: the coroots of the diagonal torus.
* `TauCeti.Matsumoto.twist`, `TauCeti.Matsumoto.titsSign`: the correction term and the sign
  attached to a permutation.

## Main results

* `TauCeti.Matsumoto.cocycle_comp_swap`, `TauCeti.Matsumoto.twist_swap_mul`,
  `TauCeti.Matsumoto.titsSign_swap_mul`: the effect of an adjacent transposition.
* `TauCeti.Matsumoto.cocycle_sub_cocycle`: the antisymmetrized cocycle, over a field.
* `TauCeti.Matsumoto.cocycle_coroot_sub_cocycle_coroot`: the commutator of two coroots with one
  common index is a symbol.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §12.
* W. D. Banks, J. Levy and M. R. Sepanski, *Block-compatible metaplectic cocycles*, J. reine
  angew. Math. 507 (1999), 131–163, for the explicit cocycle on the diagonal torus.
-/

public section

noncomputable section

namespace TauCeti.Matsumoto

open SymbolGroup

variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]

/-- The *diagonal cocycle* `σ(u, v) = ∑_{i < j} {u i, v j}` on the diagonal torus, with values in
the symbol group of a commutative ring. It is bimultiplicative. -/
def cocycle (u v : ι → Rˣ) : SymbolGroup R :=
  ∑ i, ∑ j, if i < j then symbol (u i) (v j) else 0

/-- The diagonal cocycle as a sum over the pairs `i < j`. -/
theorem cocycle_def (u v : ι → Rˣ) :
    cocycle u v = ∑ i, ∑ j, if i < j then symbol (u i) (v j) else 0 := (rfl)

/-- The diagonal cocycle is multiplicative in its first argument. -/
theorem cocycle_mul_left (u u' v : ι → Rˣ) :
    cocycle (u * u') v = cocycle u v + cocycle u' v := by
  simp only [cocycle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- The diagonal cocycle is multiplicative in its second argument. -/
theorem cocycle_mul_right (u v v' : ι → Rˣ) :
    cocycle u (v * v') = cocycle u v + cocycle u v' := by
  simp only [cocycle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Exchanging two adjacent coordinates in both arguments changes only the term of the diagonal
cocycle at those two coordinates. -/
theorem cocycle_comp_swap {k l : ι} (h : k ⋖ l) (u v : ι → Rˣ) :
    cocycle (u ∘ Equiv.swap k l) (v ∘ Equiv.swap k l) =
      cocycle u v - symbol (u k) (v l) + symbol (u l) (v k) := by
  simp only [cocycle, Function.comp_apply]
  rw [Finset.sum_lt_comp_swap (fun i j ↦ symbol (u i) (v j)) h]
  abel

section Coroot

omit [Fintype ι]

/-- The coroot `k, l ↦ (u at k, u⁻¹ at l, 1 elsewhere)` of the diagonal torus. -/
def coroot (k l : ι) (u : Rˣ) : ι → Rˣ := Pi.mulSingle k u * Pi.mulSingle l u⁻¹

/-- The coroot as a product of two one-coordinate vectors. -/
theorem coroot_eq_mulSingle_mul_mulSingle (k l : ι) (u : Rˣ) :
    coroot k l u = Pi.mulSingle k u * Pi.mulSingle l u⁻¹ := (rfl)

/-- The entry of a coroot at its first index. -/
theorem coroot_apply_left {k l : ι} (h : k ≠ l) (u : Rˣ) : coroot k l u k = u := by
  simp [coroot, h]

/-- The entry of a coroot at its second index. -/
theorem coroot_apply_right {k l : ι} (h : k ≠ l) (u : Rˣ) : coroot k l u l = u⁻¹ := by
  simp [coroot, h.symm]

/-- The entries of a coroot away from its two indices are `1`. -/
theorem coroot_apply_of_ne {k l i : ι} (hk : i ≠ k) (hl : i ≠ l) (u : Rˣ) :
    coroot k l u i = 1 := by
  simp [coroot, hk, hl]

/-- Exchanging the two indices of a coroot inverts its parameter. -/
theorem coroot_symm (k l : ι) (u : Rˣ) : coroot l k u = coroot k l u⁻¹ := by
  simp [coroot, mul_comm]

/-- The inverse of a coroot has the inverse parameter. -/
theorem coroot_inv (k l : ι) (u : Rˣ) : (coroot k l u)⁻¹ = coroot k l u⁻¹ := by
  simp [coroot, ← Pi.mulSingle_inv, mul_comm]

/-- Permuting the coordinates of a coroot permutes its two indices. -/
theorem coroot_comp_symm (p : Equiv.Perm ι) (k l : ι) (u : Rˣ) :
    coroot k l u ∘ p.symm = coroot (p k) (p l) u := by
  funext i
  simp [coroot, Pi.mulSingle_apply, Equiv.symm_apply_eq]

end Coroot

/-- A sum of symbols against a coroot has at most two nonzero terms. -/
private theorem sum_coroot_right {k l : ι} (hkl : k ≠ l) (P : ι → Prop) [DecidablePred P]
    (x : Rˣ) (u : Rˣ) :
    (∑ j, if P j then symbol x (coroot k l u j) else 0) =
      (if P k then symbol x u else 0) - (if P l then symbol x u else 0) := by
  have : ∀ j, (if P j then symbol x (coroot k l u j) else 0) =
      (if j = k then (if P k then symbol x u else 0) else 0) -
        (if j = l then (if P l then symbol x u else 0) else 0) := fun j ↦ by
    rcases eq_or_ne j k with rfl | hk
    · simp [coroot_apply_left hkl, hkl]
    · rcases eq_or_ne j l with rfl | hl
      · by_cases hP : P j <;> simp [coroot_apply_right hkl, hk, hP]
      · simp [coroot_apply_of_ne hk hl, hk, hl]
  simp [this]

/-- Against a simple coroot on the right, the diagonal cocycle is a single symbol. -/
theorem cocycle_coroot_right {k l : ι} (h : k ⋖ l) (d : ι → Rˣ) (u : Rˣ) :
    cocycle d (coroot k l u) = -symbol (d k) u := by
  simp only [cocycle, sum_coroot_right h.lt.ne]
  rw [Finset.sum_eq_single k]
  · simp [h.lt]
  · intro i _ hi
    simp [h.lt_iff_le_left, hi.le_iff_lt]
  · simp

/-- Against a simple coroot on the left, the diagonal cocycle is a single symbol. -/
theorem cocycle_coroot_left {k l : ι} (h : k ⋖ l) (d : ι → Rˣ) (u : Rˣ) :
    cocycle (coroot k l u) d = symbol u (d l) := by
  have hsum (j : ι) : (∑ i, if i < j then symbol (coroot k l u i) (d j) else 0) =
      if j = l then symbol u (d l) else 0 := by
    rw [Finset.sum_eq_add k l h.lt.ne]
    · rcases eq_or_ne j l with rfl | hj
      · simp [coroot_apply_left h.lt.ne, h.lt]
      · have : k < j ↔ l < j := h.lt_iff_le_right.trans hj.symm.le_iff_lt
        by_cases hlj : l < j <;>
          simp [coroot_apply_left h.lt.ne, coroot_apply_right h.lt.ne, this, hlj, hj]
    · intro i _ hi
      simp [coroot_apply_of_ne hi.1 hi.2]
    · simp
    · simp
  rw [cocycle, Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ hsum j]
  simp

/-- The correction term for moving the diagonal vector `e` from the right of the permutation matrix
of `p` to its left: minus the sum of the symbols `{-e i, e j}` over the inversions `i < j`,
`p j < p i`. -/
def twist (p : Equiv.Perm ι) (e : ι → Rˣ) : SymbolGroup R :=
  -∑ q ∈ Finset.univ.inversions p, symbol (-e q.1) (e q.2)

/-- The correction term `twist` as minus a sum over the inversions of the permutation. -/
theorem twist_def (p : Equiv.Perm ι) (e : ι → Rˣ) :
    twist p e = -∑ q ∈ Finset.univ.inversions p, symbol (-e q.1) (e q.2) := (rfl)

/-- The identity permutation has no correction term. -/
@[simp]
theorem twist_one (e : ι → Rˣ) : twist 1 e = 0 := by
  rw [twist, neg_eq_zero]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  simp only [Finset.mem_inversions, Equiv.Perm.one_apply] at hq
  exact absurd hq.2.2.1 hq.2.2.2.not_gt

/-- Multiplying a permutation on the left by an adjacent transposition that lengthens it adds one
term to the correction term `twist`. -/
theorem twist_swap_mul {k l : ι} (h : k ⋖ l) (p : Equiv.Perm ι) (hp : p.symm k < p.symm l)
    (e : ι → Rˣ) :
    twist (Equiv.swap k l * p) e =
      twist p e - symbol (-e (p.symm k)) (e (p.symm l)) := by
  rw [twist, Equiv.Perm.inversions_swap_mul_of_lt p h hp, Finset.sum_insert, twist,
    Equiv.Perm.inv_def]
  · abel
  · simp [h.lt.not_gt]

/-- The correction term `twist` vanishes on a simple coroot that the permutation carries to a simple
coroot or to the inverse of one, if the parameter `u` satisfies `{-u, u} = 0`. This condition holds
for all units of a field (`TauCeti.SymbolGroup.symbol_neg_self_left`). -/
theorem twist_coroot {m n : ι} (h : m ⋖ n) (p : Equiv.Perm ι) (hp : p m ⋖ p n ∨ p n ⋖ p m)
    {u : Rˣ} (hu : symbol (-u) u = 0) : twist p (coroot m n u) = 0 := by
  have hinv : Finset.univ.inversions p =
      ({q | q.1 < q.2 ∧ p q.2 < p q.1} : Finset (ι × ι)) := by ext; simp
  rw [twist, hinv, Finset.sum_filter, ← Finset.univ_product_univ,
    Finset.sum_product, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  dsimp only
  rw [sum_coroot_right h.lt.ne (fun j ↦ i < j ∧ p j < p i)]
  rcases eq_or_ne i m with rfl | him
  · simp [h.lt, coroot_apply_left h.lt.ne, hu]
  rcases eq_or_ne i n with rfl | hin
  · simp [h.lt.not_gt]
  have h1 : i < n ↔ i < m := h.lt_iff_le_left.trans him.le_iff_lt
  have h2 : p m < p i ↔ p n < p i := by
    rcases hp with hp | hp
    · exact hp.lt_iff_le_right.trans (p.injective.ne hin).symm.le_iff_lt
    · exact (hp.lt_iff_le_right.trans (p.injective.ne him).symm.le_iff_lt).symm
  simp [h1, h2]

/-- The sign in row `a` of the product of the matrices `[0, -1; 1, 0]` along a reduced word of `p`:
the parity of the number of `b > a` with `p⁻¹ b < p⁻¹ a`. These signs give Tits' lift of the
permutation `p` to a signed permutation matrix. -/
def titsSign (p : Equiv.Perm ι) (a : ι) : Rˣ :=
  ∏ b, if a < b ∧ p.symm b < p.symm a then -1 else 1

/-- The Tits sign as a product over the rows below. -/
theorem titsSign_def (p : Equiv.Perm ι) (a : ι) :
    titsSign (R := R) p a = ∏ b, if a < b ∧ p.symm b < p.symm a then -1 else 1 := (rfl)

/-- The Tits signs of the identity are trivial. -/
@[simp]
theorem titsSign_one (a : ι) : titsSign (R := R) 1 a = 1 := by
  rw [titsSign]
  refine Finset.prod_eq_one fun b _ ↦ ite_eq_right fun hb ↦ ?_
  exact hb.1.not_gt (by simpa [← Equiv.Perm.inv_def] using hb.2)

/-- The Tits signs of `p` after multiplying on the left by an adjacent transposition. -/
theorem titsSign_swap_mul {k l : ι} (h : k ⋖ l) (p : Equiv.Perm ι) (a : ι) :
    titsSign (R := R) (Equiv.swap k l * p) (Equiv.swap k l a) =
      (if p.symm k < p.symm l then if a = l then -1 else 1 else if a = k then -1 else 1) *
        titsSign p a := by
  have hkl := h.lt
  have hs : ∀ (j₀ : ι) (u : Rˣ), (∏ j, if j = j₀ then u else 1) = u := fun j₀ u ↦ by simp
  have h0 : titsSign (R := R) (Equiv.swap k l * p) (Equiv.swap k l a) =
      ∏ b, if Equiv.swap k l a < Equiv.swap k l b ∧ p.symm b < p.symm a then -1 else 1 := by
    rw [titsSign, ← Equiv.prod_comp (Equiv.swap k l)]
    simp [← Equiv.Perm.inv_def]
  have hpkl : p.symm k ≠ p.symm l := p.symm.injective.ne hkl.ne
  rw [h0, titsSign]
  rcases eq_or_ne a l with rfl | hal
  · rw [← hs k (if p.symm k < p.symm a then if a = a then -1 else 1 else
      if a = k then -1 else 1), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rcases eq_or_ne b k with rfl | hb
    · simp [hkl, hkl.not_gt, hkl.ne']
    · simp [Equiv.swap_apply_lt_swap_apply_iff h (i := a) (j := b) (by simp [hkl.ne'])
        (by simp [hb]), hb, -Equiv.swap_apply_right]
  · rcases eq_or_ne a k with rfl | hak
    · rw [← hs l (if p.symm a < p.symm l then if a = l then -1 else 1 else
        if a = a then -1 else 1), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rcases eq_or_ne b l with rfl | hb
      · rcases hpkl.lt_or_gt with h' | h' <;> simp [hkl, hkl.not_gt, hkl.ne, h', h'.not_gt]
      · simp [Equiv.swap_apply_lt_swap_apply_iff h (i := a) (j := b) (by simp [hb])
          (by simp [hkl.ne]), hb, -Equiv.swap_apply_left]
    · simp only [hal, hak, ite_false, ite_self, one_mul]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      simp only [Equiv.swap_apply_lt_swap_apply_iff h (i := a) (j := b) (by simp [hak])
        (by simp [hal])]

/-- The Tits signs of `q` after multiplying on the right by an adjacent transposition that
lengthens it. -/
theorem titsSign_mul_swap {m n : ι} (h : m ⋖ n) (q : Equiv.Perm ι) (hq : q m < q n) (a : ι) :
    titsSign (R := R) (q * Equiv.swap m n) a = (if a = q m then -1 else 1) * titsSign q a := by
  obtain ⟨c, rfl⟩ := q.surjective a
  have h0 : ∀ r : Equiv.Perm ι, titsSign (R := R) r (q c) =
      ∏ b, if q c < q b ∧ r.symm (q b) < r.symm (q c) then -1 else 1 := fun r ↦ by
    rw [titsSign, ← Equiv.prod_comp q]
  have h1 : ∀ b, (q * Equiv.swap m n).symm (q b) = Equiv.swap m n b := fun b ↦ by
    rw [Equiv.symm_apply_eq]
    simp
  simp only [h0, h1, Equiv.symm_apply_apply, q.injective.eq_iff]
  rcases eq_or_ne c m with rfl | hc
  · have hs : ∀ (j₀ : ι) (u : Rˣ), (∏ j, if j = j₀ then u else 1) = u := fun j₀ u ↦ by simp
    rw [← hs n (if c = c then -1 else 1), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rcases eq_or_ne b n with rfl | hb
    · simp [hq, h.lt, h.lt.not_gt]
    · by_cases hb' : b = c
      · simp [hb', h.lt.ne]
      · simp [Equiv.swap_apply_lt_swap_apply_iff h (i := b) (j := c) (by simp [hb'])
          (by simp [hb]), hb, -Equiv.swap_apply_left]
  · simp only [hc, ite_false, one_mul]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    by_cases hb : c = n ∧ b = m
    · obtain ⟨rfl, rfl⟩ := hb
      simp [hq.not_gt]
    · simp only [Equiv.swap_apply_lt_swap_apply_iff h (i := b) (j := c) (by tauto) (by tauto)]

/-- Over a field, the antisymmetrized diagonal cocycle is the symbol of the two determinants minus
the sum of the symbols of the coordinates. In particular, it does not depend on the order of the
index type. -/
theorem cocycle_sub_cocycle {F : Type*} [Field F] (u v : ι → Fˣ) :
    cocycle u v - cocycle v u =
      symbol (∏ i, u i) (∏ i, v i) - ∑ i, symbol (u i) (v i) := by
  have hprod : symbol (∏ i, u i) (∏ i, v i) = ∑ i, ∑ j, symbol (u i) (v j) := by
    rw [symbol_prod_left]
    exact Finset.sum_congr rfl fun i _ ↦ symbol_prod_right _ _ _
  have hswap : cocycle v u = -∑ i, ∑ j, if j < i then symbol (u i) (v j) else 0 := by
    rw [cocycle, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · exact symbol_swap _ _
    · simp
  have hdiag : ∑ i, symbol (u i) (v i) = ∑ i, ∑ j, if i = j then symbol (u i) (v j) else 0 := by
    simp
  rw [hprod, hswap, hdiag, cocycle, sub_neg_eq_add, eq_sub_iff_add_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt, h.ne]
  · simp
  · simp [h, h.not_gt, h.ne']

/-- The antisymmetrized diagonal cocycle of two coroots with exactly one common index is the symbol
of their parameters, up to sign. This is where symbols enter as commutators of diagonal matrices. -/
theorem cocycle_coroot_sub_cocycle_coroot {F : Type*} [Field F] {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (a b : Fˣ) :
    cocycle (coroot i j a) (coroot i k b) - cocycle (coroot i k b) (coroot i j a) =
      -symbol a b := by
  have hprod {l : ι} (c : Fˣ) : ∏ x, coroot i l c x = 1 := by
    simp [coroot, Finset.prod_mul_distrib]
  rw [cocycle_sub_cocycle, hprod, symbol_one_left, zero_sub, Finset.sum_eq_single i]
  · rw [coroot_apply_left hij, coroot_apply_left hik]
  · intro x _ hx
    rcases eq_or_ne x j with rfl | hj
    · rw [coroot_apply_of_ne hx hjk, symbol_one_right]
    · rw [coroot_apply_of_ne hx hj, symbol_one_left]
  · simp

/-- If `q` preserves the order of an adjacent pair and keeps it adjacent, then the two Tits signs in
the rows of its image agree. -/
theorem titsSign_apply_eq {m n : ι} (h : m ⋖ n) (q : Equiv.Perm ι) (hq : q m ⋖ q n) :
    titsSign (R := R) q (q m) = titsSign q (q n) := by
  have h1 := titsSign_swap_mul (R := R) hq q (q n)
  rw [← Equiv.mul_swap_eq_swap_mul, titsSign_mul_swap h q hq.lt] at h1
  simpa [h.lt] using h1

/-- If `q` reverses the order of an adjacent pair and keeps it adjacent, then the two Tits signs in
the rows of its image are opposite. -/
theorem titsSign_apply_eq_neg {m n : ι} (h : m ⋖ n) (q : Equiv.Perm ι) (hq : q n ⋖ q m) :
    titsSign (R := R) q (q n) = -titsSign q (q m) := by
  have h1 := titsSign_mul_swap (R := R) h (q * Equiv.swap m n) (by simpa using hq.lt)
  have h2 := titsSign_apply_eq (R := R) h (q * Equiv.swap m n) (by simpa using hq)
  simp only [mul_assoc, Equiv.swap_mul_self, mul_one, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
  rw [h1 (q n), h1 (q m), h2]
  simp [hq.lt.ne']

end TauCeti.Matsumoto
