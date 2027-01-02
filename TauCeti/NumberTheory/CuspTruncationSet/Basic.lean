/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Nat
public import TauCeti.NumberTheory.FrobeniusNumber
public import TauCeti.NumberTheory.NumericalSemigroup.TwoGenerator
public import TauCeti.RingTheory.WittVector.Big.TruncationSet.Basic

/-!
# The cusp counting function and the cusp truncation sets

For positive integers `a`, `b` and `m`, the *cusp counting function* `ℓ(a,b,m)` is the number of
pairs `(i,j)` of positive integers with `a * i + b * j = m`. For `r : ℕ` the set
`S(a,b,r) = {m ≥ 1 : ℓ(a,b,m) ≤ r}` is a truncation set, and so is its coprime part
`T(a,b,r) = {m ∈ S(a,b,r) : a ∤ m, b ∤ m}`. These sets index the relative K-groups of the planar
cuspidal curve `y ^ a = x ^ b`: by the theorem of Hesselholt and Nikolaus, for coprime `a, b ≥ 2`
and a perfect `𝔽_p`-algebra `k` the group `K_{2r}(k[x,y]/(y^a - x^b),(x,y))` is the quotient of the
big Witt vectors `W_{S(a,b,r)}(k)` by the images of `V_a` and `V_b`, which is `W_{T(a,b,r)}(k)`.

For coprime `a` and `b` we prove the periodicity `ℓ(a,b,m + ab) = ℓ(a,b,m) + 1` for `m ≥ 1`,
the bound `ℓ(a,b,m) ≤ 1` for `m ≤ ab`, and the values `ℓ(a,b,an) = ⌊(n-1)/b⌋`. Since
`ℓ(a,b,m) > 0` exactly when `m ≥ a + b` and `m - (a + b)` lies in the numerical semigroup
`⟨a, b⟩`, the set `S(a,b,0)` is counted by the genus of `⟨a, b⟩`, and Sylvester's formula for
that genus (`AddSubmonoid.two_mul_numericalGenus_closure_pair`) together with the periodicity
gives the cardinalities
* `#S(a,b,r) = ½(a+1)(b+1) - 1 + rab`, and
* `#T(a,b,r) = ½(2r+1)(a-1)(b-1)` (*Sylvester's count*),
the second by inclusion–exclusion over the multiples of `a`, `b` and `ab`. For a perfect field
`k`, the second number is the length over `W(k)` of the cusp K-group above.

## Main definitions

* `TauCeti.cuspCount a b m`: the cusp counting function `ℓ(a,b,m)`.
* `TauCeti.cuspSolutions a b m`: the set of pairs it counts.
* `TauCeti.cuspTruncationSet a b r`: the truncation set `S(a,b,r)`.
* `TauCeti.cuspCoprimeSet a b r`: its coprime part `T(a,b,r)`.

## Main results

* `TauCeti.cuspCount_pos_iff`: `ℓ(a,b,m) > 0` iff `a + b ≤ m` and `m - (a + b) ∈ ⟨a, b⟩`.
* `TauCeti.cuspCount_add_mul`: `ℓ(a,b,m + ab) = ℓ(a,b,m) + 1` for coprime `a, b` and `m ≥ 1`.
* `TauCeti.cuspCount_le_one`: `ℓ(a,b,m) ≤ 1` for coprime `a, b` and `m ≤ ab`.
* `TauCeti.cuspCount_mem_Icc`: `ℓ(a,b,m) ∈ {r, r+1}` for coprime `a, b` and `rab < m ≤ (r+1)ab`.
* `TauCeti.cuspCount_mul_left`: `ℓ(a,b,an) = (n - 1) / b` for coprime `a, b`; without
  coprimality `TauCeti.div_le_cuspCount_mul_left` gives `(n - 1) / b ≤ ℓ(a,b,an)`.
* `TauCeti.ncard_cuspTruncationSet`: `2 * #S(a,b,r) + 2 = (a+1)(b+1) + 2rab` for coprime `a, b`.
* `TauCeti.ncard_cuspCoprimeSet`: `2 * #T(a,b,r) = (2r+1)(a-1)(b-1)` for coprime `a, b`.

## References

* L. Hesselholt, *On the K-theory of planar cuspical curves and a new family of polytopes*,
  Contemp. Math. 620 (2014), Lemma 1.4 and Corollaries 1.6–1.7.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*, arXiv:1903.08295.
-/

public section

namespace TauCeti

open BigWitt

/-- The cusp counting function `ℓ(a,b,m)`: the number of pairs `(i,j)` of positive integers with
`a * i + b * j = m`. For positive `a` and `b` every such pair has `i, j ≤ m`, so the pairs may be
searched for in `[1,m] × [1,m]`. -/
def cuspCount (a b m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun ij ↦ a * ij.1 + b * ij.2 = m)).card

variable {a b m n r : ℕ}

/-- The set of pairs `(i,j)` of positive integers with `a * i + b * j = m`, whose cardinality
is `ℓ(a,b,m)` when `a` and `b` are positive (`cuspCount_eq_ncard`). -/
def cuspSolutions (a b m : ℕ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ a * p.1 + b * p.2 = m}

@[simp]
theorem mem_cuspSolutions {p : ℕ × ℕ} :
    p ∈ cuspSolutions a b m ↔ 0 < p.1 ∧ 0 < p.2 ∧ a * p.1 + b * p.2 = m :=
  Iff.rfl

theorem finite_cuspSolutions (ha : 0 < a) (hb : 0 < b) : (cuspSolutions a b m).Finite := by
  refine ((Set.finite_Iic m).prod (Set.finite_Iic m)).subset ?_
  rintro ⟨i, j⟩ ⟨hi, hj, h⟩
  simp only [Set.mem_prod, Set.mem_Iic]
  constructor <;> nlinarith

/-- For positive `a` and `b`, `ℓ(a,b,m)` is the number of pairs of positive integers `(i,j)`
with `a * i + b * j = m`, without an a priori bound on `i` and `j`. -/
theorem cuspCount_eq_ncard (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    cuspCount a b m = (cuspSolutions a b m).ncard := by
  rw [cuspCount, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq,
    mem_cuspSolutions]
  constructor
  · rintro ⟨⟨⟨hi, -⟩, hj, -⟩, h⟩
    exact ⟨hi, hj, h⟩
  · rintro ⟨hi, hj, h⟩
    refine ⟨⟨⟨hi, ?_⟩, hj, ?_⟩, h⟩ <;> nlinarith

/-- `ℓ(a,b,m)` is symmetric in `a` and `b`. -/
theorem cuspCount_comm (a b m : ℕ) : cuspCount a b m = cuspCount b a m := by
  refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
  · rintro ⟨i, j⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq,
      Prod.swap_prod_mk] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, by rw [← h.2]; ring⟩

@[simp]
theorem cuspCount_zero (a b : ℕ) : cuspCount a b 0 = 0 := by
  simp [cuspCount]

/-- If `n ∣ m` and `m ≠ 0`, then `ℓ(a,b,n) ≤ ℓ(a,b,m)`. -/
theorem cuspCount_le_of_dvd (hm : m ≠ 0) (h : n ∣ m) : cuspCount a b n ≤ cuspCount a b m := by
  obtain ⟨t, rfl⟩ := h
  have ht : 0 < t := Nat.pos_of_ne_zero (right_ne_zero_of_mul hm)
  refine Finset.card_le_card_of_injOn (fun p ↦ (t * p.1, t * p.2)) ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨⟨hi, hi'⟩, hj, hj'⟩, h⟩ := hp
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩, ?_⟩
    rw [← h]; ring
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_left ht h.1, Nat.eq_of_mul_eq_mul_left ht h.2⟩

/-- For positive `a` and `b`, `ℓ(a,b,m)` is nonzero exactly when `m - (a + b)` is a natural
number in the numerical semigroup `⟨a, b⟩` generated by `a` and `b`. -/
theorem cuspCount_pos_iff (ha : 0 < a) (hb : 0 < b) :
    0 < cuspCount a b m ↔ a + b ≤ m ∧ m - (a + b) ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := by
  rw [cuspCount_eq_ncard ha hb, Set.ncard_pos (finite_cuspSolutions ha hb),
    AddSubmonoid.mem_closure_pair]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨⟨i, j⟩, hi, hj, h⟩
    dsimp only at hi hj h
    refine ⟨by nlinarith, i - 1, j - 1, ?_⟩
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul, mul_comm i a, mul_comm j b]
    have : a ≤ a * i := Nat.le_mul_of_pos_right a hi
    have : b ≤ b * j := Nat.le_mul_of_pos_right b hj
    omega
  · rintro ⟨hle, x, y, h⟩
    refine ⟨(x + 1, y + 1), by omega, by omega, ?_⟩
    dsimp only
    rw [mul_add, mul_add, mul_one, mul_one, mul_comm a x, mul_comm b y]
    omega

/-! ### Uniqueness of small solutions -/

/-- For coprime `a` and `b`, a solution `(i,j)` of `a * i + b * j = m` in positive integers is
determined by `m` once `j ≤ a`. -/
private theorem eq_of_mem_cuspSolutions (ha : 0 < a) (hab : a.Coprime b) {p q : ℕ × ℕ}
    (hp : p ∈ cuspSolutions a b m) (hq : q ∈ cuspSolutions a b m) (hp' : p.2 ≤ a)
    (hq' : q.2 ≤ a) : p = q := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  obtain ⟨hi, hj, h⟩ := hp
  obtain ⟨hi', hj', h'⟩ := hq
  simp only at hi hj h hi' hj' h' hp' hq'
  have key : ∀ {i j i' j' : ℕ}, 0 < j → j' ≤ a → a * i + b * j = a * i' + b * j' →
      j ≤ j' → i = i' ∧ j = j' := by
    intro i j i' j' hj hj' h hle
    have hd := hab.dvd_sub_of_mul_add_mul_eq h hle
    have h0 : j' - j = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    have hjj : j = j' := by omega
    subst hjj
    exact ⟨Nat.eq_of_mul_eq_mul_left ha (by omega), rfl⟩
  rcases le_total j j' with hle | hle
  · obtain ⟨h1, h2⟩ := key hj hq' (h.trans h'.symm) hle
    rw [h1, h2]
  · obtain ⟨h1, h2⟩ := key hj' hp' (h'.trans h.symm) hle
    rw [h1, h2]

/-- For coprime `a` and `b`, `ℓ(a,b,m) ≤ 1` whenever `m ≤ ab`. -/
theorem cuspCount_le_one (hab : a.Coprime b) (hm : m ≤ a * b) : cuspCount a b m ≤ 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp_all
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp_all
  rw [cuspCount_eq_ncard ha hb, Set.ncard_le_one_iff (finite_cuspSolutions ha hb)]
  intro p q hp hq
  have small : ∀ {p : ℕ × ℕ}, p ∈ cuspSolutions a b m → p.2 ≤ a := by
    rintro ⟨i, j⟩ ⟨hi, -, h⟩
    by_contra hja
    push Not at hja
    simp only at hja h hi
    nlinarith
  exact eq_of_mem_cuspSolutions ha hab hp hq (small hp) (small hq)

/-! ### Periodicity -/

/-- For coprime positive `a` and `b` and `m ≥ 1`, the equation `a * i + b * j = m + ab` has
exactly one solution in positive integers with `j ≤ a`. -/
private theorem ncard_cuspSolutions_add_mul (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hm : 0 < m) :
    {p ∈ cuspSolutions a b (m + a * b) | p.2 ≤ a}.ncard = 1 := by
  set N := m + a * b
  -- A solution in positive integers exists by the two-generator conductor bound.
  have hcond : (a - 1) * (b - 1) + (1 * a + 1 * b) = a * b + 1 := by
    obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hex : ∃ j, ∃ i, 0 < i ∧ 0 < j ∧ a * i + b * j = N := by
    obtain ⟨x, y, hx, hy, hxy⟩ := Nat.Coprime.exists_le_and_eq_add_mul (r := 1) (s := 1)
      (m := N) hab (by omega)
    exact ⟨y, x, hx, hy, by rw [hxy]; ring⟩
  -- The solution with least `j` has `j ≤ a`, since `(i + b, j - a)` is again a solution.
  classical
  obtain ⟨i₀, hi₀, hj₀, h₀⟩ := Nat.find_spec hex
  have hj₀a : Nat.find hex ≤ a := by
    by_contra hlt
    push Not at hlt
    refine Nat.find_min hex (m := Nat.find hex - a) (by omega)
      ⟨i₀ + b, by omega, by omega, ?_⟩
    have : b * Nat.find hex = b * (Nat.find hex - a) + b * a := by
      rw [← mul_add, Nat.sub_add_cancel hlt.le]
    rw [mul_add, mul_comm a b]
    omega
  rw [Set.ncard_eq_one]
  refine ⟨(i₀, Nat.find hex),
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨hi₀, hj₀, h₀⟩, hj₀a⟩, ?_⟩⟩
  rintro q ⟨hq, hqa⟩
  exact eq_of_mem_cuspSolutions ha hab hq ⟨hi₀, hj₀, h₀⟩ hqa hj₀a

/-- **Periodicity of the cusp counting function.** For coprime positive `a` and `b` and `m ≥ 1`,
`ℓ(a,b,m + ab) = ℓ(a,b,m) + 1`. -/
theorem cuspCount_add_mul (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hm : 0 < m) :
    cuspCount a b (m + a * b) = cuspCount a b m + 1 := by
  rw [cuspCount_eq_ncard ha hb, cuspCount_eq_ncard ha hb]
  have hsplit : cuspSolutions a b (m + a * b) =
      (fun p : ℕ × ℕ ↦ (p.1, p.2 + a)) '' cuspSolutions a b m ∪
        {p ∈ cuspSolutions a b (m + a * b) | p.2 ≤ a} := by
    ext ⟨i, j⟩
    simp only [mem_cuspSolutions, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq,
      Prod.exists]
    constructor
    · rintro ⟨hi, hj, h⟩
      by_cases hja : j ≤ a
      · exact Or.inr ⟨⟨hi, hj, h⟩, hja⟩
      · refine Or.inl ⟨i, j - a, ⟨hi, by omega, ?_⟩, rfl, by omega⟩
        rw [Nat.mul_sub, mul_comm b a]
        have : a * b ≤ b * j := by rw [mul_comm a b]; exact Nat.mul_le_mul_left b (by omega)
        omega
    · rintro (⟨i', j', ⟨hi, hj, h⟩, rfl, rfl⟩ | ⟨h, -⟩)
      · exact ⟨hi, by omega, by rw [← h]; ring⟩
      · exact h
  have hdisj : Disjoint ((fun p : ℕ × ℕ ↦ (p.1, p.2 + a)) '' cuspSolutions a b m)
      {p ∈ cuspSolutions a b (m + a * b) | p.2 ≤ a} := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨i, j⟩, ⟨-, hj, -⟩, rfl⟩ ⟨-, hle⟩
    simp only at hle
    omega
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + a)) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  rw [hsplit, Set.ncard_union_eq hdisj ((finite_cuspSolutions ha hb).image _)
    ((finite_cuspSolutions ha hb).subset fun _ h ↦ h.1), Set.ncard_image_of_injective _ hinj,
    ncard_cuspSolutions_add_mul ha hb hab hm]

/-- Iterated periodicity: `ℓ(a,b,m + k·ab) = ℓ(a,b,m) + k` for coprime positive `a`, `b` and
`m ≥ 1`. -/
theorem cuspCount_add_mul_mul (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hm : 0 < m)
    (k : ℕ) : cuspCount a b (m + k * (a * b)) = cuspCount a b m + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, ← add_assoc, cuspCount_add_mul ha hb hab (by omega), ih, add_assoc]

/-! ### Values on multiples of `a` and `b` -/

/-- The map `k ↦ (n - b * k, a * k)`, which lists solutions of `a * i + b * j = a * n`, is
injective. -/
private theorem injective_sub_mul_mul (ha : 0 < a) (b n : ℕ) :
    Function.Injective (fun k ↦ (n - b * k, a * k)) := fun _ _ h ↦
  Nat.eq_of_mul_eq_mul_left ha (Prod.mk.inj h).2

/-- For `1 ≤ k ≤ (n - 1) / b`, the pair `(n - b * k, a * k)` is a solution of
`a * i + b * j = a * n` in positive integers. -/
private theorem image_Icc_subset_cuspSolutions (ha : 0 < a) (b n : ℕ) :
    (fun k ↦ (n - b * k, a * k)) '' Set.Icc 1 ((n - 1) / b) ⊆ cuspSolutions a b (a * n) := by
  rintro _ ⟨k, ⟨hk, hkn⟩, rfl⟩
  have hbk : b * k ≤ n - 1 := by rw [mul_comm]; exact Nat.mul_le_of_le_div _ _ _ hkn
  have hn : 0 < n - 1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hkn; omega
  refine ⟨by dsimp only; omega, Nat.mul_pos ha hk, ?_⟩
  dsimp only
  rw [Nat.mul_sub]
  have : a * (b * k) ≤ a * n := Nat.mul_le_mul_left a (by omega)
  have : b * (a * k) = a * (b * k) := by ring
  omega

/-- For positive `a` and any `b`, not necessarily coprime to `a`, `⌊(n-1)/b⌋ ≤ ℓ(a,b,an)`. For
coprime positive `a` and `b` this is an equality (`cuspCount_mul_left`). -/
theorem div_le_cuspCount_mul_left (ha : 0 < a) (b n : ℕ) :
    (n - 1) / b ≤ cuspCount a b (a * n) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h := Set.ncard_le_ncard (image_Icc_subset_cuspSolutions ha b n)
    (finite_cuspSolutions ha hb)
  rwa [Set.ncard_image_of_injective _ (injective_sub_mul_mul ha b n), Set.ncard_Icc_nat,
    Nat.add_sub_cancel, ← cuspCount_eq_ncard ha hb] at h

/-- For coprime positive `a` and `b`, `ℓ(a,b,an) = ⌊(n-1)/b⌋`: the solutions of
`a * i + b * j = a * n` are `(n - b * k, a * k)` for `1 ≤ k ≤ (n - 1) / b`. -/
theorem cuspCount_mul_left (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (n : ℕ) :
    cuspCount a b (a * n) = (n - 1) / b := by
  rw [cuspCount_eq_ncard ha hb]
  have himage : cuspSolutions a b (a * n) =
      (fun k ↦ (n - b * k, a * k)) '' Set.Icc 1 ((n - 1) / b) := by
    refine Set.Subset.antisymm ?_ (image_Icc_subset_cuspSolutions ha b n)
    rintro ⟨i, j⟩ ⟨hi, hj, h⟩
    dsimp only at hi hj h
    obtain ⟨k, rfl⟩ : a ∣ j :=
      hab.dvd_of_dvd_mul_left ⟨n - i, by rw [Nat.mul_sub, ← h]; omega⟩
    have hik : i + b * k = n := by
      apply Nat.eq_of_mul_eq_mul_left ha
      rw [mul_add, ← h]; ring
    have hbk : b * k ≤ n - 1 := by omega
    exact ⟨k, ⟨by nlinarith, (Nat.le_div_iff_mul_le hb).2 (by rw [mul_comm]; exact hbk)⟩,
      Prod.ext (by dsimp only; omega) rfl⟩
  rw [himage, Set.ncard_image_of_injective _ (injective_sub_mul_mul ha b n), Set.ncard_Icc_nat,
    Nat.add_sub_cancel]

/-- For coprime positive `a` and `b`, `ℓ(a,b,bn) = ⌊(n-1)/a⌋`. -/
theorem cuspCount_mul_right (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (n : ℕ) :
    cuspCount a b (b * n) = (n - 1) / a := by
  rw [cuspCount_comm, cuspCount_mul_left hb ha hab.symm]

/-- For coprime positive `a` and `b`, `ℓ(a,b,abn) = n - 1`. -/
theorem cuspCount_mul_mul (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (n : ℕ) :
    cuspCount a b (a * b * n) = n - 1 := by
  rw [mul_assoc, cuspCount_mul_left ha hb hab]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · apply le_antisymm
    · rw [← Nat.lt_add_one_iff, Nat.sub_add_cancel hn, Nat.div_lt_iff_lt_mul hb, mul_comm]
      have : 0 < n * b := Nat.mul_pos hn hb
      omega
    · rw [Nat.le_div_iff_mul_le hb, Nat.sub_mul, one_mul, Nat.mul_comm n b]
      have : b ≤ b * n := Nat.le_mul_of_pos_right b hn
      omega

/-- For coprime `a` and `b`, `ℓ(a,b,m) = 0` when `a ∣ m` and `m ≤ ab`. -/
theorem cuspCount_eq_zero_of_dvd_left (hab : a.Coprime b) (hm : m ≤ a * b) (h : a ∣ m) :
    cuspCount a b m = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp_all
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp_all
  obtain ⟨n, rfl⟩ := h
  rw [cuspCount_mul_left ha hb hab, Nat.div_eq_zero_iff_lt hb]
  have : n ≤ b := Nat.le_of_mul_le_mul_left hm ha
  omega

/-- For coprime `a` and `b`, `ℓ(a,b,m) = 0` when `b ∣ m` and `m ≤ ab`. -/
theorem cuspCount_eq_zero_of_dvd_right (hab : a.Coprime b) (hm : m ≤ a * b) (h : b ∣ m) :
    cuspCount a b m = 0 := by
  rw [cuspCount_comm]
  exact cuspCount_eq_zero_of_dvd_left hab.symm (by rwa [mul_comm]) h

/-! ### The window `rab < m ≤ (r+1)ab` -/

/-- A natural number `m` with `rab < m ≤ (r+1)ab` is `m₀ + rab` with `1 ≤ m₀ ≤ ab`; in
particular `a` and `b` are positive. -/
private theorem exists_eq_add_mul_mul (hlo : r * (a * b) < m) (hhi : m ≤ (r + 1) * (a * b)) :
    0 < a ∧ 0 < b ∧ ∃ m₀, 0 < m₀ ∧ m₀ ≤ a * b ∧ m = m₀ + r * (a * b) := by
  rw [add_mul, one_mul] at hhi
  have hab : 0 < a * b := by omega
  exact ⟨Nat.pos_of_mul_pos_right hab, Nat.pos_of_mul_pos_left hab, m - r * (a * b), by omega,
    by omega, by omega⟩

/-- For coprime `a` and `b`, `ℓ(a,b,m) ∈ {r, r+1}` whenever `rab < m ≤ (r+1)ab`. -/
theorem cuspCount_mem_Icc (hab : a.Coprime b) (hlo : r * (a * b) < m)
    (hhi : m ≤ (r + 1) * (a * b)) : cuspCount a b m ∈ Set.Icc r (r + 1) := by
  obtain ⟨ha, hb, m₀, hm₀, hm₀ab, rfl⟩ := exists_eq_add_mul_mul hlo hhi
  have := cuspCount_le_one hab hm₀ab
  rw [cuspCount_add_mul_mul ha hb hab hm₀, Set.mem_Icc]
  omega

/-- For coprime `a` and `b`, `ℓ(a,b,m) = r` when `a ∣ m` and `rab < m ≤ (r+1)ab`. -/
theorem cuspCount_eq_of_dvd_left (hab : a.Coprime b) (hlo : r * (a * b) < m)
    (hhi : m ≤ (r + 1) * (a * b)) (h : a ∣ m) : cuspCount a b m = r := by
  obtain ⟨ha, hb, m₀, hm₀, hm₀ab, rfl⟩ := exists_eq_add_mul_mul hlo hhi
  rw [Nat.dvd_add_left ((dvd_mul_right a b).mul_left r)] at h
  rw [cuspCount_add_mul_mul ha hb hab hm₀, cuspCount_eq_zero_of_dvd_left hab hm₀ab h, zero_add]

/-- For coprime `a` and `b`, `ℓ(a,b,m) = r` when `b ∣ m` and `rab < m ≤ (r+1)ab`. -/
theorem cuspCount_eq_of_dvd_right (hab : a.Coprime b) (hlo : r * (a * b) < m)
    (hhi : m ≤ (r + 1) * (a * b)) (h : b ∣ m) : cuspCount a b m = r := by
  rw [cuspCount_comm]
  exact cuspCount_eq_of_dvd_left hab.symm (by rwa [mul_comm b a]) (by rwa [mul_comm b a]) h

/-! ### The cusp truncation set -/

/-- The cusp truncation set `S(a,b,r) = {m ≥ 1 : ℓ(a,b,m) ≤ r}`. It is closed under divisors
because `ℓ(a,b,-)` is monotone for divisibility. -/
def cuspTruncationSet (a b r : ℕ) : TruncationSet where
  carrier := {m | 0 < m ∧ cuspCount a b m ≤ r}
  positive _ h := h.1
  divisor_closed hm hd h := ⟨hd, (cuspCount_le_of_dvd hm.1.ne' h).trans hm.2⟩

@[simp]
theorem mem_cuspTruncationSet : m ∈ cuspTruncationSet a b r ↔ 0 < m ∧ cuspCount a b m ≤ r :=
  Iff.rfl

/-- `S(a,b,r)` is symmetric in `a` and `b`. -/
theorem cuspTruncationSet_comm (a b r : ℕ) :
    cuspTruncationSet a b r = cuspTruncationSet b a r := by
  ext m
  simp [cuspCount_comm a b]

/-- `S(a,b,r) ⊆ S(a,b,r')` for `r ≤ r'`. -/
theorem cuspTruncationSet_mono (a b : ℕ) : Monotone (cuspTruncationSet a b) :=
  fun _ _ h _ hm ↦ ⟨hm.1, hm.2.trans h⟩

/-- Every positive integer lies in `S(a,b,r)` for all sufficiently large `r`. -/
theorem eventually_mem_cuspTruncationSet (a b : ℕ) (hm : 0 < m) :
    ∀ᶠ r in Filter.atTop, m ∈ cuspTruncationSet a b r :=
  Filter.eventually_atTop.2 ⟨cuspCount a b m, fun _ hr ↦ ⟨hm, hr⟩⟩

/-- For positive `b`, not necessarily coprime to `a`, `S(a,b,r) / a ⊆ {1, …, (r+1)b}`. For coprime
positive `a` and `b` this is an equality (`coe_cuspTruncationSet_div_left`). -/
theorem cuspTruncationSet_div_left_le (hb : 0 < b) (a r : ℕ) :
    cuspTruncationSet a b r / a ≤ TruncationSet.Ioc ((r + 1) * b) := by
  intro n hn
  obtain ⟨hpos, hle⟩ := mem_cuspTruncationSet.1 (TruncationSet.mem_div.1 hn)
  have hlt := Nat.lt_succ_of_le
    ((div_le_cuspCount_mul_left (Nat.pos_of_mul_pos_right hpos) b n).trans hle)
  rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_eq_add_one] at hlt
  exact TruncationSet.mem_Ioc.2 ⟨Nat.pos_of_mul_pos_left hpos, by omega⟩

/-- `S(a,b,r) / a = {1, …, (r+1)b}` for coprime positive `a` and `b`. -/
theorem coe_cuspTruncationSet_div_left (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (r : ℕ) :
    ((cuspTruncationSet a b r / a : TruncationSet) : Set ℕ) = Set.Icc 1 ((r + 1) * b) := by
  ext n
  simp only [TruncationSet.coe_div, mem_cuspTruncationSet,
    cuspCount_mul_left ha hb hab, Set.mem_ofPred_eq, Set.mem_Icc, Nat.mul_pos_iff_of_pos_left ha]
  rw [← Nat.lt_add_one_iff (n := r), Nat.div_lt_iff_lt_mul hb]
  omega

/-- `S(a,b,r) / b = {1, …, (r+1)a}` for coprime positive `a` and `b`. -/
theorem coe_cuspTruncationSet_div_right (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (r : ℕ) :
    ((cuspTruncationSet a b r / b : TruncationSet) : Set ℕ) = Set.Icc 1 ((r + 1) * a) := by
  rw [cuspTruncationSet_comm, coe_cuspTruncationSet_div_left hb ha hab.symm]

/-- `S(a,b,r) / ab = {1, …, r+1}` for coprime positive `a` and `b`. -/
theorem coe_cuspTruncationSet_div_mul (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (r : ℕ) :
    ((cuspTruncationSet a b r / (a * b) : TruncationSet) : Set ℕ) = Set.Icc 1 (r + 1) := by
  ext n
  simp only [TruncationSet.coe_div, mem_cuspTruncationSet,
    cuspCount_mul_mul ha hb hab, Set.mem_ofPred_eq, Set.mem_Icc,
    Nat.mul_pos_iff_of_pos_left (Nat.mul_pos ha hb)]
  omega

/-! ### The coprime part -/

/-- The coprime part `T(a,b,r) = {m ∈ S(a,b,r) : a ∤ m and b ∤ m}` of the cusp truncation set. -/
def cuspCoprimeSet (a b r : ℕ) : TruncationSet :=
  (cuspTruncationSet a b r).withoutMultiples {a, b}

theorem cuspCoprimeSet_def (a b r : ℕ) :
    cuspCoprimeSet a b r = (cuspTruncationSet a b r).withoutMultiples {a, b} :=
  (rfl)

@[simp]
theorem mem_cuspCoprimeSet :
    m ∈ cuspCoprimeSet a b r ↔ m ∈ cuspTruncationSet a b r ∧ ¬ a ∣ m ∧ ¬ b ∣ m := by
  simp only [cuspCoprimeSet_def, TruncationSet.mem_withoutMultiples, Set.forall_mem_insert,
    Set.forall_mem_singleton]

/-- `T(a,b,r) ⊆ S(a,b,r)`. -/
theorem cuspCoprimeSet_le_cuspTruncationSet (a b r : ℕ) :
    cuspCoprimeSet a b r ≤ cuspTruncationSet a b r :=
  TruncationSet.withoutMultiples_le _ _

/-! ### The cardinality of `S(a,b,r)` -/

/-- For coprime positive `a` and `b`, `S(a,b,r) ⊆ [1, (r+1)ab]`. -/
theorem coe_cuspTruncationSet_subset_Icc (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (r : ℕ) : (cuspTruncationSet a b r : Set ℕ) ⊆ Set.Icc 1 ((r + 1) * (a * b)) := by
  rintro m ⟨hm, hle⟩
  refine ⟨hm, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_lt hlt
  rw [show (r + 1) * (a * b) + m' + 1 = m' + 1 + (r + 1) * (a * b) by ring,
    cuspCount_add_mul_mul ha hb hab (by omega)] at hle
  omega

/-- For coprime positive `a` and `b`, the cusp truncation set `S(a,b,r)` is finite. -/
theorem finite_cuspTruncationSet (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (r : ℕ) :
    (cuspTruncationSet a b r : Set ℕ).Finite :=
  (Set.finite_Icc _ _).subset (coe_cuspTruncationSet_subset_Icc ha hb hab r)

/-- For coprime positive `a` and `b`, the coprime part `T(a,b,r)` is finite. -/
theorem finite_cuspCoprimeSet (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (r : ℕ) :
    (cuspCoprimeSet a b r : Set ℕ).Finite :=
  (finite_cuspTruncationSet ha hb hab r).subset (cuspCoprimeSet_le_cuspTruncationSet a b r)

/-- For positive `a` and `b`, `S(a,b,0)` consists of the integers in `[1, a + b)` together with
the translates by `a + b` of the gaps of the numerical semigroup `⟨a, b⟩`. -/
private theorem coe_cuspTruncationSet_zero (ha : 0 < a) (hb : 0 < b) :
    (cuspTruncationSet a b 0 : Set ℕ) = Set.Ico 1 (a + b) ∪
      (· + (a + b)) '' (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGaps := by
  ext m
  simp only [SetLike.mem_coe, mem_cuspTruncationSet, Set.mem_union, Set.mem_Ico, Set.mem_image,
    AddSubmonoid.mem_numericalGaps]
  rw [← not_lt, cuspCount_pos_iff ha hb]
  constructor
  · rintro ⟨hm, h⟩
    by_cases hab : a + b ≤ m
    · exact Or.inr ⟨m - (a + b), fun hg ↦ h ⟨hab, hg⟩, Nat.sub_add_cancel hab⟩
    · exact Or.inl ⟨hm, by omega⟩
  · rintro (⟨hm, hlt⟩ | ⟨g, hg, rfl⟩)
    · exact ⟨by omega, fun h ↦ by omega⟩
    · exact ⟨by omega, fun h ↦ hg (by simpa only [Nat.add_sub_cancel] using h.2)⟩

/-- For coprime positive `a` and `b`, `#S(a,b,0) = a + b - 1 + g`, where `g` is the genus of the
numerical semigroup `⟨a, b⟩`. -/
private theorem ncard_cuspTruncationSet_zero (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (cuspTruncationSet a b 0 : Set ℕ).ncard + 1 =
      a + b + (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus := by
  have hfin := ((AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).2 hab).finite_numericalGaps
  have hdisj : Disjoint (Set.Ico 1 (a + b))
      ((· + (a + b)) '' (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGaps) := by
    rw [Set.disjoint_left]
    rintro m ⟨-, hm⟩ ⟨g, -, rfl⟩
    dsimp only at hm
    omega
  rw [coe_cuspTruncationSet_zero ha hb, Set.ncard_union_eq hdisj (Set.finite_Ico _ _)
    (hfin.image _), Set.ncard_image_of_injective _ (add_left_injective _), Set.ncard_Ico_nat,
    AddSubmonoid.numericalGenus_def]
  omega

/-- For coprime positive `a` and `b`, `S(a,b,r+1)` is the disjoint union of `[1, ab]` and the
translate of `S(a,b,r)` by `ab`. -/
theorem coe_cuspTruncationSet_succ (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (r : ℕ) : (cuspTruncationSet a b (r + 1) : Set ℕ) =
      Set.Icc 1 (a * b) ∪ (· + a * b) '' (cuspTruncationSet a b r : Set ℕ) := by
  ext m
  simp only [SetLike.mem_coe, mem_cuspTruncationSet, Set.mem_union, Set.mem_Icc,
    Set.mem_image]
  constructor
  · rintro ⟨hm, hle⟩
    by_cases hmab : m ≤ a * b
    · exact Or.inl ⟨hm, hmab⟩
    · push Not at hmab
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_lt hmab
      rw [show a * b + m' + 1 = m' + 1 + a * b by ring,
        cuspCount_add_mul ha hb hab (by omega)] at hle
      exact Or.inr ⟨m' + 1, ⟨by omega, by omega⟩, by ring⟩
  · rintro (⟨hm, hmab⟩ | ⟨m', ⟨hm', hle⟩, rfl⟩)
    · exact ⟨hm, (cuspCount_le_one hab hmab).trans (by omega)⟩
    · exact ⟨by omega, by rw [cuspCount_add_mul ha hb hab hm']; omega⟩

private theorem ncard_cuspTruncationSet_eq (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (r : ℕ) : (cuspTruncationSet a b r : Set ℕ).ncard =
      (cuspTruncationSet a b 0 : Set ℕ).ncard + r * (a * b) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hdisj : Disjoint (Set.Icc 1 (a * b))
        ((· + a * b) '' (cuspTruncationSet a b r : Set ℕ)) := by
      rw [Set.disjoint_left]
      rintro m ⟨-, hm⟩ ⟨m', hm', rfl⟩
      have := (cuspTruncationSet a b r).pos_of_mem hm'
      dsimp only at hm
      omega
    rw [coe_cuspTruncationSet_succ ha hb hab, Set.ncard_union_eq hdisj (Set.finite_Icc _ _)
      ((finite_cuspTruncationSet ha hb hab r).image _),
      Set.ncard_image_of_injective _ (add_left_injective _), ih, Set.ncard_Icc_nat]
    ring_nf
    omega

/-- For coprime positive `a` and `b`, the cusp truncation set `S(a,b,r)` is finite with
`½(a+1)(b+1) - 1 + rab` elements, stated without subtraction or halving. Since `Set.ncard`
vanishes on infinite sets, the finiteness is also part of the content. -/
theorem ncard_cuspTruncationSet (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (r : ℕ) :
    2 * (cuspTruncationSet a b r : Set ℕ).ncard + 2 = (a + 1) * (b + 1) + 2 * r * a * b := by
  have h0 := ncard_cuspTruncationSet_zero ha hb hab
  have hg := AddSubmonoid.two_mul_numericalGenus_closure_pair hab
  rw [ncard_cuspTruncationSet_eq ha hb hab]
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hg
  linarith

/-- **Sylvester's count.** For coprime positive `a` and `b`, the coprime part `T(a,b,r)` of the
cusp truncation set has `½(2r+1)(a-1)(b-1)` elements. It is finite by `finite_cuspCoprimeSet`. -/
theorem ncard_cuspCoprimeSet (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (r : ℕ) :
    2 * (cuspCoprimeSet a b r : Set ℕ).ncard = (2 * r + 1) * (a - 1) * (b - 1) := by
  -- Inclusion–exclusion on the multiples of `a`, of `b` and of `ab` in `S(a,b,r)`.
  set S := cuspTruncationSet a b r
  have hSfin : (S : Set ℕ).Finite := finite_cuspTruncationSet ha hb hab r
  set A := {m | m ∈ S ∧ a ∣ m}
  set B := {m | m ∈ S ∧ b ∣ m}
  have hA : A.ncard = (r + 1) * b := by
    rw [← TruncationSet.ncard_coe_div, coe_cuspTruncationSet_div_left ha hb hab,
      Set.ncard_Icc_nat, Nat.add_sub_cancel]
  have hB : B.ncard = (r + 1) * a := by
    rw [← TruncationSet.ncard_coe_div, coe_cuspTruncationSet_div_right ha hb hab,
      Set.ncard_Icc_nat, Nat.add_sub_cancel]
  have hAB : (A ∩ B).ncard = r + 1 := by
    have hAB' : A ∩ B = {m | m ∈ S ∧ a * b ∣ m} := by
      ext m
      simp only [A, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨h, h₁⟩, _, h₂⟩ ↦ ⟨h, hab.mul_dvd_of_dvd_of_dvd h₁ h₂⟩, fun ⟨h, h'⟩ ↦
        ⟨⟨h, (dvd_mul_right a b).trans h'⟩, h, (dvd_mul_left b a).trans h'⟩⟩
    rw [hAB', ← TruncationSet.ncard_coe_div,
      coe_cuspTruncationSet_div_mul ha hb hab, Set.ncard_Icc_nat, Nat.add_sub_cancel]
  have hT : (cuspCoprimeSet a b r : Set ℕ) = (S : Set ℕ) \ (A ∪ B) := by
    ext m
    simp only [SetLike.mem_coe, mem_cuspCoprimeSet, A, B, Set.mem_sdiff, Set.mem_union,
      Set.mem_ofPred_eq]
    tauto
  have hsub : A ∪ B ⊆ S := Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have h₁ := Set.ncard_sdiff_add_ncard_of_subset hsub hSfin
  have h₂ := Set.ncard_union_add_ncard_inter A B (hSfin.subset fun _ h ↦ h.1)
    (hSfin.subset fun _ h ↦ h.1)
  have h₃ := ncard_cuspTruncationSet ha hb hab r
  rw [hT]
  rw [hA, hB, hAB] at h₂
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  linarith

end TauCeti
