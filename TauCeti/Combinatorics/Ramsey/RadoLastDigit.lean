/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Multiplicity
public import TauCeti.Combinatorics.Ramsey.Rado

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Necessity in Rado's theorem: last-digit colourings

For a prime `p`, colour a positive integer `n` by its last nonzero digit in base `p`,
`lastDigit p n = n / p ^ multiplicity p n % p`. If a rational system `A x = 0` has a monochromatic
positive solution for these colourings for infinitely many primes, then `A` satisfies Rado's
columns condition. In particular every partition regular system satisfies it.

The proof is by contradiction. If the columns condition fails, every ordered partition of the
columns into at most `#κ` blocks has a block whose column sum `S` lies outside the span of the
earlier columns; a linear functional `f` vanishing on those columns with `f S ≠ 0` gives, after
clearing denominators, a nonzero integer. For a prime `p` larger than all of these integers and a
monochromatic solution `x`, order the columns by the `p`-adic valuation of `x i`. Dividing
`∑ i, x i * f (A.col i) = 0` by the least relevant power of `p` and reducing modulo `p` shows that
`p` divides the integer of that partition, which is too small to be divisible by `p`.

## Main results

* `TauCeti.lastDigit`: the last nonzero digit of `n` in base `p`; for `p ≥ 2` and `n ≥ 1` it lies
  in `[1, p − 1]` (`TauCeti.lastDigit_pos`, `TauCeti.lastDigit_lt`).
* `TauCeti.prime_dvd_sum_of_lastDigit_eq`: the reduction modulo `p` behind the proof.
* `Matrix.exists_dual_of_notMem_span`, `Matrix.sum_natCast_mul_eq_zero`,
  `Matrix.exists_le_card_fin_order`, `TauCeti.exists_pos_forall_mul_eq_intCast`: the linear
  algebra and bookkeeping steps.
* `Matrix.columnsCondition_of_frequently_lastDigit`: monochromatic positive solutions for the
  last-digit colourings of infinitely many primes force the columns condition.
* `Matrix.IsPartitionRegular.columnsCondition`: partition regular systems satisfy the columns
  condition.
* `TauCeti.exists_sum_eq_zero_of_lastDigit_eq`: for one equation with integer coefficients and a
  prime `p > ∑ |aᵢ|`, a monochromatic solution gives a nonempty set of coefficients with sum `0`.

## References

* D. Chua, *Part III — Ramsey Theory*, notes of lectures by B. P. Narayanan, University of
  Cambridge, Lent 2017, §3, the Proposition on p. 32 and p. 30.
-/

public section

open Finset

namespace TauCeti

variable {κ : Type*} [Fintype κ]

/-- The last nonzero digit of `n` in base `p`. -/
noncomputable def lastDigit (p n : ℕ) : ℕ := n / p ^ multiplicity p n % p

theorem lastDigit_lt {p : ℕ} (hp : 0 < p) (n : ℕ) : lastDigit p n < p :=
  Nat.mod_lt _ hp

/-- Writing `n = p ^ v * y` with `v = multiplicity p n`, `p` does not divide `y`. -/
theorem not_dvd_div_pow_multiplicity {p n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) :
    ¬ p ∣ n / p ^ multiplicity p n := by
  rintro ⟨y, hy⟩
  have h := Nat.mul_div_cancel' (pow_multiplicity_dvd p n)
  rw [hy] at h
  exact (Nat.finiteMultiplicity_iff.2 ⟨hp, Nat.pos_of_ne_zero hn⟩).not_pow_dvd_of_multiplicity_lt
    (Nat.lt_succ_self _) ⟨y, by rw [pow_succ, mul_assoc, h]⟩

/-- For `p ≠ 1` and `n ≥ 1`, the last nonzero digit of `n` in base `p` is nonzero. -/
theorem lastDigit_pos {p n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) : 0 < lastDigit p n :=
  Nat.pos_of_ne_zero fun h ↦ not_dvd_div_pow_multiplicity hp hn (Nat.dvd_of_mod_eq_zero h)

/-- **The reduction modulo `p`.** Let `x : κ → ℕ` be positive with a common last nonzero digit in
base `p`, and let `w : κ → ℤ` satisfy `∑ i, x i * w i = 0` and `w i = 0` whenever the valuation
`multiplicity p (x i)` is below `L`. Then `p` divides the sum of the `w i` of valuation exactly
`L`. -/
theorem prime_dvd_sum_of_lastDigit_eq {p : ℕ} (hp : p.Prime) {x : κ → ℕ} (hx : ∀ i, 0 < x i)
    (hd : ∀ i j, lastDigit p (x i) = lastDigit p (x j)) {w : κ → ℤ}
    (hw : ∑ i, (x i : ℤ) * w i = 0) (L : ℕ) (hL : ∀ i, multiplicity p (x i) < L → w i = 0) :
    (p : ℤ) ∣ ∑ i with multiplicity p (x i) = L, w i := by
  have := Fact.mk hp
  classical
  set v : κ → ℕ := fun i ↦ multiplicity p (x i)
  set y : κ → ℕ := fun i ↦ x i / p ^ v i
  have hxy (i : κ) : x i = p ^ v i * y i := (Nat.mul_div_cancel' (pow_multiplicity_dvd p _)).symm
  by_cases hne : ∃ i₀, v i₀ = L
  swap
  · push Not at hne
    rw [filter_false_of_mem fun i _ ↦ hne i, sum_empty]
    exact dvd_zero _
  obtain ⟨i₀, -⟩ := hne
  -- Divide by `p ^ L`: the terms of valuation at least `L` sum to `0`.
  set g : κ → ℤ := fun i ↦ if L ≤ v i then (p : ℤ) ^ (v i - L) * y i * w i else 0
  have hg : (p : ℤ) ^ L * ∑ i, g i = 0 := by
    rw [mul_sum, ← hw]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : L ≤ v i
    · simp only [g, hi, ↓reduceIte, hxy i]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
      push_cast
      ring
    · simp [g, hi, hL i (not_le.1 hi)]
  have hg0 : ∑ i, g i = 0 :=
    (mul_eq_zero.1 hg).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  -- Reduce modulo `p`: only the terms of valuation exactly `L` survive, each `≡ c * w i`.
  have hc : ((y i₀ : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact not_dvd_div_pow_multiplicity hp.ne_one (hx i₀).ne'
  have hyc (i : κ) : ((y i : ℕ) : ZMod p) = y i₀ := by
    rw [← ZMod.natCast_mod (y i), ← ZMod.natCast_mod (y i₀)]
    exact congrArg Nat.cast (hd i i₀)
  have hmod : ((∑ i, g i : ℤ) : ZMod p) =
      (y i₀ : ZMod p) * ((∑ i with v i = L, w i : ℤ) : ZMod p) := by
    push_cast
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : v i = L
    · simp [g, hi, hyc i]
    · by_cases hi' : L ≤ v i
      · have : v i - L ≠ 0 := by omega
        simp [g, hi, hi', zero_pow this]
      · simp [g, hi, hi']
  rw [hg0, Int.cast_zero, eq_comm, mul_eq_zero] at hmod
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (hmod.resolve_left hc)

/-- A common denominator: for finitely many rationals `w i` there is `D > 0` with every `D * w i`
an integer. -/
theorem exists_pos_forall_mul_eq_intCast {ι : Type*} [Finite ι] (w : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = D * w i := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (w i).den, prod_pos fun i _ ↦ (w i).den_pos, fun i ↦
    ⟨(∏ j ∈ univ.erase i, ((w j).den : ℤ)) * (w i).num, ?_⟩⟩
  rw [← mul_prod_erase univ (fun j ↦ (w j).den) (mem_univ i)]
  push_cast
  rw [mul_comm ((w i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- **The single equation check.** For integer coefficients `a` and a prime `p > ∑ |aᵢ|`, a positive
solution of `∑ aᵢ xᵢ = 0` with a common last nonzero digit in base `p` gives a nonempty set of
indices whose coefficients sum to `0`. -/
theorem exists_sum_eq_zero_of_lastDigit_eq [Nonempty κ] {p : ℕ} (hp : p.Prime) (a : κ → ℤ)
    (hap : ∑ i, (a i).natAbs < p) {x : κ → ℕ} (hx : ∀ i, 0 < x i)
    (hd : ∀ i j, lastDigit p (x i) = lastDigit p (x j)) (hax : ∑ i, (x i : ℤ) * a i = 0) :
    ∃ I : Finset κ, I.Nonempty ∧ ∑ i ∈ I, a i = 0 := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := univ.exists_min_image (fun i ↦ multiplicity p (x i)) univ_nonempty
  set L := multiplicity p (x i₀)
  refine ⟨univ.filter fun i ↦ multiplicity p (x i) = L, ⟨i₀, by simp [L]⟩, ?_⟩
  have hdvd := prime_dvd_sum_of_lastDigit_eq hp hx hd hax L fun i hi ↦
    absurd (hi₀ i (mem_univ i)) (not_le.2 hi)
  rw [Int.natCast_dvd] at hdvd
  have hle : (∑ i with multiplicity p (x i) = L, a i).natAbs < p :=
    (Int.natAbs_sum_le _ _).trans_lt ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt hap)
  exact Int.natAbs_eq_zero.1 (Nat.eq_zero_of_dvd_of_lt hdvd hle)

theorem lastDigit_five_seventyFive : lastDigit 5 75 = 3 := by
  have : multiplicity 5 75 = 2 :=
    multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  simp [lastDigit, this]

theorem lastDigit_seven_one : lastDigit 7 1 = 1 := by
  simp [lastDigit, multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 1)]

end TauCeti

namespace Matrix

open TauCeti

variable {ι κ : Type*} [Fintype κ]

/-- Ordering finitely many values: any `v : κ → ℕ` factors through at most `#κ` levels, with
equality and order of levels matching those of the values. -/
theorem exists_le_card_fin_order (v : κ → ℕ) : ∃ t ≤ Fintype.card κ, ∃ b : κ → Fin t,
    ∀ i j, (b i = b j ↔ v i = v j) ∧ (b i < b j ↔ v i < v j) := by
  classical
  set T := univ.image v
  let e := T.orderIsoOfFin rfl
  refine ⟨T.card, card_image_le.trans_eq card_univ,
    fun i ↦ e.symm ⟨v i, mem_image_of_mem v (mem_univ i)⟩, fun i j ↦ ?_⟩
  simp only [e.symm.injective.eq_iff, e.symm.lt_iff_lt, Subtype.mk.injEq, Subtype.mk_lt_mk,
    and_self]

/-- A block sum outside the span of the earlier columns is detected by a functional vanishing on
the earlier columns. -/
theorem exists_dual_of_notMem_span (A : Matrix ι κ ℚ) {t : ℕ} (b : κ → Fin t)
    {s : Fin t} (hs : ∑ i with b i = s, A.col i ∉ Submodule.span ℚ (A.col '' {i | b i < s})) :
    ∃ f : Module.Dual ℚ (ι → ℚ), f (∑ i with b i = s, A.col i) ≠ 0 ∧
      ∀ i, b i < s → f (A.col i) = 0 := by
  obtain ⟨f, hf, hfmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hs inferInstance
  refine ⟨f, hf, fun i hi ↦ ?_⟩
  have := Submodule.mem_map_of_mem (f := f)
    (Submodule.subset_span (Set.mem_image_of_mem A.col (show i ∈ {i | b i < s} from hi)))
  rwa [hfmap, Submodule.mem_bot] at this

/-- If `A x = 0` and the integers `W i` are `D` times the values of a functional on the columns,
then `∑ i, x i * W i = 0`. -/
theorem sum_natCast_mul_eq_zero (A : Matrix ι κ ℚ) (f : Module.Dual ℚ (ι → ℚ))
    {D : ℕ} {W : κ → ℤ} (hW : ∀ i, (W i : ℚ) = D * f (A.col i)) {x : κ → ℕ}
    (hAx : A *ᵥ (fun i ↦ (x i : ℚ)) = 0) : ∑ i, (x i : ℤ) * W i = 0 := by
  have h1 : ∑ i, (x i : ℚ) • A.col i = 0 := by
    rw [← hAx]
    ext j
    simp [Finset.sum_apply, mulVec, dotProduct, mul_comm]
  have h2 : ((∑ i, (x i : ℤ) * W i : ℤ) : ℚ) = D * f (∑ i, (x i : ℚ) • A.col i) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, hW, map_sum, map_smul, smul_eq_mul,
      mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h1, map_zero, mul_zero] at h2
  exact_mod_cast h2

/-- **Necessity in Rado's theorem, strong form**: if for infinitely many primes `p` the colouring
of the positive integers by their last nonzero digit in base `p` admits a monochromatic positive
solution of `A x = 0`, then `A` satisfies the columns condition. -/
theorem columnsCondition_of_frequently_lastDigit (A : Matrix ι κ ℚ)
    (h : ∀ N : ℕ, ∃ p, N ≤ p ∧ p.Prime ∧ ∃ x : κ → ℕ, (∀ i, 0 < x i) ∧
      A *ᵥ (fun i ↦ (x i : ℚ)) = 0 ∧ ∀ i j, lastDigit p (x i) = lastDigit p (x j)) :
    A.ColumnsCondition := by
  classical
  by_contra hA
  -- Every ordered partition into at most `#κ` blocks has a failing block `s tb`, with a functional
  -- `f tb` vanishing on the earlier columns and not on the block's column sum.
  have hfail (tb : Σ t : Fin (Fintype.card κ + 1), κ → Fin t) : ∃ s,
      ∑ i with tb.2 i = s, A.col i ∉ Submodule.span ℚ (A.col '' {i | tb.2 i < s}) := by
    by_contra hs
    push Not at hs
    exact hA (columnsCondition_iff.2 ⟨tb.1, tb.2, hs⟩)
  choose s hs using hfail
  have key (tb : Σ t : Fin (Fintype.card κ + 1), κ → Fin t) :=
    exists_dual_of_notMem_span A tb.2 (hs tb)
  choose f hf hf0 using key
  -- Clear denominators of the values `f tb (A.col i)`.
  choose D hD W hW using fun tb ↦ exists_pos_forall_mul_eq_intCast fun i ↦ f tb (A.col i)
  set Z : (Σ t : Fin (Fintype.card κ + 1), κ → Fin t) → ℤ :=
    fun tb ↦ ∑ i with tb.2 i = s tb, W tb i
  have hZ (tb) : Z tb ≠ 0 := by
    intro h0
    have : ((Z tb : ℤ) : ℚ) = D tb * f tb (∑ i with tb.2 i = s tb, A.col i) := by
      simp only [Z, Int.cast_sum, hW, map_sum, mul_sum]
    rw [h0, Int.cast_zero, eq_comm, mul_eq_zero] at this
    exact this.elim (fun h ↦ (hD tb).ne' (by exact_mod_cast h)) (hf tb)
  -- A large prime with a monochromatic solution.
  obtain ⟨p, hNp, hp, x, hx, hAx, hd⟩ := h (univ.sup fun tb ↦ (Z tb).natAbs + 1)
  -- The ordered partition of the columns by the valuation of `x i`.
  set v : κ → ℕ := fun i ↦ multiplicity p (x i)
  obtain ⟨t, ht, b, hb⟩ := exists_le_card_fin_order v
  let tb : Σ t : Fin (Fintype.card κ + 1), κ → Fin t := ⟨⟨t, Nat.lt_succ_of_le ht⟩, b⟩
  -- The failing block is nonempty, since the empty sum lies in every span.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, b i₀ = s tb := by
    by_contra hne
    push Not at hne
    refine hs tb ?_
    rw [filter_false_of_mem fun i _ ↦ hne i, sum_empty]
    exact Submodule.zero_mem _
  have hblock (i : κ) : b i = s tb ↔ v i = v i₀ := hi₀ ▸ (hb i i₀).1
  have hearlier (i : κ) : b i < s tb ↔ v i < v i₀ := hi₀ ▸ (hb i i₀).2
  -- `p` divides `Z tb`.
  have hsum := sum_natCast_mul_eq_zero A (f tb) (hW tb) hAx
  have hdvd := prime_dvd_sum_of_lastDigit_eq hp hx hd hsum (v i₀) fun i hi ↦ by
    have : (W tb i : ℚ) = 0 := by rw [hW, hf0 tb i ((hearlier i).2 hi), mul_zero]
    exact_mod_cast this
  have hZeq : ∑ i with multiplicity p (x i) = v i₀, W tb i = Z tb :=
    sum_congr (filter_congr fun i _ ↦ (hblock i).symm) fun _ _ ↦ rfl
  rw [hZeq, Int.natCast_dvd] at hdvd
  have hle : (Z tb).natAbs + 1 ≤ p :=
    (le_sup (f := fun tb ↦ (Z tb).natAbs + 1) (mem_univ tb)).trans hNp
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 (hZ tb)) hdvd) (by omega)

/-- **Necessity in Rado's theorem**: a partition regular system satisfies the columns condition.
-/
theorem IsPartitionRegular.columnsCondition {A : Matrix ι κ ℚ} (hA : A.IsPartitionRegular) :
    A.ColumnsCondition := by
  refine A.columnsCondition_of_frequently_lastDigit fun N ↦ ?_
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  obtain ⟨x, hx, hAx, hχ⟩ :=
    isPartitionRegular_iff.1 hA p fun n ↦ ⟨lastDigit p n, lastDigit_lt hp.pos n⟩
  exact ⟨p, hNp, hp, x, hx, hAx, fun i j ↦ congrArg Fin.val (hχ i j)⟩

end Matrix
