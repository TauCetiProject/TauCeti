/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Multiplicity
public import TauCeti.Combinatorics.Ramsey.Rado.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Data.Fintype.OrderRank
import TauCeti.Data.Nat.Multiplicity
import TauCeti.Data.Rat.ZMultiples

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
  in `[1, p − 1]` (`TauCeti.lastDigit_pos`, `TauCeti.lastDigit_lt`). It is `n % p` when `p ∤ n`
  (`TauCeti.lastDigit_of_not_dvd`) and does not change under multiplication by powers of `p`
  (`TauCeti.lastDigit_pow_mul`).
* `TauCeti.prime_dvd_sum_of_lastDigit_eq`: the reduction modulo `p` behind the proof.
* `Matrix.exists_dual_of_notMem_span`: the linear algebra step.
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

/-- The formula for the last nonzero digit. -/
theorem lastDigit_def (p n : ℕ) : lastDigit p n = n / p ^ multiplicity p n % p := by rfl

/-- The last nonzero digit of `0` is `0`. -/
@[simp]
theorem lastDigit_zero (p : ℕ) : lastDigit p 0 = 0 := by
  simp [lastDigit_def]

theorem lastDigit_lt {p : ℕ} (hp : 0 < p) (n : ℕ) : lastDigit p n < p := by
  rw [lastDigit_def]
  exact Nat.mod_lt _ hp

/-- If `p ∤ c`, the last nonzero digit of `p ^ k * c` in base `p` is `c % p`. -/
theorem lastDigit_pow_mul_of_not_dvd {p c : ℕ} (hp : p ≠ 0) (hc : ¬ p ∣ c) (k : ℕ) :
    lastDigit p (p ^ k * c) = c % p := by
  have hpk : 0 < p ^ k := pow_pos (Nat.pos_of_ne_zero hp) k
  have hv : multiplicity p (p ^ k * c) = k := by
    refine multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _) fun h ↦ hc ?_
    rw [pow_succ] at h
    exact (Nat.mul_dvd_mul_iff_left hpk).1 h
  rw [lastDigit_def, hv, Nat.mul_div_cancel_left _ hpk]

/-- If `p ∤ n`, the last nonzero digit of `n` in base `p` is `n % p`. -/
theorem lastDigit_of_not_dvd {p n : ℕ} (hp : p ≠ 0) (hn : ¬ p ∣ n) : lastDigit p n = n % p := by
  simpa using lastDigit_pow_mul_of_not_dvd hp hn 0

/-- Multiplying by a power of the base does not change the last nonzero digit. -/
theorem lastDigit_pow_mul {p : ℕ} (hp : p ≠ 0) (n k : ℕ) :
    lastDigit p (p ^ k * n) = lastDigit p n := by
  rcases eq_or_ne p 1 with rfl | hp1
  · simp [lastDigit_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨c, hc, hnc⟩ :=
    (Nat.finiteMultiplicity_iff.2 ⟨hp1, Nat.pos_of_ne_zero hn⟩).exists_eq_pow_mul_and_not_dvd
  rw [hc, ← mul_assoc, ← pow_add, lastDigit_pow_mul_of_not_dvd hp hnc,
    lastDigit_pow_mul_of_not_dvd hp hnc]

/-- For `p ≠ 1` and `n ≥ 1`, the last nonzero digit of `n` in base `p` is nonzero. -/
theorem lastDigit_pos {p n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) : 0 < lastDigit p n :=
  Nat.pos_of_ne_zero fun h ↦ Nat.not_dvd_div_pow_multiplicity hp hn
    (Nat.dvd_of_mod_eq_zero (by rwa [lastDigit_def] at h))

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
    exact Nat.not_dvd_div_pow_multiplicity hp.ne_one (hx i₀).ne'
  have hyc (i : κ) : ((y i : ℕ) : ZMod p) = y i₀ := by
    have h := hd i i₀
    rw [lastDigit_def, lastDigit_def] at h
    rw [← ZMod.natCast_mod (y i), ← ZMod.natCast_mod (y i₀)]
    simp only [y, v, h]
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
  rw [(by norm_num : 75 = 5 ^ 2 * 3), lastDigit_pow_mul_of_not_dvd (by norm_num) (by norm_num)]

theorem lastDigit_seven_one : lastDigit 7 1 = 1 :=
  lastDigit_of_not_dvd (by norm_num) (by norm_num)

end TauCeti

namespace Matrix

open TauCeti

variable {ι κ : Type*} [Fintype κ]

/-- A block sum outside the span of the earlier columns is detected by a functional vanishing on
the earlier columns. -/
theorem exists_dual_of_notMem_span (A : Matrix ι κ ℚ) {t : ℕ} (b : κ → Fin t)
    {s : Fin t} (hs : ∑ i with b i = s, A.col i ∉ Submodule.span ℚ (A.col '' {i | b i < s})) :
    ∃ f : Module.Dual ℚ (ι → ℚ), f (∑ i with b i = s, A.col i) ≠ 0 ∧
      ∀ i, b i < s → f (A.col i) = 0 := by
  obtain ⟨f, hf, hfmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hs inferInstance
  refine ⟨f, hf, fun i hi ↦ ?_⟩
  have := Submodule.mem_map_of_mem (f := f)
    (Submodule.subset_span (Set.mem_image_of_mem A.col (Set.mem_ofPred.2 hi : i ∈ {i | b i < s})))
  rwa [hfmap, Submodule.mem_bot] at this

/-- If `A x = 0` and the integers `W i` are `D` times the values of a functional on the columns,
then `∑ i, x i * W i = 0`. -/
private theorem sum_natCast_mul_eq_zero (A : Matrix ι κ ℚ) (f : Module.Dual ℚ (ι → ℚ))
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
  choose D hD hmem using fun tb ↦ Rat.exists_forall_mem_zmultiples_inv_natCast fun i ↦
    f tb (A.col i)
  choose W hW' using fun tb i ↦ AddSubgroup.mem_zmultiples_iff.1 (hmem tb i)
  have hW (tb i) : (W tb i : ℚ) = D tb * f tb (A.col i) := by
    have : (D tb : ℚ) ≠ 0 := by exact_mod_cast (hD tb).ne'
    rw [← hW' tb i, zsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ this, mul_one]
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
  obtain ⟨t, ht, b, hb⟩ := Fintype.exists_le_card_fin_eq_iff_and_lt_iff v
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
