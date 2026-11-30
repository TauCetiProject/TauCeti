/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.StrassenPreorder
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Topology.Order.PartialSups

/-!
# The asymptotic preorder of a Strassen preorder

The asymptotic preorder `asympLE le` of a preorder `le` puts `a ≲ b` when
`aⁿ ≤ 2 ^ (f n) * bⁿ` for every `n`, for some `f : ℕ → ℕ` with `f n / n → 0`; powers are
Mathlib's `npowRec` and the natural number `2 ^ f n` is `Nat.unaryCast (2 ^ f n)`. It is the
preorder that Strassen's duality theorem characterises by the points of the asymptotic spectrum.

For a Strassen preorder `le`, the asymptotic preorder is again a Strassen preorder, it contains
`le`, and it is closed: the asymptotic preorder of `asympLE le` is `asympLE le` itself. The proofs
take place in the ordered commutative semiring `IsStrassenPreorder.Classes` of classes, where
`asympLE le` reads `xⁿ ≤ 2 ^ (f n) * yⁿ`. A key step is `asympLE_of_forall_exists_le`: to prove
`a ≲ b` it suffices to find, for every `ε > 0`, one exponent `N ≥ 1` and `k ≤ ε N` with
`aᴺ ≤ 2 ^ k * bᴺ`. Its proof applies Fekete's lemma to the least such `k`, which is subadditive
in `N`.

## Main definitions

* `TauCeti.asympLE le`: the asymptotic preorder of `le`.

## Main results

* `TauCeti.isStrassenPreorder_asympLE`: the asymptotic preorder of a Strassen preorder is a
  Strassen preorder.
* `TauCeti.asympLE_of_le`: it contains the Strassen preorder.
* `TauCeti.asympLE_asympLE`: it is closed, `asympLE (asympLE le) = asympLE le`.
* `TauCeti.asympLE_of_forall_exists_le`: one good exponent for every `ε > 0` suffices.

## References

* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, Definition 2.1, Lemma 2.3 and Lemma 2.4 (iii).
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Definition 3.1, Lemma 3.3 and Lemma 3.5.
-/

public section

open Filter Topology

namespace TauCeti

variable {R : Type*} [Zero R] [One R] [Add R] [Mul R]

/-- The asymptotic preorder of `le`: `a ≲ b` when `aⁿ ≤ 2 ^ (f n) * bⁿ` for every `n`, for some
`f : ℕ → ℕ` with `f n / n → 0`. -/
def asympLE (le : R → R → Prop) (a b : R) : Prop :=
  ∃ f : ℕ → ℕ, Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 0) ∧
    ∀ n, le (npowRec n a) (Nat.unaryCast (2 ^ f n) * npowRec n b)

/-- The defining property of the asymptotic preorder. -/
theorem asympLE_iff {le : R → R → Prop} {a b : R} :
    asympLE le a b ↔ ∃ f : ℕ → ℕ, Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 0) ∧
      ∀ n, le (npowRec n a) (Nat.unaryCast (2 ^ f n) * npowRec n b) :=
  Iff.rfl

/-! ### Natural numbers -/

/-- If `mᴺ ≤ 2 ^ (f N) * nᴺ` for every `N`, with `f` sublinear, then `m ≤ n`. -/
private theorem le_of_forall_pow_le {m n : ℕ} {f : ℕ → ℕ}
    (hf : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 0)) (h : ∀ N, m ^ N ≤ 2 ^ f N * n ^ N) :
    m ≤ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h 1
  -- Taking logarithms, `log m ≤ (f N / N) * log 2 + log n` for every `N ≥ 1`.
  have key : ∀ N : ℕ, 0 < N → Real.log m ≤ (f N : ℝ) / N * Real.log 2 + Real.log n := by
    intro N hN
    have h₁ : (m : ℝ) ^ N ≤ 2 ^ f N * (n : ℝ) ^ N := by exact_mod_cast h N
    have h₂ := Real.log_le_log (by positivity) h₁
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at h₂
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_mul_eq_mul_div, div_add' _ _ _ hN'.ne', le_div_iff₀ hN']
    linarith
  have hlim : Tendsto (fun N : ℕ => (f N : ℝ) / N * Real.log 2 + Real.log n) atTop
      (𝓝 (Real.log n)) := by
    simpa using (hf.mul_const (Real.log 2)).add_const (Real.log n)
  have hlog := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono key)
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).1 hlog

/-! ### The asymptotic preorder in the classes -/

variable {le : R → R → Prop}

/-- The asymptotic preorder of a Strassen preorder, read in its classes. -/
theorem asympLE_iff_toClasses (hP : IsStrassenPreorder le) {a b : R} :
    asympLE le a b ↔ ∃ f : ℕ → ℕ, Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 0) ∧
      ∀ n, hP.toClasses a ^ n ≤ 2 ^ f n * hP.toClasses b ^ n := by
  simp only [asympLE, ← hP.toClasses_le_toClasses, hP.toClasses_mul, hP.toClasses_unaryCast,
    hP.toClasses_npowRec, Nat.cast_pow, Nat.cast_ofNat]

/-- A class whose power is below `2 ^ k` times the same power of the zero class is zero. -/
private theorem eq_zero_of_pow_le (hP : IsStrassenPreorder le) {x : hP.Classes} {N k : ℕ}
    (hN : 0 < N) (h : x ^ N ≤ 2 ^ k * 0 ^ N) : x = 0 := by
  rw [zero_pow hN.ne', mul_zero] at h
  exact pow_eq_zero_iff hN.ne' |>.1 (le_antisymm h (hP.zero_le _))

/-- Every power of `x` lies below `2 ^ k` times the same power of a nonzero `y`, for some `k`. -/
private theorem exists_pow_le (hP : IsStrassenPreorder le) (x : hP.Classes) {y : hP.Classes}
    (hy : y ≠ 0) (n : ℕ) : ∃ k : ℕ, x ^ n ≤ 2 ^ k * y ^ n := by
  obtain ⟨r, hr⟩ := hP.exists_le_natCast_mul (x ^ n) (pow_ne_zero n hy)
  refine ⟨r, hr.trans (mul_le_mul_of_nonneg_right ?_ (hP.zero_le _))⟩
  exact_mod_cast (Nat.lt_two_pow_self (n := r)).le

/-- One good exponent for each `ε > 0` gives the asymptotic preorder, in the classes: the least
exponent `k` with `xⁿ ≤ 2 ^ k * yⁿ` is subadditive in `n`, so by Fekete's lemma `k / n`
converges, to its infimum, which the hypothesis makes `0`. -/
private theorem exists_of_forall_exists_le (hP : IsStrassenPreorder le) {x y : hP.Classes}
    (h : ∀ ε > 0, ∃ N k : ℕ, 0 < N ∧ (k : ℝ) ≤ ε * N ∧ x ^ N ≤ 2 ^ k * y ^ N) :
    ∃ f : ℕ → ℕ, Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 0) ∧
      ∀ n, x ^ n ≤ 2 ^ f n * y ^ n := by
  classical
  rcases eq_or_ne y 0 with rfl | hy
  · obtain ⟨N, k, hN, -, hk⟩ := h 1 one_pos
    obtain rfl := eq_zero_of_pow_le hP hN hk
    exact ⟨0, by simp, fun n => by simp⟩
  let u n := Nat.find (exists_pow_le hP x hy n)
  have hu n : x ^ n ≤ 2 ^ u n * y ^ n := Nat.find_spec (exists_pow_le hP x hy n)
  have hsub : Subadditive fun n => (u n : ℝ) := fun m n => by
    have hle : u (m + n) ≤ u m + u n := Nat.find_min' (exists_pow_le hP x hy (m + n)) <|
      calc x ^ (m + n) = x ^ m * x ^ n := pow_add x m n
        _ ≤ (2 ^ u m * y ^ m) * (2 ^ u n * y ^ n) :=
          mul_le_mul (hu m) (hu n) (hP.zero_le _) (hP.zero_le _)
        _ = 2 ^ (u m + u n) * y ^ (m + n) := by ring
    beta_reduce
    exact_mod_cast hle
  have hbdd : BddBelow (Set.range fun n => (u n : ℝ) / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hlim := hsub.tendsto_lim hbdd
  have hL : hsub.lim = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (ge_of_tendsto' hlim fun n => by positivity)
    obtain ⟨N, k, hN, hk, hxy⟩ := h ε hε
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    calc hsub.lim ≤ u N / N := hsub.lim_le_div hbdd hN.ne'
      _ ≤ k / N := by gcongr; exact_mod_cast Nat.find_min' _ hxy
      _ ≤ 0 + ε := by rw [zero_add, div_le_iff₀ hN']; exact hk
  exact ⟨u, hL ▸ hlim, hu⟩

/-! ### The asymptotic preorder is a closed Strassen preorder -/

/-- The asymptotic preorder of a Strassen preorder contains it. -/
theorem asympLE_of_le (hP : IsStrassenPreorder le) {a b : R} (h : le a b) : asympLE le a b :=
  (asympLE_iff_toClasses hP).2 ⟨0, by simp, fun n => by
    simpa using pow_le_pow_left₀ (hP.zero_le _) (hP.toClasses_le_toClasses.2 h) n⟩

/-- The asymptotic preorder of a Strassen preorder is reflexive. -/
theorem asympLE_refl (hP : IsStrassenPreorder le) (a : R) : asympLE le a a :=
  asympLE_of_le hP (hP.refl_le a)

/-- The asymptotic preorder of a Strassen preorder is transitive. -/
theorem asympLE_trans (hP : IsStrassenPreorder le) {a b c : R} (hab : asympLE le a b)
    (hbc : asympLE le b c) : asympLE le a c := by
  rw [asympLE_iff_toClasses hP] at *
  obtain ⟨f, hf, hab⟩ := hab
  obtain ⟨g, hg, hbc⟩ := hbc
  refine ⟨f + g, by simpa [add_div] using hf.add hg, fun n => ?_⟩
  calc hP.toClasses a ^ n ≤ 2 ^ f n * hP.toClasses b ^ n := hab n
    _ ≤ 2 ^ f n * (2 ^ g n * hP.toClasses c ^ n) :=
      mul_le_mul_of_nonneg_left (hbc n) (hP.zero_le _)
    _ = 2 ^ (f + g) n * hP.toClasses c ^ n := by rw [Pi.add_apply, pow_add, mul_assoc]

/-- The asymptotic preorder of a Strassen preorder is compatible with multiplication. -/
theorem asympLE_mul_right (hP : IsStrassenPreorder le) {a b : R} (h : asympLE le a b) (c : R) :
    asympLE le (a * c) (b * c) := by
  rw [asympLE_iff_toClasses hP] at *
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, fun n => ?_⟩
  simp only [hP.toClasses_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (hP.zero_le _)

/-- The asymptotic preorder of a Strassen preorder is compatible with addition: expand
`(a + c)ⁿ` binomially and bound every `aᵐ` with `m ≤ n` by the running maximum of the
exponents. -/
theorem asympLE_add_right (hP : IsStrassenPreorder le) {a b : R} (h : asympLE le a b) (c : R) :
    asympLE le (a + c) (b + c) := by
  rw [asympLE_iff_toClasses hP] at *
  obtain ⟨f, hf, h⟩ := h
  have hcast (n : ℕ) : ((partialSups f n : ℕ) : ℝ) = partialSups (fun k => (f k : ℝ)) n := by
    induction n with
    | zero => simp only [partialSups_zero]
    | succ n ih => simp only [← Order.succ_eq_add_one, partialSups_succ, Nat.cast_max, ih]
  refine ⟨partialSups f, by simpa only [hcast] using hf.partialSups_div, fun n => ?_⟩
  simp only [hP.toClasses_add, add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hpow : (2 : hP.Classes) ^ f m ≤ 2 ^ partialSups f n :=
    pow_le_pow_right₀ one_le_two (le_partialSups_of_le f (Finset.mem_range_succ_iff.1 hm))
  calc hP.toClasses a ^ m * hP.toClasses c ^ (n - m) * (n.choose m : hP.Classes)
      ≤ 2 ^ f m * hP.toClasses b ^ m * hP.toClasses c ^ (n - m) * (n.choose m : hP.Classes) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h m) (hP.zero_le _))
          (hP.zero_le _)
    _ ≤ 2 ^ partialSups f n * hP.toClasses b ^ m * hP.toClasses c ^ (n - m) *
          (n.choose m : hP.Classes) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (hP.zero_le _)) (hP.zero_le _)) (hP.zero_le _)
    _ = _ := by ring

/-- The asymptotic preorder of a Strassen preorder orders the natural numbers as `ℕ` does. -/
theorem asympLE_unaryCast_iff (hP : IsStrassenPreorder le) {m n : ℕ} :
    asympLE le (Nat.unaryCast m) (Nat.unaryCast n) ↔ m ≤ n := by
  refine ⟨fun h => ?_, fun h => asympLE_of_le hP ((hP.unaryCast_le_iff m n).2 h)⟩
  obtain ⟨f, hf, h⟩ := (asympLE_iff_toClasses hP).1 h
  simp only [hP.toClasses_unaryCast] at h
  exact le_of_forall_pow_le hf fun N => by exact_mod_cast h N

/-- To prove `a ≲ b` it suffices to find, for every `ε > 0`, one exponent `N ≥ 1` and some
`k ≤ ε N` with `aᴺ ≤ 2 ^ k * bᴺ`. -/
theorem asympLE_of_forall_exists_le (hP : IsStrassenPreorder le) {a b : R}
    (h : ∀ ε > 0, ∃ N k : ℕ, 0 < N ∧ (k : ℝ) ≤ ε * N ∧
      le (npowRec N a) (Nat.unaryCast (2 ^ k) * npowRec N b)) :
    asympLE le a b := by
  refine (asympLE_iff_toClasses hP).2 (exists_of_forall_exists_le hP fun ε hε => ?_)
  obtain ⟨N, k, hN, hk, h⟩ := h ε hε
  refine ⟨N, k, hN, hk, ?_⟩
  simpa using hP.toClasses_le_toClasses.2 h

/-- The asymptotic preorder of a Strassen preorder is a Strassen preorder. -/
theorem isStrassenPreorder_asympLE (hP : IsStrassenPreorder le) :
    IsStrassenPreorder (asympLE le) where
  refl_le := asympLE_refl hP
  trans_le _ _ _ := asympLE_trans hP
  add_comm_le a b := asympLE_of_le hP (hP.add_comm_le a b)
  add_assoc_equiv a b c :=
    ⟨asympLE_of_le hP (hP.add_assoc_equiv a b c).1, asympLE_of_le hP (hP.add_assoc_equiv a b c).2⟩
  zero_add_equiv a := ⟨asympLE_of_le hP (hP.zero_add_equiv a).1,
    asympLE_of_le hP (hP.zero_add_equiv a).2⟩
  mul_comm_le a b := asympLE_of_le hP (hP.mul_comm_le a b)
  mul_assoc_equiv a b c :=
    ⟨asympLE_of_le hP (hP.mul_assoc_equiv a b c).1, asympLE_of_le hP (hP.mul_assoc_equiv a b c).2⟩
  one_mul_equiv a := ⟨asympLE_of_le hP (hP.one_mul_equiv a).1,
    asympLE_of_le hP (hP.one_mul_equiv a).2⟩
  zero_mul_equiv a := ⟨asympLE_of_le hP (hP.zero_mul_equiv a).1,
    asympLE_of_le hP (hP.zero_mul_equiv a).2⟩
  mul_add_equiv a b c :=
    ⟨asympLE_of_le hP (hP.mul_add_equiv a b c).1, asympLE_of_le hP (hP.mul_add_equiv a b c).2⟩
  add_right_mono _ _ c h := asympLE_add_right hP h c
  mul_right_mono _ _ c h := asympLE_mul_right hP h c
  unaryCast_le_iff _ _ := asympLE_unaryCast_iff hP
  exists_le_unaryCast_mul a b hb := by
    obtain ⟨r, hr⟩ := hP.exists_le_unaryCast_mul a b fun h => hb (asympLE_of_le hP h)
    exact ⟨r, asympLE_of_le hP hr⟩

/-- The asymptotic preorder of a Strassen preorder is closed: the asymptotic preorder of
`asympLE le` is `asympLE le` itself. -/
theorem asympLE_asympLE (hP : IsStrassenPreorder le) : asympLE (asympLE le) = asympLE le := by
  ext a b
  refine ⟨fun h => ?_, asympLE_of_le (isStrassenPreorder_asympLE hP)⟩
  obtain ⟨f, hf, hab⟩ := h
  refine asympLE_of_forall_exists_le hP fun ε hε => ?_
  -- Choose `N` with `f N ≤ ε N / 2` and `1 ≤ ε N / 2`.
  obtain ⟨N, hfN, hN⟩ : ∃ N : ℕ, (f N : ℝ) / N ≤ ε / 2 ∧ 2 / ε ≤ N :=
    ((hf.eventually (ge_mem_nhds (half_pos hε))).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / ε))).exists
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  -- Then choose `M ≥ 1` with `g M ≤ M` for the exponents `g` of `aᴺ ≲ 2 ^ (f N) * bᴺ`.
  obtain ⟨g, hg, hgN⟩ := (asympLE_iff_toClasses hP).1 (hab N)
  obtain ⟨M, hgM, hM⟩ : ∃ M : ℕ, (g M : ℝ) / M ≤ 1 ∧ 0 < M :=
    ((hg.eventually (ge_mem_nhds one_pos)).and (eventually_gt_atTop 0)).exists
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨N * M, g M + f N * M, Nat.mul_pos (by exact_mod_cast hN0) hM, ?_, ?_⟩
  · rw [div_le_one hM0] at hgM
    rw [div_le_iff₀ hN0] at hfN
    rw [div_le_iff₀ hε] at hN
    push_cast
    nlinarith
  · rw [← hP.toClasses_le_toClasses]
    have h := hgN M
    simp only [hP.toClasses_mul, hP.toClasses_unaryCast, hP.toClasses_npowRec, Nat.cast_pow,
      Nat.cast_ofNat] at h ⊢
    calc hP.toClasses a ^ (N * M) = (hP.toClasses a ^ N) ^ M := pow_mul _ _ _
      _ ≤ 2 ^ g M * (2 ^ f N * hP.toClasses b ^ N) ^ M := h
      _ = 2 ^ (g M + f N * M) * hP.toClasses b ^ (N * M) := by ring

end TauCeti
