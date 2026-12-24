/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Ring
import TauCeti.Data.Int.Digits

/-!
# Good tame presentations

Fix integers `n` (the rank), `f` and `p`, and put `q = p ^ f`. A *tame presentation* is a pair
`(s, μ)` of a tuple `s = (s_j)` of permutations of `{0, …, n - 1}` and a tuple `μ = (μ_j)` of
integer vectors of length `n`, both indexed by `j ∈ ℤ / f`. Such pairs describe tame inertial
parameters `τ(s, μ)` over an unramified extension of `ℚ_p` of degree `f`, and the monomial
residual representations attached to them: the orbits of the permutation
`s_τ = s₀ s_{f-1} ⋯ s₁` cut the parameter into blocks, and the block of an orbit of length `D`
is built from a power of a fundamental character of niveau `f D` with an explicit exponent.

For `i` in an orbit of length `D = d(i)`, this exponent is
`∑_{j < f D} p ^ j μ_j(s_j ⋯ s₁ i)`, indices of `s` and `μ` read modulo `f`. In the notation
`(w · x)_a = x_{w⁻¹ a}` for the action of permutations on vectors, this is
`∑_{j < f D} p ^ j (s₁⁻¹ ⋯ s_j⁻¹ μ_j)_i`. The pair is *good* if for every `i` and every proper
divisor `d` of `d(i)` the exponent is not divisible by `(q ^ d(i) - 1) / (q ^ d - 1)`, that is,
if the power of the fundamental character attached to each orbit has exact niveau `f d(i)`.

The main result is that if `μ - η` lies in the lowest alcove `C₀`, with `η = (n - 1, …, 1, 0)`,
that is, `0 < μ_j a - μ_j b < p` for all `j` and all `a < b`, then `(s, μ)` is good for every
`s`. Equivalently, `(s, μ - η)` is a lowest-alcove presentation in the sense of BHHMS23,
Definition 2.3.3 (its weight `μ - η` is `0`-deep), and goodness is asserted for the shifted pair
`(s, μ)`. More generally it suffices that the entries of each
`μ_j` are pairwise distinct with pairwise differences below `p` in absolute value. The proof
writes the exponent of an orbit of length `D` as a base-`q` number `∑_{k < D} q ^ k ν(s_τ ^ k i)`
whose digits `ν(x) = ∑_{r < f} p ^ r μ_r(s_r ⋯ s₁ x)` are pairwise distinct along the orbit and
differ by less than `q`. Divisibility by `(q ^ D - 1) / (q ^ d - 1)` would make the number
congruent modulo `q ^ D - 1` to its rotation by `D - d` digits, and the difference of the two is
a nonzero digit sequence with digit sum zero, which `q ^ D - 1` cannot divide.

## Main definitions

* `TauCeti.TamePresentation.partialPerm s j`: the product `s_j ⋯ s₁`.
* `TauCeti.TamePresentation.typePerm s`: the permutation `s_τ = s₀ s_{f-1} ⋯ s₁`.
* `TauCeti.TamePresentation.baseExponent p s μ x`: the exponent `∑_{r < f} p ^ r μ_r(s_r ⋯ s₁ x)`.
* `TauCeti.TamePresentation.orbitExponent p s μ i`: the exponent of the orbit of `i`.
* `TauCeti.TamePresentation.IsGood p s μ`: the presentation is good.

## Main results

* `TauCeti.TamePresentation.orbitExponent_eq_sum`: the orbit exponent in base `q`.
* `TauCeti.TamePresentation.isGood_of_typePerm_eq_one`: if `s_τ = 1` every pair is good.
* `TauCeti.TamePresentation.isGood_iff_of_typePerm_eq_swap`: in rank two with `s_τ` the
  transposition, the pair is good exactly when the exponent of the two-cycle is not divisible by
  `q + 1`.
* `TauCeti.TamePresentation.isGood_of_injective`: distinct entries with differences below `p`
  give a good pair.
* `TauCeti.TamePresentation.isGood_of_lowestAlcove`: if `μ - η` lies in the lowest alcove, then
  `(s, μ)` is good.

## References

* [BHHMS23] C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and
  mod p cohomology for GL₂*, Invent. Math. 234 (2023), Definition 3.2.1, Remark 3.2.2 and
  Lemma 3.2.3.
* [LLHL19] D. Le, B. V. Le Hung, B. Levin, *Weight elimination in Serre-type conjectures*,
  Duke Math. J. 168 (2019), §3.1.
-/

public section

open Equiv Finset Function

namespace TauCeti.TamePresentation

variable {n f : ℕ}

/-- The partial product `s_j ⋯ s₁` of a tuple `s` of permutations indexed by `ℤ / f`, with the
indices of `s` read modulo `f`; the empty product `j = 0` is `1`. -/
def partialPerm (s : ZMod f → Perm (Fin n)) : ℕ → Perm (Fin n)
  | 0 => 1
  | j + 1 => s ((j + 1 : ℕ) : ZMod f) * partialPerm s j

@[simp]
theorem partialPerm_zero (s : ZMod f → Perm (Fin n)) : partialPerm s 0 = 1 := (rfl)

theorem partialPerm_succ (s : ZMod f → Perm (Fin n)) (j : ℕ) :
    partialPerm s (j + 1) = s ((j + 1 : ℕ) : ZMod f) * partialPerm s j := (rfl)

/-- The permutation `s_τ = s₀ s_{f-1} ⋯ s₁` of a tuple `s` of permutations indexed by `ℤ / f`:
the partial product `s_f ⋯ s₁`, where `s_f = s₀`. -/
def typePerm (s : ZMod f → Perm (Fin n)) : Perm (Fin n) := partialPerm s f

theorem typePerm_def (s : ZMod f → Perm (Fin n)) : typePerm s = partialPerm s f := (rfl)

/-- After `f` further factors the partial products pick up a factor `s_τ`:
`s_{j+f} ⋯ s₁ = (s_j ⋯ s₁) s_τ`. -/
theorem partialPerm_add (s : ZMod f → Perm (Fin n)) (j : ℕ) :
    partialPerm s (j + f) = partialPerm s j * typePerm s := by
  induction j with
  | zero => simp [typePerm_def]
  | succ j ih =>
    rw [show j + 1 + f = j + f + 1 by omega, partialPerm_succ, ih, partialPerm_succ, mul_assoc]
    congr 2
    push_cast
    simp

theorem partialPerm_add_mul (s : ZMod f → Perm (Fin n)) (j k : ℕ) :
    partialPerm s (j + f * k) = partialPerm s j * typePerm s ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, ← add_assoc, partialPerm_add, ih, pow_succ, mul_assoc]

/-- The exponent `ν(x) = ∑_{r < f} p ^ r μ_r(s_r ⋯ s₁ x)` of a tame presentation `(s, μ)` at
`x`, indices of `s` and `μ` read modulo `f`. In the notation `(w · y)_a = y_{w⁻¹ a}` it is the
`x`-th entry of `∑_{r < f} p ^ r s₁⁻¹ ⋯ s_r⁻¹ μ_r`. -/
def baseExponent (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n) : ℤ :=
  ∑ r ∈ range f, (p : ℤ) ^ r * μ (r : ZMod f) (partialPerm s r x)

theorem baseExponent_def (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (x : Fin n) :
    baseExponent p s μ x = ∑ r ∈ range f, (p : ℤ) ^ r * μ (r : ZMod f) (partialPerm s r x) :=
  (rfl)

/-- The exponent `∑_{j < f d(i)} p ^ j μ_j(s_j ⋯ s₁ i)` of the orbit of `i` under the permutation
`s_τ` of a tame presentation `(s, μ)`, where `d(i)` is the length of that orbit and the indices of
`s` and `μ` are read modulo `f`. -/
noncomputable def orbitExponent (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (i : Fin n) : ℤ :=
  ∑ j ∈ range (f * minimalPeriod (typePerm s) i),
    (p : ℤ) ^ j * μ (j : ZMod f) (partialPerm s j i)

theorem orbitExponent_def (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (i : Fin n) :
    orbitExponent p s μ i = ∑ j ∈ range (f * minimalPeriod (typePerm s) i),
      (p : ℤ) ^ j * μ (j : ZMod f) (partialPerm s j i) :=
  (rfl)

/-- The first `f m` terms of the orbit-exponent series, grouped into blocks of `f`, form the
base-`q` number with digits `ν(s_τ ^ k i)`. -/
private theorem sum_range_mul_eq (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (i : Fin n) (m : ℕ) :
    ∑ j ∈ range (f * m), (p : ℤ) ^ j * μ (j : ZMod f) (partialPerm s j i) =
      ∑ k ∈ range m, ((p : ℤ) ^ f) ^ k * baseExponent p s μ ((typePerm s ^ k) i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ, baseExponent_def, mul_sum]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    have hcast : ((f * m + r : ℕ) : ZMod f) = (r : ZMod f) := by simp
    rw [hcast, add_comm (f * m) r, partialPerm_add_mul, pow_add, ← pow_mul]
    simp only [Perm.mul_apply]
    ring

/-- The orbit exponent of `i` is the base-`q` number, `q = p ^ f`, whose digits are the exponents
`ν(s_τ ^ k i)` along the orbit of `i`, the `k`-th digit with weight `q ^ k`. -/
theorem orbitExponent_eq_sum (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (i : Fin n) :
    orbitExponent p s μ i = ∑ k ∈ range (minimalPeriod (typePerm s) i),
      ((p : ℤ) ^ f) ^ k * baseExponent p s μ ((typePerm s ^ k) i) :=
  sum_range_mul_eq p s μ i _

/-- A tame presentation `(s, μ)` is *good* (with respect to `p`) if for each `i`, of orbit length
`D = d(i)` under `s_τ`, and each proper divisor `d` of `D`, the orbit exponent of `i` is not
divisible by `(q ^ D - 1) / (q ^ d - 1)`, where `q = p ^ f`. -/
def IsGood (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) : Prop :=
  ∀ i, ∀ d ∈ (minimalPeriod (typePerm s) i).properDivisors,
    ¬(((p : ℤ) ^ f) ^ minimalPeriod (typePerm s) i - 1) / (((p : ℤ) ^ f) ^ d - 1) ∣
      orbitExponent p s μ i

theorem isGood_iff (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    IsGood p s μ ↔ ∀ i, ∀ d ∈ (minimalPeriod (typePerm s) i).properDivisors,
      ¬(((p : ℤ) ^ f) ^ minimalPeriod (typePerm s) i - 1) / (((p : ℤ) ^ f) ^ d - 1) ∣
        orbitExponent p s μ i :=
  Iff.rfl

/-- If `s_τ = 1`, every orbit is a single point and every pair `(s, μ)` is good. -/
theorem isGood_of_typePerm_eq_one {p : ℕ} {s : ZMod f → Perm (Fin n)} (μ : ZMod f → Fin n → ℤ)
    (h : typePerm s = 1) : IsGood p s μ := by
  intro i d hd
  simp [h] at hd

/-- In rank two, if `s_τ` is the transposition, the pair `(s, μ)` is good exactly when the
exponent of the two-cycle, `ν(0) + q ν(1)`, is not divisible by `q + 1`, where `q = p ^ f`. -/
theorem isGood_iff_of_typePerm_eq_swap {p : ℕ} (hp : 1 < p) {s : ZMod f → Perm (Fin 2)}
    (μ : ZMod f → Fin 2 → ℤ) (h : typePerm s = swap 0 1) :
    IsGood p s μ ↔ ¬(p : ℤ) ^ f + 1 ∣ orbitExponent p s μ 0 := by
  have hf : f ≠ 0 := by
    rintro rfl
    have h01 := congr($h 0)
    simp [typePerm_def] at h01
  have hper : ∀ i : Fin 2, minimalPeriod (typePerm s) i = 2 := by
    intro i
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine minimalPeriod_eq_prime ?_ ?_
    · rw [IsPeriodicPt, IsFixedPt, h, ← Perm.coe_pow]
      simp [sq]
    · rw [IsFixedPt, h]
      fin_cases i <;> simp
  have hq : (p : ℤ) ^ f - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ (p : ℤ) ^ f := by
      calc (2 : ℤ) ≤ p := by exact_mod_cast hp
        _ = (p : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℤ) ^ f := pow_le_pow_right₀ (by exact_mod_cast hp.le) (Nat.one_le_iff_ne_zero.2 hf)
    omega
  have hdiv : (((p : ℤ) ^ f) ^ 2 - 1) / ((p : ℤ) ^ f - 1) = (p : ℤ) ^ f + 1 := by
    rw [show ((p : ℤ) ^ f) ^ 2 - 1 = ((p : ℤ) ^ f - 1) * ((p : ℤ) ^ f + 1) by ring,
      Int.mul_ediv_cancel_left _ hq]
  have hsum : orbitExponent p s μ 0 + orbitExponent p s μ 1 =
      ((p : ℤ) ^ f + 1) * (baseExponent p s μ 0 + baseExponent p s μ 1) := by
    rw [orbitExponent_eq_sum, orbitExponent_eq_sum, hper, hper, h]
    simp [sum_range_succ]
    ring
  have hS : (p : ℤ) ^ f + 1 ∣ orbitExponent p s μ 0 + orbitExponent p s μ 1 :=
    hsum ▸ dvd_mul_right _ _
  have hdvd : (p : ℤ) ^ f + 1 ∣ orbitExponent p s μ 1 ↔
      (p : ℤ) ^ f + 1 ∣ orbitExponent p s μ 0 :=
    ⟨fun h1 => by simpa using dvd_sub hS h1, fun h0 => by simpa using dvd_sub hS h0⟩
  simp only [isGood_iff, hper, Nat.prime_two.properDivisors, mem_singleton, forall_eq, pow_one,
    hdiv, Fin.forall_fin_two, hdvd, and_self]

/-- The difference of two exponents `ν(x) - ν(y)` as a signed base-`p` number, with `r`-th digit
`μ_r(s_r ⋯ s₁ x) - μ_r(s_r ⋯ s₁ y)`. -/
private theorem baseExponent_sub_eq_sum (p : ℕ) (s : ZMod f → Perm (Fin n))
    (μ : ZMod f → Fin n → ℤ) (x y : Fin n) :
    baseExponent p s μ x - baseExponent p s μ y = ∑ r : Fin f,
      (μ (r : ZMod f) (partialPerm s r x) - μ (r : ZMod f) (partialPerm s r y)) *
        (p : ℤ) ^ (r : ℕ) := by
  rw [baseExponent_def, baseExponent_def, ← sum_sub_distrib,
    sum_range fun r => (p : ℤ) ^ r * μ (r : ZMod f) (partialPerm s r x) -
      (p : ℤ) ^ r * μ (r : ZMod f) (partialPerm s r y)]
  exact sum_congr rfl fun r _ => by ring

/-- If distinct entries of every `μ_j` differ by less than `p`, the exponents `ν(x)` and `ν(y)`
at distinct points differ by less than `q = p ^ f`. -/
theorem abs_baseExponent_sub_lt {p : ℕ} (s : ZMod f → Perm (Fin n)) {μ : ZMod f → Fin n → ℤ}
    (hlt : ∀ j a b, a ≠ b → |μ j a - μ j b| < p) {x y : Fin n} (hxy : x ≠ y) :
    |baseExponent p s μ x - baseExponent p s μ y| < (p : ℤ) ^ f := by
  rw [baseExponent_sub_eq_sum]
  have := Int.abs_sum_mul_pow_le fun r : Fin f =>
    hlt ((r : ℕ) : ZMod f) _ _ ((partialPerm s r).injective.ne hxy)
  omega

/-- If the entries of every `μ_j` are pairwise distinct and differ by less than `p`, the
exponents `ν(x)` at the points `x` are pairwise distinct (for `f ≠ 0`). -/
theorem baseExponent_injective {p : ℕ} (s : ZMod f → Perm (Fin n)) {μ : ZMod f → Fin n → ℤ}
    (hf : f ≠ 0) (hinj : ∀ j, Injective (μ j)) (hlt : ∀ j a b, a ≠ b → |μ j a - μ j b| < p) :
    Injective (baseExponent p s μ) := by
  intro x y hxy
  by_contra hne
  have h0 := congrFun (Int.eq_zero_of_sum_mul_pow_eq_zero
    (fun r : Fin f => hlt ((r : ℕ) : ZMod f) _ _ ((partialPerm s r).injective.ne hne))
    (by rw [← baseExponent_sub_eq_sum, hxy, sub_self])) ⟨0, Nat.pos_of_ne_zero hf⟩
  simp only [Nat.cast_zero, partialPerm_zero, Perm.one_apply, Pi.zero_apply, sub_eq_zero] at h0
  exact hne (hinj 0 h0)

/-- **Distinct entries give good presentations** (BHHMS23, Lemma 3.2.3). If for every `j` the
entries of `μ_j` are pairwise distinct and differ pairwise by less than `p` in absolute value,
then `(s, μ)` is good for every tuple `s` of permutations. -/
theorem isGood_of_injective {p : ℕ} (s : ZMod f → Perm (Fin n)) {μ : ZMod f → Fin n → ℤ}
    (hinj : ∀ j, Injective (μ j)) (hlt : ∀ j a b, a ≠ b → |μ j a - μ j b| < p) :
    IsGood p s μ := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact isGood_of_typePerm_eq_one μ (by simp [typePerm_def])
  intro i d hd
  obtain ⟨hdD, hdlt⟩ := Nat.mem_properDivisors.1 hd
  obtain ⟨D, hD⟩ : ∃ D, minimalPeriod (typePerm s) i = D := ⟨_, rfl⟩
  rw [hD] at hdD hdlt ⊢
  have hDpos : 0 < D :=
    hD ▸ minimalPeriod_pos_of_mem_periodicPts ((typePerm s).injective.mem_periodicPts i)
  have hiter : (typePerm s ^ D) i = i := by
    rw [Perm.coe_pow, ← hD]
    exact iterate_minimalPeriod
  -- The digits `g k = ν(s_τ ^ k i)` of the orbit exponent are `D`-periodic.
  let g : ℕ → ℤ := fun k => baseExponent p s μ ((typePerm s ^ k) i)
  have hg : ∀ k, g (k + D) = g k := fun k => by
    simp only [g, pow_add, Perm.mul_apply, hiter]
  set q : ℤ := (p : ℤ) ^ f
  have hy : orbitExponent p s μ i = ∑ k ∈ range D, g k * q ^ k := by
    rw [orbitExponent_eq_sum, hD]
    exact sum_congr rfl fun k _ => mul_comm _ _
  -- Rotating the orbit by `D - d` steps moves every point.
  have hmove : ∀ k, (typePerm s ^ (k + (D - d))) i ≠ (typePerm s ^ k) i := by
    intro k heq
    rw [pow_add, Perm.mul_apply] at heq
    have hfix : IsPeriodicPt (typePerm s) (D - d) i := by
      rw [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow]
      exact (typePerm s ^ k).injective heq
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdD hDpos
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hD ▸ hfix.minimalPeriod_dvd)
  -- The digit differences between the rotated orbit exponent and the orbit exponent.
  let c : Fin D → ℤ := fun k => g (k + (D - d)) - g k
  have hc : ∀ k, |c k| < q := fun k => abs_baseExponent_sub_lt s hlt (hmove k)
  have hc0 : c ≠ 0 := fun h => by
    have := congrFun h ⟨0, hDpos⟩
    simp only [c, g, Pi.zero_apply, sub_eq_zero] at this
    exact hmove 0 (baseExponent_injective s hf hinj hlt this)
  have hs : ∑ k, c k = 0 := by
    have h1 := Int.pow_mul_sum_range_add_mul_pow_modEq hg 1 (D - d)
    simp only [one_pow, mul_one, one_mul, sub_self, Int.modEq_zero_iff] at h1
    simp only [c, Fin.sum_univ_eq_sum_range (fun k => g (k + (D - d)) - g k), sum_sub_distrib, h1,
      sub_self]
  -- Divisibility by `(q ^ D - 1) / (q ^ d - 1)` makes the orbit exponent congruent to its
  -- rotation modulo `q ^ D - 1`, which the digit differences `c` forbid.
  intro hdvd
  have hrot := Int.dvd_sum_range_sub_mul_pow_of_dvd hg hdD q (hy ▸ hdvd)
  rw [← Fin.sum_univ_eq_sum_range (fun k => (g (k + (D - d)) - g k) * q ^ k)] at hrot
  exact Int.not_dvd_sum_mul_pow_of_sum_eq_zero hc hs hc0 hrot

/-- If `0 < μ_j a - μ_j b < p` for every `j` and all `a < b`, that is, if `μ - η` lies in the
lowest alcove, then distinct entries of each `μ_j` differ by less than `p` in absolute value. -/
theorem abs_sub_lt_of_lowestAlcove {p : ℕ} {μ : ZMod f → Fin n → ℤ}
    (hμ : ∀ j a b, a < b → 0 < μ j a - μ j b ∧ μ j a - μ j b < p) (j : ZMod f) {a b : Fin n}
    (hab : a ≠ b) : |μ j a - μ j b| < p := by
  rcases hab.lt_or_gt with h | h
  · obtain ⟨h1, h2⟩ := hμ j a b h
    exact abs_lt.2 ⟨by omega, h2⟩
  · obtain ⟨h1, h2⟩ := hμ j b a h
    exact abs_lt.2 ⟨by omega, by omega⟩

/-- **Alcove presentations are good** (BHHMS23, Lemma 3.2.3). If `μ - η` lies in the lowest
alcove `C₀`, with `η = (n - 1, …, 1, 0)`, that is, `0 < μ_j a - μ_j b < p` for every `j` and all
`a < b`, or `0 < ⟨μ_j, α^∨⟩ < p` for every positive root `α` of `GL_n`, then `(s, μ)` is good for
every tuple `s` of permutations. Equivalently, `(s, μ - η)` is a lowest-alcove presentation
(BHHMS23, Definition 2.3.3: its weight `μ - η` is `0`-deep), and the conclusion concerns the
shifted pair `(s, μ)`, not `(s, μ - η)`. -/
theorem isGood_of_lowestAlcove {p : ℕ} (s : ZMod f → Perm (Fin n)) {μ : ZMod f → Fin n → ℤ}
    (hμ : ∀ j a b, a < b → 0 < μ j a - μ j b ∧ μ j a - μ j b < p) : IsGood p s μ :=
  isGood_of_injective s
    (fun j => StrictAnti.injective fun a b hab => sub_pos.1 (hμ j a b hab).1)
    fun j _ _ hab => abs_sub_lt_of_lowestAlcove hμ j hab

end TauCeti.TamePresentation
