/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Algebra.Order.AsymptoticSpectrum.StrassenPreorder
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.SpecificLimits.NatPowLe

/-!
# The asymptotic spectrum

The `asymptoticSpectrum` of a relation consists of the real-valued maps that are monotone,
additive, multiplicative and preserve one. The basic value formulas use the unary numerals
`Nat.unaryCast` and recursive powers `npowRec` from Mathlib, without requiring a semiring
structure on the domain. The spectrum is closed in the product topology on `R → ℝ`
(`TauCeti.isClosed_asymptoticSpectrum`).

For a Strassen preorder, additivity may be weakened to additivity up to a constant factor: a
monotone multiplicative function `φ` with `φ (Nat.unaryCast n) = n` and
`φ (a + b) ≤ κ * max (φ a) (φ b)` is a spectral point
(`TauCeti.IsStrassenPreorder.mem_asymptoticSpectrum_of_map_add_le_mul_max`). In the semiring of
classes, the binomial expansion of `(a + b) ^ N` has `N + 1` terms. Each term lies below
`(a + b) ^ N`, which gives `(φ a + φ b) ^ N ≤ (N + 1) * φ (a + b) ^ N`; adding the terms along a
balanced binary tree gives `φ (a + b) ^ N ≤ κ * N ^ k * (φ a + φ b) ^ N` for a fixed `k`. Polynomial
factors do not survive `N`-th roots as `N → ∞`.

## Main results

* `TauCeti.isClosed_asymptoticSpectrum`: the asymptotic spectrum is closed.
* `TauCeti.IsStrassenPreorder.mem_asymptoticSpectrum_of_map_add_le_mul_max`: for a Strassen
  preorder, additivity up to a constant factor suffices for a spectral point.

## References

* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, Definition 2.8.
* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint dated November 24,
  2026, in the repository [openai/math](https://github.com/openai/math); not peer reviewed.
  Section 2.2, p. 8, proves additivity of the exponential of a price by the binomial blocks of a
  power of a direct sum, as in the criterion here.
-/

public section

namespace TauCeti

variable {R : Type*} [One R] [Add R] [Mul R]

/-- The asymptotic spectrum of `le` consists of maps `φ : R → ℝ` preserving addition,
multiplication and one, and satisfying `φ a ≤ φ b` whenever `le a b`. -/
def asymptoticSpectrum (le : R → R → Prop) : Set (R → ℝ) :=
  {φ | (∀ a b, φ (a + b) = φ a + φ b) ∧ (∀ a b, φ (a * b) = φ a * φ b) ∧
    φ 1 = 1 ∧ ∀ a b, le a b → φ a ≤ φ b}

variable {le : R → R → Prop} {φ : R → ℝ}

/-- Membership in `asymptoticSpectrum le` is preservation of addition, multiplication and one,
together with monotonicity for `le`. -/
@[simp]
theorem mem_asymptoticSpectrum_iff : φ ∈ asymptoticSpectrum le ↔
    (∀ a b, φ (a + b) = φ a + φ b) ∧ (∀ a b, φ (a * b) = φ a * φ b) ∧
      φ 1 = 1 ∧ ∀ a b, le a b → φ a ≤ φ b :=
  Iff.rfl

/-- Enlarging the relation imposes more monotonicity constraints on spectral points. -/
theorem asymptoticSpectrum_antitone : Antitone (asymptoticSpectrum (R := R)) := by
  intro r s hrs φ hφ
  obtain ⟨ha, hm, h₁, hmono⟩ := mem_asymptoticSpectrum_iff.mp hφ
  exact mem_asymptoticSpectrum_iff.mpr ⟨ha, hm, h₁, fun a b hab => hmono a b (hrs a b hab)⟩

/-- The asymptotic spectrum is closed in `R → ℝ`. -/
theorem isClosed_asymptoticSpectrum (le : R → R → Prop) : IsClosed (asymptoticSpectrum le) := by
  have h : asymptoticSpectrum le = {φ : R → ℝ | ∀ a b, φ (a + b) = φ a + φ b} ∩
      ({φ : R → ℝ | ∀ a b, φ (a * b) = φ a * φ b} ∩ ({φ : R → ℝ | φ 1 = 1} ∩
        ⋂ a, ⋂ b, ⋂ (_ : le a b), {φ : R → ℝ | φ a ≤ φ b})) := by
    ext φ
    simp only [mem_asymptoticSpectrum_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact (isClosed_setOfPred_map_add R ℝ).inter <| (isClosed_setOfPred_map_mul R ℝ).inter <|
    (isClosed_setOfPred_map_one R ℝ).inter <|
      isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply a) (continuous_apply b)

namespace AsymptoticSpectrum

/-- A spectral point preserves addition. -/
protected theorem map_add (hφ : φ ∈ asymptoticSpectrum le) (a b : R) :
    φ (a + b) = φ a + φ b := (mem_asymptoticSpectrum_iff.mp hφ).1 a b

/-- A spectral point preserves multiplication. -/
protected theorem map_mul (hφ : φ ∈ asymptoticSpectrum le) (a b : R) :
    φ (a * b) = φ a * φ b := (mem_asymptoticSpectrum_iff.mp hφ).2.1 a b

/-- A spectral point preserves one. -/
protected theorem map_one (hφ : φ ∈ asymptoticSpectrum le) : φ 1 = 1 :=
  (mem_asymptoticSpectrum_iff.mp hφ).2.2.1

/-- A spectral point is monotone for `le`. -/
protected theorem mono (hφ : φ ∈ asymptoticSpectrum le) {a b : R} (hab : le a b) : φ a ≤ φ b :=
  (mem_asymptoticSpectrum_iff.mp hφ).2.2.2 a b hab

/-- A spectral point takes equal values at elements equivalent for `le`. -/
theorem map_eq_of_antisymmRel (hφ : φ ∈ asymptoticSpectrum le) {a b : R}
    (h : AntisymmRel le a b) : φ a = φ b :=
  le_antisymm (AsymptoticSpectrum.mono hφ h.1) (AsymptoticSpectrum.mono hφ h.2)

/-- A spectral point `φ` sends zero to zero if `0 + 0` and `0` are equivalent for `le`. -/
protected theorem map_zero [Zero R] (hφ : φ ∈ asymptoticSpectrum le)
    (hzero : AntisymmRel le (0 + 0) 0) : φ 0 = 0 := by
  have hcancel : φ 0 + φ 0 = 0 + φ 0 := by
    rw [← AsymptoticSpectrum.map_add hφ, map_eq_of_antisymmRel hφ hzero, zero_add]
  exact add_right_cancel hcancel

/-- A spectral point is nonnegative above `0` if `0 + 0` and `0` are equivalent for `le`. -/
theorem nonneg [Zero R] (hφ : φ ∈ asymptoticSpectrum le)
    (hzero : AntisymmRel le (0 + 0) 0) {a : R} (ha : le 0 a) : 0 ≤ φ a := by
  rw [← AsymptoticSpectrum.map_zero hφ hzero]
  exact AsymptoticSpectrum.mono hφ ha

/-- A spectral point `φ` sends the unary numeral `Nat.unaryCast n` to `n` if
`0 + 0` and `0` are equivalent for `le`. -/
theorem map_unaryCast [Zero R] (hφ : φ ∈ asymptoticSpectrum le)
    (hzero : AntisymmRel le (0 + 0) 0) (n : ℕ) : φ (Nat.unaryCast n) = n := by
  induction n with
  | zero => simpa only [Nat.unaryCast, Nat.cast_zero] using AsymptoticSpectrum.map_zero hφ hzero
  | succ n ih =>
    simp only [Nat.unaryCast, AsymptoticSpectrum.map_add hφ, ih, AsymptoticSpectrum.map_one hφ,
      Nat.cast_succ]

/-- A spectral point `φ` sends the recursive power `npowRec n a` to `φ a ^ n`. -/
theorem map_npowRec (hφ : φ ∈ asymptoticSpectrum le) (a : R) (n : ℕ) :
    φ (npowRec n a) = φ a ^ n := by
  let hmul := AsymptoticSpectrum.map_mul hφ
  let hone := AsymptoticSpectrum.map_one hφ
  induction n with
  | zero => simpa only [npowRec, pow_zero] using hone
  | succ n ih => simp only [npowRec, hmul, ih, pow_succ]

end AsymptoticSpectrum

/-! ### A criterion for spectral points of a Strassen preorder -/

/-- If `f (x + y) ≤ κ * max (f x) (f y)` for all `x` and `y`, then the sum of `2 ^ j` terms on each
of which `f` is at most `B` has `f` at most `κ ^ j * B`: add the terms in pairs, along a balanced
binary tree of depth `j`. -/
private theorem map_sum_range_two_pow_le {S : Type*} [AddCommMonoid S] {f : S → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hadd : ∀ x y, f (x + y) ≤ κ * max (f x) (f y)) {B : ℝ} (j : ℕ) :
    ∀ z : ℕ → S, (∀ k < 2 ^ j, f (z k) ≤ B) →
      f (∑ k ∈ Finset.range (2 ^ j), z k) ≤ κ ^ j * B := by
  induction j with
  | zero => exact fun z hz => by simpa using hz 0 (by simp)
  | succ j ih =>
    intro z hz
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    rw [h2, Finset.sum_range_add, pow_succ', mul_assoc]
    refine (hadd _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hκ)
    · exact ih z fun k hk => hz k (by omega)
    · exact ih _ fun k hk => hz _ (by omega)

section OrderedSemiring

variable {S : Type*} [CommSemiring S] {f : S → ℝ}

/-- A multiplicative `f` with `f 1 = 1` sends powers to powers. -/
private theorem map_pow_of_map_mul (hmul : ∀ x y, f (x * y) = f x * f y) (hone : f 1 = 1) (z : S)
    (n : ℕ) : f (z ^ n) = f z ^ n :=
  map_pow (⟨⟨f, hone⟩, hmul⟩ : S →* ℝ) z n

/-- A multiplicative `f` with `f n = n` on natural numbers sends the term
`x ^ m * y ^ (N - m) * C(N, m)` of the binomial expansion of `(x + y) ^ N` to the corresponding
term of the binomial expansion of `(f x + f y) ^ N`. -/
private theorem map_binomial_term (hmul : ∀ x y, f (x * y) = f x * f y) (hnat : ∀ n : ℕ, f n = n)
    (x y : S) (N m : ℕ) :
    f (x ^ m * y ^ (N - m) * N.choose m) = f x ^ m * f y ^ (N - m) * N.choose m := by
  have hone : f 1 = 1 := by simpa using hnat 1
  rw [hmul, hmul, map_pow_of_map_mul hmul hone, map_pow_of_map_mul hmul hone, hnat]

variable [PartialOrder S] [IsOrderedRing S] (h0 : ∀ x : S, 0 ≤ x) (hmono : Monotone f)
  (hmul : ∀ x y, f (x * y) = f x * f y) (hnat : ∀ n : ℕ, f n = n)
include h0 hmono hmul hnat

/-- **The binomial lower bound.** In an ordered commutative semiring with nonnegative elements, a
monotone multiplicative `f` with `f n = n` on natural numbers has
`(f x + f y) ^ N ≤ (N + 1) * f (x + y) ^ N`: each of the `N + 1` terms of the binomial expansion of
`(x + y) ^ N` lies below the whole. -/
private theorem pow_add_le_mul_pow (x y : S) (N : ℕ) :
    (f x + f y) ^ N ≤ (N + 1) * f (x + y) ^ N := by
  have hone : f 1 = 1 := by simpa using hnat 1
  calc (f x + f y) ^ N = ∑ m ∈ Finset.range (N + 1), f (x ^ m * y ^ (N - m) * N.choose m) := by
        rw [add_pow]
        exact Finset.sum_congr rfl fun m _ => (map_binomial_term hmul hnat x y N m).symm
    _ ≤ ∑ _m ∈ Finset.range (N + 1), f ((x + y) ^ N) := Finset.sum_le_sum fun _ hm => hmono <| by
        rw [add_pow]
        exact Finset.single_le_sum (f := fun i => x ^ i * y ^ (N - i) * (N.choose i : S))
          (fun i _ => h0 _) hm
    _ = (N + 1) * f (x + y) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_pow_of_map_mul hmul hone]
        push_cast
        ring

omit [IsOrderedRing S] in
/-- **The binary-tree upper bound.** If moreover `f (x + y) ≤ κ * max (f x) (f y)`, with
`κ ≤ 2 ^ k`, then `f (x + y) ^ N ≤ κ * N ^ k * (f x + f y) ^ N` for `N ≠ 0`: the `N + 1` terms of
the binomial expansion of `(x + y) ^ N`, each with `f` at most `(f x + f y) ^ N`, are added along
a binary tree of depth `⌊log₂ N⌋ + 1`, and `κ ^ ⌊log₂ N⌋ ≤ N ^ k`. -/
private theorem pow_map_add_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hadd : ∀ x y, f (x + y) ≤ κ * max (f x) (f y)) {k : ℕ} (hk : κ ≤ 2 ^ k) (x y : S) {N : ℕ}
    (hN : N ≠ 0) : f (x + y) ^ N ≤ κ * N ^ k * (f x + f y) ^ N := by
  have hone : f 1 = 1 := by simpa using hnat 1
  have hf0 (z : S) : 0 ≤ f z := (show f 0 = 0 by simpa using hnat 0) ▸ hmono (h0 z)
  have hu : 0 ≤ (f x + f y) ^ N := pow_nonneg (add_nonneg (hf0 x) (hf0 y)) N
  have hNL : N + 1 ≤ 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  have hLN : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN
  -- The binomial expansion of `(x + y) ^ N`, padded by zeros to `2 ^ (⌊log₂ N⌋ + 1)` terms.
  let z : ℕ → S := fun m => if m < N + 1 then x ^ m * y ^ (N - m) * N.choose m else 0
  have hz : ∑ m ∈ Finset.range (2 ^ (Nat.log 2 N + 1)), z m = (x + y) ^ N := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hNL)
      fun m _ hm => by simp_all [z], add_pow]
    exact Finset.sum_congr rfl fun m hm => by simp_all [z]
  have hbound : ∀ m < 2 ^ (Nat.log 2 N + 1), f (z m) ≤ (f x + f y) ^ N := fun m _ => by
    dsimp only [z]
    split_ifs with hm
    · rw [map_binomial_term hmul hnat, add_pow]
      exact Finset.single_le_sum (f := fun i => f x ^ i * f y ^ (N - i) * (N.choose i : ℝ))
        (fun i _ => by have := hf0 x; have := hf0 y; positivity) (Finset.mem_range.2 hm)
    · exact (show f 0 = 0 by simpa using hnat 0) ▸ hu
  have htree := map_sum_range_two_pow_le hκ hadd _ z hbound
  rw [hz, map_pow_of_map_mul hmul hone, pow_succ'] at htree
  refine htree.trans (mul_le_mul_of_nonneg_right ?_ hu)
  refine mul_le_mul_of_nonneg_left ?_ hκ
  calc κ ^ Nat.log 2 N ≤ ((2 : ℝ) ^ k) ^ Nat.log 2 N := pow_le_pow_left₀ hκ hk _
    _ = ((2 : ℝ) ^ Nat.log 2 N) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (N : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hLN) k

/-- In an ordered commutative semiring with nonnegative elements, a monotone multiplicative `f`
with `f n = n` on natural numbers that is additive up to a constant factor is additive. -/
private theorem map_add_of_map_add_le_mul_max {κ : ℝ}
    (hadd : ∀ x y, f (x + y) ≤ κ * max (f x) (f y)) (x y : S) : f (x + y) = f x + f y := by
  have hf0 (z : S) : 0 ≤ f z := (show f 0 = 0 by simpa using hnat 0) ▸ hmono (h0 z)
  have hκ : 0 ≤ κ := by
    have h := hadd 1 0
    rw [add_zero] at h
    simp only [show f 1 = 1 by simpa using hnat 1, show f 0 = 0 by simpa using hnat 0,
      zero_le_one, max_eq_left, mul_one] at h
    linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt κ one_lt_two
  refine le_antisymm ?_ ?_
  · refine Real.le_of_eventually_pow_le_mul_pow_mul_pow (C := κ) (k := k)
      (add_nonneg (hf0 x) (hf0 y)) ?_
    filter_upwards [Filter.eventually_ne_atTop 0] with N hN
    exact pow_map_add_le h0 hmono hmul hnat hκ hadd hk.le x y hN
  · refine Real.le_of_eventually_pow_le_mul_pow_mul_pow (C := 2) (k := 1) (hf0 _) ?_
    filter_upwards [Filter.eventually_ne_atTop 0] with N hN
    refine (pow_add_le_mul_pow h0 hmono hmul hnat x y N).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hf0 _) N))
    have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    rw [pow_one]
    linarith

end OrderedSemiring

namespace IsStrassenPreorder

variable {R : Type*} [Zero R] [One R] [Add R] [Mul R] {le : R → R → Prop}

/-- **A criterion for spectral points.** For a Strassen preorder `le`, a real function `φ` that is
monotone for `le` and multiplicative, takes the value `n` at the unary numeral `Nat.unaryCast n`,
and is additive up to a constant factor, `φ (a + b) ≤ κ * max (φ a) (φ b)`, is a point of the
asymptotic spectrum: it is additive. -/
theorem mem_asymptoticSpectrum_of_map_add_le_mul_max (hP : IsStrassenPreorder le) {φ : R → ℝ}
    {κ : ℝ} (hmono : ∀ a b, le a b → φ a ≤ φ b) (hmul : ∀ a b, φ (a * b) = φ a * φ b)
    (hnat : ∀ n, φ (Nat.unaryCast n) = n) (hadd : ∀ a b, φ (a + b) ≤ κ * max (φ a) (φ b)) :
    φ ∈ asymptoticSpectrum le := by
  -- `φ` is constant on classes, so it descends to a function `f` on the semiring of classes.
  let f : hP.Classes → ℝ := fun x => φ (hP.toClasses_surjective x).choose
  have hf (a : R) : f (hP.toClasses a) = φ a := by
    have h := hP.toClasses_eq_toClasses.1 (hP.toClasses_surjective (hP.toClasses a)).choose_spec
    exact le_antisymm (hmono _ _ h.1) (hmono _ _ h.2)
  have hfmono : Monotone f := hP.toClasses_surjective.forall₂.2 fun a b h => by
    rw [hf, hf]
    exact hmono a b (hP.toClasses_le_toClasses.1 h)
  have hfmul : ∀ x y, f (x * y) = f x * f y := hP.toClasses_surjective.forall₂.2 fun a b => by
    rw [← hP.toClasses_mul, hf, hf, hf, hmul]
  have hfnat (n : ℕ) : f n = n := by rw [← hP.toClasses_unaryCast, hf, hnat]
  have hfadd : ∀ x y, f (x + y) ≤ κ * max (f x) (f y) :=
    hP.toClasses_surjective.forall₂.2 fun a b => by
      rw [← hP.toClasses_add, hf, hf, hf]
      exact hadd a b
  refine mem_asymptoticSpectrum_iff.2 ⟨fun a b => ?_, hmul, ?_, hmono⟩
  · rw [← hf, hP.toClasses_add,
      map_add_of_map_add_le_mul_max hP.zero_le hfmono hfmul hfnat hfadd, hf, hf]
  · rw [← hf, hP.toClasses_one]
    simpa using hfnat 1

end IsStrassenPreorder

end TauCeti
