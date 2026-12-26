/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.Submodule

import TauCeti.QuantumGroups.QuantumInteger.LeadingTerm

/-!
# The left and right strings of a primitive vector agree modulo the maximal ideal

Let `M` be a `TauCeti.TwoSidedBoson` with parameter `p` on a `K`-vector space `V`, and let `c` be a
primitive vector of weight `m ≥ 0` with `κ_(m+1) = 0`. The vectors `l^(n-s) κ_s` for `s ≤ min n m`
are the *left strings* of `c` in degree `n`. Exchanging the two sides gives the *right strings*
`r^(n-t) κ*_t`. Let `A` be a local ring mapping to `K` such that `p` is the image of an element of
the maximal ideal. This file shows that every right string `r^(b) κ*_t` with `t ≤ m` can be written
as a linear combination of the left strings of the same degree with coefficients in the image of `A`
that have the following property: modulo the image of the maximal ideal, the coefficient of the left
string with `s = min b (m - t)` is `1` and all others are `0`.

If `c ≠ 0` and `p ≠ 0`, then the left strings of each degree are linearly independent, so that the
coefficients are unique. They satisfy two recursions, obtained by applying the two removal
operators, and these determine them modulo the maximal ideal by induction on the degree. If `c = 0`
or `p = 0`, then left strings can be zero and the coefficients need not be unique; in these cases
the right string is equal to the left string with `s = min b (m - t)`. No bilinear form is used, and
the proof is uniform in `m`.

On Lusztig's half algebra this is the rank-one step of a construction of the crystal basis. It takes
the place of the rank-one computation with tensor products in Kashiwara's argument.

## Main definitions

* `TauCeti.TwoSidedBoson.IsCoord`: a function lists the coordinates of a vector in the left strings.

## Main results

* `TauCeti.TwoSidedBoson.exists_isCoord_iff_mem_span`, `TauCeti.TwoSidedBoson.IsCoord.unique`: the
  vectors with coordinates are those in the span of the left strings of degree `n`, and the
  coordinates are unique if `c ≠ 0` and `[m]!`, `[n]!` are not zero.
* `TauCeti.TwoSidedBoson.flip_dividedLeft_adString_mem_span`: for a vector `c` of weight `m`, if
  `κ_(m+1) = 0` and `[n]! ≠ 0`, the right strings of degree `n` are in the span of the left strings
  of degree `n`.
* `TauCeti.TwoSidedBoson.flip_adString_eq_zero`: `κ_(m+1) = 0` implies `κ*_(m+1) = 0`, for every
  `p`.
* `TauCeti.TwoSidedBoson.exists_isCoord_sub_mem_coeSubmodule`: the comparison of the left and the
  right strings.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §§3-4, for the crystal lattice of the half algebra.
* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke
  Math. J. 71 (1993), for using the operators of both sides together.
-/

public section

noncomputable section

namespace TauCeti

namespace TwoSidedBoson

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K}

/-! ### The recursion for the coefficients -/

section Transition

open HasLeadingZPow

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K] {a : A}

local notation "𝔪" => IsLocalization.coeSubmodule K (IsLocalRing.maximalIdeal A)

section Congruence

variable {P : Prop} [Decidable P] {x u : K} {d : ℤ}

/-- Multiplication by an element with leading term `a ^ 0` keeps a congruence to `0` or `1`. -/
private theorem mul_sub_ite_mem (hu : HasLeadingZPow a 0 u)
    (hx : x - (if P then 1 else 0) ∈ 𝔪) : u * x - (if P then 1 else 0) ∈ 𝔪 := by
  have h0 := hu.algebraMap_ne_zero
  split_ifs at hx ⊢
  · rw [← hasLeadingZPow_zero_iff_sub_one_mem h0] at hx ⊢
    simpa using hu.mul hx
  · rw [sub_zero] at hx ⊢
    exact hu.mul_mem_coeSubmodule le_rfl hx

/-- A congruence to `0` or `1` can be checked after multiplication by an element with leading term
`a ^ 0`. -/
private theorem sub_ite_mem_of_mul (hu : HasLeadingZPow a 0 u)
    (hx : u * x - (if P then 1 else 0) ∈ 𝔪) : x - (if P then 1 else 0) ∈ 𝔪 := by
  have hv : HasLeadingZPow a 0 u⁻¹ := by simpa using hu.inv
  have h := mul_sub_ite_mem hv hx
  rwa [inv_mul_cancel_left₀ hu.ne_zero] at h

/-- An element with leading term `a ^ d`, `d > 0`, times one congruent to `0` or `1`. -/
private theorem mul_mem_of_sub_ite_mem (ha : a ∈ IsLocalRing.maximalIdeal A)
    (hu : HasLeadingZPow a d u) (hd : 0 < d) (hx : x - (if P then 1 else 0) ∈ 𝔪) : u * x ∈ 𝔪 := by
  split_ifs at hx
  · rw [← hasLeadingZPow_zero_iff_sub_one_mem hu.algebraMap_ne_zero] at hx
    exact (IsLocalization.mem_coeSubmodule K _).2
      ((hu.mul hx).exists_mem_maximalIdeal ha (by simpa using hd))
  · exact hu.mul_mem_coeSubmodule hd.le (by simpa using hx)

end Congruence

/-- The recursion satisfied by the coefficients `G b t s` of `r^(b) κ*_t` in the vectors
`l^(b+t-s) κ_s`. -/
private structure IsTransition (p : K) (m : ℕ) (G : ℕ → ℕ → ℕ → K) : Prop where
  one : G 0 0 0 = 1
  eq_zero_of_lt : ∀ b t s, b + t < s → G b t s = 0
  eq_zero_of_weight_lt : ∀ b t s, m < s → G b t s = 0
  left : ∀ b t s k, b + t = k + 1 → s ≤ k → s ≤ m →
    G b t s = p ^ ((b : ℤ) - s) * (1 - p ^ (2 * ((m : ℤ) - t + 1))) *
        (if t = 0 then 0 else G b (t - 1) s) +
      p ^ ((m : ℤ) - t - s) * (if b = 0 then 0 else G (b - 1) t s)
  right : ∀ b t s k, b + t = k + 1 → s ≤ k → s ≤ m →
    (1 - p ^ (2 * ((m : ℤ) - s))) * G b t (s + 1) =
      p ^ ((s : ℤ) + 1 - b) * (if b = 0 then 0 else G (b - 1) t s) -
        p ^ ((m : ℤ) - k) * G b t s

section Recursion

variable {m k : ℕ} {G : ℕ → ℕ → ℕ → K} {b t : ℕ}

/-- The coefficients before the diagonal. -/
private theorem transition_mem_of_lt (hG : IsTransition (algebraMap A K a) m G)
    (h0 : algebraMap A K a ≠ 0) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    (hn : b + t = k + 1) {s : ℕ} (hlt : s < min b (m - t)) : G b t s ∈ 𝔪 := by
  rw [hG.left b t s k hn (by omega) (by omega)]
  refine add_mem ?_ ?_
  · split_ifs with h
    · simp
    · exact mul_mem_of_sub_ite_mem ha
        ((self h0 _).mul ((self h0 _).one_sub ha (by omega))) (by omega)
        (ih b (t - 1) s (by omega) (by omega))
  · split_ifs with h
    · simp
    · exact mul_mem_of_sub_ite_mem ha (self h0 _) (by omega) (ih (b - 1) t s (by omega) (by omega))

/-- The diagonal coefficient in total degree at most `m`. -/
private theorem transition_diag_sub_one_mem (hG : IsTransition (algebraMap A K a) m G)
    (h0 : algebraMap A K a ≠ 0) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    (hn : b + t = k + 1) (hkm : k < m) : G b t b - 1 ∈ 𝔪 := by
  rcases b with _ | b
  · have h := ih 0 (t - 1) 0 (by omega) (by omega)
    have hu : HasLeadingZPow a 0 (1 - algebraMap A K a ^ (2 * ((m : ℤ) - t + 1))) :=
      (self h0 _).one_sub ha (by omega)
    rw [hG.left 0 t 0 k hn (by omega) (by omega), ite_eq_right (by omega : t ≠ 0)]
    simpa using mul_sub_ite_mem hu h
  · have hu : HasLeadingZPow a 0 (1 - algebraMap A K a ^ (2 * ((m : ℤ) - b))) :=
      (self h0 _).one_sub ha (by omega)
    have h := hG.right (b + 1) t b k hn (by omega) (by omega)
    have h1 := ih b t b (by omega) (by omega)
    have h2 := (self h0 ((m : ℤ) - k)).mul_mem_coeSubmodule (by omega)
      (transition_mem_of_lt hG h0 ha ih hn (s := b) (by omega))
    have h3 := sub_mem h1 h2
    rw [ite_eq_left (by omega), sub_right_comm] at h3
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one, sub_self, zpow_zero, one_mul] at h
    rw [← h] at h3
    simpa using sub_ite_mem_of_mul (P := True) hu (by simpa using h3)

/-- The coefficients from the diagonal on, in total degree at most `m`. -/
private theorem transition_add_sub_mem (hG : IsTransition (algebraMap A K a) m G)
    (h0 : algebraMap A K a ≠ 0) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    (hn : b + t = k + 1) (hkm : k < m) (j : ℕ) (hj : b + j ≤ k + 1) :
    G b t (b + j) - (if j = 0 then 1 else 0) ∈ 𝔪 := by
  induction j with
  | zero => simpa using transition_diag_sub_one_mem hG h0 ha ih hn hkm
  | succ j ihj =>
    have hu : HasLeadingZPow a 0 (1 - algebraMap A K a ^ (2 * ((m : ℤ) - (b + j : ℕ)))) :=
      (self h0 _).one_sub ha (by omega)
    refine sub_ite_mem_of_mul hu ?_
    rw [ite_eq_right j.succ_ne_zero, sub_zero, ← add_assoc,
      hG.right b t (b + j) k hn (by omega) (by omega)]
    refine sub_mem ?_ (mul_mem_of_sub_ite_mem ha (self h0 _) (by omega) (ihj (by omega)))
    split_ifs with hb
    · simp
    · exact mul_mem_of_sub_ite_mem ha (self h0 _) (by omega)
        (ih (b - 1) t (b + j) (by omega) (by omega))

/-- For `p ≠ 0`, in total degree above `m`, the coefficient `s ≤ m` in terms of the total degree
below and of the coefficient `s + 1`. -/
private theorem transition_eq_sub (hG : IsTransition p m G) (h0 : p ≠ 0) (ht : t ≤ m)
    (hn : b + t = k + 1) (hkm : m ≤ k) {s : ℕ} (hsm : s ≤ m) :
    G b t s = p ^ ((s : ℤ) - (m - t : ℕ)) * G (b - 1) t s -
      p ^ ((k : ℤ) - m) * ((1 - p ^ (2 * ((m : ℤ) - s))) * G b t (s + 1)) := by
  have h := hG.right b t s k hn (by omega) hsm
  rw [ite_eq_right (by omega : b ≠ 0)] at h
  have e1 : p ^ ((k : ℤ) - m) * p ^ ((s : ℤ) + 1 - b) = p ^ ((s : ℤ) - (m - t : ℕ)) := by
    rw [← zpow_add₀ h0]; congr 1; omega
  have e2 : p ^ ((k : ℤ) - m) * p ^ ((m : ℤ) - k) = 1 := by
    rw [← zpow_add₀ h0]; simp
  rw [h, ← e1]
  linear_combination -(G b t s) * e2

/-- The step from the coefficient `s + 1` to the coefficient `s ≥ m - t` in total degree above
`m`. -/
private theorem transition_sub_mem_of_succ (hG : IsTransition (algebraMap A K a) m G)
    (h0 : algebraMap A K a ≠ 0) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    (ht : t ≤ m) (hn : b + t = k + 1) (hkm : m ≤ k) {s : ℕ} (hsm : s ≤ m)
    (hle : m - t ≤ s)
    (hs : (1 - algebraMap A K a ^ (2 * ((m : ℤ) - s))) * G b t (s + 1) ∈ 𝔪) :
    G b t s - (if s = m - t then 1 else 0) ∈ 𝔪 := by
  have h1 := ih (b - 1) t s ht (by omega)
  rw [show min (b - 1) (m - t) = m - t by omega] at h1
  rw [transition_eq_sub hG h0 ht hn hkm hsm, sub_right_comm]
  refine sub_mem ?_ ((self h0 _).mul_mem_coeSubmodule (by omega) hs)
  rcases hle.eq_or_lt with h | h
  · simpa [← h] using h1
  · rw [ite_eq_right h.ne', sub_zero]
    exact mul_mem_of_sub_ite_mem ha (self h0 _) (by omega) h1

/-- The coefficients from the diagonal on, in total degree above `m`. -/
private theorem transition_sub_mem_of_le (hG : IsTransition (algebraMap A K a) m G)
    (h0 : algebraMap A K a ≠ 0) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    (ht : t ≤ m) (hn : b + t = k + 1) (hkm : m ≤ k) {s : ℕ} (hsm : s ≤ m)
    (hle : m - t ≤ s) :
    G b t s - (if s = m - t then 1 else 0) ∈ 𝔪 := by
  induction hsm using Nat.decreasingInduction with
  | self => exact transition_sub_mem_of_succ hG h0 ha ih ht hn hkm le_rfl hle (by simp)
  | of_succ s hs ihs =>
    have h5 := ihs (by omega)
    rw [ite_eq_right (by omega), sub_zero] at h5
    exact transition_sub_mem_of_succ hG h0 ha ih ht hn hkm (by omega) hle
      (((self h0 _).one_sub ha (by omega)).mul_mem_coeSubmodule le_rfl h5)

end Recursion

/-- For `p ≠ 0`, **the recursion for the transition coefficients** determines them modulo the
maximal ideal, for `t ≤ m`:
`G b t s ≡ δ_(s, min(b, m - t))`. -/
private theorem IsTransition.sub_mem {m : ℕ} {G : ℕ → ℕ → ℕ → K}
    (hG : IsTransition (algebraMap A K a) m G) (h0 : algebraMap A K a ≠ 0)
    (ha : a ∈ IsLocalRing.maximalIdeal A) (b t s : ℕ) (ht : t ≤ m) :
    G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪 := by
  obtain ⟨n, hn⟩ : ∃ n, b + t = n := ⟨_, rfl⟩
  induction n generalizing b t s with
  | zero =>
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ t = 0 := by omega
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [hG.one]
    · rw [hG.eq_zero_of_lt 0 0 s (by omega)]
      simp [hs.ne']
  | succ k ih =>
    rcases lt_or_ge m s with hs | hsm
    · rw [hG.eq_zero_of_weight_lt b t s hs, ite_eq_right (by omega), sub_zero]
      exact zero_mem _
    rcases lt_or_ge (k + 1) s with hs | hsk
    · rw [hG.eq_zero_of_lt b t s (by omega), ite_eq_right (by omega), sub_zero]
      exact zero_mem _
    rcases lt_or_ge s (min b (m - t)) with h | h
    · rw [ite_eq_right h.ne, sub_zero]
      exact transition_mem_of_lt hG h0 ha ih hn h
    rcases lt_or_ge k m with hkm | hkm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ s by omega)
      rw [show min b (m - t) = b by omega]
      simpa using transition_add_sub_mem hG h0 ha ih hn hkm j hsk
    · rw [show min b (m - t) = m - t by omega] at h ⊢
      exact transition_sub_mem_of_le hG h0 ha ih ht hn hkm hsm h

end Transition

/-! ### Coordinates -/

section Coordinates

variable {M : TwoSidedBoson p V} {m : ℕ} {c : V}
open Finset

/-- `g` lists the coordinates of `x` in the vectors `M.stringVec c n s`, `s ≤ min n m`, and is `0`
for `s > min n m`. If `[m]!` and `[n]!` are not `0` and `c` is a nonzero primitive vector of weight
`m`, there is at most one such `g` (`TauCeti.TwoSidedBoson.IsCoord.unique`). -/
structure IsCoord (M : TwoSidedBoson p V) (m : ℕ) (c : V) (n : ℕ) (g : ℕ → K) (x : V) : Prop where
  eq_zero_of_lt : ∀ s, n < s → g s = 0
  eq_zero_of_weight_lt : ∀ s, m < s → g s = 0
  eq_sum : x = ∑ s ∈ range (m + 1), g s • M.stringVec c n s

namespace IsCoord

variable {n : ℕ} {f g : ℕ → K} {x y : V}

/-- A vector with coordinates is in the span of the vectors `M.stringVec c n s`, `s ≤ m`. -/
theorem mem_span (hg : IsCoord M m c n g x) :
    x ∈ Submodule.span K (M.stringVec c n '' (range (m + 1) : Set ℕ)) :=
  (Submodule.mem_span_image_finset_iff_exists_fun' K).2 ⟨g, hg.eq_sum.symm⟩

variable (M m c n) in
/-- The vector `0` has the coordinates `0`. -/
@[simp]
theorem zero : IsCoord M m c n 0 0 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, by simp⟩

/-- Coordinates add. -/
theorem add (hf : IsCoord M m c n f x) (hg : IsCoord M m c n g y) :
    IsCoord M m c n (f + g) (x + y) where
  eq_zero_of_lt s hs := by rw [Pi.add_apply, hf.eq_zero_of_lt s hs, hg.eq_zero_of_lt s hs, add_zero]
  eq_zero_of_weight_lt s hs := by
    rw [Pi.add_apply, hf.eq_zero_of_weight_lt s hs, hg.eq_zero_of_weight_lt s hs, add_zero]
  eq_sum := by simp only [Pi.add_apply, add_smul, sum_add_distrib, ← hf.eq_sum, ← hg.eq_sum]

/-- Coordinates are compatible with scalars. -/
theorem smul (a : K) (hg : IsCoord M m c n g x) : IsCoord M m c n (a • g) (a • x) where
  eq_zero_of_lt s hs := by rw [Pi.smul_apply, hg.eq_zero_of_lt s hs, smul_zero]
  eq_zero_of_weight_lt s hs := by rw [Pi.smul_apply, hg.eq_zero_of_weight_lt s hs, smul_zero]
  eq_sum := by simp only [Pi.smul_apply, smul_assoc, ← smul_sum, ← hg.eq_sum]

end IsCoord

/-- For `s ≤ min n m`, the vector `M.stringVec c n s` has the coordinate `1` at `s` and `0`
elsewhere. -/
@[simp]
theorem isCoord_stringVec (M : TwoSidedBoson p V) (c : V) {n s : ℕ} (hsn : s ≤ n) (hsm : s ≤ m) :
    IsCoord M m c n (Pi.single s 1) (M.stringVec c n s) where
  eq_zero_of_lt r hr := Pi.single_eq_of_ne (by omega) 1
  eq_zero_of_weight_lt r hr := Pi.single_eq_of_ne (by omega) 1
  eq_sum := by
    rw [sum_eq_single s (fun r _ hr => by rw [Pi.single_eq_of_ne hr, zero_smul])
      (fun h => absurd (mem_range.2 (by omega)) h), Pi.single_eq_same, one_smul]

/-- A vector has coordinates exactly when it is in the span of the vectors `M.stringVec c n s`,
`s ≤ m`. -/
theorem exists_isCoord_iff_mem_span {n : ℕ} {x : V} :
    (∃ g, IsCoord M m c n g x) ↔
      x ∈ Submodule.span K (M.stringVec c n '' (range (m + 1) : Set ℕ)) := by
  refine ⟨fun ⟨g, hg⟩ => hg.mem_span, fun hx => ?_⟩
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).1 hx
  refine ⟨fun s => if s ≤ n ∧ s ≤ m then g s else 0, fun s hs => ite_eq_right (by omega),
    fun s hs => ite_eq_right (by omega), sum_congr rfl fun s hs => ?_⟩
  have hsm : s ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hs)
  by_cases h : s ≤ n
  · rw [ite_eq_left ⟨h, hsm⟩]
  · rw [stringVec_of_lt (by omega), smul_zero, smul_zero]

private theorem mulLeft_mem_span {n : ℕ} (hn : quantumFactorial p (n + 1) ≠ 0) {x : V}
    (hx : x ∈ Submodule.span K (M.stringVec c n '' (range (m + 1) : Set ℕ))) :
    M.mulLeft x ∈ Submodule.span K (M.stringVec c (n + 1) '' (range (m + 1) : Set ℕ)) := by
  refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem hx)
  rintro _ ⟨s, hs, rfl⟩
  rcases le_or_gt s n with h | h
  · rw [mulLeft_stringVec hn h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  · rw [stringVec_of_lt h, map_zero]
    exact zero_mem _

private theorem mulRight_mem_span (hS : M.scale c = p ^ (m : ℤ) • c)
    (hm : M.adString c (m + 1) = 0) {n : ℕ}
    (hn : quantumFactorial p (n + 1) ≠ 0) {x : V}
    (hx : x ∈ Submodule.span K (M.stringVec c n '' (range (m + 1) : Set ℕ))) :
    M.mulRight x ∈ Submodule.span K (M.stringVec c (n + 1) '' (range (m + 1) : Set ℕ)) := by
  refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem hx)
  rintro _ ⟨s, hs, rfl⟩
  rcases le_or_gt s n with h | h
  · rw [mulRight_stringVec hn hS h]
    refine add_mem (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩))
    rcases (by simpa [Nat.lt_succ_iff] using hs : s ≤ m).eq_or_lt with rfl | hlt
    · rw [stringVec_of_le (by omega), hm, map_zero]
      exact zero_mem _
    · exact Submodule.subset_span ⟨s + 1, by simpa using hlt, rfl⟩
  · rw [stringVec_of_lt h, map_zero]
    exact zero_mem _

/-- If `c` has weight `m`, `κ_(m+1) = 0` and `[b + t]! ≠ 0`, the right string `r^(b) κ*_t` is in
the span of the left strings `l^(b+t-s) κ_s` of the same degree. -/
theorem flip_dividedLeft_adString_mem_span (hS : M.scale c = p ^ (m : ℤ) • c)
    (hm : M.adString c (m + 1) = 0) {b t : ℕ}
    (hn : quantumFactorial p (b + t) ≠ 0) :
    M.flip.dividedLeft b (M.flip.adString c t) ∈
      Submodule.span K (M.stringVec c (b + t) '' (range (m + 1) : Set ℕ)) := by
  induction b with
  | zero =>
    simp only [dividedLeft_zero, zero_add] at hn ⊢
    induction t with
    | zero =>
      exact Submodule.subset_span ⟨0, by simp, by simp [stringVec_of_le]⟩
    | succ t ih =>
      have ih := ih (quantumFactorial_ne_zero_of_le t.le_succ hn)
      rw [adString_succ, flip_mulRight, flip_mulLeft]
      refine Submodule.smul_mem _ _ (sub_mem (mulLeft_mem_span hn ih) ?_)
      rw [scale_adString (M.flip_scale ▸ hS), map_smul]
      exact Submodule.smul_mem _ _ (mulRight_mem_span hS hm hn ih)
  | succ b ih =>
    rw [add_right_comm] at hn ⊢
    rw [dividedLeft_succ, flip_mulLeft]
    exact Submodule.smul_mem _ _ (mulRight_mem_span hS hm hn
      (ih (quantumFactorial_ne_zero_of_le (b + t).le_succ hn)))

variable (hc : M.IsPrimitive m c)
include hc

private theorem coord_eq (hm : quantumFactorial p m ≠ 0) {n : ℕ} (hn : quantumFactorial p n ≠ 0)
    (hc0 : c ≠ 0) {f g : ℕ → K}
    (h : ∑ s ∈ range (m + 1), f s • M.stringVec c n s =
      ∑ s ∈ range (m + 1), g s • M.stringVec c n s) {s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    f s = g s := by
  rw [← sub_eq_zero, ← sum_sub_distrib] at h
  simp only [← sub_smul] at h
  exact sub_eq_zero.1 (eq_zero_of_sum_stringVec_eq_zero hc hm hn hc0 h hsm hsn)

/-- If `[m]!` and `[n]!` are not `0` and `c` is a nonzero primitive vector of weight `m`, a vector
has at most one list of coordinates. -/
theorem IsCoord.unique (hm : quantumFactorial p m ≠ 0) {n : ℕ} (hn : quantumFactorial p n ≠ 0)
    (hc0 : c ≠ 0) {f g : ℕ → K} {x : V} (hf : IsCoord M m c n f x) (hg : IsCoord M m c n g x) :
    f = g := by
  funext s
  rcases lt_or_ge n s with h | hsn
  · rw [hf.eq_zero_of_lt s h, hg.eq_zero_of_lt s h]
  rcases lt_or_ge m s with h | hsm
  · rw [hf.eq_zero_of_weight_lt s h, hg.eq_zero_of_weight_lt s h]
  exact coord_eq hc hm hn hc0 (hf.eq_sum.symm.trans hg.eq_sum) hsm hsn

/-- If `c` is a primitive vector of weight `m ≥ 0` with `κ_(m+1) = 0`, then also `κ*_(m+1) = 0`.
This holds for every `p`: if `[m + 1]! = 0`, both vectors are `0` by definition. -/
theorem flip_adString_eq_zero (hm : M.adString c (m + 1) = 0) :
    M.flip.adString c (m + 1) = 0 := by
  by_cases hf : quantumFactorial p (m + 1) = 0
  · rw [adString_def, quantumDividedPower_eq_zero_of_quantumFactorial_eq_zero hf,
      LinearMap.zero_apply]
  by_cases hc0 : c = 0
  · rw [hc0, adString_zero_left]
  have hmem := flip_dividedLeft_adString_mem_span hc.scale_eq hm (b := 0) (t := m + 1)
    (by rwa [zero_add])
  rw [dividedLeft_zero, zero_add] at hmem
  obtain ⟨g, hg⟩ := exists_isCoord_iff_mem_span.2 hmem
  have h : M.removeLeft (M.flip.adString c (m + 1)) = 0 := by
    rw [← flip_removeRight]
    exact hc.flip.adString_succ.removeRight_eq_zero
  rw [hg.eq_sum] at h ⊢
  simp only [map_sum, map_smul, removeLeft_stringVec_succ hf hc.removeLeft_eq_zero, smul_smul] at h
  have hf' := quantumFactorial_ne_zero_of_le m.le_succ hf
  refine sum_eq_zero fun s hs => ?_
  have hs' : s ≤ m := by simpa [Nat.lt_succ_iff] using hs
  rw [(mul_eq_zero.1 (eq_zero_of_sum_stringVec_eq_zero hc hf' hf' hc0 h hs' hs')).resolve_right
    (zpow_ne_zero _ (ne_zero_of_quantumFactorial_ne_zero m.succ_ne_zero hf)), zero_smul]

omit hc

/-- The operator `R` on a right string of degree `b + t`, if `[b + t]! ≠ 0`. -/
private theorem removeRight_flip_dividedLeft_adString (hR : M.removeRight c = 0) {b t : ℕ}
    (hn : quantumFactorial p (b + t) ≠ 0) :
    M.removeRight (M.flip.dividedLeft b (M.flip.adString c t)) =
      p ^ (1 - b : ℤ) •
        if b = 0 then 0 else M.flip.dividedLeft (b - 1) (M.flip.adString c t) := by
  rw [← flip_removeLeft] at hR ⊢
  rcases b with _ | b
  · simpa using removeLeft_adString hR t
  · rw [Nat.add_right_comm] at hn
    have h := removeLeft_stringVec_succ hn hR t
    rw [stringVec_add_self b t, Nat.add_right_comm, stringVec_add_self (b + 1) t] at h
    rw [ite_eq_right b.succ_ne_zero, Nat.add_sub_cancel]
    refine h.trans ?_
    congr 2; push_cast; ring

/-- The operator `L` on a right string of degree `b + t`, if `[b + t]! ≠ 0`. -/
private theorem removeLeft_flip_dividedLeft_adString (hL : M.removeLeft c = 0)
    (hS : M.scale c = p ^ (m : ℤ) • c) {b t : ℕ} (hn : quantumFactorial p (b + t) ≠ 0) :
    M.removeLeft (M.flip.dividedLeft b (M.flip.adString c t)) =
      (p ^ (1 - t : ℤ) * (1 - p ^ (2 * ((m : ℤ) - t + 1)))) •
          (if t = 0 then 0 else M.flip.dividedLeft b (M.flip.adString c (t - 1))) +
        p ^ ((m : ℤ) - 2 * t + 1 - b) •
          if b = 0 then 0 else M.flip.dividedLeft (b - 1) (M.flip.adString c t) := by
  rw [← flip_removeRight] at hL ⊢
  rw [← flip_scale] at hS
  rcases t with _ | t
  · rcases b with _ | b
    · simpa using hL
    · have h := removeRight_stringVec_zero hn hL hS
      rw [stringVec_of_le b.zero_le, stringVec_of_le (b + 1).zero_le] at h
      refine h.trans ?_
      rw [ite_eq_left rfl, smul_zero, zero_add, ite_eq_right b.succ_ne_zero]
      congr 2; push_cast; ring
  · have h := removeRight_stringVec_succ (k := b + t) hn hL hS t
    rw [stringVec_add_self b t, Nat.add_assoc, stringVec_add_self b (t + 1)] at h
    refine h.trans ?_
    rw [ite_eq_right t.succ_ne_zero, Nat.add_sub_cancel]
    congr 1
    · congr 3
      · push_cast; ring
      · congr 2; push_cast; ring
    · rcases b with _ | b
      · rw [stringVec_of_lt (by omega), ite_eq_left rfl, smul_zero, smul_zero]
      · rw [Nat.succ_add_eq_add_succ, stringVec_add_self b (t + 1), ite_eq_right b.succ_ne_zero,
          Nat.add_sub_cancel]
        congr 2; push_cast; ring

end Coordinates

/-! ### The theorem -/

section Main

open Finset

variable {M : TwoSidedBoson p V} {m : ℕ} {c : V}

section Recursion

variable (hc : M.IsPrimitive m c) (hm : quantumFactorial p m ≠ 0) (hc0 : c ≠ 0)
  {G : ℕ → ℕ → ℕ → K}
  (hG : ∀ b t, IsCoord M m c (b + t) (G b t) (M.flip.dividedLeft b (M.flip.adString c t)))
  {b t s k : ℕ} (hk : b + t = k + 1) (hn : quantumFactorial p (k + 1) ≠ 0) (hs : s ≤ k)
  (hsm : s ≤ m)

include hG hk in
private theorem isCoord_pred_left :
    IsCoord M m c k (if b = 0 then 0 else G (b - 1) t)
      (if b = 0 then 0 else M.flip.dividedLeft (b - 1) (M.flip.adString c t)) := by
  split_ifs with h
  · exact .zero M m c k
  · have := hG (b - 1) t
    rwa [show b - 1 + t = k by omega] at this

include hG hk in
private theorem isCoord_pred_right :
    IsCoord M m c k (if t = 0 then 0 else G b (t - 1))
      (if t = 0 then 0 else M.flip.dividedLeft b (M.flip.adString c (t - 1))) := by
  split_ifs with h
  · exact .zero M m c k
  · have := hG b (t - 1)
    rwa [show b + (t - 1) = k by omega] at this

include hc hm hc0 hG hk hn hs hsm

/-- The recursion for the coordinates that comes from the left removal operator. -/
private theorem isCoord_left : G b t s = p ^ ((b : ℤ) - s) * (1 - p ^ (2 * ((m : ℤ) - t + 1))) *
      (if t = 0 then 0 else G b (t - 1) s) +
    p ^ ((m : ℤ) - t - s) * (if b = 0 then 0 else G (b - 1) t s) := by
  have h0 := ne_zero_of_quantumFactorial_ne_zero k.succ_ne_zero hn
  have h := removeLeft_flip_dividedLeft_adString hc.removeLeft_eq_zero hc.scale_eq (hk ▸ hn)
  rw [(hG b t).eq_sum, hk] at h
  simp only [map_sum, map_smul, removeLeft_stringVec_succ hn hc.removeLeft_eq_zero, smul_smul] at h
  have h2 := coord_eq hc hm (quantumFactorial_ne_zero_of_le k.le_succ hn) hc0
    (f := fun s => G b t s * p ^ ((s : ℤ) - k)) (h.trans
      (((isCoord_pred_right hG hk).smul _).add ((isCoord_pred_left hG hk).smul _)).eq_sum) hsm hs
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_apply, Pi.zero_apply] at h2
  have h3 : G b t s = p ^ ((k : ℤ) - s) * (G b t s * p ^ ((s : ℤ) - k)) := by
    rw [mul_left_comm, ← zpow_add₀ h0]; simp
  rw [h3, h2, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add₀ h0,
    ← zpow_add₀ h0, show (k : ℤ) - s + (1 - t) = b - s by omega,
    show (k : ℤ) - s + (m - 2 * t + 1 - b) = m - t - s by omega]

/-- The recursion for the coordinates that comes from the right removal operator. -/
private theorem isCoord_right : (1 - p ^ (2 * ((m : ℤ) - s))) * G b t (s + 1) =
    p ^ ((s : ℤ) + 1 - b) * (if b = 0 then 0 else G (b - 1) t s) -
      p ^ ((m : ℤ) - k) * G b t s := by
  have h0 := ne_zero_of_quantumFactorial_ne_zero k.succ_ne_zero hn
  have h := removeRight_flip_dividedLeft_adString hc.removeRight_eq_zero (hk ▸ hn)
  rw [(hG b t).eq_sum, hk, sum_range_succ'] at h
  simp only [map_add, map_sum, map_smul,
    removeRight_stringVec_succ hn hc.removeRight_eq_zero hc.scale_eq,
    removeRight_stringVec_zero hn hc.removeRight_eq_zero hc.scale_eq, smul_add, smul_smul,
    sum_add_distrib] at h
  have h2 := coord_eq hc hm (quantumFactorial_ne_zero_of_le k.le_succ hn) hc0
    (f := fun s => G b t (s + 1) * (p ^ (-s : ℤ) * (1 - p ^ (2 * ((m : ℤ) - s)))) +
      G b t s * p ^ ((m : ℤ) - s - k))
    (Eq.trans ?_ (h.trans ((isCoord_pred_left hG hk).smul _).eq_sum)) hsm hs
  · simp only [Pi.smul_apply, smul_eq_mul, ite_apply, Pi.zero_apply] at h2
    have e1 : p ^ (s : ℤ) * p ^ (-s : ℤ) = 1 := by rw [← zpow_add₀ h0]; simp
    have e2 : p ^ (s : ℤ) * p ^ ((m : ℤ) - s - k) = p ^ ((m : ℤ) - k) := by
      rw [← zpow_add₀ h0]; congr 1; ring
    have e3 : p ^ (s : ℤ) * p ^ (1 - b : ℤ) = p ^ ((s : ℤ) + 1 - b) := by
      rw [← zpow_add₀ h0]; congr 1; ring
    rw [← e2, ← e3]
    linear_combination (p ^ (s : ℤ)) * h2 - (G b t (s + 1) * (1 - p ^ (2 * ((m : ℤ) - s)))) * e1
  · simp only [add_smul, sum_add_distrib]
    rw [sum_range_succ (fun s => (G b t (s + 1) * _) • _),
      (hG b t).eq_zero_of_weight_lt (m + 1) (by omega), zero_mul, zero_smul, add_zero,
      sum_range_succ' (fun s => (G b t s * _) • _), add_assoc]
    simp

end Recursion

/-- For `p = 0` the divided powers `l^(n)`, `r^(n)` and the vectors `κ_n`, `κ*_n` vanish for
`n > 0`, so that both families consist of `c` in degree `0` and of zero vectors in positive
degree. -/
private theorem flip_dividedLeft_adString_eq_stringVec_of_eq_zero (h0 : p = 0) (b t : ℕ) :
    M.flip.dividedLeft b (M.flip.adString c t) =
      M.stringVec c (b + t) (min b (m - t)) := by
  subst h0
  have hd (N : TwoSidedBoson (0 : K) V) {n : ℕ} (hn : n ≠ 0) (x : V) : N.dividedLeft n x = 0 := by
    rw [N.dividedLeft_def, quantumDividedPower_zero_left_of_ne_zero _ hn, LinearMap.zero_apply]
  have hk (N : TwoSidedBoson (0 : K) V) {n : ℕ} (hn : n ≠ 0) : N.adString c n = 0 := by
    rw [N.adString_def, quantumDividedPower_zero_left_of_ne_zero _ hn, LinearMap.zero_apply]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp [stringVec_of_le]
    · rw [hk _ ht0.ne', map_zero, stringVec_of_le (by omega), hd _ (by omega)]
  · rw [hd _ hb.ne']
    rcases Nat.eq_zero_or_pos (min b (m - t)) with h | h
    · rw [h, stringVec_of_le (Nat.zero_le _), hd _ (by omega)]
    · rw [stringVec_of_le (by omega), hk _ h.ne', map_zero]

variable (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K]

/-- **The left and right strings of a primitive vector agree modulo the maximal ideal.** Let
`p` be the image of an element of the maximal ideal of the local ring `A`, let `c` be primitive
of weight `m ≥ 0` with `κ_(m+1) = 0`, and let `t ≤ m`. Then `r^(b) κ*_t` has coordinates in the left
strings `l^(b+t-s) κ_s` that are congruent to `1` for `s = min b (m - t)` and to `0` otherwise,
modulo the image of the maximal ideal. If `p ≠ 0` and `c ≠ 0`, then `p` is generic, and these are
the only coordinates (`TauCeti.TwoSidedBoson.IsCoord.unique`). -/
theorem exists_isCoord_sub_mem_coeSubmodule
    (hpA : p ∈ IsLocalization.coeSubmodule K (IsLocalRing.maximalIdeal A))
    (hc : M.IsPrimitive m c) (hm : M.adString c (m + 1) = 0) (b : ℕ) {t : ℕ} (ht : t ≤ m) :
    ∃ g : ℕ → K, IsCoord M m c (b + t) g (M.flip.dividedLeft b (M.flip.adString c t)) ∧
      ∀ s, g s - (if s = min b (m - t) then 1 else 0) ∈
        IsLocalization.coeSubmodule K (IsLocalRing.maximalIdeal A) := by
  have hsingle (h : M.flip.dividedLeft b (M.flip.adString c t) =
      M.stringVec c (b + t) (min b (m - t))) :
      ∃ g : ℕ → K, IsCoord M m c (b + t) g (M.flip.dividedLeft b (M.flip.adString c t)) ∧
        ∀ s, g s - (if s = min b (m - t) then 1 else 0) ∈
          IsLocalization.coeSubmodule K (IsLocalRing.maximalIdeal A) :=
    ⟨Pi.single (min b (m - t)) 1, h ▸ isCoord_stringVec M c (by omega) (by omega),
      fun s => by simp [Pi.single_apply]⟩
  by_cases hc0 : c = 0
  · exact hsingle (by simp [hc0])
  by_cases h0 : p = 0
  · exact hsingle (flip_dividedLeft_adString_eq_stringVec_of_eq_zero h0 b t)
  obtain ⟨a, ha, rfl⟩ := (IsLocalization.mem_coeSubmodule K _).1 hpA
  have hp := isGenericQuantumParameter_map_of_mem_maximalIdeal h0 ha
  choose G hG using fun b t => exists_isCoord_iff_mem_span.2
    (flip_dividedLeft_adString_mem_span hc.scale_eq hm (quantumFactorial_ne_zero hp (b + t)))
  refine ⟨G b t, hG b t, fun s => IsTransition.sub_mem ⟨?_, ?_, ?_, ?_, ?_⟩ h0 ha b t s ht⟩
  · have h := (hG 0 0).unique hc (quantumFactorial_ne_zero hp m) (n := 0) (by simp) hc0
      (by simpa [stringVec_of_le] using isCoord_stringVec M c (n := 0) le_rfl m.zero_le)
    rw [h, Pi.single_eq_same]
  · exact fun b t => (hG b t).eq_zero_of_lt
  · exact fun b t => (hG b t).eq_zero_of_weight_lt
  · exact fun b t s k hk hs hsm => isCoord_left hc (quantumFactorial_ne_zero hp m) hc0 hG hk
      (quantumFactorial_ne_zero hp _) hs hsm
  · exact fun b t s k hk hs hsm => isCoord_right hc (quantumFactorial_ne_zero hp m) hc0 hG hk
      (quantumFactorial_ne_zero hp _) hs hsm

end Main

end TwoSidedBoson

end TauCeti
