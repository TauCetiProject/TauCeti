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
# The two string bases of a primitive vector agree modulo the maximal ideal

Let `M` be a `TauCeti.TwoSidedBoson` with parameter `p` on a `K`-vector space `V`, and let `c` be a
primitive vector of weight `m ≥ 0` with `κ_(m+1) = 0`. The vectors `l^(n-s) κ_s` for `s ≤ min n m`
are the *left strings* of `c` in degree `n`. Exchanging the two sides gives the *right strings*
`r^(n-t) κ*_t`. Let `A` be a local ring mapping to `K` such that `p` is the image of an element of
the maximal ideal. This file shows that every right string `r^(b) κ*_t` with `t ≤ m` is a linear
combination of the left strings of the same degree with coefficients in the image of `A`, and that
modulo the image of the maximal ideal the coefficient of the left string with `s = min b (m - t)` is
`1` and all others are `0`.

The coordinates satisfy two recursions, obtained by applying the two removal operators, and these
determine them modulo the maximal ideal by induction on the degree. No bilinear form is used, and
the proof is uniform in `m`.

On Lusztig's half algebra this is the rank-one step of a construction of the crystal basis. It takes
the place of the rank-one computation with tensor products in Kashiwara's argument.

## Main definitions

* `TauCeti.TwoSidedBoson.IsCoord`: a function lists the coordinates of a vector in the left strings.

## Main results

* `TauCeti.TwoSidedBoson.linearIndepOn_stringVec`: for generic `p` and `c ≠ 0`, the left strings of
  one degree are linearly independent.
* `TauCeti.TwoSidedBoson.flip_adString_eq_zero`: for generic `p`, `κ_(m+1) = 0` implies
  `κ*_(m+1) = 0`.
* `TauCeti.TwoSidedBoson.exists_isCoord_sub_mem_coeSubmodule`: the comparison of the two families.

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
    exact (hu.mul hx).mem_coeSubmodule ha (by simpa using hd)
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
    (ht : t ≤ m) (hn : b + t = k + 1) {s : ℕ} (hs : s ≤ k)
    (hlt : s < min b (m - t)) : G b t s ∈ 𝔪 := by
  rw [hG.left b t s k hn hs (by omega)]
  refine add_mem ?_ ?_
  · split_ifs with h
    · simp
    · exact mul_mem_of_sub_ite_mem ha
        ((self h0 _).mul ((self h0 _).one_sub ha (by omega))) (by omega)
        (ih b (t - 1) s (by omega) (by omega))
  · split_ifs with h
    · simp
    · exact mul_mem_of_sub_ite_mem ha (self h0 _) (by omega) (ih (b - 1) t s ht (by omega))

/-- The diagonal coefficient in total degree at most `m`. -/
private theorem transition_diag_sub_one_mem (hG : IsTransition (algebraMap A K a) m G)
    (h0 : algebraMap A K a ≠ 0) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    (ht : t ≤ m) (hn : b + t = k + 1) (hkm : k < m) : G b t b - 1 ∈ 𝔪 := by
  rcases b with _ | b
  · have h := ih 0 (t - 1) 0 (by omega) (by omega)
    have hu : HasLeadingZPow a 0 (1 - algebraMap A K a ^ (2 * ((m : ℤ) - t + 1))) :=
      (self h0 _).one_sub ha (by omega)
    rw [hG.left 0 t 0 k hn (by omega) (by omega), ite_eq_right (by omega : t ≠ 0)]
    simpa using mul_sub_ite_mem hu h
  · have hu : HasLeadingZPow a 0 (1 - algebraMap A K a ^ (2 * ((m : ℤ) - b))) :=
      (self h0 _).one_sub ha (by omega)
    have h := hG.right (b + 1) t b k hn (by omega) (by omega)
    have h1 := ih b t b ht (by omega)
    have h2 := (self h0 ((m : ℤ) - k)).mul_mem_coeSubmodule (by omega)
      (transition_mem_of_lt hG h0 ha ih ht hn (s := b) (by omega) (by omega))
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
    (ht : t ≤ m) (hn : b + t = k + 1) (hkm : k < m) (j : ℕ)
    (h1 : b + j ≤ k + 1) (h2 : b + j ≤ m) : G b t (b + j) - (if j = 0 then 1 else 0) ∈ 𝔪 := by
  induction j with
  | zero => simpa using transition_diag_sub_one_mem hG h0 ha ih ht hn hkm
  | succ j ihj =>
    have hu : HasLeadingZPow a 0 (1 - algebraMap A K a ^ (2 * ((m : ℤ) - (b + j : ℕ)))) :=
      (self h0 _).one_sub ha (by omega)
    refine sub_ite_mem_of_mul hu ?_
    rw [ite_eq_right j.succ_ne_zero, sub_zero, ← add_assoc,
      hG.right b t (b + j) k hn (by omega) (by omega)]
    refine sub_mem ?_
      (mul_mem_of_sub_ite_mem ha (self h0 _) (by omega) (ihj (by omega) (by omega)))
    split_ifs with hb
    · simp
    · exact mul_mem_of_sub_ite_mem ha (self h0 _) (by omega) (ih (b - 1) t (b + j) ht (by omega))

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

/-- **The recursion for the transition coefficients** determines them modulo the maximal ideal:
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
      exact transition_mem_of_lt hG h0 ha ih ht hn (by omega) h
    rcases lt_or_ge k m with hkm | hkm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ s by omega)
      rw [show min b (m - t) = b by omega]
      simpa using transition_add_sub_mem hG h0 ha ih ht hn hkm j hsk hsm
    · rw [show min b (m - t) = m - t by omega] at h ⊢
      exact transition_sub_mem_of_le hG h0 ha ih ht hn hkm hsm h

end Transition

/-! ### Coordinates -/

section Coordinates

variable {M : TwoSidedBoson p V} {m : ℕ} {c : V}
open Finset

/-- `g` lists the coordinates of `x` in the vectors `M.stringVec c n s`, `s ≤ min n m`, and is `0`
for `s > min n m`. If `p` is generic and `c` is a nonzero primitive vector of weight `m`, there is
at most one such `g` (`TauCeti.TwoSidedBoson.IsCoord.unique`). -/
structure IsCoord (M : TwoSidedBoson p V) (m : ℕ) (c : V) (n : ℕ) (g : ℕ → K) (x : V) : Prop where
  eq_zero_of_lt : ∀ s, n < s → g s = 0
  eq_zero_of_weight_lt : ∀ s, m < s → g s = 0
  eq_sum : x = ∑ s ∈ range (m + 1), g s • M.stringVec c n s

/-- Every vector in the span of the vectors `M.stringVec c n s`, `s ≤ m`, has coordinates. -/
theorem exists_isCoord_of_mem_span {n : ℕ} {x : V}
    (hx : x ∈ Submodule.span K (M.stringVec c n '' (range (m + 1) : Set ℕ))) :
    ∃ g, IsCoord M m c n g x := by
  classical
  obtain ⟨g, rfl⟩ := Submodule.mem_span_image_finset_iff_exists_fun K |>.1 hx
  refine ⟨fun s => if h : s ≤ n ∧ s ∈ range (m + 1) then g ⟨s, h.2⟩ else 0,
    fun s hs => dite_eq_right (by omega), fun s hs => dite_eq_right (by simp; omega), ?_⟩
  rw [← sum_coe_sort (range (m + 1))]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : (s : ℕ) ≤ n
  · rw [dite_eq_left ⟨h, s.property⟩]
  · rw [stringVec_of_lt (by omega), smul_zero, smul_zero]

variable (hc : M.IsPrimitive m c) (hp : IsGenericQuantumParameter p)
include hc hp

omit hc in
private theorem mulLeft_mem_span {n : ℕ} {x : V}
    (hx : x ∈ Submodule.span K (M.stringVec c n '' (range (m + 1) : Set ℕ))) :
    M.mulLeft x ∈ Submodule.span K (M.stringVec c (n + 1) '' (range (m + 1) : Set ℕ)) := by
  refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem hx)
  rintro _ ⟨s, hs, rfl⟩
  rcases le_or_gt s n with h | h
  · rw [mulLeft_stringVec (quantumFactorial_ne_zero hp _) h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  · rw [stringVec_of_lt h, map_zero]
    exact zero_mem _

private theorem mulRight_mem_span (hm : M.adString c (m + 1) = 0) {n : ℕ} {x : V}
    (hx : x ∈ Submodule.span K (M.stringVec c n '' (range (m + 1) : Set ℕ))) :
    M.mulRight x ∈ Submodule.span K (M.stringVec c (n + 1) '' (range (m + 1) : Set ℕ)) := by
  refine (Submodule.map_span_le _ _ _).2 ?_ (Submodule.mem_map_of_mem hx)
  rintro _ ⟨s, hs, rfl⟩
  rcases le_or_gt s n with h | h
  · rw [mulRight_stringVec (quantumFactorial_ne_zero hp _) hc.scale_eq h]
    refine add_mem (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩))
    rcases (by simpa [Nat.lt_succ_iff] using hs : s ≤ m).eq_or_lt with rfl | hlt
    · rw [stringVec_of_le (by omega), hm, map_zero]
      exact zero_mem _
    · exact Submodule.subset_span ⟨s + 1, by simpa using hlt, rfl⟩
  · rw [stringVec_of_lt h, map_zero]
    exact zero_mem _

/-- Every right string lies in the span of the left strings of the same degree. -/
private theorem flip_mem_span (hm : M.adString c (m + 1) = 0) (b t : ℕ) :
    M.flip.dividedLeft b (M.flip.adString c t) ∈
      Submodule.span K (M.stringVec c (b + t) '' (range (m + 1) : Set ℕ)) := by
  induction b with
  | zero =>
    simp only [dividedLeft_zero, zero_add]
    induction t with
    | zero =>
      exact Submodule.subset_span ⟨0, by simp, by simp [stringVec_of_le]⟩
    | succ t ih =>
      rw [adString_succ, flip_mulRight, flip_mulLeft]
      refine Submodule.smul_mem _ _ (sub_mem (mulLeft_mem_span hp ih) ?_)
      rw [scale_adString hc.flip.scale_eq, map_smul]
      exact Submodule.smul_mem _ _ (mulRight_mem_span hc hp hm ih)
  | succ b ih =>
    rw [dividedLeft_succ, add_right_comm, flip_mulLeft]
    exact Submodule.smul_mem _ _ (mulRight_mem_span hc hp hm ih)

/-- If `p` is generic, `c` is a nonzero primitive vector of weight `m` and `s ≤ m`, the vector `κ_s`
is nonzero. -/
theorem adString_ne_zero (hc0 : c ≠ 0) {s : ℕ} (hs : s ≤ m) : M.adString c s ≠ 0 := by
  induction s with
  | zero => simpa
  | succ s ih =>
    intro h
    have h1 := removeRight_adString_succ (quantumFactorial_ne_zero hp (s + 1))
      hc.removeRight_eq_zero hc.scale_eq
    rw [h, map_zero, eq_comm, smul_eq_zero] at h1
    refine h1.elim (fun h2 => ?_) (ih (by omega))
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact zpow_ne_zero _ hp.ne_zero h2
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * ((m : ℤ) - s) = j := ⟨(2 * ((m : ℤ) - s)).toNat, by omega⟩
      rw [hj, zpow_natCast, sub_eq_zero] at h2
      exact hp.pow_ne_one (by omega) h2.symm

/-- If `p` is generic and `c` is a nonzero primitive vector of weight `m`, a vanishing linear
combination of the vectors `M.stringVec c n s`, `s ≤ m`, has coefficient `0` at every
`s ≤ min n m`. -/
theorem eq_zero_of_sum_stringVec_eq_zero (hc0 : c ≠ 0) {n : ℕ} {g : ℕ → K}
    (h : ∑ s ∈ range (m + 1), g s • M.stringVec c n s = 0) {s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    g s = 0 := by
  induction n generalizing g s with
  | zero =>
    obtain rfl : s = 0 := by omega
    rw [sum_eq_single 0 (fun s _ hs => by rw [stringVec_of_lt (by omega), smul_zero])
      (by simp)] at h
    simpa [stringVec_of_le, hc0] using h
  | succ n ih =>
    have low : ∀ s, s ≤ m → s ≤ n → g s = 0 := by
      intro s h1 h2
      have h3 := congrArg M.removeLeft h
      simp only [map_sum, map_smul, removeLeft_stringVec_succ (quantumFactorial_ne_zero hp (n + 1))
        hc.removeLeft_eq_zero, smul_smul, map_zero] at h3
      exact (mul_eq_zero.1 (ih h3 h1 h2)).resolve_right (zpow_ne_zero _ hp.ne_zero)
    rcases hsn.eq_or_lt with rfl | hlt
    · rw [sum_eq_single (n + 1)] at h
      · rw [stringVec_of_le le_rfl, Nat.sub_self, dividedLeft_zero] at h
        exact (smul_eq_zero.1 h).resolve_right (adString_ne_zero hc hp hc0 hsm)
      · intro j hj hne
        rcases lt_or_ge (n + 1) j with h' | h'
        · rw [stringVec_of_lt h', smul_zero]
        · rw [low j (by simpa [Nat.lt_succ_iff] using hj) (by omega), zero_smul]
      · intro h'; exact absurd (mem_range.2 (by omega)) h'
    · exact low s hsm (by omega)

/-- If `p` is generic and `c` is a nonzero primitive vector of weight `m`, the left strings
`M.stringVec c n s`, `s ≤ min n m`, are linearly independent. -/
theorem linearIndepOn_stringVec (hc0 : c ≠ 0) (n : ℕ) :
    LinearIndepOn K (M.stringVec c n) (Set.Iic (min n m)) := by
  rw [← Finset.coe_Iic, linearIndepOn_finset_iff]
  intro g hg s hs
  have hs' : s ≤ n ∧ s ≤ m := by simpa using hs
  have h : ∑ s ∈ range (m + 1), (if s ≤ n then g s else 0) • M.stringVec c n s = 0 := by
    rw [← hg]
    refine (sum_subset (fun i hi => ?_) fun i hi hi' => ?_).symm.trans
      (sum_congr rfl fun i hi => ?_)
    · have : i ≤ n ∧ i ≤ m := by simpa using hi
      exact mem_range.2 (by omega)
    · have h1 : ¬ i ≤ n := fun h => hi' (by simp at hi ⊢; omega)
      rw [ite_eq_right h1, zero_smul]
    · rw [ite_eq_left (by simp at hi; omega)]
  simpa [hs'.1] using eq_zero_of_sum_stringVec_eq_zero hc hp hc0 h hs'.2 hs'.1

private theorem coord_eq (hc0 : c ≠ 0) {n : ℕ} {f g : ℕ → K}
    (h : ∑ s ∈ range (m + 1), f s • M.stringVec c n s =
      ∑ s ∈ range (m + 1), g s • M.stringVec c n s) {s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    f s = g s := by
  rw [← sub_eq_zero, ← sum_sub_distrib] at h
  simp only [← sub_smul] at h
  exact sub_eq_zero.1 (eq_zero_of_sum_stringVec_eq_zero hc hp hc0 h hsm hsn)

/-- If `p` is generic and `c` is a nonzero primitive vector of weight `m`, a vector has at most one
list of coordinates. -/
theorem IsCoord.unique (hc0 : c ≠ 0) {n : ℕ} {f g : ℕ → K} {x : V} (hf : IsCoord M m c n f x)
    (hg : IsCoord M m c n g x) : f = g := by
  funext s
  rcases lt_or_ge n s with h | hsn
  · rw [hf.eq_zero_of_lt s h, hg.eq_zero_of_lt s h]
  rcases lt_or_ge m s with h | hsm
  · rw [hf.eq_zero_of_weight_lt s h, hg.eq_zero_of_weight_lt s h]
  exact coord_eq hc hp hc0 (hf.eq_sum.symm.trans hg.eq_sum) hsm hsn

/-- The operator `R` on a right string. -/
private theorem removeRight_flip (b t : ℕ) :
    M.removeRight (M.flip.dividedLeft b (M.flip.adString c t)) =
      if b = 0 then 0 else
        p ^ (1 - b : ℤ) • M.flip.dividedLeft (b - 1) (M.flip.adString c t) := by
  rcases b with _ | b
  · simpa using removeLeft_adString hc.flip.removeLeft_eq_zero t
  · have h := M.flip.removeLeft_dividedLeft_succ (quantumFactorial_ne_zero hp (b + 1))
      (M.flip.adString c t)
    rw [removeLeft_adString hc.flip.removeLeft_eq_zero, map_zero, smul_zero, add_zero] at h
    rw [ite_eq_right b.succ_ne_zero, Nat.add_sub_cancel, ← flip_removeLeft]
    refine h.trans ?_
    congr 2; push_cast; ring

/-- The operator `L` on a right string. -/
private theorem removeLeft_flip (b t : ℕ) :
    M.removeLeft (M.flip.dividedLeft b (M.flip.adString c t)) =
      (if t = 0 then 0 else (p ^ (1 - t : ℤ) * (1 - p ^ (2 * ((m : ℤ) - t + 1)))) •
          M.flip.dividedLeft b (M.flip.adString c (t - 1))) +
        if b = 0 then 0 else p ^ ((m : ℤ) - 2 * t + 1 - b) •
          M.flip.dividedLeft (b - 1) (M.flip.adString c t) := by
  have ht : M.removeLeft (M.flip.adString c t) = if t = 0 then 0 else
      (p ^ (1 - t : ℤ) * (1 - p ^ (2 * ((m : ℤ) - t + 1)))) • M.flip.adString c (t - 1) := by
    rcases t with _ | t
    · simpa using hc.removeLeft_eq_zero
    · rw [ite_eq_right t.succ_ne_zero, Nat.add_sub_cancel, ← flip_removeRight]
      refine (removeRight_adString_succ (quantumFactorial_ne_zero hp (t + 1))
        hc.flip.removeRight_eq_zero hc.flip.scale_eq).trans ?_
      congr 3
      · push_cast; ring
      · congr 2; push_cast; ring
  rcases b with _ | b
  · simpa using ht
  · rw [← flip_removeRight]
    refine (M.flip.removeRight_dividedLeft_succ (quantumFactorial_ne_zero hp (b + 1))
      (M.flip.adString c t)).trans ?_
    rw [scale_adString hc.flip.scale_eq, flip_removeRight, ht,
      ite_eq_right b.succ_ne_zero,
      Nat.add_sub_cancel, map_smul, smul_smul, ← zpow_add₀ hp.ne_zero]
    congr 1
    · split_ifs <;> simp
    · congr 2; push_cast; ring

/-- If `p` is generic and `c` is a primitive vector of weight `m ≥ 0` with `κ_(m+1) = 0`, then also
`κ*_(m+1) = 0`. -/
theorem flip_adString_eq_zero (hm : M.adString c (m + 1) = 0) :
    M.flip.adString c (m + 1) = 0 := by
  by_cases hc0 : c = 0
  · rw [hc0, adString_zero_left]
  have hmem := flip_mem_span hc hp hm 0 (m + 1)
  rw [dividedLeft_zero, zero_add] at hmem
  obtain ⟨g, hg⟩ := exists_isCoord_of_mem_span hmem
  have h : M.removeLeft (M.flip.adString c (m + 1)) = 0 := by
    rw [← flip_removeRight]
    refine (removeRight_adString_succ (quantumFactorial_ne_zero hp (m + 1))
      hc.flip.removeRight_eq_zero hc.flip.scale_eq).trans ?_
    simp
  rw [hg.eq_sum] at h ⊢
  simp only [map_sum, map_smul, removeLeft_stringVec_succ (quantumFactorial_ne_zero hp (m + 1))
    hc.removeLeft_eq_zero, smul_smul] at h
  refine sum_eq_zero fun s hs => ?_
  have hs' : s ≤ m := by simpa [Nat.lt_succ_iff] using hs
  rw [(mul_eq_zero.1 (eq_zero_of_sum_stringVec_eq_zero hc hp hc0 h hs' hs')).resolve_right
    (zpow_ne_zero _ hp.ne_zero), zero_smul]

end Coordinates

/-! ### The theorem -/

section Main

open Finset

variable {M : TwoSidedBoson p V} {m : ℕ} {c : V}

section Recursion

variable (hc : M.IsPrimitive m c) (hp : IsGenericQuantumParameter p) (hc0 : c ≠ 0)
  {G : ℕ → ℕ → ℕ → K}
  (hG : ∀ b t, IsCoord M m c (b + t) (G b t) (M.flip.dividedLeft b (M.flip.adString c t)))
  {b t s k : ℕ} (hk : b + t = k + 1) (hs : s ≤ k) (hsm : s ≤ m)
include hc hp hc0 hG hk hs hsm

/-- The recursion for the coordinates that comes from the left removal operator. -/
private theorem isCoord_left : G b t s = p ^ ((b : ℤ) - s) * (1 - p ^ (2 * ((m : ℤ) - t + 1))) *
      (if t = 0 then 0 else G b (t - 1) s) +
    p ^ ((m : ℤ) - t - s) * (if b = 0 then 0 else G (b - 1) t s) := by
  have h0 := hp.ne_zero
  have h := removeLeft_flip hc hp b t
  rw [(hG b t).eq_sum, hk] at h
  simp only [map_sum, map_smul, removeLeft_stringVec_succ (quantumFactorial_ne_zero hp (k + 1))
    hc.removeLeft_eq_zero, smul_smul] at h
  have h2 := coord_eq hc hp hc0 (n := k) (f := fun s => G b t s * p ^ ((s : ℤ) - k))
    (g := fun s => (p ^ (1 - t : ℤ) * (1 - p ^ (2 * ((m : ℤ) - t + 1)))) *
        (if t = 0 then 0 else G b (t - 1) s) +
      p ^ ((m : ℤ) - 2 * t + 1 - b) * (if b = 0 then 0 else G (b - 1) t s))
    (h.trans ?_) hsm hs
  · have h3 : G b t s = p ^ ((k : ℤ) - s) * (G b t s * p ^ ((s : ℤ) - k)) := by
      rw [mul_left_comm, ← zpow_add₀ h0]; simp
    rw [h3, h2, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add₀ h0,
      ← zpow_add₀ h0, show (k : ℤ) - s + (1 - t) = b - s by omega,
      show (k : ℤ) - s + (m - 2 * t + 1 - b) = m - t - s by omega]
  · simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum]
    congr 1
    · split_ifs with h4
      · simp
      · have := (hG b (t - 1)).eq_sum
        rw [show b + (t - 1) = k by omega] at this
        rw [this]
    · split_ifs with h4
      · simp
      · have := (hG (b - 1) t).eq_sum
        rw [show b - 1 + t = k by omega] at this
        rw [this]

/-- The recursion for the coordinates that comes from the right removal operator. -/
private theorem isCoord_right : (1 - p ^ (2 * ((m : ℤ) - s))) * G b t (s + 1) =
    p ^ ((s : ℤ) + 1 - b) * (if b = 0 then 0 else G (b - 1) t s) -
      p ^ ((m : ℤ) - k) * G b t s := by
  have h0 := hp.ne_zero
  have h := removeRight_flip hc hp b t
  rw [(hG b t).eq_sum, hk, sum_range_succ'] at h
  simp only [map_add, map_sum, map_smul,
    removeRight_stringVec_succ (quantumFactorial_ne_zero hp (k + 1)) hc.removeRight_eq_zero
      hc.scale_eq,
    removeRight_stringVec_zero (quantumFactorial_ne_zero hp (k + 1)) hc.removeRight_eq_zero
      hc.scale_eq, smul_add, smul_smul,
    sum_add_distrib] at h
  have h2 := coord_eq hc hp hc0 (n := k)
    (f := fun s => G b t (s + 1) * (p ^ (-s : ℤ) * (1 - p ^ (2 * ((m : ℤ) - s)))) +
      G b t s * p ^ ((m : ℤ) - s - k))
    (g := fun s => p ^ (1 - b : ℤ) * (if b = 0 then 0 else G (b - 1) t s)) ?_ hsm hs
  · have e1 : p ^ (s : ℤ) * p ^ (-s : ℤ) = 1 := by rw [← zpow_add₀ h0]; simp
    have e2 : p ^ (s : ℤ) * p ^ ((m : ℤ) - s - k) = p ^ ((m : ℤ) - k) := by
      rw [← zpow_add₀ h0]; congr 1; ring
    have e3 : p ^ (s : ℤ) * p ^ (1 - b : ℤ) = p ^ ((s : ℤ) + 1 - b) := by
      rw [← zpow_add₀ h0]; congr 1; ring
    rw [← e2, ← e3]
    linear_combination (p ^ (s : ℤ)) * h2 - (G b t (s + 1) * (1 - p ^ (2 * ((m : ℤ) - s)))) * e1
  · refine Eq.trans ?_ (h.trans ?_)
    · simp only [add_smul, sum_add_distrib]
      rw [sum_range_succ (fun s => (G b t (s + 1) * _) • _),
        (hG b t).eq_zero_of_weight_lt (m + 1) (by omega), zero_mul, zero_smul, add_zero,
        sum_range_succ' (fun s => (G b t s * _) • _), add_assoc]
      simp
    · simp only [mul_smul, ← smul_sum]
      split_ifs with h4
      · simp
      · have := (hG (b - 1) t).eq_sum
        rw [show b - 1 + t = k by omega] at this
        rw [this]

end Recursion

/-- For `p = 0` the divided powers `l^(n)`, `r^(n)` and the vectors `κ_n`, `κ*_n` vanish for
`n > 0`, so that both families consist of `c` in degree `0` and of zero vectors in positive
degree. -/
private theorem flip_eq_sum_of_eq_zero (h0 : p = 0) (b : ℕ) {t : ℕ} (ht : t ≤ m) :
    M.flip.dividedLeft b (M.flip.adString c t) =
      ∑ s ∈ range (m + 1), (if s = min b (m - t) then (1 : K) else 0) •
        M.stringVec c (b + t) s := by
  have hf {n : ℕ} (hn : n ≠ 0) : quantumFactorial p n = 0 := by
    by_contra h
    exact ne_zero_of_quantumFactorial_ne_zero hn h h0
  have hd (N : TwoSidedBoson p V) {n : ℕ} (hn : n ≠ 0) (x : V) : N.dividedLeft n x = 0 := by
    rw [N.dividedLeft_apply, hf hn, inv_zero, zero_smul]
  have hk (N : TwoSidedBoson p V) {n : ℕ} (hn : n ≠ 0) : N.adString c n = 0 := by
    rw [N.adString_def, quantumDividedPower_def, hf hn, inv_zero, zero_smul, LinearMap.zero_apply]
  simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', mem_range]
  rw [ite_eq_left (by omega)]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp [stringVec_of_le]
    · rw [hk _ ht0.ne', map_zero, stringVec_of_le (by omega), hd _ (by omega)]
  · rw [hd _ hb.ne']
    rcases Nat.eq_zero_or_pos (min b (m - t)) with h | h
    · rw [h, stringVec_of_le (Nat.zero_le _), hd _ (by omega)]
    · rcases le_or_gt (min b (m - t)) (b + t) with h' | h'
      · rw [stringVec_of_le h', hk _ h.ne', map_zero]
      · rw [stringVec_of_lt h']

variable (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K]

/-- **The two families of strings through a primitive vector agree modulo the maximal ideal.** Let
`p` be the image of an element of the maximal ideal of the local ring `A`, let `c` be primitive
of weight `m ≥ 0` with `κ_(m+1) = 0`, and let `t ≤ m`. Then the coordinates of `r^(b) κ*_t` in the
left strings `l^(b+t-s) κ_s` are congruent to `1` for `s = min b (m - t)` and to `0` otherwise,
modulo the image of the maximal ideal. -/
theorem exists_isCoord_sub_mem_coeSubmodule
    (hpA : p ∈ IsLocalization.coeSubmodule K (IsLocalRing.maximalIdeal A))
    (hc : M.IsPrimitive m c) (hm : M.adString c (m + 1) = 0) (b : ℕ) {t : ℕ} (ht : t ≤ m) :
    ∃ g : ℕ → K, IsCoord M m c (b + t) g (M.flip.dividedLeft b (M.flip.adString c t)) ∧
      ∀ s, g s - (if s = min b (m - t) then 1 else 0) ∈
        IsLocalization.coeSubmodule K (IsLocalRing.maximalIdeal A) := by
  by_cases hc0 : c = 0
  · refine ⟨fun s => if s = min b (m - t) then 1 else 0, ⟨fun s hs => ite_eq_right (by omega),
      fun s hs => ite_eq_right (by omega), ?_⟩, fun s => by simp⟩
    simp [hc0]
  by_cases h0 : p = 0
  · refine ⟨fun s => if s = min b (m - t) then 1 else 0, ⟨fun s hs => ite_eq_right (by omega),
      fun s hs => ite_eq_right (by omega), ?_⟩, fun s => by simp⟩
    exact flip_eq_sum_of_eq_zero h0 b ht
  obtain ⟨a, ha, rfl⟩ := (IsLocalization.mem_coeSubmodule K _).1 hpA
  have hp := isGenericQuantumParameter_map_of_mem_maximalIdeal h0 ha
  choose G hG using fun b t => exists_isCoord_of_mem_span (flip_mem_span hc hp hm b t)
  refine ⟨G b t, hG b t, fun s => IsTransition.sub_mem ⟨?_, ?_, ?_, ?_, ?_⟩ h0 ha b t s ht⟩
  · refine coord_eq hc hp hc0 (n := 0) (f := G 0 0) (g := fun s => if s = 0 then 1 else 0)
      ((hG 0 0).eq_sum.symm.trans ?_) (Nat.zero_le m) le_rfl
    simp [stringVec_of_le]
  · exact fun b t => (hG b t).eq_zero_of_lt
  · exact fun b t => (hG b t).eq_zero_of_weight_lt
  · exact fun b t s k hk hs hsm => isCoord_left hc hp hc0 hG hk hs hsm
  · exact fun b t s k hk hs hsm => isCoord_right hc hp hc0 hG hk hs hsm

end Main

end TwoSidedBoson

end TauCeti
