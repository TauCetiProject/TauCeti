/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.Decomposition
public import TauCeti.QuantumGroups.TwoSidedBoson.Lattice
import TauCeti.Algebra.Module.Submodule.IdealSMul
import TauCeti.QuantumGroups.QuantumInteger.LeadingTerm

/-!
# Lattices stable under Kashiwara's operators on both sides

Let `M` be a `TauCeti.TwoSidedBoson` with parameter `p` on a `K`-vector space `V`, and let `A` be a
local ring with maximal ideal `𝔪` mapping to `K`, such that `p` is the image of an element of `𝔪`.
Let `F`, `E` and `F'`, `E'` be Kashiwara's operators for the left and for the right strings, and
suppose that `r - l S` is locally nilpotent on the kernel of the left removal operator
(`TauCeti.TwoSidedBoson.IsAdNilpotent`).

Let `N 0, …, N J` be `A`-submodules of `V` of weights `k, k - 2, …, k - 2J`, stable under the four
operators as far as these stay inside the range (`TauCeti.TwoSidedBoson.IsStringFamily`). This file
shows that `N j` is spanned over `A` by the vectors `l^(n-s) κ_s` of the primitive vectors
`c ∈ N (j - n)`. So a statement about `N j` can be checked on one string, where the operators are
known modulo `𝔪` (`TauCeti.QuantumGroups.TwoSidedBoson.Lattice`).

## Main definitions

* `TauCeti.TwoSidedBoson.IsStringFamily`: the stability hypothesis.
* `TauCeti.TwoSidedBoson.stringSet`: the vectors `l^(n-s) κ_s` of the primitive vectors in the
  submodules.

## Main results

* `TauCeti.TwoSidedBoson.IsStringFamily.stringLattice_le`: the submodules contain the lattices of
  their primitive vectors.
* `TauCeti.TwoSidedBoson.IsStringFamily.span_stringSet`: the submodules are spanned by the strings
  of their primitive vectors.
* `TauCeti.TwoSidedBoson.IsStringFamily.lower_raise`: `E F = 1` on every `N j`.
* `TauCeti.TwoSidedBoson.IsStringFamily.lower_flip_raise_mem`,
  `TauCeti.TwoSidedBoson.IsStringFamily.flip_lower_raise_mem`: `E F'` and `E' F` preserve every
  `N j`, also the last one.
* `TauCeti.TwoSidedBoson.IsStringFamily.exists_isPrimitive_sub_mem`: a vector of `N (j + 1)` that
  `E` and `E'` map into `𝔪 N j` is congruent to a primitive vector modulo `𝔪 N (j + 1)`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §§3-4, for the crystal lattice of the half algebra.
* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke
  Math. J. 71 (1993), for using the operators of both sides together.

The argument with lattices stable under the operators of both sides is not Kashiwara's: it replaces
the part of his induction that uses tensor products.
-/

public section

noncomputable section

namespace TauCeti

namespace TwoSidedBoson

open Finset IsLocalRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K}

/-- Submodules `N 0, …, N J` of weights `k, k - 2, …, k - 2J`, stable under the raising and lowering
operators of the two sides as far as these stay inside the range. The submodules `N j` with `j > J`
play no role. -/
structure IsStringFamily {A : Type*} [CommRing A] [Module A V] (M : TwoSidedBoson p V)
    (F E F' E' : Module.End K V) (N : ℕ → Submodule A V) (k : ℤ) (J : ℕ) : Prop where
  /-- The vectors of `N j` have weight `k - 2j`. -/
  scale_eq {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) : M.scale x = p ^ (k - 2 * j) • x
  /-- The right removal operator is nilpotent on `N j`, of order at most `j + 1`. -/
  removeRight_pow {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) : (M.removeRight ^ (j + 1)) x = 0
  /-- `F` maps `N j` into `N (j + 1)`. -/
  raise {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N j) : F x ∈ N (j + 1)
  /-- `F'` maps `N j` into `N (j + 1)`. -/
  flip_raise {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N j) : F' x ∈ N (j + 1)
  /-- `E` maps `N (j + 1)` into `N j`. -/
  lower {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N (j + 1)) : E x ∈ N j
  /-- `E'` maps `N (j + 1)` into `N j`. -/
  flip_lower {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N (j + 1)) : E' x ∈ N j
  /-- `E` is zero on `N 0`. -/
  lower_zero {x : V} (hx : x ∈ N 0) : E x = 0

variable {M : TwoSidedBoson p V} {F E F' E' : Module.End K V} {k : ℤ} {J : ℕ}

section Ring

variable {A : Type*} [CommRing A] [Module A V] {N : ℕ → Submodule A V}

/-- `F E` preserves every `N j` with `j ≤ J`. -/
theorem IsStringFamily.raise_lower_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J)
    {x : V} (hx : x ∈ N j) : F (E x) ∈ N j := by
  rcases j with _ | j
  · rw [hN.lower_zero hx, map_zero]
    exact zero_mem _
  · exact hN.raise hj (hN.lower hj hx)

/-- `E F = 1` on every `N j` with `j ≤ J`, also on the last one. -/
theorem IsStringFamily.lower_raise (hN : IsStringFamily M F E F' E' N k J)
    (hFE : M.IsStringOperators F E) {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) :
    E (F x) = x := by
  -- `x` is the sum of `F (E x)` and a vector `y` in the kernel of `L`, and `Fⁱ y = l^(i) y`. For
  -- the induction on `j` the statement is needed for all `Fⁱ x`.
  have hF {y : V} (hy : M.removeLeft y = 0) (i : ℕ) : (F ^ i) y = M.dividedLeft i y := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, hFE.raise i y hy]
  have h (i : ℕ) : E ((F ^ (i + 1)) x) = (F ^ i) x := by
    induction j generalizing x i with
    | zero =>
      have hL : M.removeLeft x = 0 := by simpa [hN.lower_zero hx] using hFE.removeLeft_sub x
      rw [hF hL, hF hL, hFE.lower i x hL]
    | succ j ih =>
      have hL := hFE.removeLeft_sub x
      have h1 : E ((F ^ (i + 1)) (F (E x))) = (F ^ i) (F (E x)) := by
        simpa only [pow_succ, mul_apply_eq_comp] using ih (by omega) (hN.lower hj hx) (i + 1)
      rw [← sub_add_cancel x (F (E x)), map_add, map_add, map_add, h1, hF hL, hF hL,
        hFE.lower i _ hL]
  simpa using h 0

/-- The vectors `l^(n-s) κ_s` in degree `j`, for `s ≤ min n m` and the primitive vectors `c` of
weight `m` in `N (j - n)`. -/
def stringSet (M : TwoSidedBoson p V) (N : ℕ → Submodule A V) (j : ℕ) : Set V :=
  {x | ∃ (n s m : ℕ) (c : V), n ≤ j ∧ c ∈ N (j - n) ∧ M.IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
    M.stringVec c n s = x}

theorem mem_stringSet {j : ℕ} {x : V} : x ∈ stringSet M N j ↔
    ∃ (n s m : ℕ) (c : V), n ≤ j ∧ c ∈ N (j - n) ∧ M.IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
      M.stringVec c n s = x := Iff.rfl

variable [Algebra A K] [IsScalarTower A K V]

/-- Multiplying the submodules by an ideal of `A` keeps the stability. -/
theorem IsStringFamily.smul (hN : IsStringFamily M F E F' E' N k J) (I : Ideal A) :
    IsStringFamily M F E F' E' (fun j => I • N j) k J where
  scale_eq hj _ hx := hN.scale_eq hj (Submodule.smul_le_right hx)
  removeRight_pow hj _ hx := hN.removeRight_pow hj (Submodule.smul_le_right hx)
  raise hj _ hx := Submodule.map_mem_smul_of_forall_mem F (fun _ => hN.raise hj) hx
  flip_raise hj _ hx := Submodule.map_mem_smul_of_forall_mem F' (fun _ => hN.flip_raise hj) hx
  lower hj _ hx := Submodule.map_mem_smul_of_forall_mem E (fun _ => hN.lower hj) hx
  flip_lower hj _ hx := Submodule.map_mem_smul_of_forall_mem E' (fun _ => hN.flip_lower hj) hx
  lower_zero hx := hN.lower_zero (Submodule.smul_le_right hx)

/-- If `L c = 0`, then `1 - F E` maps the lattice `Λ_n` of `c` into the line of `κ_n`. -/
theorem IsStringOperators.sub_mem_span_adString (hFE : M.IsStringOperators F E) {m : ℕ} {c : V}
    (hL : M.removeLeft c = 0) {n : ℕ} {x : V} (hx : x ∈ stringLattice A M m c n) :
    x - F (E x) ∈ Submodule.span A {M.adString c n} := by
  have h : stringLattice A M m c n ≤ (Submodule.span A {M.adString c n}).comap
      ((1 - F * E : Module.End K V).restrictScalars A) := by
    refine stringLattice_le_iff.2 fun s _ => ?_
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.sub_apply,
      one_apply_eq_self, mul_apply_eq_comp]
    rcases lt_trichotomy s n with h | rfl | h
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt h)
      rw [hFE.lower_stringVec hL, hFE.raise_stringVec hL (by omega), sub_self]
      exact zero_mem _
    · rw [stringVec_self, hFE.lower_eq_zero _ (removeLeft_adString hL s), map_zero, sub_zero]
      exact Submodule.mem_span_singleton_self _
    · rw [stringVec_of_lt h, map_zero, map_zero, sub_zero]
      exact zero_mem _
  exact h hx

end Ring

/-- A primitive vector that is zero when its weight is less than `s` is primitive of a weight
`m ≥ s`: the zero vector is primitive of every weight. -/
private theorem exists_le_isPrimitive {w : ℤ} {c : V} {s : ℕ} (hc : M.IsPrimitive w c)
    (h0 : w < s → c = 0) : ∃ m : ℕ, s ≤ m ∧ M.IsPrimitive m c := by
  rcases lt_or_ge w s with h | h
  · rw [h0 h]
    exact ⟨s, le_rfl, M.isPrimitive_zero _⟩
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg s).trans h)
    exact ⟨m, by exact_mod_cast h, hc⟩

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]
variable {N : ℕ → Submodule A V}

section Projection

variable (hFE : M.IsStringOperators F E) (hFE' : M.flip.IsStringOperators F' E') {m : ℕ} {c : V}
include hFE

/-- If `L c = 0` and `x` is congruent to `κ_n` modulo `𝔪 Λ_n`, then `(1 - F E) x` is a unit multiple
of `κ_n`. -/
private theorem exists_units_sub_eq_smul_adString (hL : M.removeLeft c = 0) {n : ℕ} {x : V}
    (hx : x - M.adString c n ∈ maximalIdeal A • stringLattice A M m c n) :
    ∃ u : Aˣ, x - F (E x) = u • M.adString c n := by
  refine Submodule.exists_units_smul_eq_of_sub_mem_smul_span_singleton
    (ringJacobson_eq_maximalIdeal A).ge ?_
  have h := Submodule.map_mem_smul_of_forall_mem (1 - F * E : Module.End K V)
    (fun y hy => hFE.sub_mem_span_adString hL hy) hx
  simpa [hFE.lower_eq_zero _ (removeLeft_adString hL n), sub_right_comm] using h

variable (hpA : p ∈ IsLocalization.coeSubmodule K (maximalIdeal A)) (hc : M.IsPrimitive m c)
  (hm : M.adString c (m + 1) = 0)
include hFE' hpA hc hm

/-- `(1 - F E) F' κ_s` is a unit multiple of `κ_(s+1)`. For `s ≥ m` both vectors are zero. -/
private theorem exists_units_raise_adString (s : ℕ) : ∃ u : Aˣ,
    F' (M.adString c s) - F (E (F' (M.adString c s))) = u • M.adString c (s + 1) := by
  rcases lt_or_ge s m with hs | hs
  · refine exists_units_sub_eq_smul_adString hFE hc.removeLeft_eq_zero (m := m) ?_
    have h := hFE'.flip_raise_stringVec_sub_mem hpA hc hm s s
    rwa [ite_eq_left hs, stringVec_self, stringVec_self] at h
  · have h0 := adString_eq_zero_of_le hm (Nat.succ_le_succ hs)
    refine ⟨1, ?_⟩
    rcases hs.eq_or_lt with rfl | hs
    · have h := hFE.sub_mem_span_adString hc.removeLeft_eq_zero
        (hFE'.flip_raise_mem_stringLattice hpA hc hm
          (stringVec_mem_stringLattice (A := A) (M := M) (c := c) (n := m) (le_refl m)))
      rw [stringVec_self, hm, Submodule.span_zero_singleton, Submodule.mem_bot] at h
      rw [h, hm, smul_zero]
    · simp [adString_eq_zero_of_le hm hs, h0]

/-- `(1 - F E) E' κ_(s+1)` is a unit multiple of `κ_s`, for `s < m`. -/
private theorem exists_units_lower_adString {s : ℕ} (hs : s < m) : ∃ u : Aˣ,
    E' (M.adString c (s + 1)) - F (E (E' (M.adString c (s + 1)))) = u • M.adString c s := by
  refine exists_units_sub_eq_smul_adString hFE hc.removeLeft_eq_zero (m := m) ?_
  have h := hFE'.flip_lower_stringVec_sub_mem hpA hc hm s (s + 1)
  rwa [ite_eq_left hs, ite_eq_right s.succ_ne_zero, Nat.add_sub_cancel, stringVec_self,
    stringVec_self] at h

end Projection

variable (hpA : p ∈ IsLocalization.coeSubmodule K (maximalIdeal A)) (hnil : M.IsAdNilpotent)
  (hFE : M.IsStringOperators F E) (hFE' : M.flip.IsStringOperators F' E')

include hpA in
private theorem not_isOfFinOrder : ¬IsOfFinOrder p := by
  obtain ⟨t, ht, rfl⟩ := (IsLocalization.mem_coeSubmodule K _).1 hpA
  exact not_isOfFinOrder_map_of_mem_maximalIdeal ht

include hpA hnil hFE hFE'

/-- `(1 - F E) E'` shifts the components of a vector in the kernel of `L` down by one, up to units
of `A`. -/
private theorem exists_units_lower_sum {w : ℤ} {c : ℕ → V}
    (hc : ∀ s : ℕ, M.IsPrimitive (w + 2 * s) (c s)) (hc0 : ∀ s : ℕ, w + 2 * s < s → c s = 0) :
    ∃ u : ℕ → Aˣ, ∀ j : ℕ, E' (∑ s ∈ range (j + 1), M.adString (c s) s) -
        F (E (E' (∑ s ∈ range (j + 1), M.adString (c s) s))) =
      ∑ s ∈ range j, M.adString (algebraMap A K (u s) • c (s + 1)) s := by
  have hunit (s : ℕ) : ∃ u : Aˣ, E' (M.adString (c (s + 1)) (s + 1)) -
      F (E (E' (M.adString (c (s + 1)) (s + 1)))) = u • M.adString (c (s + 1)) s := by
    obtain ⟨m, hsm, hm⟩ := exists_le_isPrimitive (hc (s + 1)) (hc0 (s + 1))
    exact exists_units_lower_adString hFE hFE' hpA hm
      (hnil.adString_eq_zero (not_isOfFinOrder hpA) hm) hsm
  choose u hu using hunit
  refine ⟨u, fun j => ?_⟩
  rw [sum_range_succ', adString_zero, map_add, hFE'.lower_eq_zero _ (hc 0).flip.removeLeft_eq_zero,
    add_zero]
  simp only [map_sum, ← sum_sub_distrib, hu, adString_smul]
  simp only [algebraMap_smul, Units.smul_def]

namespace IsStringFamily

/-- Let `M.IsAdNilpotent` hold and let `p` be the image of an element of `𝔪`. If `N i` contains the
primitive vector `c` of weight `m ≥ 0` and `i + s ≤ J`, then `N (i + s)` contains `κ_s`. -/
theorem adString_mem (hN : IsStringFamily M F E F' E' N k J) {m i s : ℕ} {c : V}
    (hc : M.IsPrimitive m c) (hcN : c ∈ N i) (hi : i + s ≤ J) : M.adString c s ∈ N (i + s) := by
  induction s with
  | zero => simpa using hcN
  | succ s ih =>
    obtain ⟨u, hu⟩ := exists_units_raise_adString (A := A) hFE hFE' hpA hc
      (hnil.adString_eq_zero (not_isOfFinOrder hpA) hc) s
    have h1 := hN.flip_raise (by omega) (ih (by omega))
    have h2 := sub_mem h1 (hN.raise_lower_mem (by omega) h1)
    rw [hu] at h2
    exact (Submodule.smul_mem_iff_of_isUnit _ u.isUnit).1 h2

/-- Let `M.IsAdNilpotent` hold and let `p` be the image of an element of `𝔪`. If `N i` contains the
primitive vector `c` of weight `m ≥ 0` and `i + n ≤ J`, then `N (i + n)` contains the lattice `Λ_n`
of `c`. -/
theorem stringLattice_le (hN : IsStringFamily M F E F' E' N k J) {m i n : ℕ} {c : V}
    (hc : M.IsPrimitive m c) (hcN : c ∈ N i) (hi : i + n ≤ J) :
    stringLattice A M m c n ≤ N (i + n) := by
  refine stringLattice_le_iff.2 fun s _ => ?_
  rcases le_or_gt s n with h | h
  · induction n, h using Nat.le_induction with
    | base =>
      rw [stringVec_self]
      exact hN.adString_mem hpA hnil hFE hFE' hc hcN hi
    | succ n hsn ih =>
      rw [← hFE.raise_stringVec hc.removeLeft_eq_zero hsn]
      exact hN.raise (j := i + n) (by omega) (ih (by omega))
  · rw [stringVec_of_lt h]
    exact zero_mem _

/-- The step for the next two results: the components of positive depth. -/
private theorem succ_mem_of_flip_lower_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ}
    (hj : j ≤ J)
    (ih : ∀ {c : ℕ → V}, (∀ s : ℕ, M.IsPrimitive (k - 2 * j + 2 * s) (c s)) →
      (∀ s : ℕ, k - 2 * j + 2 * s < s → c s = 0) →
      ∑ s ∈ range (j + 1), M.adString (c s) s ∈ N j → ∀ {s : ℕ}, s ≤ j → c s ∈ N (j - s))
    {c : ℕ → V} (hc : ∀ s : ℕ, M.IsPrimitive (k - 2 * (j + 1 : ℕ) + 2 * s) (c s))
    (hc0 : ∀ s : ℕ, k - 2 * (j + 1 : ℕ) + 2 * s < s → c s = 0)
    (hy : E' (∑ s ∈ range (j + 1 + 1), M.adString (c s) s) ∈ N j) {s : ℕ} (hs : s ≤ j) :
    c (s + 1) ∈ N (j - s) := by
  obtain ⟨u, hu⟩ := exists_units_lower_sum (A := A) hpA hnil hFE hFE' hc hc0
  have h1 := sub_mem hy (hN.raise_lower_mem hj hy)
  rw [hu] at h1
  have h2 := ih (c := fun s => algebraMap A K (u s) • c (s + 1)) (fun s => ?_) (fun s hs => ?_)
    h1 hs
  · rw [algebraMap_smul] at h2
    exact (Submodule.smul_mem_iff_of_isUnit _ (u s).isUnit).1 h2
  · have h3 := hc (s + 1)
    rw [show k - 2 * ((j + 1 : ℕ) : ℤ) + 2 * ((s + 1 : ℕ) : ℤ) = k - 2 * j + 2 * s by
      push_cast; ring] at h3
    exact h3.smul _
  · rw [hc0 (s + 1) (by push_cast; omega), smul_zero]

/-- The part of positive depth lies in `N (j + 1)` when the components do. -/
private theorem sum_succ_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j + 1 ≤ J)
    {w : ℤ} {c : ℕ → V} (hc : ∀ s : ℕ, M.IsPrimitive (w + 2 * s) (c s))
    (hsucc : ∀ s, s ≤ j → c (s + 1) ∈ N (j - s)) :
    ∑ s ∈ range (j + 1), M.adString (c (s + 1)) (s + 1) ∈ N (j + 1) := by
  refine sum_mem fun s hs => ?_
  have hs' : s ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hs)
  obtain ⟨m, -, hm⟩ := exists_le_isPrimitive (s := 0) (hc (s + 1)) fun hw =>
    hnil.eq_zero_of_isPrimitive (not_isOfFinOrder hpA) hw (hc (s + 1))
  have h := hN.adString_mem hpA hnil hFE hFE' hm (hsucc s hs') (s := s + 1) (by omega)
  rwa [show j - s + (s + 1) = j + 1 by omega] at h

/-- Let `M.IsAdNilpotent` hold and let `p` be the image of an element of `𝔪`. If a vector
`∑ κ_s (c s)` is in `N j`, with `c s` primitive of weight `k - 2j + 2s`, and zero if this weight is
less than `s`, then `c s ∈ N (j - s)`. -/
theorem mem_of_sum_adString_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J)
    {c : ℕ → V} (hc : ∀ s : ℕ, M.IsPrimitive (k - 2 * j + 2 * s) (c s))
    (hc0 : ∀ s : ℕ, k - 2 * j + 2 * s < s → c s = 0)
    (hy : ∑ s ∈ range (j + 1), M.adString (c s) s ∈ N j) {s : ℕ} (hs : s ≤ j) :
    c s ∈ N (j - s) := by
  induction j generalizing c s with
  | zero =>
    obtain rfl : s = 0 := by omega
    simpa using hy
  | succ j ih =>
    have hsucc (s : ℕ) (hs : s ≤ j) : c (s + 1) ∈ N (j - s) :=
      hN.succ_mem_of_flip_lower_mem hpA hnil hFE hFE' (by omega)
        (fun hc hc0 hy _ hs => ih (by omega) hc hc0 hy hs) hc hc0 (hN.flip_lower hj hy) hs
    rcases s with _ | s
    · rw [sum_range_succ', adString_zero] at hy
      exact (Submodule.add_mem_iff_right _
        (hN.sum_succ_mem hpA hnil hFE hFE' hj hc hsucc)).1 hy
    · rw [Nat.succ_sub_succ]
      exact hsucc s (by omega)

omit [IsScalarTower A K V] hFE hFE' in
/-- Let `M.IsAdNilpotent` hold and let `p` be the image of an element of `𝔪`. A vector of `N j` in
the kernel of `L` is a sum of vectors `κ_s (c s)` with `c s` primitive. By
`TauCeti.TwoSidedBoson.IsStringFamily.mem_of_sum_adString_mem`, `c s` is in `N (j - s)`. -/
theorem exists_eq_sum_adString (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J)
    {y : V} (hy : y ∈ N j) (hL : M.removeLeft y = 0) :
    ∃ c : ℕ → V, (∀ s : ℕ, M.IsPrimitive (k - 2 * j + 2 * s) (c s)) ∧
      (∀ s : ℕ, k - 2 * j + 2 * s < s → c s = 0) ∧
      y = ∑ s ∈ range (j + 1), M.adString (c s) s :=
  hnil.exists_eq_sum_adString (not_isOfFinOrder hpA) (j + 1) hL (hN.scale_eq hj hy)
    (hN.removeRight_pow hj hy)

/-- A vector of `N j` in the kernel of `L` is in the span of the strings of the primitive vectors
in the submodules. -/
private theorem mem_span_stringSet_of_removeLeft_eq_zero (hN : IsStringFamily M F E F' E' N k J)
    {j : ℕ} (hj : j ≤ J) {y : V} (hy : y ∈ N j) (hL : M.removeLeft y = 0) :
    y ∈ Submodule.span A (stringSet M N j) := by
  obtain ⟨c, hc, hc0, rfl⟩ := hN.exists_eq_sum_adString hpA hnil hj hy hL
  refine sum_mem fun s hs => ?_
  have hs' : s ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hs)
  obtain ⟨m, hsm, hm⟩ := exists_le_isPrimitive (hc s) (hc0 s)
  exact Submodule.subset_span (mem_stringSet.2 ⟨s, s, m, c s, hs',
    hN.mem_of_sum_adString_mem hpA hnil hFE hFE' hj hc hc0 hy hs', hm, hsm, le_rfl,
    stringVec_self s⟩)

/-- **The submodules are spanned by the strings of their primitive vectors**, if `M.IsAdNilpotent`
holds and `p` is the image of an element of `𝔪`. -/
theorem span_stringSet (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) :
    Submodule.span A (stringSet M N j) = N j := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨n, s, m, c, hn, hcN, hc, hsm, -, rfl⟩
    have h := hN.stringLattice_le hpA hnil hFE hFE' hc hcN (n := n) (by omega)
    rw [Nat.sub_add_cancel hn] at h
    exact h (stringVec_mem_stringLattice hsm)
  induction j with
  | zero =>
    intro x hx
    refine hN.mem_span_stringSet_of_removeLeft_eq_zero hpA hnil hFE hFE' hj hx ?_
    simpa [hN.lower_zero hx] using hFE.removeLeft_sub x
  | succ j ih =>
    intro x hx
    have h1 : Submodule.span A (stringSet M N j) ≤
        (Submodule.span A (stringSet M N (j + 1))).comap (F.restrictScalars A) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨n, s, m, c, hn, hcN, hc, hsm, hsn, rfl⟩
      exact Submodule.subset_span (mem_stringSet.2 ⟨n + 1, s, m, c, by omega,
        by rwa [Nat.succ_sub_succ], hc, hsm, by omega,
        (hFE.raise_stringVec hc.removeLeft_eq_zero hsn).symm⟩)
    have h2 := hN.mem_span_stringSet_of_removeLeft_eq_zero hpA hnil hFE hFE' hj
      (sub_mem hx (hN.raise_lower_mem hj hx)) (hFE.removeLeft_sub x)
    rw [← sub_add_cancel x (F (E x))]
    exact add_mem h2 (h1 (ih (by omega) (hN.lower hj hx)))

/-- Let `M.IsAdNilpotent` hold and let `p` be the image of an element of `𝔪`. A linear map that
preserves the lattices of the primitive vectors of weight `m ≥ 0` preserves every `N j`, `j ≤ J`. -/
theorem map_mem_of_forall_stringLattice (hN : IsStringFamily M F E F' E' N k J) {j : ℕ}
    (hj : j ≤ J) (G : Module.End K V)
    (hG : ∀ (m n : ℕ) (c x : V), M.IsPrimitive m c → x ∈ stringLattice A M m c n →
      G x ∈ stringLattice A M m c n) {x : V} (hx : x ∈ N j) : G x ∈ N j := by
  have h : Submodule.span A (stringSet M N j) ≤ (N j).comap (G.restrictScalars A) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, s, m, c, hn, hcN, hc, hsm, -, rfl⟩
    have h1 := hN.stringLattice_le hpA hnil hFE hFE' hc hcN (n := n) (by omega)
    rw [Nat.sub_add_cancel hn] at h1
    exact h1 (hG m n c _ hc (stringVec_mem_stringLattice hsm))
  rw [hN.span_stringSet hpA hnil hFE hFE' hj] at h
  exact h hx

/-- Let `M.IsAdNilpotent` hold and let `p` be the image of an element of `𝔪`. Then `E F'`
preserves every `N j` with `j ≤ J`, also the last one. -/
theorem lower_flip_raise_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) {x : V}
    (hx : x ∈ N j) : E (F' x) ∈ N j :=
  hN.map_mem_of_forall_stringLattice hpA hnil hFE hFE' hj (E * F') (fun _ _ _ _ hc hx =>
    hFE.lower_mem_stringLattice hc.removeLeft_eq_zero (hFE'.flip_raise_mem_stringLattice hpA hc
      (hnil.adString_eq_zero (not_isOfFinOrder hpA) hc) hx)) hx

/-- Let `M.IsAdNilpotent` hold and let `p` be the image of an element of `𝔪`. Then `E' F`
preserves every `N j` with `j ≤ J`, also the last one. -/
theorem flip_lower_raise_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) {x : V}
    (hx : x ∈ N j) : E' (F x) ∈ N j :=
  hN.map_mem_of_forall_stringLattice hpA hnil hFE hFE' hj (E' * F) (fun _ _ _ _ hc hx =>
    hFE'.flip_lower_mem_stringLattice hpA hc (hnil.adString_eq_zero (not_isOfFinOrder hpA) hc)
      (hFE.raise_mem_stringLattice hc.removeLeft_eq_zero hx)) hx

/-- **Vectors killed by both lowering operators modulo the maximal ideal.** Let `M.IsAdNilpotent`
hold and let `p` be the image of an element of `𝔪`. If `E` and `E'` map `x ∈ N (j + 1)` into
`𝔪 N j`, then `x` is congruent modulo `𝔪 N (j + 1)` to a primitive vector of `N (j + 1)`. -/
theorem exists_isPrimitive_sub_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ}
    (hj : j + 1 ≤ J) {x : V} (hx : x ∈ N (j + 1)) (hE : E x ∈ maximalIdeal A • N j)
    (hE' : E' x ∈ maximalIdeal A • N j) :
    ∃ (m : ℕ) (c : V), M.IsPrimitive m c ∧ c ∈ N (j + 1) ∧
      x - c ∈ maximalIdeal A • N (j + 1) := by
  -- Write `x - F (E x) = ∑ κ_s (c s)`. The components with `s > 0` are in the family `𝔪 N`, because
  -- `E' (x - F (E x))` is, so that `x ≡ c 0`.
  have hmN := hN.smul (maximalIdeal A)
  have hFEx := hmN.raise hj hE
  have hyN := sub_mem hx (hN.raise_lower_mem hj hx)
  obtain ⟨c, hc, hc0, h⟩ := hN.exists_eq_sum_adString hpA hnil hj hyN (hFE.removeLeft_sub x)
  rw [h] at hyN
  have hcN := hN.mem_of_sum_adString_mem hpA hnil hFE hFE' hj hc hc0 hyN (Nat.zero_le _)
  have hy' : E' (∑ s ∈ range (j + 1 + 1), M.adString (c s) s) ∈ maximalIdeal A • N j := by
    rw [← h, map_sub]
    exact sub_mem hE' (hmN.flip_lower hj hFEx)
  have hsucc (s : ℕ) (hs : s ≤ j) : c (s + 1) ∈ maximalIdeal A • N (j - s) :=
    hmN.succ_mem_of_flip_lower_mem hpA hnil hFE hFE' (by omega)
      (fun hc hc0 hy _ hs => hmN.mem_of_sum_adString_mem hpA hnil hFE hFE' (by omega) hc hc0
        hy hs) hc hc0 hy' hs
  have hz := hmN.sum_succ_mem hpA hnil hFE hFE' hj hc hsucc
  obtain ⟨m, -, hm⟩ := exists_le_isPrimitive (hc 0) (hc0 0)
  refine ⟨m, c 0, hm, hcN, ?_⟩
  rw [sum_range_succ', adString_zero] at h
  rw [show x - c 0 = F (E x) + (x - F (E x) - c 0) by abel, h, add_sub_cancel_right]
  exact add_mem hFEx hz

end IsStringFamily

end TwoSidedBoson

end TauCeti
