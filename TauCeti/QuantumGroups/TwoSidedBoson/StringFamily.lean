/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.Decomposition
public import TauCeti.QuantumGroups.TwoSidedBoson.Lattice
import TauCeti.RingTheory.Ideal.Operations.LinearMap
import TauCeti.RingTheory.LocalRing.MaximalIdeal.FiniteOrder

/-!
# Lattices stable under Kashiwara's operators on both sides

Let `M` be a `TauCeti.TwoSidedBoson` with parameter `p` on a `K`-vector space `V`, and let `A` be a
local ring with maximal ideal `𝔪` mapping to `K`, such that `p` is the image of an element of `𝔪`.
Let `F`, `E` and `F'`, `E'` be Kashiwara's operators for the left and for the right strings, and
suppose that `r - l S` is locally nilpotent on the kernel of the left removal operator
(`TauCeti.TwoSidedBoson.IsAdLocallyNilpotentOnKer`).

Let `N 0, …, N J` be `A`-submodules of `V` of weights `k, k - 2, …, k - 2J`, stable under the four
operators as far as these stay inside the range, such that `E` is zero on `N 0` and the power
`R^(j+1)` of the right removal operator is zero on `N j` (`TauCeti.TwoSidedBoson.IsStringFamily`).
This file shows that `N j` is spanned over `A` by the vectors `l^(n-s) κ_s` of the primitive vectors
`c ∈ N (j - n)`. So a property of the vectors of `N j` that is preserved under `A`-linear
combinations, for example that a linear map sends them into `N j`, can be checked on one string,
where the operators are known modulo `𝔪` (`TauCeti.QuantumGroups.TwoSidedBoson.Lattice`).

## Main definitions

* `TauCeti.TwoSidedBoson.IsStringFamily`: the hypotheses on the submodules.
* `TauCeti.TwoSidedBoson.stringSet`: the vectors `l^(n-s) κ_s` of the primitive vectors in the
  submodules.

## Main results

* `TauCeti.TwoSidedBoson.IsStringFamily.stringLattice_le`: the submodules contain the lattices of
  their primitive vectors.
* `TauCeti.TwoSidedBoson.IsStringFamily.span_stringSet`: the submodules are spanned by the strings
  of their primitive vectors.
* `TauCeti.TwoSidedBoson.IsStringFamily.E_F_eq_self`,
  `TauCeti.TwoSidedBoson.IsStringFamily.flipE_flipF_eq_self`: `E F = 1` and `E' F' = 1` on
  every `N j`.
* `TauCeti.TwoSidedBoson.IsStringFamily.E_flipF_mem`,
  `TauCeti.TwoSidedBoson.IsStringFamily.flipE_F_mem`: `E F'` and `E' F` preserve every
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

open Finset _root_.IsLocalRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K}

/-- Submodules `N 0, …, N J` of weights `k, k - 2, …, k - 2J`, stable under the operators `F`, `E`,
`F'` and `E'` as far as these stay inside the range, and such that `R^(j+1)` is zero on `N j` and
`E` is zero on `N 0`. The submodules `N j` with `j > J` play no role. -/
structure IsStringFamily {A : Type*} [Semiring A] [Module A V] (M : TwoSidedBoson p V)
    (F E F' E' : Module.End K V) (N : ℕ → Submodule A V) (k : ℤ) (J : ℕ) : Prop where
  /-- The vectors of `N j` have weight `k - 2j`. -/
  scale_eq {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) : M.scale x = p ^ (k - 2 * j) • x
  /-- The right removal operator is nilpotent on `N j`, of order at most `j + 1`. -/
  removeRight_pow {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) : (M.removeRight ^ (j + 1)) x = 0
  /-- `F` maps `N j` into `N (j + 1)`. -/
  F_mem {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N j) : F x ∈ N (j + 1)
  /-- `F'` maps `N j` into `N (j + 1)`. -/
  flipF_mem {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N j) : F' x ∈ N (j + 1)
  /-- `E` maps `N (j + 1)` into `N j`. -/
  E_mem {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N (j + 1)) : E x ∈ N j
  /-- `E'` maps `N (j + 1)` into `N j`. -/
  flipE_mem {j : ℕ} (hj : j < J) {x : V} (hx : x ∈ N (j + 1)) : E' x ∈ N j
  /-- `E` is zero on `N 0`. -/
  E_eq_zero {x : V} (hx : x ∈ N 0) : E x = 0

variable {M : TwoSidedBoson p V} {F E F' E' : Module.End K V} {k : ℤ} {J : ℕ}

section Semiring

variable {A : Type*} [Semiring A] [Module A V] {N : ℕ → Submodule A V}

/-- `E'` is zero on `N 0`: this follows from `R x = 0`. -/
theorem IsStringFamily.flipE_eq_zero (hN : IsStringFamily M F E F' E' N k J)
    (hFE' : M.flip.IsStringOperators F' E') {x : V} (hx : x ∈ N 0) : E' x = 0 :=
  hFE'.E_eq_zero x (by simpa using hN.removeRight_pow (Nat.zero_le J) hx)

/-- `F E` preserves every `N j` with `j ≤ J`. -/
theorem IsStringFamily.F_E_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J)
    {x : V} (hx : x ∈ N j) : F (E x) ∈ N j := by
  rcases j with _ | j
  · rw [hN.E_eq_zero hx, map_zero]
    exact zero_mem _
  · exact hN.F_mem hj (hN.E_mem hj hx)

/-- `F' E'` preserves every `N j` with `j ≤ J`. -/
theorem IsStringFamily.flipF_flipE_mem (hN : IsStringFamily M F E F' E' N k J)
    (hFE' : M.flip.IsStringOperators F' E') {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) :
    F' (E' x) ∈ N j := by
  rcases j with _ | j
  · rw [hN.flipE_eq_zero hFE' hx, map_zero]
    exact zero_mem _
  · exact hN.flipF_mem hj (hN.flipE_mem hj hx)

/-- `E^(j+1)` is zero on `N j`, for `j ≤ J`. -/
theorem IsStringFamily.E_pow_eq_zero (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J)
    {x : V} (hx : x ∈ N j) : (E ^ (j + 1)) x = 0 := by
  induction j generalizing x with
  | zero => simpa using hN.E_eq_zero hx
  | succ j ih => rw [pow_succ, mul_apply_eq_comp, ih (by omega) (hN.E_mem hj hx)]

/-- `E'^(j+1)` is zero on `N j`, for `j ≤ J`. -/
theorem IsStringFamily.flipE_pow_eq_zero (hN : IsStringFamily M F E F' E' N k J)
    (hFE' : M.flip.IsStringOperators F' E') {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) :
    (E' ^ (j + 1)) x = 0 := by
  induction j generalizing x with
  | zero => simpa using hN.flipE_eq_zero hFE' hx
  | succ j ih => rw [pow_succ, mul_apply_eq_comp, ih (by omega) (hN.flipE_mem hj hx)]

/-- `E F = 1` on every `N j` with `j ≤ J`, also on the last one. -/
theorem IsStringFamily.E_F_eq_self (hN : IsStringFamily M F E F' E' N k J)
    (hFE : M.IsStringOperators F E) {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) : E (F x) = x :=
  hFE.E_F_eq_self_of_pow_eq_zero (hN.E_pow_eq_zero hj hx)

/-- `E' F' = 1` on every `N j` with `j ≤ J`, also on the last one. -/
theorem IsStringFamily.flipE_flipF_eq_self (hN : IsStringFamily M F E F' E' N k J)
    (hFE' : M.flip.IsStringOperators F' E') {j : ℕ} (hj : j ≤ J) {x : V} (hx : x ∈ N j) :
    E' (F' x) = x :=
  hFE'.E_F_eq_self_of_pow_eq_zero (hN.flipE_pow_eq_zero hFE' hj hx)

/-- The vectors `l^(n-s) κ_s` in degree `j`, for `s ≤ min n m` and the primitive vectors `c` of
weight `m` in `N (j - n)`. -/
def stringSet (M : TwoSidedBoson p V) (N : ℕ → Submodule A V) (j : ℕ) : Set V :=
  {x | ∃ (n s m : ℕ) (c : V), n ≤ j ∧ c ∈ N (j - n) ∧ M.IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
    M.stringVec c n s = x}

theorem mem_stringSet {j : ℕ} {x : V} : x ∈ stringSet M N j ↔
    ∃ (n s m : ℕ) (c : V), n ≤ j ∧ c ∈ N (j - n) ∧ M.IsPrimitive m c ∧ s ≤ m ∧ s ≤ n ∧
      M.stringVec c n s = x := Iff.rfl

/-- Let `M.IsAdLocallyNilpotentOnKer` hold and let `p` be not a root of unity. A vector of `N j` in
the kernel of `L` is a sum of vectors `κ_s (c s)`, `s ≤ j`, with `c s` primitive of weight
`k - 2j + 2s`, and zero if this weight is less than `s`. -/
theorem IsStringFamily.exists_eq_sum_adString (hN : IsStringFamily M F E F' E' N k J)
    (hp : ¬IsOfFinOrder p) (hnil : M.IsAdLocallyNilpotentOnKer) {j : ℕ} (hj : j ≤ J) {y : V}
    (hy : y ∈ N j) (hL : M.removeLeft y = 0) :
    ∃ c : ℕ → V, (∀ s : ℕ, M.IsPrimitive (k - 2 * j + 2 * s) (c s)) ∧
      (∀ s : ℕ, k - 2 * j + 2 * s < s → c s = 0) ∧
      y = ∑ s ∈ range (j + 1), M.adString (c s) s :=
  hnil.exists_eq_sum_adString hp (j + 1) hL (hN.scale_eq hj hy) (hN.removeRight_pow hj hy)

variable [LinearMap.CompatibleSMul V V A K]

/-- Multiplying the submodules by an ideal of `A` keeps the stability. -/
theorem IsStringFamily.smul (hN : IsStringFamily M F E F' E' N k J) (I : Ideal A) :
    IsStringFamily M F E F' E' (fun j => I • N j) k J where
  scale_eq hj _ hx := hN.scale_eq hj (Submodule.smul_le_right hx)
  removeRight_pow hj _ hx := hN.removeRight_pow hj (Submodule.smul_le_right hx)
  F_mem hj _ hx := Submodule.map_mem_smul (fun _ => hN.F_mem hj) hx
  flipF_mem hj _ hx := Submodule.map_mem_smul (fun _ => hN.flipF_mem hj) hx
  E_mem hj _ hx := Submodule.map_mem_smul (fun _ => hN.E_mem hj) hx
  flipE_mem hj _ hx := Submodule.map_mem_smul (fun _ => hN.flipE_mem hj) hx
  E_eq_zero hx := hN.E_eq_zero (Submodule.smul_le_right hx)

end Semiring

/-- A primitive vector that is zero when its weight is less than `s` is primitive of a weight
`m ≥ s`: the zero vector is primitive of every weight. -/
private theorem exists_le_isPrimitive {w : ℤ} {c : V} {s : ℕ} (hc : M.IsPrimitive w c)
    (h0 : w < s → c = 0) : ∃ m : ℕ, s ≤ m ∧ M.IsPrimitive m c := by
  rcases lt_or_ge w s with h | h
  · rw [h0 h]
    exact ⟨s, le_rfl, M.isPrimitive_zero _⟩
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg s).trans h)
    exact ⟨m, by exact_mod_cast h, hc⟩

/-- If `r - l S` is locally nilpotent on the kernel of `L` and `p` is the image of an element of
`𝔪`, then `κ_(m+1) = 0` for a primitive vector of weight `m ≥ 0`. -/
private theorem adString_eq_zero_of_isPrimitive {A : Type*} [CommRing A]
    [IsLocalRing A] [Algebra A K]
    (hpA : p ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
    (hnil : M.IsAdLocallyNilpotentOnKer) {m : ℕ} {c : V} (hc : M.IsPrimitive m c) :
    M.adString c (m + 1) = 0 :=
  hnil.adString_eq_zero (IsLocalRing.not_isOfFinOrder_of_mem_coeSubmodule_maximalIdeal hpA) hc

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]
variable {N : ℕ → Submodule A V}

variable (hpA : p ∈ IsLocalization.coeSubmodule K (maximalIdeal A))
  (hFE : M.IsStringOperators F E) (hFE' : M.flip.IsStringOperators F' E')
include hpA hFE hFE'

namespace IsStringFamily

/-- Let `p` be the image of an element of `𝔪`. If `N i` contains the primitive vector `c` of weight
`m ≥ 0`, `κ_(m+1) = 0` and `i + n ≤ J`, then `N (i + n)` contains the lattice `Λ_n` of `c`. -/
theorem stringLattice_le (hN : IsStringFamily M F E F' E' N k J) {m i n : ℕ} {c : V}
    (hc : M.IsPrimitive m c) (hm : M.adString c (m + 1) = 0) (hcN : c ∈ N i) (hi : i + n ≤ J) :
    stringLattice A M m c n ≤ N (i + n) := by
  induction n with
  | zero =>
    refine stringLattice_le_iff.2 fun s _ => ?_
    rcases s with _ | s
    · simpa using hcN
    · rw [stringVec_of_lt s.succ_pos]
      exact zero_mem _
  | succ n ih =>
    refine (hFE.stringLattice_succ_le hpA hc hm hFE' n).trans (sup_le ?_ ?_) <;>
      refine Submodule.map_le_iff_le_comap.2 fun x hx => ?_ <;>
      rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
    · exact hN.F_mem (j := i + n) (by omega) (ih (by omega) hx)
    · exact hN.flipF_mem (j := i + n) (by omega) (ih (by omega) hx)

/-- Let `p` be the image of an element of `𝔪`. If `N i` contains the primitive vector `c` of weight
`m ≥ 0`, `κ_(m+1) = 0` and `i + s ≤ J`, then `N (i + s)` contains `κ_s`. -/
theorem adString_mem (hN : IsStringFamily M F E F' E' N k J) {m i s : ℕ} {c : V}
    (hc : M.IsPrimitive m c) (hm : M.adString c (m + 1) = 0) (hcN : c ∈ N i) (hi : i + s ≤ J) :
    M.adString c s ∈ N (i + s) := by
  rcases le_or_gt s m with hs | hs
  · rw [← stringVec_self]
    exact hN.stringLattice_le hpA hFE hFE' hc hm hcN hi (stringVec_mem_stringLattice hs)
  · rw [adString_eq_zero_of_le hm hs]
    exact zero_mem _

end IsStringFamily

variable (hnil : M.IsAdLocallyNilpotentOnKer)
include hnil

/-- `(1 - F E) E'` shifts the components of a vector in the kernel of `L` down by one, up to units
of `A`. -/
private theorem exists_units_flipE_sum {w : ℤ} {c : ℕ → V}
    (hc : ∀ s : ℕ, M.IsPrimitive (w + 2 * s) (c s)) (hc0 : ∀ s : ℕ, w + 2 * s < s → c s = 0) :
    ∃ u : ℕ → Aˣ, ∀ j : ℕ, E' (∑ s ∈ range (j + 1), M.adString (c s) s) -
        F (E (E' (∑ s ∈ range (j + 1), M.adString (c s) s))) =
      ∑ s ∈ range j, M.adString (algebraMap A K (u s) • c (s + 1)) s := by
  have hunit (s : ℕ) : ∃ u : Aˣ, E' (M.adString (c (s + 1)) (s + 1)) -
      F (E (E' (M.adString (c (s + 1)) (s + 1)))) = u • M.adString (c (s + 1)) s := by
    obtain ⟨m, hsm, hm⟩ := exists_le_isPrimitive (hc (s + 1)) (hc0 (s + 1))
    exact IsStringOperators.exists_units_flipE_adString_sub hpA hm
      (adString_eq_zero_of_isPrimitive hpA hnil hm) hFE hFE' hsm
  choose u hu using hunit
  refine ⟨u, fun j => ?_⟩
  rw [sum_range_succ', adString_zero, map_add, hFE'.E_eq_zero _ (hc 0).flip.removeLeft_eq_zero,
    add_zero]
  simp only [map_sum, ← sum_sub_distrib, hu, adString_smul]
  simp only [algebraMap_smul, Units.smul_def]

namespace IsStringFamily

/-- The step for the next two results: the components of positive depth. -/
private theorem succ_mem_of_flipE_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ}
    (hj : j ≤ J)
    (ih : ∀ {c : ℕ → V}, (∀ s : ℕ, M.IsPrimitive (k - 2 * j + 2 * s) (c s)) →
      (∀ s : ℕ, k - 2 * j + 2 * s < s → c s = 0) →
      ∑ s ∈ range (j + 1), M.adString (c s) s ∈ N j → ∀ {s : ℕ}, s ≤ j → c s ∈ N (j - s))
    {c : ℕ → V} (hc : ∀ s : ℕ, M.IsPrimitive (k - 2 * (j + 1 : ℕ) + 2 * s) (c s))
    (hc0 : ∀ s : ℕ, k - 2 * (j + 1 : ℕ) + 2 * s < s → c s = 0)
    (hy : E' (∑ s ∈ range (j + 1 + 1), M.adString (c s) s) ∈ N j) {s : ℕ} (hs : s ≤ j) :
    c (s + 1) ∈ N (j - s) := by
  obtain ⟨u, hu⟩ := exists_units_flipE_sum (A := A) hpA hFE hFE' hnil hc hc0
  have h1 := sub_mem hy (hN.F_E_mem hj hy)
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
    hnil.eq_zero_of_isPrimitive
      (IsLocalRing.not_isOfFinOrder_of_mem_coeSubmodule_maximalIdeal hpA) hw (hc (s + 1))
  have h := hN.adString_mem hpA hFE hFE' hm (adString_eq_zero_of_isPrimitive hpA hnil hm)
    (hsucc s hs') (s := s + 1) (by omega)
  rwa [show j - s + (s + 1) = j + 1 by omega] at h

/-- Let `M.IsAdLocallyNilpotentOnKer` hold and let `p` be the image of an element of `𝔪`. If a
vector `∑ κ_s (c s)` is in `N j`, with `c s` primitive of weight `k - 2j + 2s`, and zero if this
weight is less than `s`, then `c s ∈ N (j - s)`. -/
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
      hN.succ_mem_of_flipE_mem hpA hFE hFE' hnil (by omega)
        (fun hc hc0 hy _ hs => ih (by omega) hc hc0 hy hs) hc hc0 (hN.flipE_mem hj hy) hs
    rcases s with _ | s
    · rw [sum_range_succ', adString_zero] at hy
      exact (Submodule.add_mem_iff_right _
        (hN.sum_succ_mem hpA hFE hFE' hnil hj hc hsucc)).1 hy
    · rw [Nat.succ_sub_succ]
      exact hsucc s (by omega)

/-- A vector of `N j` in the kernel of `L` is in the span of the strings of the primitive vectors
in the submodules. -/
private theorem mem_span_stringSet_of_removeLeft_eq_zero (hN : IsStringFamily M F E F' E' N k J)
    {j : ℕ} (hj : j ≤ J) {y : V} (hy : y ∈ N j) (hL : M.removeLeft y = 0) :
    y ∈ Submodule.span A (stringSet M N j) := by
  obtain ⟨c, hc, hc0, rfl⟩ := hN.exists_eq_sum_adString
    (IsLocalRing.not_isOfFinOrder_of_mem_coeSubmodule_maximalIdeal hpA) hnil hj hy hL
  refine sum_mem fun s hs => ?_
  have hs' : s ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hs)
  obtain ⟨m, hsm, hm⟩ := exists_le_isPrimitive (hc s) (hc0 s)
  exact Submodule.subset_span (mem_stringSet.2 ⟨s, s, m, c s, hs',
    hN.mem_of_sum_adString_mem hpA hFE hFE' hnil hj hc hc0 hy hs', hm, hsm, le_rfl,
    stringVec_self s⟩)

/-- **The submodules are spanned by the strings of their primitive vectors**, if
`M.IsAdLocallyNilpotentOnKer` holds and `p` is the image of an element of `𝔪`. -/
theorem span_stringSet (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) :
    Submodule.span A (stringSet M N j) = N j := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · intro x hx
    obtain ⟨n, s, m, c, hn, hcN, hc, hsm, -, rfl⟩ := mem_stringSet.1 hx
    have h := hN.stringLattice_le hpA hFE hFE' hc
      (adString_eq_zero_of_isPrimitive hpA hnil hc) hcN (n := n) (by omega)
    rw [Nat.sub_add_cancel hn] at h
    exact SetLike.mem_coe.2 (h (stringVec_mem_stringLattice hsm))
  induction j with
  | zero =>
    intro x hx
    refine hN.mem_span_stringSet_of_removeLeft_eq_zero hpA hFE hFE' hnil hj hx ?_
    simpa [hN.E_eq_zero hx] using hFE.removeLeft_sub x
  | succ j ih =>
    intro x hx
    have h1 : Submodule.span A (stringSet M N j) ≤
        (Submodule.span A (stringSet M N (j + 1))).comap (F.restrictScalars A) := by
      refine Submodule.span_le.2 ?_
      intro x hx
      obtain ⟨n, s, m, c, hn, hcN, hc, hsm, hsn, rfl⟩ := mem_stringSet.1 hx
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply]
      exact Submodule.subset_span (mem_stringSet.2 ⟨n + 1, s, m, c, by omega,
        by rwa [Nat.succ_sub_succ], hc, hsm, by omega,
        (hFE.F_stringVec hc.removeLeft_eq_zero hsn).symm⟩)
    have h2 := hN.mem_span_stringSet_of_removeLeft_eq_zero hpA hFE hFE' hnil hj
      (sub_mem hx (hN.F_E_mem hj hx)) (hFE.removeLeft_sub x)
    rw [← sub_add_cancel x (F (E x))]
    have h3 := h1 (ih (by omega) (hN.E_mem hj hx))
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply] at h3
    exact add_mem h2 h3

/-- Let `M.IsAdLocallyNilpotentOnKer` hold and let `p` be the image of an element of `𝔪`. An
`A`-linear map that preserves the lattices of the primitive vectors of weight `m ≥ 0` preserves
every `N j`, `j ≤ J`. -/
theorem map_mem_of_forall_stringLattice (hN : IsStringFamily M F E F' E' N k J) {j : ℕ}
    (hj : j ≤ J) (G : V →ₗ[A] V)
    (hG : ∀ (m n : ℕ) (c x : V), M.IsPrimitive m c → x ∈ stringLattice A M m c n →
      G x ∈ stringLattice A M m c n) {x : V} (hx : x ∈ N j) : G x ∈ N j := by
  have h : Submodule.span A (stringSet M N j) ≤ (N j).comap G := by
    refine Submodule.span_le.2 ?_
    intro x hx
    obtain ⟨n, s, m, c, hn, hcN, hc, hsm, -, rfl⟩ := mem_stringSet.1 hx
    have h1 := hN.stringLattice_le hpA hFE hFE' hc
      (adString_eq_zero_of_isPrimitive hpA hnil hc) hcN (n := n) (by omega)
    rw [Nat.sub_add_cancel hn] at h1
    exact SetLike.mem_coe.2 (Submodule.mem_comap.2 (h1 (hG m n c _ hc
      (stringVec_mem_stringLattice hsm))))
  rw [hN.span_stringSet hpA hFE hFE' hnil hj] at h
  exact Submodule.mem_comap.1 (h hx)

/-- Let `M.IsAdLocallyNilpotentOnKer` hold and let `p` be the image of an element of `𝔪`. Then
`E F'` preserves every `N j` with `j ≤ J`, also the last one. -/
theorem E_flipF_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) {x : V}
    (hx : x ∈ N j) : E (F' x) ∈ N j := by
  simpa only [LinearMap.restrictScalars_apply, mul_apply_eq_comp] using
    hN.map_mem_of_forall_stringLattice hpA hFE hFE' hnil hj ((E * F').restrictScalars A)
      (fun _ _ _ _ hc hx => by
        simpa using hFE.E_mem_stringLattice hc.removeLeft_eq_zero
          (hFE'.flipF_mem_stringLattice hpA hc (adString_eq_zero_of_isPrimitive hpA hnil hc) hx)) hx

/-- Let `M.IsAdLocallyNilpotentOnKer` hold and let `p` be the image of an element of `𝔪`. Then
`E' F` preserves every `N j` with `j ≤ J`, also the last one. -/
theorem flipE_F_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ} (hj : j ≤ J) {x : V}
    (hx : x ∈ N j) : E' (F x) ∈ N j := by
  simpa only [LinearMap.restrictScalars_apply, mul_apply_eq_comp] using
    hN.map_mem_of_forall_stringLattice hpA hFE hFE' hnil hj ((E' * F).restrictScalars A)
      (fun _ _ _ _ hc hx => by
        simpa using hFE'.flipE_mem_stringLattice hpA hc
          (adString_eq_zero_of_isPrimitive hpA hnil hc)
          (hFE.F_mem_stringLattice hc.removeLeft_eq_zero hx)) hx

/-- **Vectors killed by both raising operators modulo the maximal ideal.** Let
`M.IsAdLocallyNilpotentOnKer` hold and let `p` be the image of an element of `𝔪`. If `E` and `E'`
map `x ∈ N (j + 1)` into `𝔪 N j`, then `x` is congruent modulo `𝔪 N (j + 1)` to a primitive
vector of `N (j + 1)`. -/
theorem exists_isPrimitive_sub_mem (hN : IsStringFamily M F E F' E' N k J) {j : ℕ}
    (hj : j + 1 ≤ J) {x : V} (hx : x ∈ N (j + 1)) (hE : E x ∈ maximalIdeal A • N j)
    (hE' : E' x ∈ maximalIdeal A • N j) :
    ∃ (m : ℕ) (c : V), M.IsPrimitive m c ∧ c ∈ N (j + 1) ∧
      x - c ∈ maximalIdeal A • N (j + 1) := by
  -- Write `x - F (E x) = ∑ κ_s (c s)`. The components with `s > 0` are in the family `𝔪 N`, because
  -- `E' (x - F (E x))` is, so that `x ≡ c 0`.
  have hmN := hN.smul (maximalIdeal A)
  have hFEx := hmN.F_mem hj hE
  have hyN := sub_mem hx (hN.F_E_mem hj hx)
  obtain ⟨c, hc, hc0, h⟩ := hN.exists_eq_sum_adString
    (IsLocalRing.not_isOfFinOrder_of_mem_coeSubmodule_maximalIdeal hpA) hnil hj hyN
    (hFE.removeLeft_sub x)
  rw [h] at hyN
  have hcN := hN.mem_of_sum_adString_mem hpA hFE hFE' hnil hj hc hc0 hyN (Nat.zero_le _)
  have hy' : E' (∑ s ∈ range (j + 1 + 1), M.adString (c s) s) ∈ maximalIdeal A • N j := by
    rw [← h, map_sub]
    exact sub_mem hE' (hmN.flipE_mem hj hFEx)
  have hsucc (s : ℕ) (hs : s ≤ j) : c (s + 1) ∈ maximalIdeal A • N (j - s) :=
    hmN.succ_mem_of_flipE_mem hpA hFE hFE' hnil (by omega)
      (fun hc hc0 hy _ hs => hmN.mem_of_sum_adString_mem hpA hFE hFE' hnil (by omega) hc hc0
        hy hs) hc hc0 hy' hs
  have hz := hmN.sum_succ_mem hpA hFE hFE' hnil hj hc hsucc
  obtain ⟨m, -, hm⟩ := exists_le_isPrimitive (hc 0) (hc0 0)
  refine ⟨m, c 0, hm, hcN, ?_⟩
  rw [sum_range_succ', adString_zero] at h
  rw [show x - c 0 = F (E x) + (x - F (E x) - c 0) by abel, h, add_sub_cancel_right]
  exact add_mem hFEx hz

end IsStringFamily

end TwoSidedBoson

end TauCeti
