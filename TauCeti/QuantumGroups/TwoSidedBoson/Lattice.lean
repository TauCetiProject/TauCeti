/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.Transition
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.Submodule.IdealSMul

/-!
# The lattice of a primitive vector and Kashiwara's operators on its two sides

Let `M` be a `TauCeti.TwoSidedBoson` with parameter `p` on a `K`-vector space `V`, and let `A` be a
local ring with maximal ideal `𝔪` mapping to `K`. A vector `c` generates the vectors
`l^(n-s) κ_s = M.stringVec c n s`. The `A`-span `Λ_n` of those with `s ≤ m` is
`TauCeti.TwoSidedBoson.stringLattice A M m c n`.

Kashiwara's operators for the left strings are operators `F` and `E` with `F l^(n) x = l^(n+1) x`
and `E l^(n+1) x = l^(n) x` for `x` in the kernel of the left removal operator `L`
(`TauCeti.TwoSidedBoson.IsStringOperators`). The operators `F'` and `E'` for the right strings are
the same for `M.flip`. If `L c = 0`, then `F` and `E` change `n` by one and keep `s`.

Now let `c` be primitive of weight `m ≥ 0` with `κ_(m+1) = 0`, and let `p` be the image of an
element of `𝔪`. Then the right strings span the same lattices `Λ_n`, and modulo `𝔪 Λ_(n+1)` the
operator `F'` maps `l^(n-s) κ_s` to `l^(n-s) κ_(s+1)` if `n < m`, and to `l^(n+1-s) κ_s` if `n ≥ m`.
This is the combinatorics of the two crystal structures on one string, and the relations between
`F`, `E`, `F'` and `E'` modulo `𝔪` follow from it.

## Main definitions

* `TauCeti.TwoSidedBoson.IsStringOperators`: Kashiwara's operators for the left strings.
* `TauCeti.TwoSidedBoson.stringLattice`: the lattice `Λ_n`.

## Main results

The results other than the first assume that `c` is primitive of weight `m` with `κ_(m+1) = 0` and
that `p` is the image of an element of `𝔪`.

* `TauCeti.TwoSidedBoson.IsStringOperators.raise_stringVec`,
  `TauCeti.TwoSidedBoson.IsStringOperators.lower_stringVec`: the operators `F` and `E` on the
  vectors `l^(n-s) κ_s`, if `L c = 0`.
* `TauCeti.TwoSidedBoson.stringLattice_flip`: the left and the right strings span the same lattice.
* `TauCeti.TwoSidedBoson.IsStringOperators.flip_raise_stringVec_sub_mem`,
  `TauCeti.TwoSidedBoson.IsStringOperators.flip_lower_stringVec_sub_mem`: the operators `F'` and
  `E'` on the vectors `l^(n-s) κ_s`, modulo `𝔪`.
* `TauCeti.TwoSidedBoson.IsStringOperators.stringLattice_succ_le`: `Λ_(n+1) ≤ F Λ_n + F' Λ_n`.
* `TauCeti.TwoSidedBoson.IsStringOperators.raise_flip_raise_stringVec_sub_mem_or`,
  `TauCeti.TwoSidedBoson.IsStringOperators.lower_flip_raise_stringVec_sub_mem_or`: the relations
  between the operators of the two sides on the vectors `l^(n-s) κ_s`, modulo `𝔪`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §3, for the operators `F` and `E` and the crystal lattice of the half algebra.
* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke
  Math. J. 71 (1993), for the comparison of the operators of the two sides on the crystal `B(∞)`.

Kashiwara compares the two sides with the help of tensor products of crystals. Here the comparison
is computed on one string, from the congruence of the left and the right strings.
-/

public section

noncomputable section

namespace TauCeti

namespace TwoSidedBoson

open IsLocalRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K}

/-- `F` and `E` are Kashiwara's raising and lowering operators for the left strings of `M`: they
change by one the exponent `n` of a vector `l^(n) x` with `L x = 0`, and `E x = 0`. The last
condition says that `1 - F E` has values in the kernel of `L`. The operators for the right strings
are those for `M.flip`. -/
structure IsStringOperators (M : TwoSidedBoson p V) (F E : Module.End K V) : Prop where
  /-- `F l^(n) x = l^(n+1) x` if `L x = 0`. -/
  raise (n : ℕ) (x : V) : M.removeLeft x = 0 → F (M.dividedLeft n x) = M.dividedLeft (n + 1) x
  /-- `E l^(n+1) x = l^(n) x` if `L x = 0`. -/
  lower (n : ℕ) (x : V) : M.removeLeft x = 0 → E (M.dividedLeft (n + 1) x) = M.dividedLeft n x
  /-- `E x = 0` if `L x = 0`. -/
  lower_eq_zero (x : V) : M.removeLeft x = 0 → E x = 0
  /-- `L (x - F (E x)) = 0` for every `x`. -/
  removeLeft_sub (x : V) : M.removeLeft (x - F (E x)) = 0

section Lattice

variable (A : Type*) [CommRing A] [Module A V] (M : TwoSidedBoson p V)

/-- The `A`-span of the vectors `l^(n-s) κ_s` with `s ≤ m`. Those with `s > n` are zero. -/
def stringLattice (m : ℕ) (c : V) (n : ℕ) : Submodule A V :=
  Submodule.span A (M.stringVec c n '' Set.Iic m)

theorem stringLattice_def (m : ℕ) (c : V) (n : ℕ) :
    stringLattice A M m c n = Submodule.span A (M.stringVec c n '' Set.Iic m) := (rfl)

variable {A M} {m : ℕ} {c : V}

/-- A submodule contains the lattice exactly when it contains the vectors `l^(n-s) κ_s`,
`s ≤ m`. -/
theorem stringLattice_le_iff {n : ℕ} {N : Submodule A V} :
    stringLattice A M m c n ≤ N ↔ ∀ s ≤ m, M.stringVec c n s ∈ N := by
  rw [stringLattice_def, Submodule.span_le, Set.image_subset_iff]
  exact Iff.rfl

/-- The vector `l^(n-s) κ_s`, `s ≤ m`, is in the lattice. -/
theorem stringVec_mem_stringLattice {n s : ℕ} (hs : s ≤ m) :
    M.stringVec c n s ∈ stringLattice A M m c n :=
  stringLattice_le_iff.1 le_rfl s hs

/-- The lattice is finitely generated. -/
theorem stringLattice_fg (n : ℕ) : (stringLattice A M m c n).FG := by
  rw [stringLattice_def]
  exact Submodule.fg_span ((Set.finite_Iic m).image _)

end Lattice

/-! ### The operators of the left strings -/

namespace IsStringOperators

variable {M : TwoSidedBoson p V} {F E : Module.End K V} {m : ℕ} {c : V}

/-- If `L c = 0` and `s ≤ n`, then `F` maps `l^(n-s) κ_s` to `l^(n+1-s) κ_s`. -/
theorem raise_stringVec (hFE : M.IsStringOperators F E) (hL : M.removeLeft c = 0) {n s : ℕ}
    (h : s ≤ n) : F (M.stringVec c n s) = M.stringVec c (n + 1) s := by
  rw [stringVec_of_le h, stringVec_of_le (h.trans n.le_succ), Nat.succ_sub h]
  exact hFE.raise _ _ (removeLeft_adString hL s)

/-- If `L c = 0`, then `E` maps `l^(n+1-s) κ_s` to `l^(n-s) κ_s`, which is `0` for `s > n`. -/
theorem lower_stringVec (hFE : M.IsStringOperators F E) (hL : M.removeLeft c = 0) (n s : ℕ) :
    E (M.stringVec c (n + 1) s) = M.stringVec c n s := by
  rcases lt_trichotomy s (n + 1) with h | rfl | h
  · have h' : s ≤ n := by omega
    rw [stringVec_of_le h.le, stringVec_of_le h', Nat.sub_add_comm h']
    exact hFE.lower _ _ (removeLeft_adString hL s)
  · rw [stringVec_self, stringVec_of_lt n.lt_succ_self]
    exact hFE.lower_eq_zero _ (removeLeft_adString hL _)
  · rw [stringVec_of_lt h, stringVec_of_lt (by omega), map_zero]

variable {A : Type*} [CommRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]

/-- If `L c = 0`, then `F` maps `Λ_n` into `Λ_(n+1)`. -/
theorem raise_mem_stringLattice (hFE : M.IsStringOperators F E) (hL : M.removeLeft c = 0) {n : ℕ}
    {x : V} (hx : x ∈ stringLattice A M m c n) : F x ∈ stringLattice A M m c (n + 1) := by
  have h : stringLattice A M m c n ≤
      (stringLattice A M m c (n + 1)).comap (F.restrictScalars A) := by
    refine stringLattice_le_iff.2 fun s hs => ?_
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
    rcases le_or_gt s n with h | h
    · rw [hFE.raise_stringVec hL h]
      exact stringVec_mem_stringLattice hs
    · rw [stringVec_of_lt h, map_zero]
      exact zero_mem _
  exact h hx

/-- If `L c = 0`, then `E` maps `Λ_(n+1)` into `Λ_n`. -/
theorem lower_mem_stringLattice (hFE : M.IsStringOperators F E) (hL : M.removeLeft c = 0) {n : ℕ}
    {x : V} (hx : x ∈ stringLattice A M m c (n + 1)) : E x ∈ stringLattice A M m c n := by
  have h : stringLattice A M m c (n + 1) ≤
      (stringLattice A M m c n).comap (E.restrictScalars A) := by
    refine stringLattice_le_iff.2 fun s hs => ?_
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, hFE.lower_stringVec hL]
    exact stringVec_mem_stringLattice hs
  exact h hx

end IsStringOperators

/-! ### The operators of the right strings -/

variable {M : TwoSidedBoson p V} {F E F' E' : Module.End K V} {m : ℕ} {c : V}
variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K] [Module A V] [IsScalarTower A K V]
variable (hpA : p ∈ IsLocalization.coeSubmodule K (maximalIdeal A)) (hc : M.IsPrimitive m c)
  (hm : M.adString c (m + 1) = 0)
include hpA hc hm

/-- Let `c` be primitive of weight `m` with `κ_(m+1) = 0`, and let `p` be the image of an
element of `𝔪`. For `t ≤ min n m`, the right string `r^(n-t) κ*_t` is congruent to the left
string `l^(n-s) κ_s` with `s = min (n - t) (m - t)`, modulo `𝔪 Λ_n`. -/
theorem flip_stringVec_sub_mem {n t : ℕ} (ht : t ≤ m) (htn : t ≤ n) :
    M.flip.stringVec c n t - M.stringVec c n (min (n - t) (m - t)) ∈
      maximalIdeal A • stringLattice A M m c n := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' htn
  obtain ⟨g, hg, hδ⟩ := exists_isCoord_sub_mem_coeSubmodule A hpA hc hm b ht
  rw [Nat.add_sub_cancel]
  have h := (isCoord_stringVec M c (n := b + t) (s := min b (m - t)) (m := m) (by omega)
    (by omega)).eq_sum
  rw [stringVec_add_self, hg.eq_sum, h, ← Finset.sum_sub_distrib]
  refine sum_mem fun s hs => ?_
  rw [← sub_smul, Pi.single_apply]
  exact Submodule.smul_mem_smul_of_mem_coeSubmodule (hδ s)
    (stringVec_mem_stringLattice (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)))

private theorem stringLattice_flip_le (n : ℕ) :
    stringLattice A M.flip m c n ≤ stringLattice A M m c n := by
  refine stringLattice_le_iff.2 fun t ht => ?_
  rcases le_or_gt t n with h | h
  · have h1 := Submodule.smul_le_right (flip_stringVec_sub_mem hpA hc hm ht h)
    exact (Submodule.sub_mem_iff_left _ (stringVec_mem_stringLattice (by omega))).1 h1
  · rw [stringVec_of_lt h]
    exact zero_mem _

/-- **The left and the right strings span the same lattice**, if `c` is primitive of weight `m` with
`κ_(m+1) = 0` and `p` is the image of an element of `𝔪`. -/
theorem stringLattice_flip (n : ℕ) : stringLattice A M.flip m c n = stringLattice A M m c n := by
  refine (stringLattice_flip_le hpA hc hm n).antisymm ?_
  have h := stringLattice_flip_le hpA hc.flip (flip_adString_eq_zero hc hm) n
  rwa [flip_flip] at h

namespace IsStringOperators

/-- Let `c` be primitive of weight `m` with `κ_(m+1) = 0`, and let `p` be the image of an
element of `𝔪`. Then the right raising operator `F'` maps `Λ_n` into `Λ_(n+1)`. -/
theorem flip_raise_mem_stringLattice (hFE' : M.flip.IsStringOperators F' E') {n : ℕ} {x : V}
    (hx : x ∈ stringLattice A M m c n) : F' x ∈ stringLattice A M m c (n + 1) := by
  rw [← stringLattice_flip hpA hc hm] at hx ⊢
  exact hFE'.raise_mem_stringLattice hc.flip.removeLeft_eq_zero hx

/-- Let `c` be primitive of weight `m` with `κ_(m+1) = 0`, and let `p` be the image of an
element of `𝔪`. Then the right lowering operator `E'` maps `Λ_(n+1)` into `Λ_n`. -/
theorem flip_lower_mem_stringLattice (hFE' : M.flip.IsStringOperators F' E') {n : ℕ} {x : V}
    (hx : x ∈ stringLattice A M m c (n + 1)) : E' x ∈ stringLattice A M m c n := by
  rw [← stringLattice_flip hpA hc hm] at hx ⊢
  exact hFE'.lower_mem_stringLattice hc.flip.removeLeft_eq_zero hx

omit hpA hc [IsLocalRing A] [Algebra A K] [IsScalarTower A K V] in
/-- If `κ_(m+1) = 0`, then the vectors `l^(n-s) κ_s` with `s > n` or `s > m` are zero. -/
private theorem stringVec_eq_zero {n s : ℕ} (h : ¬(s ≤ n ∧ s ≤ m)) : M.stringVec c n s = 0 := by
  rcases le_or_gt s n with hs | hs
  · exact stringVec_eq_zero_of_le hm (by omega)
  · exact stringVec_of_lt hs

/-- The left string `l^(n-s) κ_s` is congruent to the right string `r^(n-t) κ*_t` with
`t = min (n - s) (m - s)`. -/
private theorem stringVec_sub_flip_mem {n s : ℕ} (hsn : s ≤ n) (hsm : s ≤ m) :
    M.stringVec c n s - M.flip.stringVec c n (min (n - s) (m - s)) ∈
      maximalIdeal A • stringLattice A M m c n := by
  have h := flip_stringVec_sub_mem hpA hc.flip (flip_adString_eq_zero hc hm) hsm hsn
  rwa [flip_flip, stringLattice_flip hpA hc hm] at h

/-- **The right raising operator on the left strings.** Let `c` be primitive of weight `m` with
`κ_(m+1) = 0`, and let `p` be the image of an element of `𝔪`. Modulo `𝔪 Λ_(n+1)`, the operator `F'`
raises `s` when `n < m`, and keeps `s` when `n ≥ m`. -/
theorem flip_raise_stringVec_sub_mem (hFE' : M.flip.IsStringOperators F' E') (n s : ℕ) :
    F' (M.stringVec c n s) - M.stringVec c (n + 1) (if n < m then s + 1 else s) ∈
      maximalIdeal A • stringLattice A M m c (n + 1) := by
  by_cases hs : s ≤ n ∧ s ≤ m
  · have h1 := Submodule.map_mem_smul_of_forall_mem F'
      (fun _ => hFE'.flip_raise_mem_stringLattice hpA hc hm)
      (stringVec_sub_flip_mem hpA hc hm hs.1 hs.2)
    rw [map_sub, hFE'.raise_stringVec hc.flip.removeLeft_eq_zero (by omega)] at h1
    have h2 := flip_stringVec_sub_mem hpA hc hm (n := n + 1) (t := min (n - s) (m - s))
      (by omega) (by omega)
    rw [show min (n + 1 - min (n - s) (m - s)) (m - min (n - s) (m - s)) =
      if n < m then s + 1 else s by split_ifs <;> omega] at h2
    simpa using add_mem h1 h2
  · rw [stringVec_eq_zero hm hs, stringVec_eq_zero hm (by split_ifs <;> omega), map_zero, sub_zero]
    exact zero_mem _

/-- **The right lowering operator on the left strings.** Let `c` be primitive of weight `m` with
`κ_(m+1) = 0`, and let `p` be the image of an element of `𝔪`. Modulo `𝔪 Λ_n`, the operator `E'`
lowers `s` when `n < m`, with value `0` for `s = 0`, and keeps `s` when `n ≥ m`. -/
theorem flip_lower_stringVec_sub_mem (hFE' : M.flip.IsStringOperators F' E') (n s : ℕ) :
    E' (M.stringVec c (n + 1) s) -
        (if n < m then if s = 0 then 0 else M.stringVec c n (s - 1) else M.stringVec c n s) ∈
      maximalIdeal A • stringLattice A M m c n := by
  by_cases hs : s ≤ n + 1 ∧ s ≤ m
  · have h1 := Submodule.map_mem_smul_of_forall_mem E'
      (fun _ => hFE'.flip_lower_mem_stringLattice hpA hc hm)
      (stringVec_sub_flip_mem hpA hc hm hs.1 hs.2)
    rw [map_sub, hFE'.lower_stringVec hc.flip.removeLeft_eq_zero] at h1
    by_cases hz : n < m ∧ s = 0
    · obtain ⟨hn, rfl⟩ := hz
      rw [stringVec_of_lt (M := M.flip) (by omega)] at h1
      simpa [hn] using h1
    · have h2 := flip_stringVec_sub_mem hpA hc hm (n := n) (t := min (n + 1 - s) (m - s))
        (by omega) (by omega)
      have e : M.stringVec c n (min (n - min (n + 1 - s) (m - s)) (m - min (n + 1 - s) (m - s))) =
          if n < m then if s = 0 then 0 else M.stringVec c n (s - 1) else M.stringVec c n s := by
        split_ifs with h3 h4
        · exact absurd ⟨h3, h4⟩ hz
        · congr 1; omega
        · congr 1; omega
      rw [e] at h2
      simpa using add_mem h1 h2
  · have h0 : (if n < m then if s = 0 then 0 else M.stringVec c n (s - 1)
        else M.stringVec c n s) = 0 := by
      split_ifs
      · rfl
      · exact stringVec_eq_zero hm (by omega)
      · exact stringVec_eq_zero hm (by omega)
    rw [stringVec_eq_zero hm hs, h0, map_zero, sub_zero]
    exact zero_mem _

/-- Let `c` be primitive of weight `m` with `κ_(m+1) = 0`, and let `p` be the image of an
element of `𝔪`. Then `Λ_(n+1)` is contained in the sum of the images of `Λ_n` under the two
raising operators. -/
theorem stringLattice_succ_le (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') (n : ℕ) :
    stringLattice A M m c (n + 1) ≤ (stringLattice A M m c n).map (F.restrictScalars A) ⊔
      (stringLattice A M m c n).map (F'.restrictScalars A) := by
  -- By Nakayama's lemma it is enough to find the generators modulo `𝔪 Λ_(n+1)`. All but the one
  -- with `s = n + 1` are in the image of `F`, and that one is congruent to `F' κ_n`.
  refine Submodule.le_of_le_smul_of_le_jacobson (stringLattice_fg _)
    (ringJacobson_eq_maximalIdeal A).ge (stringLattice_le_iff.2 fun s hs => ?_)
  rcases lt_trichotomy s (n + 1) with h | rfl | h
  · rw [← hFE.raise_stringVec hc.removeLeft_eq_zero (Nat.lt_succ_iff.1 h)]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_map_of_mem (f := F.restrictScalars A) (stringVec_mem_stringLattice hs)))
  · have h1 := hFE'.flip_raise_stringVec_sub_mem hpA hc hm n n
    rw [ite_eq_left (by omega)] at h1
    have h2 := Submodule.mem_map_of_mem (f := F'.restrictScalars A)
      (stringVec_mem_stringLattice (A := A) (M := M) (c := c) (n := n) (n.le_succ.trans hs))
    rw [← sub_sub_cancel (F' (M.stringVec c n n)) (M.stringVec c (n + 1) (n + 1))]
    exact sub_mem (Submodule.mem_sup_left (Submodule.mem_sup_right h2)) (Submodule.mem_sup_right h1)
  · rw [stringVec_of_lt h]
    exact zero_mem _

/-- **Exchanging a left and a right raising operator.** Let `c` be primitive of weight `m` with
`κ_(m+1) = 0`, and let `p` be the image of an element of `𝔪`. For `y = l^(n-s) κ_s`, the vector
`F F' y` is congruent to `F' F y` or to `F' F' y` modulo `𝔪 Λ_(n+2)`. -/
theorem raise_flip_raise_stringVec_sub_mem_or (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') (n s : ℕ) :
    F (F' (M.stringVec c n s)) - F' (F (M.stringVec c n s)) ∈
        maximalIdeal A • stringLattice A M m c (n + 2) ∨
      F (F' (M.stringVec c n s)) - F' (F' (M.stringVec c n s)) ∈
        maximalIdeal A • stringLattice A M m c (n + 2) := by
  by_cases hs : s ≤ n ∧ s ≤ m
  swap
  · left
    simp [stringVec_eq_zero hm hs]
  have hL := hc.removeLeft_eq_zero
  have hy := hFE'.flip_raise_stringVec_sub_mem hpA hc hm n s
  have h1 := Submodule.map_mem_smul_of_forall_mem F (fun _ => hFE.raise_mem_stringLattice hL) hy
  rw [map_sub, hFE.raise_stringVec hL (by split_ifs <;> omega)] at h1
  by_cases hn : n + 1 = m
  · right
    have h2 := Submodule.map_mem_smul_of_forall_mem F'
      (fun _ => hFE'.flip_raise_mem_stringLattice hpA hc hm) hy
    have h3 := hFE'.flip_raise_stringVec_sub_mem hpA hc hm (n + 1) (if n < m then s + 1 else s)
    rw [ite_eq_right (c := n + 1 < m) (by omega)] at h3
    rw [map_sub] at h2
    simpa using sub_mem h1 (add_mem h2 h3)
  · left
    have h2 := hFE'.flip_raise_stringVec_sub_mem hpA hc hm (n + 1) s
    rw [← hFE.raise_stringVec hL hs.1, show (if n + 1 < m then s + 1 else s) =
      if n < m then s + 1 else s by split_ifs <;> omega] at h2
    simpa using sub_mem h1 h2

/-- **Lowering on the left after raising on the right.** Let `c` be primitive of weight `m` with
`κ_(m+1) = 0`, and let `p` be the image of an element of `𝔪`. Modulo `𝔪` times the lattices, for
`y = l^(n+1-s) κ_s` either `F' y ≡ F y`, or `E F' y ≡ F' E y`; in the second case either `E y = 0`
or `F F' E y ≡ F' y`. -/
theorem lower_flip_raise_stringVec_sub_mem_or (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') (n s : ℕ) :
    F' (M.stringVec c (n + 1) s) - F (M.stringVec c (n + 1) s) ∈
        maximalIdeal A • stringLattice A M m c (n + 2) ∨
      E (F' (M.stringVec c (n + 1) s)) - F' (E (M.stringVec c (n + 1) s)) ∈
          maximalIdeal A • stringLattice A M m c (n + 1) ∧
        (E (M.stringVec c (n + 1) s) = 0 ∨
          F (F' (E (M.stringVec c (n + 1) s))) - F' (M.stringVec c (n + 1) s) ∈
            maximalIdeal A • stringLattice A M m c (n + 2)) := by
  by_cases hs : s ≤ n + 1 ∧ s ≤ m
  swap
  · left
    simp [stringVec_eq_zero hm hs]
  have hL := hc.removeLeft_eq_zero
  have hy := hFE'.flip_raise_stringVec_sub_mem hpA hc hm (n + 1) s
  by_cases hn : n + 1 < m
  · right
    rw [ite_eq_left hn] at hy
    have h1 := Submodule.map_mem_smul_of_forall_mem E (fun _ => hFE.lower_mem_stringLattice hL) hy
    rw [map_sub, hFE.lower_stringVec hL] at h1
    have h2 := hFE'.flip_raise_stringVec_sub_mem hpA hc hm n s
    rw [ite_eq_left (by omega)] at h2
    rw [hFE.lower_stringVec hL]
    refine ⟨by simpa using sub_mem h1 h2, ?_⟩
    rcases hs.1.eq_or_lt with rfl | hlt
    · exact Or.inl (stringVec_of_lt n.lt_succ_self)
    · right
      have h3 := Submodule.map_mem_smul_of_forall_mem F
        (fun _ => hFE.raise_mem_stringLattice hL) h2
      rw [map_sub, hFE.raise_stringVec hL (by omega)] at h3
      simpa using sub_mem h3 hy
  · left
    rwa [ite_eq_right hn, ← hFE.raise_stringVec hL hs.1] at hy

/-- The degree-zero case of `lower_flip_raise_stringVec_sub_mem_or`, where `y = c` and `E c = 0`,
under the same hypotheses: either `F' c ≡ F c`, or `E F' c ≡ 0`. -/
theorem lower_flip_raise_sub_mem_or (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') :
    F' c - F c ∈ maximalIdeal A • stringLattice A M m c 1 ∨
      E (F' c) ∈ maximalIdeal A • stringLattice A M m c 0 := by
  have hL := hc.removeLeft_eq_zero
  have hy := hFE'.flip_raise_stringVec_sub_mem hpA hc hm 0 0
  by_cases hn : 0 < m
  · right
    have h1 := Submodule.map_mem_smul_of_forall_mem E (fun _ => hFE.lower_mem_stringLattice hL) hy
    rwa [ite_eq_left hn, map_sub, hFE.lower_stringVec hL, stringVec_of_lt Nat.one_pos, sub_zero,
      stringVec_self, adString_zero] at h1
  · left
    rwa [ite_eq_right hn, ← hFE.raise_stringVec hL le_rfl, stringVec_self, adString_zero] at hy

end IsStringOperators

end TwoSidedBoson

end TauCeti
