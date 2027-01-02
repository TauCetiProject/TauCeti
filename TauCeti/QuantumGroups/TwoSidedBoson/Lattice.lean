/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.Transition
import Mathlib.RingTheory.Nakayama
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.Ideal.Operations.LinearMap
import TauCeti.RingTheory.Ideal.Operations.SMul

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

* `TauCeti.TwoSidedBoson.stringLattice`: the lattice `Λ_n`.

## Main results

* `TauCeti.TwoSidedBoson.IsStringOperators.F_mem_stringLattice`,
  `TauCeti.TwoSidedBoson.IsStringOperators.E_mem_stringLattice`: if `L c = 0`, then `F` maps `Λ_n`
  into `Λ_(n+1)`, and `E` maps `Λ_(n+1)` into `Λ_n`.
* `TauCeti.TwoSidedBoson.IsStringOperators.sub_mem_span_adString`: if `L c = 0`, then `1 - F E` maps
  `Λ_n` into the line of `κ_n`.

The following results assume that `c` is primitive of weight `m` with `κ_(m+1) = 0` and that `p` is
the image of an element of `𝔪`.

* `TauCeti.TwoSidedBoson.stringLattice_flip`: the left and the right strings span the same lattice.
* `TauCeti.TwoSidedBoson.flip_stringVec_sub_mem`, `TauCeti.TwoSidedBoson.stringVec_sub_flip_mem`:
  each right string is congruent to a left string modulo `𝔪`, and conversely.
* `TauCeti.TwoSidedBoson.IsStringOperators.flipF_stringVec_sub_mem`,
  `TauCeti.TwoSidedBoson.IsStringOperators.flipE_stringVec_succ_sub_mem`: the operators `F'` and
  `E'` on the vectors `l^(n-s) κ_s`, modulo `𝔪`.
* `TauCeti.TwoSidedBoson.IsStringOperators.stringLattice_succ_le`: `Λ_(n+1) ≤ F Λ_n + F' Λ_n`.
* `TauCeti.TwoSidedBoson.IsStringOperators.F_flipF_stringVec_sub_mem_or`,
  `TauCeti.TwoSidedBoson.IsStringOperators.E_flipF_stringVec_succ_sub_mem_or`: the relations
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

section Lattice

variable (A : Type*) [Semiring A] [Module A V] (M : TwoSidedBoson p V)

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
  simp only [stringLattice_def, Submodule.span_image_le_iff, Set.mem_Iic]

/-- The vector `l^(n-s) κ_s`, `s ≤ m`, is in the lattice. -/
theorem stringVec_mem_stringLattice {n s : ℕ} (hs : s ≤ m) :
    M.stringVec c n s ∈ stringLattice A M m c n :=
  stringLattice_le_iff.1 le_rfl s hs

/-- The elements of the lattice are the combinations of the vectors `l^(n-s) κ_s`, `s ≤ m`, with
coefficients in `A`. -/
theorem mem_stringLattice_iff {n : ℕ} {x : V} : x ∈ stringLattice A M m c n ↔
    ∃ a : ℕ → A, x = ∑ s ∈ Finset.range (m + 1), a s • M.stringVec c n s := by
  rw [stringLattice_def, ← Finset.coe_Iic, ← Nat.range_succ_eq_Iic,
    Submodule.mem_span_image_finset_iff_exists_fun']
  simp only [eq_comm]

/-- The lattice is finitely generated. -/
theorem stringLattice_fg (n : ℕ) : (stringLattice A M m c n).FG := by
  rw [stringLattice_def]
  exact Submodule.fg_span ((Set.finite_Iic m).image _)

end Lattice

/-! ### The operators of the left strings -/

namespace IsStringOperators

variable {M : TwoSidedBoson p V} {F E : Module.End K V} {m : ℕ} {c : V}
variable {A : Type*} [Semiring A] [Module A V] [LinearMap.CompatibleSMul V V A K]

/-- If `L c = 0`, then `F` maps `Λ_n` into `Λ_(n+1)`. -/
theorem F_mem_stringLattice (hFE : M.IsStringOperators F E) (hL : M.removeLeft c = 0) {n : ℕ}
    {x : V} (hx : x ∈ stringLattice A M m c n) : F x ∈ stringLattice A M m c (n + 1) := by
  have h : stringLattice A M m c n ≤
      (stringLattice A M m c (n + 1)).comap (F.restrictScalars A) := by
    refine stringLattice_le_iff.2 fun s hs => ?_
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
    rcases le_or_gt s n with h | h
    · rw [hFE.F_stringVec hL h]
      exact stringVec_mem_stringLattice hs
    · rw [stringVec_of_lt h, map_zero]
      exact zero_mem _
  simpa only [Submodule.mem_comap, LinearMap.restrictScalars_apply] using h hx

/-- If `L c = 0`, then `E` maps `Λ_(n+1)` into `Λ_n`. -/
theorem E_mem_stringLattice (hFE : M.IsStringOperators F E) (hL : M.removeLeft c = 0) {n : ℕ}
    {x : V} (hx : x ∈ stringLattice A M m c (n + 1)) : E x ∈ stringLattice A M m c n := by
  have h : stringLattice A M m c (n + 1) ≤
      (stringLattice A M m c n).comap (E.restrictScalars A) := by
    refine stringLattice_le_iff.2 fun s hs => ?_
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, hFE.E_stringVec_succ hL]
    exact stringVec_mem_stringLattice hs
  simpa only [Submodule.mem_comap, LinearMap.restrictScalars_apply] using h hx

/-- If `L c = 0`, then `1 - F E` maps the lattice `Λ_n` of `c` into the line of `κ_n`. -/
theorem sub_mem_span_adString (hFE : M.IsStringOperators F E)
    (hL : M.removeLeft c = 0) {n : ℕ} {x : V} (hx : x ∈ stringLattice A M m c n) :
    x - F (E x) ∈ Submodule.span A {M.adString c n} := by
  have h : stringLattice A M m c n ≤ (Submodule.span A {M.adString c n}).comap
      ((1 - F * E : Module.End K V).restrictScalars A) := by
    refine stringLattice_le_iff.2 fun s _ => ?_
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.sub_apply,
      one_apply_eq_self, mul_apply_eq_comp]
    rcases lt_trichotomy s n with h | rfl | h
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt h)
      rw [hFE.E_stringVec_succ hL, hFE.F_stringVec hL (by omega), sub_self]
      exact zero_mem _
    · rw [stringVec_self, hFE.E_eq_zero _ (removeLeft_adString hL s), map_zero, sub_zero]
      exact Submodule.mem_span_singleton_self _
    · rw [stringVec_of_lt h, map_zero, map_zero, sub_zero]
      exact zero_mem _
  simpa only [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.sub_apply,
    one_apply_eq_self, mul_apply_eq_comp] using h hx

/-- Let `I` be an ideal in the Jacobson radical of `A`. If `L c = 0` and `x` is congruent to `κ_n`
modulo `I Λ_n`, then `(1 - F E) x` is a unit multiple of `κ_n`. -/
theorem exists_units_sub_eq_smul_adString {A : Type*} [Ring A] [Module A V]
    [LinearMap.CompatibleSMul V V A K] {I : Ideal A} (hI : I ≤ Ring.jacobson A)
    (hFE : M.IsStringOperators F E) (hL : M.removeLeft c = 0) {n : ℕ} {x : V}
    (hx : x - M.adString c n ∈ I • stringLattice A M m c n) :
    ∃ u : Aˣ, x - F (E x) = u • M.adString c n := by
  refine Submodule.exists_units_smul_eq_of_sub_mem_smul_span_singleton hI ?_
  have h := Submodule.map_mem_smul (g := (1 - F * E : Module.End K V)) (fun y hy => by
    simpa only [LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp] using
      hFE.sub_mem_span_adString hL hy) hx
  simpa [hFE.E_eq_zero _ (removeLeft_adString hL n), sub_right_comm] using h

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

/-- Let `c` be primitive of weight `m` with `κ_(m+1) = 0`, and let `p` be the image of an
element of `𝔪`. For `s ≤ min n m`, the left string `l^(n-s) κ_s` is congruent to the right
string `r^(n-t) κ*_t` with `t = min (n - s) (m - s)`, modulo `𝔪 Λ_n`. -/
theorem stringVec_sub_flip_mem {n s : ℕ} (hsn : s ≤ n) (hsm : s ≤ m) :
    M.stringVec c n s - M.flip.stringVec c n (min (n - s) (m - s)) ∈
      maximalIdeal A • stringLattice A M m c n := by
  have h := flip_stringVec_sub_mem hpA hc.flip (flip_adString_eq_zero hc hm) hsm hsn
  rwa [flip_flip, stringLattice_flip hpA hc hm] at h

namespace IsStringOperators

/-- Let `c` be primitive of weight `m` with `κ_(m+1) = 0`, and let `p` be the image of an
element of `𝔪`. Then the right lowering operator `F'` maps `Λ_n` into `Λ_(n+1)`. -/
theorem flipF_mem_stringLattice (hFE' : M.flip.IsStringOperators F' E') {n : ℕ} {x : V}
    (hx : x ∈ stringLattice A M m c n) : F' x ∈ stringLattice A M m c (n + 1) := by
  rw [← stringLattice_flip hpA hc hm] at hx ⊢
  exact hFE'.F_mem_stringLattice hc.flip.removeLeft_eq_zero hx

/-- Let `c` be primitive of weight `m` with `κ_(m+1) = 0`, and let `p` be the image of an
element of `𝔪`. Then the right raising operator `E'` maps `Λ_(n+1)` into `Λ_n`. -/
theorem flipE_mem_stringLattice (hFE' : M.flip.IsStringOperators F' E') {n : ℕ} {x : V}
    (hx : x ∈ stringLattice A M m c (n + 1)) : E' x ∈ stringLattice A M m c n := by
  rw [← stringLattice_flip hpA hc hm] at hx ⊢
  exact hFE'.E_mem_stringLattice hc.flip.removeLeft_eq_zero hx

omit hpA hc [IsLocalRing A] [Algebra A K] [IsScalarTower A K V] in
/-- If `κ_(m+1) = 0`, then the vectors `l^(n-s) κ_s` with `s > n` or `s > m` are zero. -/
private theorem stringVec_eq_zero {n s : ℕ} (h : ¬(s ≤ n ∧ s ≤ m)) : M.stringVec c n s = 0 := by
  rcases le_or_gt s n with hs | hs
  · exact stringVec_eq_zero_of_le hm (by omega)
  · exact stringVec_of_lt hs

/-- **The right lowering operator on the left strings.** Let `c` be primitive of weight `m` with
`κ_(m+1) = 0`, and let `p` be the image of an element of `𝔪`. Modulo `𝔪 Λ_(n+1)`, the operator `F'`
increases `s` by one when `n < m`, and keeps `s` when `n ≥ m`. -/
theorem flipF_stringVec_sub_mem (hFE' : M.flip.IsStringOperators F' E') (n s : ℕ) :
    F' (M.stringVec c n s) - M.stringVec c (n + 1) (if n < m then s + 1 else s) ∈
      maximalIdeal A • stringLattice A M m c (n + 1) := by
  by_cases hs : s ≤ n ∧ s ≤ m
  · have h1 := Submodule.map_mem_smul
      (fun _ => hFE'.flipF_mem_stringLattice hpA hc hm)
      (stringVec_sub_flip_mem hpA hc hm hs.1 hs.2)
    rw [map_sub, hFE'.F_stringVec hc.flip.removeLeft_eq_zero (by omega)] at h1
    have h2 := flip_stringVec_sub_mem hpA hc hm (n := n + 1) (t := min (n - s) (m - s))
      (by omega) (by omega)
    rw [show min (n + 1 - min (n - s) (m - s)) (m - min (n - s) (m - s)) =
      if n < m then s + 1 else s by split_ifs <;> omega] at h2
    simpa using add_mem h1 h2
  · rw [stringVec_eq_zero hm hs, stringVec_eq_zero hm (by split_ifs <;> omega), map_zero, sub_zero]
    exact zero_mem _

/-- **The right raising operator on the left strings.** Let `c` be primitive of weight `m` with
`κ_(m+1) = 0`, and let `p` be the image of an element of `𝔪`. Modulo `𝔪 Λ_n`, the operator `E'`
decreases `s` by one when `n < m`, with value `0` for `s = 0`, and keeps `s` when `n ≥ m`. -/
theorem flipE_stringVec_succ_sub_mem (hFE' : M.flip.IsStringOperators F' E') (n s : ℕ) :
    E' (M.stringVec c (n + 1) s) -
        (if n < m then if s = 0 then 0 else M.stringVec c n (s - 1) else M.stringVec c n s) ∈
      maximalIdeal A • stringLattice A M m c n := by
  by_cases hs : s ≤ n + 1 ∧ s ≤ m
  · have h1 := Submodule.map_mem_smul
      (fun _ => hFE'.flipE_mem_stringLattice hpA hc hm)
      (stringVec_sub_flip_mem hpA hc hm hs.1 hs.2)
    rw [map_sub, hFE'.E_stringVec_succ hc.flip.removeLeft_eq_zero] at h1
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
lowering operators. -/
theorem stringLattice_succ_le (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') (n : ℕ) :
    stringLattice A M m c (n + 1) ≤ (stringLattice A M m c n).map (F.restrictScalars A) ⊔
      (stringLattice A M m c n).map (F'.restrictScalars A) := by
  -- By Nakayama's lemma it is enough to find the generators modulo `𝔪 Λ_(n+1)`. All but the one
  -- with `s = n + 1` are in the image of `F`, and that one is congruent to `F' κ_n`.
  refine Submodule.le_of_le_smul_of_le_jacobson (stringLattice_fg _)
    (ringJacobson_eq_maximalIdeal A).ge (stringLattice_le_iff.2 fun s hs => ?_)
  rcases lt_trichotomy s (n + 1) with h | rfl | h
  · rw [← hFE.F_stringVec hc.removeLeft_eq_zero (Nat.lt_succ_iff.1 h)]
    have h1 := Submodule.mem_map_of_mem (f := F.restrictScalars A)
      (stringVec_mem_stringLattice (A := A) (M := M) (c := c) (n := n) hs)
    rw [LinearMap.restrictScalars_apply] at h1
    exact Submodule.mem_sup_left (Submodule.mem_sup_left h1)
  · have h1 := hFE'.flipF_stringVec_sub_mem hpA hc hm n n
    rw [ite_eq_left (by omega)] at h1
    have h2 := Submodule.mem_map_of_mem (f := F'.restrictScalars A)
      (stringVec_mem_stringLattice (A := A) (M := M) (c := c) (n := n) (n.le_succ.trans hs))
    rw [LinearMap.restrictScalars_apply] at h2
    rw [← sub_sub_cancel (F' (M.stringVec c n n)) (M.stringVec c (n + 1) (n + 1))]
    exact sub_mem (Submodule.mem_sup_left (Submodule.mem_sup_right h2)) (Submodule.mem_sup_right h1)
  · rw [stringVec_of_lt h]
    exact zero_mem _

/-- **Exchanging a left and a right lowering operator.** Let `c` be primitive of weight `m` with
`κ_(m+1) = 0`, and let `p` be the image of an element of `𝔪`. For `y = l^(n-s) κ_s`, the vector
`F F' y` is congruent to `F' F y` or to `F' F' y` modulo `𝔪 Λ_(n+2)`. -/
theorem F_flipF_stringVec_sub_mem_or (hFE : M.IsStringOperators F E)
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
  have hy := hFE'.flipF_stringVec_sub_mem hpA hc hm n s
  have h1 := Submodule.map_mem_smul (fun _ => hFE.F_mem_stringLattice hL) hy
  rw [map_sub, hFE.F_stringVec hL (by split_ifs <;> omega)] at h1
  by_cases hn : n + 1 = m
  · right
    have h2 := Submodule.map_mem_smul
      (fun _ => hFE'.flipF_mem_stringLattice hpA hc hm) hy
    have h3 := hFE'.flipF_stringVec_sub_mem hpA hc hm (n + 1) (if n < m then s + 1 else s)
    rw [ite_eq_right (c := n + 1 < m) (by omega)] at h3
    rw [map_sub] at h2
    simpa using sub_mem h1 (add_mem h2 h3)
  · left
    have h2 := hFE'.flipF_stringVec_sub_mem hpA hc hm (n + 1) s
    rw [← hFE.F_stringVec hL hs.1, show (if n + 1 < m then s + 1 else s) =
      if n < m then s + 1 else s by split_ifs <;> omega] at h2
    simpa using sub_mem h1 h2

/-- **Raising on the left after lowering on the right.** Let `c` be primitive of weight `m` with
`κ_(m+1) = 0`, and let `p` be the image of an element of `𝔪`. Modulo `𝔪` times the lattices, for
`y = l^(n+1-s) κ_s` either `F' y ≡ F y`, or `E F' y ≡ F' E y`; in the second case either `E y = 0`
or `F F' E y ≡ F' y`. -/
theorem E_flipF_stringVec_succ_sub_mem_or (hFE : M.IsStringOperators F E)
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
  have hy := hFE'.flipF_stringVec_sub_mem hpA hc hm (n + 1) s
  by_cases hn : n + 1 < m
  · right
    rw [ite_eq_left hn] at hy
    have h1 := Submodule.map_mem_smul (fun _ => hFE.E_mem_stringLattice hL) hy
    rw [map_sub, hFE.E_stringVec_succ hL] at h1
    have h2 := hFE'.flipF_stringVec_sub_mem hpA hc hm n s
    rw [ite_eq_left (by omega)] at h2
    rw [hFE.E_stringVec_succ hL]
    refine ⟨by simpa using sub_mem h1 h2, ?_⟩
    rcases hs.1.eq_or_lt with rfl | hlt
    · exact Or.inl (stringVec_of_lt n.lt_succ_self)
    · right
      have h3 := Submodule.map_mem_smul
        (fun _ => hFE.F_mem_stringLattice hL) h2
      rw [map_sub, hFE.F_stringVec hL (by omega)] at h3
      simpa using sub_mem h3 hy
  · left
    rwa [ite_eq_right hn, ← hFE.F_stringVec hL hs.1] at hy

/-- The degree-zero case of `E_flipF_stringVec_succ_sub_mem_or`, where `y = c` and `E c = 0`,
under the same hypotheses: either `F' c ≡ F c`, or `E F' c ≡ 0`. -/
theorem E_flipF_sub_mem_or (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') :
    F' c - F c ∈ maximalIdeal A • stringLattice A M m c 1 ∨
      E (F' c) ∈ maximalIdeal A • stringLattice A M m c 0 := by
  have hL := hc.removeLeft_eq_zero
  have hy := hFE'.flipF_stringVec_sub_mem hpA hc hm 0 0
  by_cases hn : 0 < m
  · right
    have h1 := Submodule.map_mem_smul (fun _ => hFE.E_mem_stringLattice hL) hy
    rwa [ite_eq_left hn, map_sub, hFE.E_stringVec_succ hL, stringVec_of_lt Nat.one_pos, sub_zero,
      stringVec_self, adString_zero] at h1
  · left
    rwa [ite_eq_right hn, ← hFE.F_stringVec hL le_rfl, stringVec_self, adString_zero] at hy

/-- Let `c` be primitive of weight `m` with `κ_(m+1) = 0`, and let `p` be the image of an
element of `𝔪`. For `s < m`, the vector `(1 - F E) E' κ_(s+1)` is a unit multiple of `κ_s`. -/
theorem exists_units_flipE_adString_sub (hFE : M.IsStringOperators F E)
    (hFE' : M.flip.IsStringOperators F' E') {s : ℕ} (hs : s < m) : ∃ u : Aˣ,
    E' (M.adString c (s + 1)) - F (E (E' (M.adString c (s + 1)))) = u • M.adString c s := by
  refine exists_units_sub_eq_smul_adString (ringJacobson_eq_maximalIdeal A).ge hFE
    hc.removeLeft_eq_zero (m := m) ?_
  have h := hFE'.flipE_stringVec_succ_sub_mem hpA hc hm s (s + 1)
  rwa [ite_eq_left hs, ite_eq_right s.succ_ne_zero, Nat.add_sub_cancel, stringVec_self,
    stringVec_self] at h

end IsStringOperators

end TwoSidedBoson

end TauCeti
