/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Torsor.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Order.Interval.Finset.Fin

import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Data.ZMod.Torsor
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Cyclic ordered pair sums of an alternating 2-form

Given a family of vectors `w : ι → N` indexed by a torsor `ι` under `ZMod n` and an alternating
2-form `ω : N [⋀^Fin 2]→ₗ[R] P`, when `n ≠ 0` cutting the cyclic order at a base point `i₀ : ι`
enumerates `ι` in the counterclockwise linear order `p ↦ (p : ZMod n) +ᵥ i₀` (`p : Fin n`) and
the clockwise linear order `p ↦ -(p : ZMod n) +ᵥ i₀`. Summing `ω ![w_p, w_q]` over strictly
increasing pairs `p < q` in `Fin n` yields the ordered area sums
`AlternatingMap.counterclockwiseAreaSum` and `AlternatingMap.clockwiseAreaSum`. For `n = 0`,
`Fin 0` is empty, so neither map enumerates `ι` and both definitions return the empty sum `0`.

This file establishes the general cyclic identities for arbitrary vector families `w`:

* `AlternatingMap.counterclockwiseAreaSum_shift`: moving the cut one step forward adds
  `(-2 : ℤ) • ω ![w i₀, ∑ j, w j]`.
* `AlternatingMap.counterclockwiseAreaSum_eq_of_sum_eq_zero`: when `∑ j, w j = 0`,
  `counterclockwiseAreaSum` is independent of the cut.
* `AlternatingMap.clockwiseAreaSum_eq_neg_counterclockwiseAreaSum`: the clockwise sum from `i₀`
  is the negative of the counterclockwise sum from `(1 : ZMod n) +ᵥ i₀`.

## Main declarations

* `AlternatingMap.counterclockwiseAreaSum`, `AlternatingMap.clockwiseAreaSum`: the
  counterclockwise and clockwise ordered pair sums.
* `AlternatingMap.counterclockwiseAreaSum_def`, `AlternatingMap.clockwiseAreaSum_def`: defining
  double-sum expansions.
* `AlternatingMap.counterclockwiseAreaSum_smul`, `AlternatingMap.clockwiseAreaSum_smul`:
  specializations to scaled families `s j • v j`.
* `AlternatingMap.counterclockwiseAreaSum_zero`, `AlternatingMap.clockwiseAreaSum_zero`: both
  sums vanish on the zero family.
* `AlternatingMap.counterclockwiseAreaSum_shift`,
  `AlternatingMap.counterclockwiseAreaSum_eq_of_sum_eq_zero`,
  `AlternatingMap.clockwiseAreaSum_eq_neg_counterclockwiseAreaSum`: cyclic shift, cut
  independence, and order reversal.
-/

public section

namespace AlternatingMap

section Definitions

variable {R N P : Type*} [Semiring R] [AddCommMonoid N] [Module R N] [AddCommMonoid P]
  [Module R P] {n : ℕ} {ι : Type*} [AddTorsor (ZMod n) ι]

/-- The counterclockwise ordered pair sum `∑_{p < q} ω(w_p, w_q)` over `p < q` in `Fin n` along
`p ↦ (p : ZMod n) +ᵥ i₀`. When `n ≠ 0`, this enumerates the `ZMod n`-torsor `ι` by cutting the
cycle at `i₀`; when `n = 0`, it returns the empty sum `0`. -/
def counterclockwiseAreaSum (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι) (w : ι → N) : P :=
  ∑ p : Fin n, ∑ q ∈ Finset.Ioi p,
    ω ![w (((p : ℕ) : ZMod n) +ᵥ i₀), w (((q : ℕ) : ZMod n) +ᵥ i₀)]

/-- The clockwise ordered pair sum `∑_{p < q} ω(w_p, w_q)` over `p < q` in `Fin n` along
`p ↦ -(p : ZMod n) +ᵥ i₀`. When `n ≠ 0`, this enumerates the `ZMod n`-torsor `ι` by cutting the
cycle at `i₀`; when `n = 0`, it returns the empty sum `0`. -/
def clockwiseAreaSum (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι) (w : ι → N) : P :=
  ∑ p : Fin n, ∑ q ∈ Finset.Ioi p,
    ω ![w (-((p : ℕ) : ZMod n) +ᵥ i₀), w (-((q : ℕ) : ZMod n) +ᵥ i₀)]

/-- Unfolding rule for `counterclockwiseAreaSum`. -/
theorem counterclockwiseAreaSum_def (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι) (w : ι → N) :
    ω.counterclockwiseAreaSum i₀ w = ∑ p : Fin n, ∑ q ∈ Finset.Ioi p,
      ω ![w (((p : ℕ) : ZMod n) +ᵥ i₀), w (((q : ℕ) : ZMod n) +ᵥ i₀)] :=
  (rfl)

/-- Unfolding rule for `clockwiseAreaSum`. -/
theorem clockwiseAreaSum_def (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι) (w : ι → N) :
    ω.clockwiseAreaSum i₀ w = ∑ p : Fin n, ∑ q ∈ Finset.Ioi p,
      ω ![w (-((p : ℕ) : ZMod n) +ᵥ i₀), w (-((q : ℕ) : ZMod n) +ᵥ i₀)] :=
  (rfl)

/-- Expanding `counterclockwiseAreaSum` for a scaled family `j ↦ s j • v j`. -/
theorem counterclockwiseAreaSum_smul (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι) (s : ι → R) (v : ι → N) :
    ω.counterclockwiseAreaSum i₀ (fun j ↦ s j • v j) =
      ∑ p : Fin n, ∑ q ∈ Finset.Ioi p,
        (s (((p : ℕ) : ZMod n) +ᵥ i₀) * s (((q : ℕ) : ZMod n) +ᵥ i₀)) •
          ω ![v (((p : ℕ) : ZMod n) +ᵥ i₀), v (((q : ℕ) : ZMod n) +ᵥ i₀)] := by
  simp only [counterclockwiseAreaSum_def, ω.map_vecCons_smul, ω.map_vecCons_smul_right, smul_smul]

/-- Expanding `clockwiseAreaSum` for a scaled family `j ↦ s j • v j`. -/
theorem clockwiseAreaSum_smul (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι) (s : ι → R) (v : ι → N) :
    ω.clockwiseAreaSum i₀ (fun j ↦ s j • v j) =
      ∑ p : Fin n, ∑ q ∈ Finset.Ioi p,
        (s (-((p : ℕ) : ZMod n) +ᵥ i₀) * s (-((q : ℕ) : ZMod n) +ᵥ i₀)) •
          ω ![v (-((p : ℕ) : ZMod n) +ᵥ i₀), v (-((q : ℕ) : ZMod n) +ᵥ i₀)] := by
  simp only [clockwiseAreaSum_def, ω.map_vecCons_smul, ω.map_vecCons_smul_right, smul_smul]

/-- The counterclockwise area sum of the zero family vanishes. -/
@[simp]
theorem counterclockwiseAreaSum_zero (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι) :
    ω.counterclockwiseAreaSum i₀ (0 : ι → N) = 0 := by
  simp [counterclockwiseAreaSum_def]

/-- The clockwise area sum of the zero family vanishes. -/
@[simp]
theorem clockwiseAreaSum_zero (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι) :
    ω.clockwiseAreaSum i₀ (0 : ι → N) = 0 := by
  simp [clockwiseAreaSum_def]

end Definitions

section CutSplit

variable {R N P : Type*} [Semiring R] [AddCommMonoid N] [Module R N] [AddCommGroup P]
  [Module R P] {m : ℕ} {ι : Type*} [AddTorsor (ZMod (m + 1)) ι]

/-- Splitting off the last element `i₀` of the order obtained by cutting at `i₁ = i₀ + 1`. -/
private theorem counterclockwiseAreaSum_split_last (ω : N [⋀^Fin 2]→ₗ[R] P) {i₀ i₁ : ι}
    (h1 : (1 : ZMod (m + 1)) +ᵥ i₀ = i₁) (w : ι → N) :
    ω.counterclockwiseAreaSum i₁ w =
      (∑ p : Fin m, ∑ q ∈ Finset.Ioi p,
        ω ![w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁), w (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)]) +
      ∑ p : Fin m, ω ![w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁), w i₀] := by
  have hlast : ((m : ℕ) : ZMod (m + 1)) +ᵥ i₁ = i₀ := by
    rw [← h1, vadd_vadd, ← Nat.cast_succ, ZMod.natCast_self, zero_vadd]
  have hsnoc (p : Fin (m + 1)) : w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁) =
      Fin.snoc (α := fun _ ↦ N) (fun p : Fin m ↦ w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁)) (w i₀) p := by
    induction p using Fin.lastCases <;> simp [hlast]
  have h := congrArg Multiplicative.toAdd <| TauCeti.prod_prod_Ioi_snoc
    (fun x y ↦ Multiplicative.ofAdd (ω ![x, y]))
    (fun p : Fin m ↦ w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁)) (w i₀)
  simp only [toAdd_prod, toAdd_mul, toAdd_ofAdd, ← hsnoc] at h
  rw [counterclockwiseAreaSum_def, h]

/-- Splitting off the first element `i₀` of the order obtained by cutting at `i₀`; the rest is
the order obtained by cutting at `i₁ = i₀ + 1` with its last element removed. -/
private theorem counterclockwiseAreaSum_split_first (ω : N [⋀^Fin 2]→ₗ[R] P) {i₀ i₁ : ι}
    (h1 : (1 : ZMod (m + 1)) +ᵥ i₀ = i₁) (w : ι → N) :
    ω.counterclockwiseAreaSum i₀ w =
      (∑ q : Fin m, ω ![w i₀, w (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)]) +
      ∑ p : Fin m, ∑ q ∈ Finset.Ioi p,
        ω ![w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁), w (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)] := by
  have hsucc (x : Fin m) :
      (((x : ℕ) : ZMod (m + 1)) + 1) +ᵥ i₀ = ((x : ℕ) : ZMod (m + 1)) +ᵥ i₁ := by
    rw [← h1, vadd_vadd, add_comm ((x : ℕ) : ZMod (m + 1)) 1]
  rw [counterclockwiseAreaSum_def, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun p _ ↦ ?_)
  · rw [Fin.sum_Ioi_zero]
    simp only [Fin.val_zero, Nat.cast_zero, zero_vadd, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      hsucc]
  · rw [Fin.sum_Ioi_succ]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, hsucc]

/-- The shift identity on `m + 1` vectors, with the sum over the order obtained by cutting at
`i₀`. -/
private theorem counterclockwiseAreaSum_shift_succ (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι) (w : ι → N) :
    ω.counterclockwiseAreaSum ((1 : ZMod (m + 1)) +ᵥ i₀) w - ω.counterclockwiseAreaSum i₀ w =
      (-2 : ℤ) • ∑ p : Fin (m + 1), ω ![w i₀, w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₀)] := by
  obtain ⟨i₁, h1⟩ : ∃ i₁ : ι, (1 : ZMod (m + 1)) +ᵥ i₀ = i₁ := ⟨_, rfl⟩
  have hsum : (∑ p : Fin (m + 1), ω ![w i₀, w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₀)]) =
      ∑ q : Fin m, ω ![w i₀, w (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)] := by
    rw [Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, zero_vadd, ω.map_vecCons_self, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← h1, vadd_vadd, Fin.val_succ, Nat.cast_succ]
  have hneg : (∑ p : Fin m, ω ![w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁), w i₀]) =
      -∑ q : Fin m, ω ![w i₀, w (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)] := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦
      ω.map_vecCons_swap (w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁)) (w i₀)
  rw [h1, ω.counterclockwiseAreaSum_split_last h1 w, ω.counterclockwiseAreaSum_split_first h1 w,
    hneg, ← hsum]
  rw [neg_smul, two_smul]
  abel

end CutSplit

section CyclicLaws

variable {R N P : Type*} [Semiring R] [AddCommMonoid N] [Module R N] [AddCommGroup P]
  [Module R P] {n : ℕ} {ι : Type*} [AddTorsor (ZMod n) ι]

/-- Moving the cut from `i₀` to `i₀ + 1` changes `counterclockwiseAreaSum` by
`(-2 : ℤ) • ω ![w i₀, ∑ j, w j]`. -/
theorem counterclockwiseAreaSum_shift [Fintype ι] (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι)
    (w : ι → N) :
    ω.counterclockwiseAreaSum ((1 : ZMod n) +ᵥ i₀) w - ω.counterclockwiseAreaSum i₀ w =
      (-2 : ℤ) • ω ![w i₀, ∑ j : ι, w j] := by
  have := TauCeti.neZero_of_finite_zmod_torsor i₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  rw [ω.counterclockwiseAreaSum_shift_succ i₀ w, TauCeti.sum_eq_sum_range_zmod_vadd w i₀,
    Finset.sum_range, ω.map_vecCons_sum_right]

/-- When `∑ j, w j = 0`, `counterclockwiseAreaSum` does not depend on the cut. -/
theorem counterclockwiseAreaSum_eq_of_sum_eq_zero [Fintype ι] (ω : N [⋀^Fin 2]→ₗ[R] P) {w : ι → N}
    (hw : ∑ j : ι, w j = 0) (i₀ i₁ : ι) :
    ω.counterclockwiseAreaSum i₁ w = ω.counterclockwiseAreaSum i₀ w := by
  refine TauCeti.eq_of_forall_vadd_one_eq (f := fun i ↦ ω.counterclockwiseAreaSum i w) (fun k ↦ ?_)
    i₀ i₁
  have h := ω.counterclockwiseAreaSum_shift k w
  rw [hw, ω.map_coord_zero (1 : Fin 2) rfl, smul_zero, sub_eq_zero] at h
  exact h

/-- Reversing the cyclic order negates the area sum: the clockwise order from `i₀` is the
reverse of the counterclockwise order from `i₀ + 1`. -/
theorem clockwiseAreaSum_eq_neg_counterclockwiseAreaSum (ω : N [⋀^Fin 2]→ₗ[R] P) (i₀ : ι)
    (w : ι → N) :
    ω.clockwiseAreaSum i₀ w = -ω.counterclockwiseAreaSum ((1 : ZMod n) +ᵥ i₀) w := by
  cases n with
  | zero => simp [clockwiseAreaSum_def, counterclockwiseAreaSum_def]
  | succ m =>
    obtain ⟨i₁, h1⟩ : ∃ i₁ : ι, (1 : ZMod (m + 1)) +ᵥ i₀ = i₁ := ⟨_, rfl⟩
    rw [h1]
    have hrev (p : Fin (m + 1)) :
        -(((Fin.rev p : Fin (m + 1)) : ℕ) : ZMod (m + 1)) +ᵥ i₀ =
          ((p : ℕ) : ZMod (m + 1)) +ᵥ i₁ := by
      have hsub : m + 1 - (p.val + 1) = m - p.val := by omega
      have hm : ((m : ℕ) : ZMod (m + 1)) = -1 :=
        eq_neg_iff_add_eq_zero.2 (by rw [← Nat.cast_succ, ZMod.natCast_self])
      have hneg_rev :
          -(((Fin.rev p : Fin (m + 1)) : ℕ) : ZMod (m + 1)) = ((p : ℕ) : ZMod (m + 1)) + 1 := by
        rw [Fin.val_rev, hsub, Nat.cast_sub (Nat.le_of_lt_succ p.isLt), hm, neg_sub,
          sub_neg_eq_add]
      rw [hneg_rev, ← h1, vadd_vadd, add_comm ((p : ℕ) : ZMod (m + 1)) 1]
    have hrev' (r : Fin (m + 1)) :
        (((Fin.rev r : Fin (m + 1)) : ℕ) : ZMod (m + 1)) +ᵥ i₁ =
          -((r : ℕ) : ZMod (m + 1)) +ᵥ i₀ := by
      rw [← hrev (Fin.rev r), Fin.rev_rev]
    rw [clockwiseAreaSum_def,
      ← Finset.sum_sum_Iio_eq_sum_sum_Ioi (fun q p : Fin (m + 1) ↦
        ω ![w (-((p : ℕ) : ZMod (m + 1)) +ᵥ i₀), w (-((q : ℕ) : ZMod (m + 1)) +ᵥ i₀)])]
    have hperm :
        (∑ q : Fin (m + 1), ∑ p ∈ Finset.Iio q,
          ω ![w (-((p : ℕ) : ZMod (m + 1)) +ᵥ i₀), w (-((q : ℕ) : ZMod (m + 1)) +ᵥ i₀)]) =
        ∑ q : Fin (m + 1), ∑ p ∈ Finset.Ioi q,
          ω ![w (((p : ℕ) : ZMod (m + 1)) +ᵥ i₁), w (((q : ℕ) : ZMod (m + 1)) +ᵥ i₁)] := by
      refine Fintype.sum_equiv (Fin.revPerm (n := m + 1)) _ _ fun q ↦ ?_
      simp only [Fin.revPerm_apply]
      symm
      refine Finset.sum_nbij' (fun p ↦ Fin.rev p) (fun p ↦ Fin.rev p)
        (fun p hp ↦ Finset.mem_Iio.2 (by simpa using Fin.rev_lt_rev.2 (Finset.mem_Ioi.1 hp)))
        (fun p hp ↦ Finset.mem_Ioi.2 (Fin.rev_lt_rev.2 (Finset.mem_Iio.1 hp)))
        (fun _ _ ↦ Fin.rev_rev _) (fun _ _ ↦ Fin.rev_rev _) fun p _ ↦ ?_
      rw [hrev p, hrev' q]
    rw [hperm, counterclockwiseAreaSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact ω.map_vecCons_swap _ _

end CyclicLaws

end AlternatingMap
