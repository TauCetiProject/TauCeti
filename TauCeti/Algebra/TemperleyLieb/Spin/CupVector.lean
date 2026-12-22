/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Spin.Stream
public import TauCeti.Algebra.TemperleyLieb.Tower

/-!
# Cup vectors in the stream model of the Temperley–Lieb algebras

A cup vector is obtained from the constant function by inserting `n` cups, one at a time
(`TauCeti.TemperleyLieb.IsCupVector`); it is the vector of a planar matching of `2 * n` points. This
file proves that every cup vector with `n` cups lies in the orbit of the vector of `n` nested cups
(`TauCeti.TemperleyLieb.nestedCup`) under the Temperley–Lieb algebra on the first `n` strands. This
is the bending of diagrams: a planar matching of `2 * n` points is a diagram on `n` strands whose
upper boundary has been bent down.

The orbit is stable under all generators on `2 * n` strands. A generator on the last `n` strands
acts on the nested cups as its mirror image, and the generator across the middle is treated with the
tower normal form
`TauCeti.TemperleyLieb.span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top`. As the generators
move a cup to any position, a submodule that is stable under them and contains one cup vector
contains all of them.

## Main definitions

* `TauCeti.TemperleyLieb.IsCupVector`: the vectors obtained by inserting `n` cups.
* `TauCeti.TemperleyLieb.nestedCup`: the vector of `n` nested cups.
* `TauCeti.TemperleyLieb.cupOrbit`: the orbit of the nested cups.

## Main results

* `TauCeti.TemperleyLieb.genAt_mem_cupOrbit`: the orbit is stable under the generators.
* `TauCeti.TemperleyLieb.IsCupVector.mem_cupOrbit`: the orbit contains every cup vector.

## References

* F. M. Goodman and H. Wenzl, *The Temperley–Lieb algebra at roots of unity*, Pacific J. Math. 161
  (1993), 307–334.
-/

@[expose] public section

open Module

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The vectors obtained from the constant function by inserting `n` cups, one at a time. -/
inductive IsCupVector : ℕ → SpinFun R → Prop
  | one : IsCupVector 0 1
  | cup {n i : ℕ} {v : SpinFun R} : IsCupVector n v → i ≤ 2 * n →
      IsCupVector (n + 1) (cupAt q i v)

/-- The vector of `n` nested cups. -/
def nestedCup : ℕ → SpinFun R
  | 0 => 1
  | n + 1 => cupAt q n (nestedCup n)

/-- The nested cups are a cup vector. -/
theorem isCupVector_nestedCup : ∀ n, IsCupVector q n (nestedCup q n)
  | 0 => .one
  | n + 1 => (isCupVector_nestedCup n).cup (by omega)

/-- Two insertions of cups can be interchanged. -/
theorem cupAt_cupAt {i j : ℕ} (h : i ≤ j) (v : SpinFun R) :
    cupAt q i (cupAt q j v) = cupAt q (j + 2) (cupAt q i v) :=
  DFunLike.congr_fun (cupAt_mul_iterate_shift q h (cupZero q)) v

/-- The generator to the left of a cup moves it one strand to the left. -/
theorem genAt_cupAt_succ (i : ℕ) (v : SpinFun R) :
    genAt q i (cupAt q (i + 1) v) = cupAt q i v :=
  DFunLike.congr_fun (genAt_mul_cupAt_succ q i) v

/-- The generator to the right of a cup moves it one strand to the right. -/
theorem genAt_succ_cupAt (i : ℕ) (v : SpinFun R) :
    genAt q (i + 1) (cupAt q i v) = cupAt q (i + 1) v :=
  DFunLike.congr_fun (genAt_succ_mul_cupAt q i) v

/-- A generator on the strands of a cup closes a loop. -/
theorem genAt_cupAt_self (i : ℕ) (v : SpinFun R) :
    genAt q i (cupAt q i v) = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • cupAt q i v :=
  DFunLike.congr_fun (genAt_mul_cupAt_self q i) v

/-- A generator to the right of a cup acts on the remaining strands. -/
theorem genAt_cupAt_of_le {i j : ℕ} (h : i ≤ j) (v : SpinFun R) :
    genAt q (j + 2) (cupAt q i v) = cupAt q i (genAt q j v) :=
  (DFunLike.congr_fun (cupAt_mul_iterate_shift q h (cupZero q * capZero q)) v).symm

/-- A generator to the left of a cup acts on the remaining strands. -/
theorem genAt_cupAt_of_add_two_le {i j : ℕ} (h : i + 2 ≤ j) (v : SpinFun R) :
    genAt q i (cupAt q j v) = cupAt q j (genAt q i v) :=
  DFunLike.congr_fun (genAt_mul_iterate_shift q h (cupZero q)) v

/-- On nested cups, a generator on the right half acts as its mirror image on the left half. -/
theorem genAt_nestedCup : ∀ n k : ℕ, k ≤ n →
    genAt q (n + k) (nestedCup q (n + 1)) = genAt q (n - k) (nestedCup q (n + 1))
  | _, 0, _ => rfl
  | n + 1, 1, _ => by
    change genAt q (n + 1 + 1) (cupAt q (n + 1) (cupAt q n (nestedCup q n))) =
      genAt q n (cupAt q (n + 1) (cupAt q n (nestedCup q n)))
    rw [genAt_succ_cupAt, genAt_cupAt_succ, cupAt_cupAt q le_rfl]
  | n + 1, k + 2, h => by
    change genAt q (n + 1 + (k + 2)) (cupAt q (n + 1) (nestedCup q (n + 1))) =
      genAt q (n + 1 - (k + 2)) (cupAt q (n + 1) (nestedCup q (n + 1)))
    rw [show n + 1 + (k + 2) = n + (k + 1) + 2 by omega,
      show n + 1 - (k + 2) = n - (k + 1) by omega, genAt_cupAt_of_le q (by omega),
      genAt_cupAt_of_add_two_le q (by omega), genAt_nestedCup n (k + 1) (by omega)]

section Orbit

variable {δ : R} (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R)))

/-- The orbit of the nested cups under the algebra on `n` strands. -/
def cupOrbit (n : ℕ) : Submodule R (SpinFun R) :=
  LinearMap.range ((LinearMap.applyₗ (nestedCup q n)).comp (streamRep q hδ n).toLinearMap)

/-- The defining elements of the orbit. -/
theorem streamRep_nestedCup_mem {n : ℕ} (x : TemperleyLieb R δ n) :
    streamRep q hδ n x (nestedCup q n) ∈ cupOrbit q hδ n := ⟨x, rfl⟩

/-- The action on the first `n` strands commutes with a generator to the right of them. -/
theorem streamRep_genAt {n j : ℕ} (hj : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ j)
    (x : TemperleyLieb R δ n) (v : SpinFun R) :
    genAt q j (streamRep q hδ n x v) = streamRep q hδ n x (genAt q j v) :=
  (DFunLike.congr_fun (streamRep_mul_iterate_shift q hδ hj x (cupZero q * capZero q)) v).symm

/-- The action on the first `n` strands commutes with the insertion of a cup to the right of
them. -/
theorem streamRep_cupAt {n j : ℕ} (hj : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ j)
    (x : TemperleyLieb R δ n) (v : SpinFun R) :
    cupAt q j (streamRep q hδ n x v) = streamRep q hδ n x (cupAt q j v) :=
  (DFunLike.congr_fun (streamRep_mul_iterate_shift q hδ hj x (cupZero q)) v).symm

/-- The generator across the middle preserves the orbit of the nested cups. -/
theorem genAt_middle_mem (n : ℕ) (x : TemperleyLieb R δ (n + 1)) :
    genAt q n (streamRep q hδ (n + 1) x (nestedCup q (n + 1))) ∈ cupOrbit q hδ (n + 1) := by
  cases n with
  | zero =>
    rw [streamRep_genAt q hδ (fun i ↦ i.elim0), nestedCup, genAt_cupAt_self, map_smul]
    exact Submodule.smul_mem _ _ (streamRep_nestedCup_mem q hδ x)
  | succ m =>
    have hm (i : Fin (m + 1 - 1)) : (i : ℕ) + 2 ≤ m + 1 := by omega
    let L : TemperleyLieb R δ (m + 2) →ₗ[R] SpinFun R :=
      (genAt q (m + 1)).comp ((LinearMap.applyₗ (nestedCup q (m + 2))).comp
        (streamRep q hδ (m + 2)).toLinearMap)
    suffices h : (⊤ : Submodule R _) ≤ (cupOrbit q hδ (m + 2)).comap L from h (x := x) trivial
    rw [← span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top, Submodule.span_le]
    rintro _ (⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · change genAt q (m + 1) (streamRep q hδ (m + 2) (strandIncl a) (nestedCup q (m + 2))) ∈
        cupOrbit q hδ (m + 2)
      rw [streamRep_strandIncl, streamRep_genAt q hδ hm, nestedCup, genAt_cupAt_self, map_smul,
        ← streamRep_strandIncl]
      exact Submodule.smul_mem _ _ (streamRep_nestedCup_mem q hδ _)
    · change genAt q (m + 1) (streamRep q hδ (m + 2)
        (strandIncl a * e δ (Fin.last m) * strandIncl b) (nestedCup q (m + 2))) ∈
        cupOrbit q hδ (m + 2)
      have : genAt q (m + 1) (streamRep q hδ (m + 2)
          (strandIncl a * e δ (Fin.last m) * strandIncl b) (nestedCup q (m + 2))) =
          streamRep q hδ (m + 2) (strandIncl a * strandIncl b) (nestedCup q (m + 2)) := by
        rw [map_mul, map_mul, map_mul, streamRep_e, streamRep_strandIncl, streamRep_strandIncl,
          Fin.val_last, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
          streamRep_genAt q hδ hm, nestedCup, ← streamRep_cupAt q hδ hm, genAt_cupAt_succ,
          genAt_succ_cupAt]
      rw [this]
      exact streamRep_nestedCup_mem q hδ _

/-- The orbit of the nested cups is stable under all generators on `2 n` strands. -/
theorem genAt_mem_cupOrbit {n i : ℕ} (hi : i + 1 < 2 * n) {v : SpinFun R}
    (hv : v ∈ cupOrbit q hδ n) : genAt q i v ∈ cupOrbit q hδ n := by
  obtain ⟨x, rfl⟩ := hv
  change genAt q i (streamRep q hδ n x (nestedCup q n)) ∈ _
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hleft {j : ℕ} (hj : j < n) (y : TemperleyLieb R δ (n + 1)) :
      genAt q j (streamRep q hδ (n + 1) y (nestedCup q (n + 1))) ∈ cupOrbit q hδ (n + 1) := by
    rw [← mul_apply_eq_comp, ← streamRep_e q hδ (n := n + 1) ⟨j, hj⟩, ← map_mul]
    exact streamRep_nestedCup_mem q hδ _
  rcases lt_trichotomy i n with h | rfl | h
  · exact hleft h x
  · exact genAt_middle_mem q hδ i x
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [streamRep_genAt q hδ (fun j ↦ by omega), add_assoc, genAt_nestedCup q n (k + 1) (by omega),
      ← streamRep_e q hδ (n := n + 1) ⟨n - (k + 1), by simp; omega⟩, ← mul_apply_eq_comp,
      ← map_mul]
    exact streamRep_nestedCup_mem q hδ _

/-- A cup can be moved to the first position without leaving the orbit. -/
theorem cupAt_mem_cupOrbit_iff {n i : ℕ} (hi : i + 2 ≤ 2 * n) (v : SpinFun R) :
    cupAt q i v ∈ cupOrbit q hδ n ↔ cupAt q 0 v ∈ cupOrbit q hδ n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega)]
    constructor <;> intro h
    · rw [← genAt_cupAt_succ]
      exact genAt_mem_cupOrbit q hδ (by omega) h
    · rw [← genAt_succ_cupAt]
      exact genAt_mem_cupOrbit q hδ (by omega) h

/-- Cups inserted in front move a later cup to the right. -/
theorem iterate_cupAt_zero (l i : ℕ) (v : SpinFun R) :
    (cupAt q 0)^[l] (cupAt q i v) = cupAt q (i + 2 * l) ((cupAt q 0)^[l] v) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, cupAt_cupAt q (Nat.zero_le _),
      Function.iterate_succ_apply', mul_add_one, add_assoc]

/-- Whether a vector of `n` cups lies in the orbit does not depend on the vector. -/
theorem IsCupVector.mem_cupOrbit_iff {n k : ℕ} {v : SpinFun R} (hv : IsCupVector q k v) :
    ∀ l, k + l = n → ((cupAt q 0)^[l] v ∈ cupOrbit q hδ n ↔
      (cupAt q 0)^[n] 1 ∈ cupOrbit q hδ n) := by
  induction hv with
  | one => intro l hl; rw [← hl, zero_add]
  | @cup k i v _ hi ih =>
    intro l hl
    rw [iterate_cupAt_zero, cupAt_mem_cupOrbit_iff q hδ (by omega), ← ih (l + 1) (by omega),
      Function.iterate_succ_apply']

/-- Every vector of `n` cups is in the orbit of the nested cups. -/
theorem IsCupVector.mem_cupOrbit {n : ℕ} {v : SpinFun R} (hv : IsCupVector q n v) :
    v ∈ cupOrbit q hδ n := by
  refine (hv.mem_cupOrbit_iff q hδ 0 (add_zero n)).2
    (((isCupVector_nestedCup q n).mem_cupOrbit_iff q hδ 0 (add_zero n)).1 ?_)
  simpa using streamRep_nestedCup_mem q hδ (1 : TemperleyLieb R δ n)

end Orbit

end TauCeti.TemperleyLieb
