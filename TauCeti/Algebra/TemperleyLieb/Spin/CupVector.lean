/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Spin.Stream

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

* `TauCeti.TemperleyLieb.nestedCup_ofFn_append`: the values of the nested cups, as products over the
  cups.
* `TauCeti.TemperleyLieb.genAt_mem_cupOrbit`: the orbit is stable under the generators.
* `TauCeti.TemperleyLieb.IsCupVector.mem_cupOrbit`: the orbit contains every cup vector.

## References

* F. M. Goodman and H. Wenzl, *The Temperley–Lieb algebra at roots of unity*, Pacific J. Math. 161
  (1993), 307–334.
-/

public section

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

@[simp]
theorem nestedCup_zero : nestedCup q 0 = 1 := (rfl)

@[simp]
theorem nestedCup_succ (n : ℕ) : nestedCup q (n + 1) = cupAt q n (nestedCup q n) := (rfl)

/-- The nested cups are a cup vector. -/
theorem isCupVector_nestedCup : ∀ n, IsCupVector q n (nestedCup q n)
  | 0 => nestedCup_zero q ▸ .one
  | n + 1 => nestedCup_succ q n ▸ (isCupVector_nestedCup n).cup (by omega)

/-- On nested cups, a generator on the right half acts as its mirror image on the left half. -/
theorem genAt_nestedCup : ∀ n k : ℕ, k ≤ n →
    genAt q (n + k) (nestedCup q (n + 1)) = genAt q (n - k) (nestedCup q (n + 1))
  | _, 0, _ => by rw [Nat.add_zero, Nat.sub_zero]
  | n + 1, 1, _ => by
    rw [Nat.add_sub_cancel, nestedCup_succ, nestedCup_succ, genAt_succ_cupAt, genAt_cupAt_succ,
      cupAt_cupAt q le_rfl]
  | n + 1, k + 2, h => by
    rw [nestedCup_succ, show n + 1 + (k + 2) = n + (k + 1) + 2 by omega,
      show n + 1 - (k + 2) = n - (k + 1) by omega, genAt_cupAt_of_le q (by omega),
      genAt_cupAt_of_add_two_le q (by omega), genAt_nestedCup n (k + 1) (by omega)]

/-- The nested cups are a perfect pairing of the first `n` strands with the next `n` strands: the
strand `i` is joined to the strand `2 * n - 1 - i`. -/
theorem nestedCup_ofFn_append {n : ℕ} (s t : Fin n → Bool) (p : Stream' Bool) :
    nestedCup q n (List.ofFn s ++ₛ (List.ofFn t ++ₛ p)) = ∏ i, spinCup q (s i) (t i.rev) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := cupAt_append q (List.ofFn fun i ↦ s i.castSucc) (s (Fin.last n)) (t 0)
      (List.ofFn (fun i ↦ t i.succ) ++ₛ p) (nestedCup q n)
    rw [List.length_ofFn, ih] at h
    rw [nestedCup_succ, List.ofFn_succ', List.concat_eq_append, List.ofFn_succ (f := t),
      Stream'.append_append_stream, Stream'.cons_append_stream, Stream'.cons_append_stream,
      Stream'.nil_append_stream, h, Fin.prod_univ_castSucc, Fin.rev_last, mul_comm]
    simp only [Fin.rev_castSucc]

section Orbit

variable {δ : R} (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R)))

/-- The orbit of the nested cups under the algebra on `n` strands. -/
def cupOrbit (n : ℕ) : Submodule R (SpinFun R) :=
  LinearMap.range ((LinearMap.applyₗ (nestedCup q n)).comp (streamRep q hδ n).toLinearMap)

/-- A vector is in the orbit if and only if an element of the algebra on `n` strands maps the nested
cups to it. -/
theorem mem_cupOrbit_iff {n : ℕ} {v : SpinFun R} :
    v ∈ cupOrbit q hδ n ↔ ∃ x : TemperleyLieb R δ n, streamRep q hδ n x (nestedCup q n) = v := by
  simp only [cupOrbit, LinearMap.mem_range, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    AlgHom.toLinearMap_apply]

/-- The defining elements of the orbit. -/
theorem streamRep_nestedCup_mem {n : ℕ} (x : TemperleyLieb R δ n) :
    streamRep q hδ n x (nestedCup q n) ∈ cupOrbit q hδ n :=
  (mem_cupOrbit_iff q hδ).2 ⟨x, rfl⟩

/-- The generator across the middle closes a loop with the innermost of the nested cups. -/
private theorem genAt_nestedCup_self (n : ℕ) :
    genAt q n (nestedCup q (n + 1)) =
      (-((q : R) + ((q⁻¹ : Rˣ) : R))) • nestedCup q (n + 1) := by
  rw [nestedCup_succ, genAt_cupAt_self]

/-- The generator across the middle preserves the orbit of the nested cups. -/
private theorem genAt_middle_mem (n : ℕ) (x : TemperleyLieb R δ (n + 1)) :
    genAt q n (streamRep q hδ (n + 1) x (nestedCup q (n + 1))) ∈ cupOrbit q hδ (n + 1) := by
  cases n with
  | zero =>
    rw [genAt_streamRep q hδ (fun i ↦ i.elim0), genAt_nestedCup_self, map_smul]
    exact Submodule.smul_mem _ _ (streamRep_nestedCup_mem q hδ x)
  | succ m =>
    have hm (i : Fin (m + 1 - 1)) : (i : ℕ) + 2 ≤ m + 1 := by omega
    -- the innermost cup is moved to the left and back to the right
    have hcup (a b : TemperleyLieb R δ (m + 1)) :
        genAt q (m + 1) (streamRep q hδ (m + 1) a (genAt q m
          (streamRep q hδ (m + 1) b (nestedCup q (m + 2))))) =
          streamRep q hδ (m + 1) a (streamRep q hδ (m + 1) b (nestedCup q (m + 2))) := by
      rw [nestedCup_succ, ← cupAt_streamRep q hδ hm, genAt_cupAt_succ, genAt_streamRep q hδ hm,
        genAt_succ_cupAt]
    let L : TemperleyLieb R δ (m + 2) →ₗ[R] SpinFun R :=
      (genAt q (m + 1)).comp ((LinearMap.applyₗ (nestedCup q (m + 2))).comp
        (streamRep q hδ (m + 2)).toLinearMap)
    have hL (x : TemperleyLieb R δ (m + 2)) :
        L x = genAt q (m + 1) (streamRep q hδ (m + 2) x (nestedCup q (m + 2))) := by
      simp only [L, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply]
    suffices h : (⊤ : Submodule R _) ≤ (cupOrbit q hδ (m + 2)).comap L by
      rw [← hL]
      exact Submodule.mem_comap.1 (h trivial)
    rw [← span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top, Submodule.span_le]
    rintro _ (⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩) <;> rw [SetLike.mem_coe, Submodule.mem_comap, hL]
    · rw [streamRep_strandIncl, genAt_streamRep q hδ hm, genAt_nestedCup_self, map_smul,
        ← streamRep_strandIncl]
      exact Submodule.smul_mem _ _ (streamRep_nestedCup_mem q hδ _)
    · simp only [map_mul, mul_apply_eq_comp, streamRep_e, streamRep_strandIncl, Fin.val_last]
      rw [hcup, ← mul_apply_eq_comp, ← map_mul, ← streamRep_strandIncl]
      exact streamRep_nestedCup_mem q hδ _

/-- The orbit of the nested cups is stable under all generators on `2 n` strands. -/
theorem genAt_mem_cupOrbit {n i : ℕ} (hi : i + 1 < 2 * n) {v : SpinFun R}
    (hv : v ∈ cupOrbit q hδ n) : genAt q i v ∈ cupOrbit q hδ n := by
  obtain ⟨x, rfl⟩ := (mem_cupOrbit_iff q hδ).1 hv
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hleft {j : ℕ} (hj : j < n) (y : TemperleyLieb R δ (n + 1)) :
      genAt q j (streamRep q hδ (n + 1) y (nestedCup q (n + 1))) ∈ cupOrbit q hδ (n + 1) := by
    rw [← mul_apply_eq_comp, ← streamRep_e q hδ (n := n + 1) ⟨j, hj⟩, ← map_mul]
    exact streamRep_nestedCup_mem q hδ _
  rcases lt_trichotomy i n with h | rfl | h
  · exact hleft h x
  · exact genAt_middle_mem q hδ i x
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [genAt_streamRep q hδ (fun j ↦ by omega), add_assoc, genAt_nestedCup q n (k + 1) (by omega),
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

/-- Whether a vector of `n` cups lies in the orbit does not depend on the vector. -/
private theorem IsCupVector.iterate_cupAt_zero_mem_cupOrbit_iff {n k : ℕ} {v : SpinFun R}
    (hv : IsCupVector q k v) :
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
  refine (hv.iterate_cupAt_zero_mem_cupOrbit_iff q hδ 0 (add_zero n)).2
    (((isCupVector_nestedCup q n).iterate_cupAt_zero_mem_cupOrbit_iff q hδ 0 (add_zero n)).1 ?_)
  simpa using streamRep_nestedCup_mem q hδ (1 : TemperleyLieb R δ n)

end Orbit

end TauCeti.TemperleyLieb
