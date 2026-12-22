/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
import TauCeti.Algebra.TemperleyLieb.Category.Presentation
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.List.Lex
import Mathlib.Data.Stream.Init
import Mathlib.RingTheory.FiniteType

/-!
# The spin model of the Temperley–Lieb algebras is faithful

For a unit `q` of a commutative ring `R`, the spin representation
`TauCeti.TemperleyLieb.spinRep q` represents the Temperley–Lieb algebra on `n` strands at the loop
value `δ = -(q + q⁻¹)` on the functions of `n` spins, that is, on the `n`-th tensor power of `R²`.
This file proves that it is injective for every commutative ring `R` and every unit `q`
(`TauCeti.TemperleyLieb.spinRep_injective`). No quantum integer has to be invertible, so roots of
unity and `q = ±1` in positive characteristic are included, where the algebra need not be
semisimple.

## The proof

The operators act on functions of an infinite sequence of spins, so that strands can be inserted
and removed without changing the space. Inserting a cup in front of the strand `i` is an operator
`C i`, and the generators satisfy `e i * C (i + 1) = C i` and `e (i + 1) * C i = C (i + 1)`. Let `z`
be the vector of `n` nested cups on `2 * n` strands.

* The orbit of `z` under the algebra on the first `n` strands is stable under all generators on
  `2 * n` strands. A generator on the last `n` strands acts on `z` as its mirror image, and the
  generator across the middle is treated with the tower normal form
  `TauCeti.TemperleyLieb.span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top`.
* The relations above move a cup to any position, so the orbit of `z` contains every vector
  obtained by inserting `n` cups one at a time.
* For each Dyck word `b` of length `2 * n` one of these vectors has an invertible value at `b` and
  vanishes at all words of spins greater than `b` in the lexicographic order. So the values at the
  Dyck words define a surjection from the algebra onto a free module of rank `catalan n`.

The algebra is itself free of rank `catalan n`, so this surjection is bijective, and it factors
through the spin representation.

## Main results

* `TauCeti.TemperleyLieb.spinRep_injective`: the spin representation is injective.

## References

* F. M. Goodman and H. Wenzl, *The Temperley–Lieb algebra at roots of unity*, Pacific J. Math. 161
  (1993), 307–334.
* H. H. Andersen, C. Stroppel and D. Tubbenhauer, *Cellular structures using `U_q`-tilting modules*,
  Pacific J. Math. 292 (2018), 21–59.
-/

public section

open Module

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R]

/-- Functions of an infinite sequence of spins. -/
private abbrev SpinFun (R : Type*) : Type _ := Stream' Bool → R

/-- An operator moved one strand to the right: it does not touch the first spin. -/
private def shift : End R (SpinFun R) →ₐ[R] End R (SpinFun R) where
  toFun T :=
    { toFun := fun f s ↦ T (fun t ↦ f (Stream'.cons s.head t)) s.tail
      map_add' := fun f g ↦ funext fun s ↦
        congrFun (map_add T (fun t ↦ f (Stream'.cons s.head t)) _) s.tail
      map_smul' := fun r f ↦ funext fun s ↦
        congrFun (map_smul T r (fun t ↦ f (Stream'.cons s.head t))) s.tail }
  map_one' := by
    ext f s
    exact congrArg f (Stream'.eta s)
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext f s
    exact congrArg (fun t ↦ r • f t) (Stream'.eta s)

private theorem shift_apply (T : End R (SpinFun R)) (f : SpinFun R) (s : Stream' Bool) :
    shift T f s = T (fun t ↦ f (Stream'.cons s.head t)) s.tail := rfl

variable (q : Rˣ)

/-- Insert a cup in front of the first strand. -/
private def cupZero : End R (SpinFun R) where
  toFun f s := spinCup q s.head s.tail.head * f s.tail.tail
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

/-- Contract the first two strands by the cap. -/
private def capZero : End R (SpinFun R) where
  toFun f s := ∑ b, ∑ c, spinCap q b c * f (.cons b (.cons c s))
  map_add' f g := funext fun s ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := funext fun s ↦ by simp; ring

private theorem cupZero_apply (f : SpinFun R) (s : Stream' Bool) :
    cupZero q f s = spinCup q s.head s.tail.head * f s.tail.tail := rfl

private theorem capZero_apply (f : SpinFun R) (s : Stream' Bool) :
    capZero q f s = ∑ b, ∑ c, spinCap q b c * f (.cons b (.cons c s)) := rfl

private theorem capZero_mul_shift_cupZero : capZero q * shift (cupZero q) = 1 := by
  ext f s
  obtain ⟨x, s, rfl⟩ : ∃ x t, s = Stream'.cons x t := ⟨_, _, (Stream'.eta s).symm⟩
  rw [mul_apply_eq_comp, capZero_apply]
  simp only [shift_apply, cupZero_apply, Stream'.head_cons, Stream'.tail_cons]
  cases x <;> simp

private theorem shift_capZero_mul_cupZero : shift (capZero q) * cupZero q = 1 := by
  ext f s
  obtain ⟨x, s, rfl⟩ : ∃ x t, s = Stream'.cons x t := ⟨_, _, (Stream'.eta s).symm⟩
  rw [mul_apply_eq_comp, shift_apply, capZero_apply]
  simp only [cupZero_apply, Stream'.head_cons, Stream'.tail_cons]
  cases x <;> simp

private theorem capZero_mul_cupZero :
    capZero q * cupZero q = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • 1 := by
  ext f s
  rw [mul_apply_eq_comp, capZero_apply]
  simp only [cupZero_apply, Stream'.head_cons, Stream'.tail_cons]
  simp
  ring

private theorem cupZero_mul (T : End R (SpinFun R)) :
    cupZero q * T = shift (shift T) * cupZero q := by
  ext f s
  have h : (fun t : Stream' Bool ↦ cupZero q f (.cons s.head (.cons s.tail.head t))) =
      spinCup q s.head s.tail.head • f := rfl
  change _ = T (fun t : Stream' Bool ↦ cupZero q f (.cons s.head (.cons s.tail.head t))) s.tail.tail
  rw [h, map_smul]
  rfl

private theorem capZero_mul (T : End R (SpinFun R)) :
    capZero q * shift (shift T) = T * capZero q := by
  ext f s
  have h : capZero q f = ∑ b, ∑ c, spinCap q b c • fun t ↦ f (.cons b (.cons c t)) := by
    ext t
    simp [capZero_apply]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h, capZero_apply]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Insert a cup in front of the strand `i`. -/
private def cupAt (i : ℕ) : End R (SpinFun R) := shift^[i] (cupZero q)

/-- The Temperley–Lieb generator on the strands `i` and `i + 1`. -/
private def genAt (i : ℕ) : End R (SpinFun R) := shift^[i] (cupZero q * capZero q)

private theorem iterate_shift_mul (i : ℕ) (S T : End R (SpinFun R)) :
    shift^[i] (S * T) = shift^[i] S * shift^[i] T := iterate_map_mul shift i S T

private theorem genAt_mul_cupAt_self (i : ℕ) :
    genAt q i * cupAt q i = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • cupAt q i := by
  rw [genAt, cupAt, ← iterate_shift_mul, mul_assoc, capZero_mul_cupZero, mul_smul_comm, mul_one]
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

private theorem genAt_mul_cupAt_succ (i : ℕ) : genAt q i * cupAt q (i + 1) = cupAt q i := by
  rw [genAt, cupAt, cupAt, Function.iterate_succ_apply, ← iterate_shift_mul, mul_assoc,
    capZero_mul_shift_cupZero, mul_one]

private theorem genAt_succ_mul_cupAt (i : ℕ) : genAt q (i + 1) * cupAt q i = cupAt q (i + 1) := by
  rw [genAt, cupAt, cupAt, Function.iterate_succ_apply, Function.iterate_succ_apply,
    ← iterate_shift_mul, map_mul, mul_assoc, shift_capZero_mul_cupZero, mul_one]

private theorem cupAt_mul {i j : ℕ} (h : i ≤ j) (T : End R (SpinFun R)) :
    cupAt q i * shift^[j] T = shift^[j + 2] T * cupAt q i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cupAt, add_assoc, Function.iterate_add_apply, Function.iterate_add_apply (f := shift) i,
    ← iterate_shift_mul, ← iterate_shift_mul, cupZero_mul, Function.iterate_succ_apply',
    Function.iterate_succ_apply']

private theorem genAt_mul {i j : ℕ} (h : i + 2 ≤ j) (T : End R (SpinFun R)) :
    genAt q i * shift^[j] T = shift^[j] T * genAt q i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [genAt, add_assoc, add_comm 2 k, Function.iterate_add_apply, ← iterate_shift_mul,
    ← iterate_shift_mul, Function.iterate_succ_apply', Function.iterate_succ_apply', mul_assoc,
    capZero_mul, ← mul_assoc, cupZero_mul, mul_assoc]

private theorem genAt_mul_genAt_self (i : ℕ) :
    genAt q i * genAt q i = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • genAt q i := by
  have h : genAt q i = cupAt q i * shift^[i] (capZero q) := iterate_shift_mul i _ _
  nth_rw 2 [h]
  rw [← mul_assoc, genAt_mul_cupAt_self, smul_mul_assoc, ← h]

private theorem genAt_mul_genAt_mul_genAt {i j : ℕ} (h : j = i + 1 ∨ i = j + 1) :
    genAt q i * genAt q j * genAt q i = genAt q i := by
  have h' (i : ℕ) : genAt q i = cupAt q i * shift^[i] (capZero q) := iterate_shift_mul i _ _
  rcases h with rfl | rfl
  · nth_rw 3 [h']
    rw [← mul_assoc, mul_assoc (genAt q i), genAt_succ_mul_cupAt, genAt_mul_cupAt_succ, ← h']
  · nth_rw 3 [h']
    rw [← mul_assoc, mul_assoc (genAt q (j + 1)), genAt_mul_cupAt_succ, genAt_succ_mul_cupAt, ← h']

section Rep

variable {δ : R} (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) {n : ℕ}

/-- The Temperley–Lieb algebra on `n` strands acting on the first `n` spins of a sequence. -/
private def streamRep (n : ℕ) : TemperleyLieb R δ n →ₐ[R] End R (SpinFun R) :=
  lift (fun i ↦ genAt q i) (fun i ↦ by rw [hδ, genAt_mul_genAt_self])
    (fun {i j} h ↦ genAt_mul_genAt_mul_genAt q (by omega))
    (fun {i j} h ↦ by
      rcases h with h | h
      · exact genAt_mul q (by omega) _
      · exact (genAt_mul q (by omega) _).symm)

private theorem streamRep_e (i : Fin (n - 1)) : streamRep q hδ n (e δ i) = genAt q i :=
  lift_e _ _ _ _ i

private theorem streamRep_strandIncl (x : TemperleyLieb R δ (n + 1)) :
    streamRep q hδ (n + 2) (strandIncl x) = streamRep q hδ (n + 1) x := by
  have h : (streamRep q hδ (n + 2)).comp strandIncl = streamRep q hδ (n + 1) :=
    hom_ext fun i ↦ by
      rw [AlgHom.comp_apply, strandIncl_e, streamRep_e, streamRep_e]
      rfl
  exact DFunLike.congr_fun h x

/-- Operators to the right of the first `n` strands commute with the action. -/
private theorem streamRep_mul {j : ℕ} (hj : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ j)
    (x : TemperleyLieb R δ n) (T : End R (SpinFun R)) :
    streamRep q hδ n x * shift^[j] T = shift^[j] T * streamRep q hδ n x := by
  induction x using TemperleyLieb.induction with
  | e i => rw [streamRep_e, genAt_mul q (hj i)]
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

end Rep

/-! ### Cup vectors -/

/-- The vectors obtained from the constant function by inserting `n` cups, one at a time. -/
private inductive IsCupVector : ℕ → SpinFun R → Prop
  | one : IsCupVector 0 1
  | cup {n i : ℕ} {v : SpinFun R} : IsCupVector n v → i ≤ 2 * n →
      IsCupVector (n + 1) (cupAt q i v)

/-- The vector of `n` nested cups. -/
private def nestedCup : ℕ → SpinFun R
  | 0 => 1
  | n + 1 => cupAt q n (nestedCup n)

private theorem isCupVector_nestedCup : ∀ n, IsCupVector q n (nestedCup q n)
  | 0 => .one
  | n + 1 => (isCupVector_nestedCup n).cup (by omega)

private theorem cupAt_cupAt {i j : ℕ} (h : i ≤ j) (v : SpinFun R) :
    cupAt q i (cupAt q j v) = cupAt q (j + 2) (cupAt q i v) :=
  DFunLike.congr_fun (cupAt_mul q h (cupZero q)) v

private theorem genAt_cupAt_succ (i : ℕ) (v : SpinFun R) :
    genAt q i (cupAt q (i + 1) v) = cupAt q i v :=
  DFunLike.congr_fun (genAt_mul_cupAt_succ q i) v

private theorem genAt_succ_cupAt (i : ℕ) (v : SpinFun R) :
    genAt q (i + 1) (cupAt q i v) = cupAt q (i + 1) v :=
  DFunLike.congr_fun (genAt_succ_mul_cupAt q i) v

private theorem genAt_cupAt_self (i : ℕ) (v : SpinFun R) :
    genAt q i (cupAt q i v) = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • cupAt q i v :=
  DFunLike.congr_fun (genAt_mul_cupAt_self q i) v

private theorem genAt_cupAt_of_le {i j : ℕ} (h : i ≤ j) (v : SpinFun R) :
    genAt q (j + 2) (cupAt q i v) = cupAt q i (genAt q j v) :=
  (DFunLike.congr_fun (cupAt_mul q h (cupZero q * capZero q)) v).symm

private theorem genAt_cupAt_of_add_two_le {i j : ℕ} (h : i + 2 ≤ j) (v : SpinFun R) :
    genAt q i (cupAt q j v) = cupAt q j (genAt q i v) :=
  DFunLike.congr_fun (genAt_mul q h (cupZero q)) v

/-- On nested cups, a generator on the right half acts as its mirror image on the left half. -/
private theorem genAt_nestedCup : ∀ n k : ℕ, k ≤ n →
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
private def cupOrbit (n : ℕ) : Submodule R (SpinFun R) :=
  LinearMap.range ((LinearMap.applyₗ (nestedCup q n)).comp (streamRep q hδ n).toLinearMap)

private theorem streamRep_nestedCup_mem {n : ℕ} (x : TemperleyLieb R δ n) :
    streamRep q hδ n x (nestedCup q n) ∈ cupOrbit q hδ n := ⟨x, rfl⟩

private theorem streamRep_genAt {n j : ℕ} (hj : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ j)
    (x : TemperleyLieb R δ n) (v : SpinFun R) :
    genAt q j (streamRep q hδ n x v) = streamRep q hδ n x (genAt q j v) :=
  (DFunLike.congr_fun (streamRep_mul q hδ hj x (cupZero q * capZero q)) v).symm

private theorem streamRep_cupAt {n j : ℕ} (hj : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ j)
    (x : TemperleyLieb R δ n) (v : SpinFun R) :
    cupAt q j (streamRep q hδ n x v) = streamRep q hδ n x (cupAt q j v) :=
  (DFunLike.congr_fun (streamRep_mul q hδ hj x (cupZero q)) v).symm

/-- The generator across the middle preserves the orbit of the nested cups. -/
private theorem genAt_middle_mem (n : ℕ) (x : TemperleyLieb R δ (n + 1)) :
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
private theorem genAt_mem_cupOrbit {n i : ℕ} (hi : i + 1 < 2 * n) {v : SpinFun R}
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
private theorem cupAt_mem_cupOrbit_iff {n i : ℕ} (hi : i + 2 ≤ 2 * n) (v : SpinFun R) :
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

private theorem iterate_cupAt_zero (l i : ℕ) (v : SpinFun R) :
    (cupAt q 0)^[l] (cupAt q i v) = cupAt q (i + 2 * l) ((cupAt q 0)^[l] v) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, cupAt_cupAt q (Nat.zero_le _),
      Function.iterate_succ_apply', mul_add_one, add_assoc]

private theorem IsCupVector.mem_iff {n k : ℕ} {v : SpinFun R} (hv : IsCupVector q k v) :
    ∀ l, k + l = n → ((cupAt q 0)^[l] v ∈ cupOrbit q hδ n ↔
      (cupAt q 0)^[n] 1 ∈ cupOrbit q hδ n) := by
  induction hv with
  | one => intro l hl; rw [← hl, zero_add]
  | @cup k i v _ hi ih =>
    intro l hl
    rw [iterate_cupAt_zero, cupAt_mem_cupOrbit_iff q hδ (by omega), ← ih (l + 1) (by omega),
      Function.iterate_succ_apply']

/-- Every vector of `n` cups is in the orbit of the nested cups. -/
private theorem IsCupVector.mem_cupOrbit {n : ℕ} {v : SpinFun R} (hv : IsCupVector q n v) :
    v ∈ cupOrbit q hδ n := by
  refine (hv.mem_iff q hδ 0 (add_zero n)).2 (((isCupVector_nestedCup q n).mem_iff q hδ 0
    (add_zero n)).1 ?_)
  simpa using streamRep_nestedCup_mem q hδ (1 : TemperleyLieb R δ n)

end Orbit

/-! ### Leading terms at Dyck words -/

private theorem cupAt_append (a : List Bool) (x y : Bool) (s : Stream' Bool) (v : SpinFun R) :
    cupAt q a.length v (a ++ₛ .cons x (.cons y s)) = spinCup q x y * v (a ++ₛ s) := by
  induction a generalizing v with
  | nil => rfl
  | cons z a ih =>
    rw [cupAt, List.length_cons, Function.iterate_succ_apply', shift_apply]
    exact ih _

/-- A nonempty word that starts with `true` and is not constant has an adjacent `true, false`. -/
private theorem exists_eq_append_true_false :
    ∀ l : List Bool, false ∈ l → ∃ a c, true :: l = a ++ true :: false :: c
  | false :: l, _ => ⟨[], l, rfl⟩
  | true :: l, h => by
    obtain ⟨a, c, hac⟩ := exists_eq_append_true_false l (by simpa using h)
    exact ⟨true :: a, c, by rw [hac]; rfl⟩

/-- The balanced words of spins all of whose prefixes contain at least as many `true` as
`false`. -/
private def IsBallot (l : List Bool) : Prop :=
  l.count true = l.count false ∧ ∀ p, p <+: l → p.count false ≤ p.count true

private theorem IsBallot.erase {a c : List Bool} (h : IsBallot (a ++ true :: false :: c)) :
    IsBallot (a ++ c) := by
  refine ⟨by have := h.1; simp at this ⊢; omega, fun p hp ↦ ?_⟩
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append a c) with hp' | ⟨r, rfl⟩
  · exact h.2 p (hp'.trans (List.prefix_append _ _))
  · have := h.2 (a ++ true :: false :: r) (by simpa using hp)
    simp at this ⊢
    omega

private theorem cons_le_cons_iff {x y : Bool} {l m : List Bool} :
    x :: l ≤ y :: m ↔ x < y ∨ x = y ∧ l ≤ m := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  constructor
  · rintro (h | h)
    · cases h with
      | rel h => exact .inl h
      | cons h => exact .inr ⟨rfl, .inl h⟩
    · exact .inr ⟨(List.cons.inj h).1, .inr (List.cons.inj h).2⟩
  · rintro (h | ⟨rfl, h | rfl⟩)
    · exact .inl (.rel h)
    · exact .inl (.cons h)
    · exact .inr rfl

private theorem append_le_append {x y : Bool} (hxy : x ≠ y) :
    ∀ {a a' c c' : List Bool}, a'.length = a.length → a' ++ c' ≤ a ++ c →
      a' ++ x :: y :: c' ≤ a ++ true :: false :: c
  | [], [], c, c', _, h => by
    cases x <;> cases y <;> simp_all [cons_le_cons_iff]
  | z :: a, z' :: a', c, c', hl, h => by
    simp only [List.cons_append, cons_le_cons_iff] at h ⊢
    exact h.imp id fun h ↦ ⟨h.1, append_le_append hxy (by simpa using hl) h.2⟩

private theorem isUnit_spinCup_true_false : IsUnit (spinCup q true false) := by
  simp

/-- For each ballot word there is a vector of cups with that word as leading term. -/
private theorem exists_isCupVector : ∀ (n : ℕ) (b : List Bool), IsBallot b → b.length = 2 * n →
    ∃ v : SpinFun R, IsCupVector q n v ∧ IsUnit (v (b ++ₛ .const false)) ∧
      ∀ d : List Bool, d.length = 2 * n → v (d ++ₛ .const false) ≠ 0 → d ≤ b
  | 0, b, _, hl => by
    obtain rfl := List.length_eq_zero_iff.1 hl
    exact ⟨1, .one, isUnit_one, fun d hd _ ↦ (List.length_eq_zero_iff.1 hd).le⟩
  | n + 1, b, hb, hl => by
    obtain ⟨a, c, rfl⟩ : ∃ a c, b = a ++ true :: false :: c := by
      match b, hb, hl with
      | false :: l, hb, _ => simpa using hb.2 [false] (by simp)
      | true :: l, hb, _ =>
        refine exists_eq_append_true_false l (List.count_pos_iff.1 ?_)
        have := hb.1
        simp at this
        omega
    simp only [List.length_append, List.length_cons] at hl
    obtain ⟨v, hv, hu, hle⟩ := exists_isCupVector n (a ++ c) hb.erase (by simp; omega)
    refine ⟨cupAt q a.length v, hv.cup (by omega), ?_, fun d hd h ↦ ?_⟩
    · rw [Stream'.append_append_stream, Stream'.cons_append_stream, Stream'.cons_append_stream,
        cupAt_append, ← Stream'.append_append_stream]
      exact (isUnit_spinCup_true_false q).mul hu
    · obtain ⟨a', x, y, c', ha, rfl⟩ : ∃ a' x y c', a'.length = a.length ∧
          d = a' ++ x :: y :: c' := by
        have h2 : 2 ≤ (d.drop a.length).length := by simp; omega
        match hd' : d.drop a.length, h2 with
        | x :: y :: c', _ =>
          exact ⟨d.take a.length, x, y, c', by simp; omega, by rw [← hd', List.take_append_drop]⟩
      rw [Stream'.append_append_stream, Stream'.cons_append_stream, Stream'.cons_append_stream,
        ← ha, cupAt_append, ← Stream'.append_append_stream] at h
      refine append_le_append (fun hxy ↦ h ?_) ha
        (hle _ (by simp at hd ⊢; omega) (right_ne_zero_of_mul h))
      rw [hxy, spinCup_self, zero_mul]

/-- The word of spins of a Dyck word, with `true` for each up step. -/
private def dyckSpins (p : DyckWord) : List Bool := p.toList.map (· = DyckStep.U)

private theorem count_map_dyckStep (l : List DyckStep) :
    (l.map (fun s ↦ decide (s = DyckStep.U))).count true = l.count .U ∧
      (l.map (fun s ↦ decide (s = DyckStep.U))).count false = l.count .D := by
  induction l with
  | nil => simp
  | cons s l ih => cases s <;> simp [ih]

private theorem isBallot_dyckSpins (p : DyckWord) : IsBallot (dyckSpins p) := by
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [dyckSpins, (count_map_dyckStep _).1, (count_map_dyckStep _).2, p.count_U_eq_count_D]
  · rw [List.prefix_iff_eq_take.1 hr, dyckSpins, ← List.map_take, (count_map_dyckStep _).1,
      (count_map_dyckStep _).2]
    exact p.count_D_le_count_U _

private theorem dyckSpins_injective : Function.Injective dyckSpins := fun p p' h ↦
  DyckWord.ext <| List.map_injective_iff.2
    (fun s t hst ↦ by cases s <;> cases t <;> simp_all) h

/-- A family of vectors with invertible leading coefficients spans. -/
private theorem eq_top_of_leading {ι α : Type*} [Finite ι] [LinearOrder α] {w : ι → α}
    (hw : Function.Injective w) (S : Submodule R (ι → R))
    (h : ∀ i, ∃ v ∈ S, IsUnit (v i) ∧ ∀ j, v j ≠ 0 → w j ≤ w i) : S = ⊤ := by
  classical
  cases nonempty_fintype ι
  have hsingle (i : ι) : Pi.single i (1 : R) ∈ S := by
    have htrans : IsTrans ι fun i j ↦ w i < w j := ⟨fun _ _ _ ↦ lt_trans⟩
    have hirrefl : Std.Irrefl fun i j : ι ↦ w i < w j := ⟨fun _ ↦ lt_irrefl _⟩
    induction i using (Finite.wellFounded_of_trans_of_irrefl fun i j : ι ↦ w i < w j).induction with
    | _ i ih =>
      obtain ⟨v, hv, ⟨u, hu⟩, hle⟩ := h i
      have hsum : v = v i • Pi.single i (1 : R) +
          ∑ j ∈ Finset.univ.erase i, v j • Pi.single j (1 : R) := by
        rw [Finset.add_sum_erase _ (fun j ↦ v j • Pi.single j (1 : R)) (Finset.mem_univ i)]
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have hmem : v i • Pi.single i (1 : R) ∈ S := by
        rw [eq_sub_of_add_eq hsum.symm]
        refine S.sub_mem hv (S.sum_mem fun j hj ↦ ?_)
        by_cases hj0 : v j = 0
        · simp [hj0]
        · exact S.smul_mem _ (ih j (lt_of_le_of_ne (hle j hj0)
            fun h ↦ (Finset.ne_of_mem_erase hj) (hw h)))
      rw [← hu] at hmem
      simpa [smul_smul] using S.smul_mem ((u⁻¹ : Rˣ) : R) hmem
  refine eq_top_iff.2 fun v _ ↦ ?_
  rw [pi_eq_sum_univ' v]
  exact S.sum_mem fun i _ ↦ S.smul_mem _ (by simpa [Pi.single_apply, funext_iff] using hsingle i)

/-! ### Comparison with the matrices of the spin model -/

section Compare

variable {n : ℕ}

/-- A configuration of `n` spins, continued by the sequence `p`. -/
private def extendSpins (p : ℕ → Bool) (s : Fin n → Bool) : ℕ → Bool :=
  fun k ↦ if h : k < n then s ⟨k, h⟩ else p k

private theorem genAt_apply (i : ℕ) (f : SpinFun R) (s : ℕ → Bool) :
    genAt q i f s = spinCup q (s i) (s (i + 1)) * ∑ b, ∑ c, spinCap q b c *
      f (Function.update (Function.update s i b) (i + 1) c) := by
  induction i generalizing f s with
  | zero =>
    refine congrArg (spinCup q (s 0) (s 1) * ·) ((capZero_apply q f _).trans
      (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
        congrArg (spinCap q b c * f ·) ?_))
    funext k
    match k with
    | 0 | 1 | _ + 2 => rfl
  | succ i ih =>
    rw [genAt, Function.iterate_succ_apply']
    refine (ih _ fun k ↦ s (k + 1)).trans (congrArg (spinCup q (s (i + 1)) (s (i + 2)) * ·)
      (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
        congrArg (spinCap q b c * f ·) ?_))
    funext k
    match k with
    | 0 => simp [Stream'.cons, Stream'.head, Stream'.get]
    | k + 1 =>
      change Function.update (Function.update (fun k ↦ s (k + 1)) i b) (i + 1) c k = _
      simp only [Function.update_apply, Nat.add_right_cancel_iff]

variable {δ : R} (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R)))

private theorem streamRep_apply (x : TemperleyLieb R δ n) (p : ℕ → Bool) (f : SpinFun R) :
    (fun s ↦ streamRep q hδ n x f (extendSpins p s)) =
      (spinRep q hδ x).mulVec fun s ↦ f (extendSpins p s) := by
  induction x using TemperleyLieb.induction generalizing f with
  | e i =>
    ext s
    have h := spinGenerator_mul_apply q (j := ⟨i, by omega⟩) (k := ⟨i + 1, by omega⟩)
      (Matrix.of fun s _ ↦ f (extendSpins p s)) s s
    rw [streamRep_e, spinRep_e, genAt_apply]
    refine Eq.trans ?_ h.symm
    have hi : (i : ℕ) < n := by omega
    have hi' : (i : ℕ) + 1 < n := by omega
    congr! with b _ c _
    · simp [extendSpins, hi]
    · simp [extendSpins, hi']
    · refine congrArg f (funext fun k ↦ ?_)
      by_cases hk : k < n
      · simp [extendSpins, Function.update_apply, hk]
      · simp [extendSpins, hk, show k ≠ i by omega,
          show k ≠ i + 1 by omega]
  | algebraMap r =>
    ext s
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, Matrix.add_mulVec, ← hx, ← hy]
    rfl
  | mul x y hx hy =>
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, ← hy, ← hx]
    rfl

private theorem streamRep_eq_zero {x : TemperleyLieb R δ n} (hx : spinRep q hδ x = 0) :
    streamRep q hδ n x = 0 := by
  ext f (s : ℕ → Bool)
  have h : extendSpins s (fun i : Fin n ↦ s i) = s := by
    funext k
    by_cases hk : k < n <;> simp [extendSpins, hk]
  have := congrFun (streamRep_apply q hδ x s f) fun i ↦ s i
  rwa [hx, Matrix.zero_mulVec, h] at this

/-- The values of the action on nested cups at the Dyck words with `n` up steps. -/
private def dyckEval (n : ℕ) :
    TemperleyLieb R δ n →ₗ[R] {p : DyckWord // p.semilength = n} → R :=
  LinearMap.pi fun p ↦ (LinearMap.proj (dyckSpins p.val ++ₛ .const false)).comp
    ((LinearMap.applyₗ (nestedCup q n)).comp (streamRep q hδ n).toLinearMap)

private theorem dyckEval_apply (x : TemperleyLieb R δ n)
    (p : {p : DyckWord // p.semilength = n}) : dyckEval q hδ n x p =
      streamRep q hδ n x (nestedCup q n) (dyckSpins p.val ++ₛ .const false) := rfl

private theorem length_dyckSpins (p : {p : DyckWord // p.semilength = n}) :
    (dyckSpins p.val).length = 2 * n := by
  obtain ⟨p, rfl⟩ := p
  rw [p.two_mul_semilength_eq_length]
  exact List.length_map _

private theorem dyckEval_surjective : Function.Surjective (dyckEval (n := n) q hδ) := by
  rw [← LinearMap.range_eq_top]
  refine eq_top_of_leading (dyckSpins_injective.comp Subtype.val_injective) _ fun i ↦ ?_
  obtain ⟨v, hv, hu, hle⟩ :=
    exists_isCupVector q n (dyckSpins i.val) (isBallot_dyckSpins _) (length_dyckSpins i)
  obtain ⟨x, rfl⟩ := hv.mem_cupOrbit q hδ
  exact ⟨dyckEval q hδ n x, ⟨x, rfl⟩, hu, fun j hj ↦ hle _ (length_dyckSpins j) hj⟩

private theorem dyckEval_injective : Function.Injective (dyckEval (n := n) q hδ) := by
  let E : JonesWord n ≃ {p : DyckWord // p.semilength = n} := Fintype.equivOfCardEq <| by
    rw [card_jonesWord, DyckWord.card_dyckWord_semilength_eq_catalan]
  let B := (basisJonesWord (linearIndependent_jonesWord_eval R δ n)).reindex E
  have h := OrzechProperty.injective_of_surjective_endomorphism
    ((dyckEval q hδ n).comp B.equivFun.symm.toLinearMap)
    ((dyckEval_surjective q hδ).comp B.equivFun.symm.surjective)
  intro x y hxy
  refine B.equivFun.injective (h ?_)
  simpa using hxy

/-- **The spin model is faithful.** Over every commutative ring and for every unit `q`, the spin
representation of the Temperley–Lieb algebra on `n` strands at the loop value `-(q + q⁻¹)` is
injective. -/
theorem spinRep_injective : Function.Injective (spinRep (n := n) q hδ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ dyckEval_injective q hδ ?_
  ext p
  rw [dyckEval_apply, streamRep_eq_zero q hδ hx, map_zero]
  rfl

end Compare

end TauCeti.TemperleyLieb
