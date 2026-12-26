/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
public import Mathlib.Data.Stream.Init
import TauCeti.Algebra.Algebra.Subalgebra.Commute
import TauCeti.Logic.Function.Extend

/-!
# The stream model of the Temperley–Lieb algebras

The spin representation `TauCeti.TemperleyLieb.spinRep q` acts on the functions of `n` spins. In
arguments that insert and remove strands it is convenient to have one space for all `n`. This file
lets the Temperley–Lieb algebras act on the functions of an infinite sequence of spins
(`TauCeti.TemperleyLieb.SpinFun`), the algebra on `n` strands acting on the first `n` of them
(`TauCeti.TemperleyLieb.streamRep`).

An operator on this space can be moved one strand to the right (`TauCeti.TemperleyLieb.shift`), and
every operator below is a shift of one that acts on the first strands: inserting a cup in front of
the strand `i` (`TauCeti.TemperleyLieb.cupAt`), and the generator on the strands `i` and `i + 1`
(`TauCeti.TemperleyLieb.genAt`). So each relation has to be checked only on the first strands. As
sequences have no end, the zigzag relations hold without conditions on the number of strands.

If a sequence is split into its first `n` spins and the rest, the action on the first `n` spins is
that of the matrices of the spin representation (`TauCeti.TemperleyLieb.streamRep_apply`, and
`TauCeti.TemperleyLieb.streamRep_ofFn_append` for sequences that start with a word).

## Main definitions

* `TauCeti.TemperleyLieb.SpinFun`: the functions of an infinite sequence of spins.
* `TauCeti.TemperleyLieb.shift`: moving an operator one strand to the right.
* `TauCeti.TemperleyLieb.cupAt`, `TauCeti.TemperleyLieb.genAt`: insertion of a cup, and the
  Temperley–Lieb generators.
* `TauCeti.TemperleyLieb.streamRep`: the action of the Temperley–Lieb algebra on `n` strands.

## Main results

* `TauCeti.TemperleyLieb.genAt_mul_cupAt_self`, `TauCeti.TemperleyLieb.genAt_mul_cupAt_succ`,
  `TauCeti.TemperleyLieb.genAt_succ_mul_cupAt`: a generator after the insertion of a cup.
* `TauCeti.TemperleyLieb.cupAt_mul_iterate_shift`, `TauCeti.TemperleyLieb.genAt_mul_iterate_shift`,
  `TauCeti.TemperleyLieb.streamRep_mul_iterate_shift`: commutation with operators further to the
  right.
* `TauCeti.TemperleyLieb.streamRep_apply`: comparison with the spin representation.

## References

* V. G. Turaev, *The Yang-Baxter equation and invariants of links*, Invent. Math. 92 (1988),
  527–553.
-/

public section

open Module

namespace TauCeti.TemperleyLieb

/-- Functions of an infinite sequence of spins. -/
abbrev SpinFun (R : Type*) : Type _ := Stream' Bool → R

section Shift

variable {R : Type*} [CommSemiring R]

/-- An operator moved one strand to the right: it does not touch the first spin. -/
def shift : End R (SpinFun R) →ₐ[R] End R (SpinFun R) where
  toFun T := LinearMap.pi fun s ↦
    (LinearMap.proj s.tail).comp (T.comp (LinearMap.funLeft R R (Stream'.cons s.head)))
  map_one' := by
    ext f s
    exact congrArg f (Stream'.eta s)
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext f s
    exact congrArg (fun t ↦ r • f t) (Stream'.eta s)

/-- A shifted operator acts on the function of the remaining spins, with the first spin fixed. -/
theorem shift_apply (T : End R (SpinFun R)) (f : SpinFun R) (s : Stream' Bool) :
    shift T f s = T (fun t ↦ f (Stream'.cons s.head t)) s.tail := (rfl)

private theorem iterate_shift_mul_eq {S T U : End R (SpinFun R)} (h : S * T = U) (i : ℕ) :
    shift^[i] S * shift^[i] T = shift^[i] U := by
  rw [← iterate_map_mul shift, h]

end Shift

variable {R : Type*} [CommRing R]

variable (q : Rˣ)

/-- Insert a cup in front of the first strand. -/
def cupZero : End R (SpinFun R) :=
  LinearMap.pi fun s ↦ spinCup q s.head s.tail.head • LinearMap.proj s.tail.tail

/-- Contract the first two strands by the cap. -/
def capZero : End R (SpinFun R) :=
  ∑ b, ∑ c, spinCap q b c • LinearMap.funLeft R R fun s ↦ .cons b (.cons c s)

/-- The value of a function after a cup has been inserted in front. -/
theorem cupZero_apply (f : SpinFun R) (s : Stream' Bool) :
    cupZero q f s = spinCup q s.head s.tail.head * f s.tail.tail := (rfl)

/-- The value of a function after its first two strands have been contracted. -/
theorem capZero_apply (f : SpinFun R) (s : Stream' Bool) :
    capZero q f s = ∑ b, ∑ c, spinCap q b c * f (.cons b (.cons c s)) := by
  simp only [capZero, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    LinearMap.funLeft_apply, smul_eq_mul]

/-- The first zigzag relation on the first three strands. -/
@[simp]
theorem capZero_mul_shift_cupZero : capZero q * shift (cupZero q) = 1 := by
  ext f s
  obtain ⟨x, s, rfl⟩ : ∃ x t, s = Stream'.cons x t := ⟨_, _, (Stream'.eta s).symm⟩
  rw [mul_apply_eq_comp, capZero_apply]
  simp only [shift_apply, cupZero_apply, Stream'.head_cons, Stream'.tail_cons]
  cases x <;> simp

/-- The second zigzag relation on the first three strands. -/
@[simp]
theorem shift_capZero_mul_cupZero : shift (capZero q) * cupZero q = 1 := by
  ext f s
  obtain ⟨x, s, rfl⟩ : ∃ x t, s = Stream'.cons x t := ⟨_, _, (Stream'.eta s).symm⟩
  rw [mul_apply_eq_comp, shift_apply, capZero_apply]
  simp only [cupZero_apply, Stream'.head_cons, Stream'.tail_cons]
  cases x <;> simp

/-- A cup followed by the cap on the same strands is the loop value. -/
@[simp]
theorem capZero_mul_cupZero :
    capZero q * cupZero q = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • 1 := by
  ext f s
  rw [mul_apply_eq_comp, capZero_apply]
  simp only [cupZero_apply, Stream'.head_cons, Stream'.tail_cons]
  simp
  ring

/-- An operator moves two strands to the right when a cup is inserted in front of it. -/
theorem cupZero_mul (T : End R (SpinFun R)) :
    cupZero q * T = shift (shift T) * cupZero q := by
  ext f s
  have h : (fun t : Stream' Bool ↦ cupZero q f (.cons s.head (.cons s.tail.head t))) =
      spinCup q s.head s.tail.head • f := by
    ext t
    simp only [cupZero_apply, Stream'.head_cons, Stream'.tail_cons, Pi.smul_apply, smul_eq_mul]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, cupZero_apply]
  simp only [shift_apply]
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul]

/-- An operator moves two strands to the left when the first two strands are contracted. -/
theorem capZero_mul (T : End R (SpinFun R)) :
    capZero q * shift (shift T) = T * capZero q := by
  ext f s
  have h (b c : Bool) : LinearMap.funLeft R R (fun t ↦ Stream'.cons b (.cons c t)) f =
      fun t ↦ f (.cons b (.cons c t)) := funext fun t ↦ LinearMap.funLeft_apply R R _ f t
  rw [mul_apply_eq_comp, mul_apply_eq_comp, capZero_apply]
  simp only [capZero, shift_apply, Stream'.head_cons, Stream'.tail_cons, LinearMap.sum_apply,
    LinearMap.smul_apply, h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Insert a cup in front of the strand `i`. -/
def cupAt (i : ℕ) : End R (SpinFun R) := shift^[i] (cupZero q)

/-- The Temperley–Lieb generator on the strands `i` and `i + 1`. -/
def genAt (i : ℕ) : End R (SpinFun R) := shift^[i] (cupZero q * capZero q)

/-- The cup in front of the strand `i` is the `i`-th shift of the cup in front of the first
strand. -/
theorem cupAt_eq_iterate_shift (i : ℕ) : cupAt q i = shift^[i] (cupZero q) := (rfl)

@[simp]
theorem cupAt_zero : cupAt q 0 = cupZero q := by
  rw [cupAt_eq_iterate_shift, Function.iterate_zero_apply]

theorem cupAt_succ (i : ℕ) : cupAt q (i + 1) = shift (cupAt q i) := by
  rw [cupAt_eq_iterate_shift, cupAt_eq_iterate_shift, Function.iterate_succ_apply']

/-- The generator on the strands `i` and `i + 1` is the `i`-th shift of the one on the first two
strands. -/
theorem genAt_eq_iterate_shift (i : ℕ) : genAt q i = shift^[i] (cupZero q * capZero q) := (rfl)

theorem genAt_zero : genAt q 0 = cupZero q * capZero q := by
  rw [genAt_eq_iterate_shift, Function.iterate_zero_apply]

theorem genAt_succ (i : ℕ) : genAt q (i + 1) = shift (genAt q i) := by
  rw [genAt_eq_iterate_shift, genAt_eq_iterate_shift, Function.iterate_succ_apply']

/-! The reductions of a generator after a cup are tagged `simp↓`: they have to apply before
`cupAt_zero` rewrites a cup at the index zero. -/

/-- A generator after the insertion of a cup on the same strands closes a loop. -/
@[simp↓]
theorem genAt_mul_cupAt_self (i : ℕ) :
    genAt q i * cupAt q i = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • cupAt q i := by
  have h : cupZero q * capZero q * cupZero q =
      (-((q : R) + ((q⁻¹ : Rˣ) : R))) • cupZero q := by
    rw [mul_assoc, capZero_mul_cupZero, mul_smul_comm, mul_one]
  rw [genAt_eq_iterate_shift, cupAt_eq_iterate_shift, iterate_shift_mul_eq h, ← AlgHom.coe_pow,
    map_smul]

/-- The generator to the left of an inserted cup moves the cup one strand to the left. -/
@[simp↓]
theorem genAt_mul_cupAt_succ (i : ℕ) : genAt q i * cupAt q (i + 1) = cupAt q i := by
  have h : cupZero q * capZero q * shift (cupZero q) = cupZero q := by
    rw [mul_assoc, capZero_mul_shift_cupZero, mul_one]
  rw [genAt_eq_iterate_shift, cupAt_eq_iterate_shift, cupAt_eq_iterate_shift,
    Function.iterate_succ_apply, iterate_shift_mul_eq h]

/-- The generator to the right of an inserted cup moves the cup one strand to the right. -/
@[simp↓]
theorem genAt_succ_mul_cupAt (i : ℕ) : genAt q (i + 1) * cupAt q i = cupAt q (i + 1) := by
  have h : shift (cupZero q * capZero q) * cupZero q = shift (cupZero q) := by
    rw [map_mul, mul_assoc, shift_capZero_mul_cupZero, mul_one]
  rw [genAt_eq_iterate_shift, cupAt_eq_iterate_shift, cupAt_eq_iterate_shift,
    Function.iterate_succ_apply, Function.iterate_succ_apply, iterate_shift_mul_eq h]

/-- An operator to the right of an inserted cup moves two strands to the right. -/
theorem cupAt_mul_iterate_shift {i j : ℕ} (h : i ≤ j) (T : End R (SpinFun R)) :
    cupAt q i * shift^[j] T = shift^[j + 2] T * cupAt q i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hk : cupZero q * shift^[k] T = shift^[k + 2] T * cupZero q := by
    rw [cupZero_mul, Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [cupAt_eq_iterate_shift, add_assoc, Function.iterate_add_apply,
    Function.iterate_add_apply (f := shift) i, iterate_shift_mul_eq hk, iterate_map_mul shift]

/-- A generator commutes with every operator to the right of its two strands. -/
theorem genAt_mul_iterate_shift {i j : ℕ} (h : i + 2 ≤ j) (T : End R (SpinFun R)) :
    genAt q i * shift^[j] T = shift^[j] T * genAt q i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hk : cupZero q * capZero q * shift^[k + 2] T =
      shift^[k + 2] T * (cupZero q * capZero q) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mul_assoc, capZero_mul,
      ← mul_assoc, cupZero_mul, mul_assoc]
  rw [genAt_eq_iterate_shift, add_assoc, add_comm 2 k, Function.iterate_add_apply,
    iterate_shift_mul_eq hk, iterate_map_mul shift]

private theorem genAt_eq_cupAt_mul (i : ℕ) :
    genAt q i = cupAt q i * shift^[i] (capZero q) := by
  rw [genAt_eq_iterate_shift, cupAt_eq_iterate_shift, iterate_map_mul shift]

/-- The quadratic Temperley–Lieb relation. -/
@[simp]
theorem genAt_mul_genAt_self (i : ℕ) :
    genAt q i * genAt q i = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • genAt q i := by
  nth_rw 2 [genAt_eq_cupAt_mul]
  rw [← mul_assoc, genAt_mul_cupAt_self, smul_mul_assoc, ← genAt_eq_cupAt_mul]

/-- The Temperley–Lieb relation for two generators that share a strand. -/
theorem genAt_mul_genAt_mul_genAt {i j : ℕ} (h : j = i + 1 ∨ i = j + 1) :
    genAt q i * genAt q j * genAt q i = genAt q i := by
  rcases h with rfl | rfl
  · nth_rw 3 [genAt_eq_cupAt_mul]
    rw [← mul_assoc, mul_assoc (genAt q i), genAt_succ_mul_cupAt, genAt_mul_cupAt_succ,
      ← genAt_eq_cupAt_mul]
  · nth_rw 3 [genAt_eq_cupAt_mul]
    rw [← mul_assoc, mul_assoc (genAt q (j + 1)), genAt_mul_cupAt_succ, genAt_succ_mul_cupAt,
      ← genAt_eq_cupAt_mul]

/-- Two generators whose strands are disjoint commute. -/
private theorem genAt_mul_genAt_comm {i j : ℕ} (h : i + 2 ≤ j) :
    genAt q i * genAt q j = genAt q j * genAt q i := by
  rw [genAt_eq_iterate_shift q j, genAt_mul_iterate_shift q h]

/-! ### The operators applied to a function -/

/-- Two insertions of cups can be interchanged. -/
theorem cupAt_cupAt {i j : ℕ} (h : i ≤ j) (v : SpinFun R) :
    cupAt q i (cupAt q j v) = cupAt q (j + 2) (cupAt q i v) := by
  rw [cupAt_eq_iterate_shift q j, cupAt_eq_iterate_shift q (j + 2), ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, cupAt_mul_iterate_shift q h]

/-- The generator to the left of a cup moves it one strand to the left. -/
@[simp↓]
theorem genAt_cupAt_succ (i : ℕ) (v : SpinFun R) :
    genAt q i (cupAt q (i + 1) v) = cupAt q i v := by
  rw [← mul_apply_eq_comp, genAt_mul_cupAt_succ]

/-- The generator to the right of a cup moves it one strand to the right. -/
@[simp↓]
theorem genAt_succ_cupAt (i : ℕ) (v : SpinFun R) :
    genAt q (i + 1) (cupAt q i v) = cupAt q (i + 1) v := by
  rw [← mul_apply_eq_comp, genAt_succ_mul_cupAt]

/-- A generator on the strands of a cup closes a loop. -/
@[simp↓]
theorem genAt_cupAt_self (i : ℕ) (v : SpinFun R) :
    genAt q i (cupAt q i v) = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • cupAt q i v := by
  rw [← mul_apply_eq_comp, genAt_mul_cupAt_self, LinearMap.smul_apply]

/-- A generator to the right of a cup acts on the remaining strands. -/
theorem genAt_cupAt_of_le {i j : ℕ} (h : i ≤ j) (v : SpinFun R) :
    genAt q (j + 2) (cupAt q i v) = cupAt q i (genAt q j v) := by
  rw [genAt_eq_iterate_shift q (j + 2), genAt_eq_iterate_shift q j, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, cupAt_mul_iterate_shift q h]

/-- A generator to the left of a cup acts on the remaining strands. -/
theorem genAt_cupAt_of_add_two_le {i j : ℕ} (h : i + 2 ≤ j) (v : SpinFun R) :
    genAt q i (cupAt q j v) = cupAt q j (genAt q i v) := by
  rw [cupAt_eq_iterate_shift q j, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    genAt_mul_iterate_shift q h]

/-- Cups inserted in front move a later cup to the right. -/
theorem iterate_cupAt_zero (l i : ℕ) (v : SpinFun R) :
    (cupAt q 0)^[l] (cupAt q i v) = cupAt q (i + 2 * l) ((cupAt q 0)^[l] v) := by
  induction l with
  | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply, mul_zero, add_zero]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, cupAt_cupAt q (Nat.zero_le _),
      Function.iterate_succ_apply', mul_add_one, add_assoc]

section Rep

variable {δ : R} (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) {n : ℕ}

/-- The Temperley–Lieb algebra on `n` strands acting on the first `n` spins of a sequence. -/
def streamRep (n : ℕ) : TemperleyLieb R δ n →ₐ[R] End R (SpinFun R) :=
  lift (fun i ↦ genAt q i) (fun i ↦ by rw [hδ, genAt_mul_genAt_self])
    (fun {i j} h ↦ genAt_mul_genAt_mul_genAt q (by omega))
    (fun {i j} h ↦ by
      rcases h with h | h
      · exact genAt_mul_genAt_comm q (by omega)
      · exact (genAt_mul_genAt_comm q (by omega)).symm)

/-- The generator `e i` acts by `TauCeti.TemperleyLieb.genAt q i`. -/
@[simp]
theorem streamRep_e (i : Fin (n - 1)) : streamRep q hδ n (e δ i) = genAt q i :=
  lift_e _ _ _ _ i

/-- The action does not change when a strand is added on the right. -/
@[simp]
theorem streamRep_strandIncl (x : TemperleyLieb R δ (n + 1)) :
    streamRep q hδ (n + 2) (strandIncl x) = streamRep q hδ (n + 1) x := by
  have h : (streamRep q hδ (n + 2)).comp strandIncl = streamRep q hδ (n + 1) :=
    hom_ext fun i ↦ by simp [strandIncl_e]
  rw [← h, AlgHom.comp_apply]

/-- Operators to the right of the first `n` strands commute with the action. -/
theorem streamRep_mul_iterate_shift {j : ℕ} (hj : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ j)
    (x : TemperleyLieb R δ n) (T : End R (SpinFun R)) :
    streamRep q hδ n x * shift^[j] T = shift^[j] T * streamRep q hδ n x := by
  rw [← AlgHom.coe_pow]
  refine AlgHom.commute_of_adjoin_eq_top adjoin_range_e (Algebra.adjoin_univ R _) ?_ x T
  rintro _ ⟨i, rfl⟩ T -
  rw [streamRep_e, AlgHom.coe_pow]
  exact genAt_mul_iterate_shift q (hj i) T

/-- The action on the first `n` strands commutes with a generator to the right of them. -/
theorem genAt_streamRep {n j : ℕ} (hj : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ j)
    (x : TemperleyLieb R δ n) (v : SpinFun R) :
    genAt q j (streamRep q hδ n x v) = streamRep q hδ n x (genAt q j v) := by
  rw [genAt_eq_iterate_shift, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    streamRep_mul_iterate_shift q hδ hj]

/-- The action on the first `n` strands commutes with the insertion of a cup to the right of
them. -/
theorem cupAt_streamRep {n j : ℕ} (hj : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ j)
    (x : TemperleyLieb R δ n) (v : SpinFun R) :
    cupAt q j (streamRep q hδ n x v) = streamRep q hδ n x (cupAt q j v) := by
  rw [cupAt_eq_iterate_shift, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    streamRep_mul_iterate_shift q hδ hj]

end Rep

/-! ### Words and configurations -/

/-- The value of a function after the insertion of a cup, at a sequence that starts with a given
word. -/
@[simp]
theorem cupAt_append (a : List Bool) (x y : Bool) (s : Stream' Bool) (v : SpinFun R) :
    cupAt q a.length v (a ++ₛ .cons x (.cons y s)) = spinCup q x y * v (a ++ₛ s) := by
  induction a generalizing v with
  | nil =>
    simp only [List.length_nil, cupAt_zero, cupZero_apply, Stream'.nil_append_stream,
      Stream'.head_cons, Stream'.tail_cons]
  | cons z a ih =>
    simp only [List.length_cons, cupAt_succ, shift_apply, Stream'.cons_append_stream,
      Stream'.head_cons, Stream'.tail_cons, ih]

section Compare

variable {n : ℕ}

/-- The action of a generator in coordinates. -/
theorem genAt_apply (i : ℕ) (f : SpinFun R) (s : ℕ → Bool) :
    genAt q i f s = spinCup q (s i) (s (i + 1)) * ∑ b, ∑ c, spinCap q b c *
      f (Function.update (Function.update s i b) (i + 1) c) := by
  -- A `Stream' Bool` is by definition a function `ℕ → Bool`. The entries of `s.head`, `s.tail` and
  -- `Stream'.cons x s` at a numeral or a successor reduce to entries of `s` or to `x`.
  induction i generalizing f s with
  | zero =>
    have h (b c : Bool) : Stream'.cons b (.cons c fun k ↦ s (k + 2)) =
        Function.update (Function.update s 0 b) (0 + 1) c := by
      funext k
      match k with
      | 0 | 1 | _ + 2 => rfl
    rw [genAt_zero, mul_apply_eq_comp]
    refine (cupZero_apply q _ s).trans (congrArg (spinCup q (s 0) (s 1) * ·) ?_)
    exact (capZero_apply q f _).trans (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
      fun c _ ↦ congrArg (spinCap q b c * f ·) (h b c))
  | succ i ih =>
    have h (b c : Bool) : Stream'.cons (s 0)
        (Function.update (Function.update (fun k ↦ s (k + 1)) i b) (i + 1) c) =
        Function.update (Function.update s (i + 1) b) (i + 1 + 1) c := by
      funext k
      match k with
      | 0 => exact (Stream'.get_zero_cons _ _).trans (by simp)
      | k + 1 =>
        refine (Stream'.get_succ_cons k _ _).trans ?_
        simp only [Stream'.get, Function.update_apply, Nat.add_right_cancel_iff]
    rw [genAt_succ]
    refine (shift_apply _ f s).trans ((ih _ fun k ↦ s (k + 1)).trans ?_)
    exact congrArg (spinCup q (s (i + 1)) (s (i + 2)) * ·) (Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ congrArg (spinCap q b c * f ·) (h b c))

variable {δ : R} (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R)))

/-- **Comparison with the spin representation.** On the sequences whose entries at the indices
`k ≥ n` are those of `p`, the Temperley–Lieb algebra on `n` strands acts by the matrices of the spin
representation. -/
theorem streamRep_apply (x : TemperleyLieb R δ n) (p : ℕ → Bool) (f : SpinFun R) :
    (fun s ↦ streamRep q hδ n x f (Function.extend Fin.val s p)) =
      (spinRep q hδ x).mulVec fun s ↦ f (Function.extend Fin.val s p) := by
  -- `Function.extend Fin.val s p : ℕ → Bool` is by definition a `Stream' Bool`.
  induction x using TemperleyLieb.induction generalizing f with
  | e i =>
    ext s
    have h := spinGenerator_mul_apply q (j := ⟨i, by omega⟩) (k := ⟨i + 1, by omega⟩)
      (Matrix.of fun s _ ↦ f (Function.extend Fin.val s p)) s s
    simp only [Matrix.mul_apply, Matrix.of_apply] at h
    rw [streamRep_e, spinRep_e, genAt_apply, Matrix.mulVec_apply_eq_sum, h]
    have hi : (i : ℕ) < n := by omega
    have hi' : (i : ℕ) + 1 < n := by omega
    congr! with b _ c _
    · exact Fin.val_injective.extend_apply s p ⟨i, hi⟩
    · exact Fin.val_injective.extend_apply s p ⟨i + 1, hi'⟩
    · simp only [Fin.val_injective.extend_update]
  | algebraMap r =>
    ext s
    have h : (r • f) (Function.extend Fin.val s p) = r * f (Function.extend Fin.val s p) :=
      (Pi.smul_apply r f _).trans (smul_eq_mul _ _)
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec] using h
  | add x y hx hy =>
    rw [map_add, map_add, Matrix.add_mulVec, ← hx, ← hy]
    simp only [LinearMap.add_apply]
    exact funext fun s ↦ Pi.add_apply (streamRep q hδ n x f) (streamRep q hδ n y f)
      (Function.extend Fin.val s p)
  | mul x y hx hy =>
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, ← hy, ← hx]
    simp only [mul_apply_eq_comp]

/-- The action on sequences factors through the spin representation. -/
theorem streamRep_eq_zero {x : TemperleyLieb R δ n} (hx : spinRep q hδ x = 0) :
    streamRep q hδ n x = 0 := by
  ext f (s : ℕ → Bool)
  have h : Function.extend Fin.val (fun i : Fin n ↦ s i) s = s :=
    Function.extend_comp_eq_of_forall_notMem_range fun _ _ ↦ rfl
  have := congrFun (streamRep_apply q hδ x s f) fun i ↦ s i
  rwa [hx, Matrix.zero_mulVec, h] at this

/-- Replacing the first `n` entries of a sequence that starts with a word of length `n`. -/
private theorem extend_ofFn_append {n : ℕ} (s t : Fin n → Bool) (p : Stream' Bool) :
    Function.extend Fin.val t (List.ofFn s ++ₛ p) = List.ofFn t ++ₛ p := by
  funext k
  rcases lt_or_ge k n with hk | hk
  · refine (Fin.val_injective.extend_apply t _ ⟨k, hk⟩).trans
      ((Stream'.get_append_left k (List.ofFn t) _ (by simpa using hk)).trans ?_).symm
    simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hr (r : Fin n → Bool) : (List.ofFn r ++ₛ p).get (n + j) = p.get j := by
      simpa using Stream'.get_append_right j (List.ofFn r) p
    exact (Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; omega)).trans
      ((hr s).trans (hr t).symm)

/-- The action at a sequence that starts with a given word, by the matrices of the spin
representation. -/
theorem streamRep_ofFn_append (x : TemperleyLieb R δ n) (f : SpinFun R) (s : Fin n → Bool)
    (p : Stream' Bool) :
    streamRep q hδ n x f (List.ofFn s ++ₛ p) =
      (spinRep q hδ x).mulVec (fun t ↦ f (List.ofFn t ++ₛ p)) s := by
  have h := congrFun (streamRep_apply q hδ x (List.ofFn s ++ₛ p) f) s
  simpa only [extend_ofFn_append] using h

end Compare

end TauCeti.TemperleyLieb
