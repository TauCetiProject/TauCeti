/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.MarkovTrace
public import Mathlib.Data.Stream.Init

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
that of the matrices of the spin representation (`TauCeti.TemperleyLieb.streamRep_apply`).

## Main definitions

* `TauCeti.TemperleyLieb.SpinFun`: the functions of an infinite sequence of spins.
* `TauCeti.TemperleyLieb.shift`: moving an operator one strand to the right.
* `TauCeti.TemperleyLieb.cupAt`, `TauCeti.TemperleyLieb.genAt`: insertion of a cup, and the
  Temperley–Lieb generators.
* `TauCeti.TemperleyLieb.streamRep`: the action of the Temperley–Lieb algebra on `n` strands.
* `TauCeti.TemperleyLieb.extendSpins`: a configuration of `n` spins continued to a sequence.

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

@[expose] public section

open Module

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R]

/-- Functions of an infinite sequence of spins. -/
abbrev SpinFun (R : Type*) : Type _ := Stream' Bool → R

/-- An operator moved one strand to the right: it does not touch the first spin. -/
def shift : End R (SpinFun R) →ₐ[R] End R (SpinFun R) where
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

/-- A shifted operator acts on the function of the remaining spins, with the first spin fixed. -/
theorem shift_apply (T : End R (SpinFun R)) (f : SpinFun R) (s : Stream' Bool) :
    shift T f s = T (fun t ↦ f (Stream'.cons s.head t)) s.tail := rfl

variable (q : Rˣ)

/-- Insert a cup in front of the first strand. -/
def cupZero : End R (SpinFun R) where
  toFun f s := spinCup q s.head s.tail.head * f s.tail.tail
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

/-- Contract the first two strands by the cap. -/
def capZero : End R (SpinFun R) where
  toFun f s := ∑ b, ∑ c, spinCap q b c * f (.cons b (.cons c s))
  map_add' f g := funext fun s ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := funext fun s ↦ by simp; ring

/-- The value of a function after a cup has been inserted in front. -/
theorem cupZero_apply (f : SpinFun R) (s : Stream' Bool) :
    cupZero q f s = spinCup q s.head s.tail.head * f s.tail.tail := rfl

/-- The value of a function after its first two strands have been contracted. -/
theorem capZero_apply (f : SpinFun R) (s : Stream' Bool) :
    capZero q f s = ∑ b, ∑ c, spinCap q b c * f (.cons b (.cons c s)) := rfl

/-- The first zigzag relation on the first three strands. -/
theorem capZero_mul_shift_cupZero : capZero q * shift (cupZero q) = 1 := by
  ext f s
  obtain ⟨x, s, rfl⟩ : ∃ x t, s = Stream'.cons x t := ⟨_, _, (Stream'.eta s).symm⟩
  rw [mul_apply_eq_comp, capZero_apply]
  simp only [shift_apply, cupZero_apply, Stream'.head_cons, Stream'.tail_cons]
  cases x <;> simp

/-- The second zigzag relation on the first three strands. -/
theorem shift_capZero_mul_cupZero : shift (capZero q) * cupZero q = 1 := by
  ext f s
  obtain ⟨x, s, rfl⟩ : ∃ x t, s = Stream'.cons x t := ⟨_, _, (Stream'.eta s).symm⟩
  rw [mul_apply_eq_comp, shift_apply, capZero_apply]
  simp only [cupZero_apply, Stream'.head_cons, Stream'.tail_cons]
  cases x <;> simp

/-- A cup followed by the cap on the same strands is the loop value. -/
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
      spinCup q s.head s.tail.head • f := rfl
  change _ = T (fun t : Stream' Bool ↦ cupZero q f (.cons s.head (.cons s.tail.head t))) s.tail.tail
  rw [h, map_smul]
  rfl

/-- An operator moves two strands to the left when the first two strands are contracted. -/
theorem capZero_mul (T : End R (SpinFun R)) :
    capZero q * shift (shift T) = T * capZero q := by
  ext f s
  have h : capZero q f = ∑ b, ∑ c, spinCap q b c • fun t ↦ f (.cons b (.cons c t)) := by
    ext t
    simp [capZero_apply]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h, capZero_apply]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Insert a cup in front of the strand `i`. -/
def cupAt (i : ℕ) : End R (SpinFun R) := shift^[i] (cupZero q)

/-- The Temperley–Lieb generator on the strands `i` and `i + 1`. -/
def genAt (i : ℕ) : End R (SpinFun R) := shift^[i] (cupZero q * capZero q)

/-- Shifting is multiplicative. -/
theorem iterate_shift_mul (i : ℕ) (S T : End R (SpinFun R)) :
    shift^[i] (S * T) = shift^[i] S * shift^[i] T := iterate_map_mul shift i S T

/-- A generator after the insertion of a cup on the same strands closes a loop. -/
theorem genAt_mul_cupAt_self (i : ℕ) :
    genAt q i * cupAt q i = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • cupAt q i := by
  rw [genAt, cupAt, ← iterate_shift_mul, mul_assoc, capZero_mul_cupZero, mul_smul_comm, mul_one]
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

/-- The generator to the left of an inserted cup moves the cup one strand to the left. -/
theorem genAt_mul_cupAt_succ (i : ℕ) : genAt q i * cupAt q (i + 1) = cupAt q i := by
  rw [genAt, cupAt, cupAt, Function.iterate_succ_apply, ← iterate_shift_mul, mul_assoc,
    capZero_mul_shift_cupZero, mul_one]

/-- The generator to the right of an inserted cup moves the cup one strand to the right. -/
theorem genAt_succ_mul_cupAt (i : ℕ) : genAt q (i + 1) * cupAt q i = cupAt q (i + 1) := by
  rw [genAt, cupAt, cupAt, Function.iterate_succ_apply, Function.iterate_succ_apply,
    ← iterate_shift_mul, map_mul, mul_assoc, shift_capZero_mul_cupZero, mul_one]

/-- An operator to the right of an inserted cup moves two strands to the right. -/
theorem cupAt_mul_iterate_shift {i j : ℕ} (h : i ≤ j) (T : End R (SpinFun R)) :
    cupAt q i * shift^[j] T = shift^[j + 2] T * cupAt q i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cupAt, add_assoc, Function.iterate_add_apply, Function.iterate_add_apply (f := shift) i,
    ← iterate_shift_mul, ← iterate_shift_mul, cupZero_mul, Function.iterate_succ_apply',
    Function.iterate_succ_apply']

/-- A generator commutes with every operator to the right of its two strands. -/
theorem genAt_mul_iterate_shift {i j : ℕ} (h : i + 2 ≤ j) (T : End R (SpinFun R)) :
    genAt q i * shift^[j] T = shift^[j] T * genAt q i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [genAt, add_assoc, add_comm 2 k, Function.iterate_add_apply, ← iterate_shift_mul,
    ← iterate_shift_mul, Function.iterate_succ_apply', Function.iterate_succ_apply', mul_assoc,
    capZero_mul, ← mul_assoc, cupZero_mul, mul_assoc]

/-- The quadratic Temperley–Lieb relation. -/
theorem genAt_mul_genAt_self (i : ℕ) :
    genAt q i * genAt q i = (-((q : R) + ((q⁻¹ : Rˣ) : R))) • genAt q i := by
  have h : genAt q i = cupAt q i * shift^[i] (capZero q) := iterate_shift_mul i _ _
  nth_rw 2 [h]
  rw [← mul_assoc, genAt_mul_cupAt_self, smul_mul_assoc, ← h]

/-- The Temperley–Lieb relation for two generators that share a strand. -/
theorem genAt_mul_genAt_mul_genAt {i j : ℕ} (h : j = i + 1 ∨ i = j + 1) :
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
def streamRep (n : ℕ) : TemperleyLieb R δ n →ₐ[R] End R (SpinFun R) :=
  lift (fun i ↦ genAt q i) (fun i ↦ by rw [hδ, genAt_mul_genAt_self])
    (fun {i j} h ↦ genAt_mul_genAt_mul_genAt q (by omega))
    (fun {i j} h ↦ by
      rcases h with h | h
      · exact genAt_mul_iterate_shift q (by omega) _
      · exact (genAt_mul_iterate_shift q (by omega) _).symm)

/-- The generator `e i` acts by `TauCeti.TemperleyLieb.genAt q i`. -/
@[simp]
theorem streamRep_e (i : Fin (n - 1)) : streamRep q hδ n (e δ i) = genAt q i :=
  lift_e _ _ _ _ i

/-- The action does not change when a strand is added on the right. -/
theorem streamRep_strandIncl (x : TemperleyLieb R δ (n + 1)) :
    streamRep q hδ (n + 2) (strandIncl x) = streamRep q hδ (n + 1) x := by
  have h : (streamRep q hδ (n + 2)).comp strandIncl = streamRep q hδ (n + 1) :=
    hom_ext fun i ↦ by
      rw [AlgHom.comp_apply, strandIncl_e, streamRep_e, streamRep_e]
      rfl
  exact DFunLike.congr_fun h x

/-- Operators to the right of the first `n` strands commute with the action. -/
theorem streamRep_mul_iterate_shift {j : ℕ} (hj : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ j)
    (x : TemperleyLieb R δ n) (T : End R (SpinFun R)) :
    streamRep q hδ n x * shift^[j] T = shift^[j] T * streamRep q hδ n x := by
  induction x using TemperleyLieb.induction with
  | e i => rw [streamRep_e, genAt_mul_iterate_shift q (hj i)]
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

end Rep

/-! ### Words and configurations -/

/-- The value of a function after the insertion of a cup, at a sequence that starts with a given
word. -/
theorem cupAt_append (a : List Bool) (x y : Bool) (s : Stream' Bool) (v : SpinFun R) :
    cupAt q a.length v (a ++ₛ .cons x (.cons y s)) = spinCup q x y * v (a ++ₛ s) := by
  induction a generalizing v with
  | nil => rfl
  | cons z a ih =>
    rw [cupAt, List.length_cons, Function.iterate_succ_apply', shift_apply]
    exact ih _

section Compare

variable {n : ℕ}

/-- A configuration of `n` spins, continued by the sequence `p`. -/
def extendSpins (p : ℕ → Bool) (s : Fin n → Bool) : ℕ → Bool :=
  fun k ↦ if h : k < n then s ⟨k, h⟩ else p k

/-- The action of a generator in coordinates. -/
theorem genAt_apply (i : ℕ) (f : SpinFun R) (s : ℕ → Bool) :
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

/-- **Comparison with the spin representation.** On sequences with a fixed continuation `p`, the
Temperley–Lieb algebra acts by the matrices of the spin representation. -/
theorem streamRep_apply (x : TemperleyLieb R δ n) (p : ℕ → Bool) (f : SpinFun R) :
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

/-- The action on sequences factors through the spin representation. -/
theorem streamRep_eq_zero {x : TemperleyLieb R δ n} (hx : spinRep q hδ x = 0) :
    streamRep q hδ n x = 0 := by
  ext f (s : ℕ → Bool)
  have h : extendSpins s (fun i : Fin n ↦ s i) = s := by
    funext k
    by_cases hk : k < n <;> simp [extendSpins, hk]
  have := congrFun (streamRep_apply q hδ x s f) fun i ↦ s i
  rwa [hx, Matrix.zero_mulVec, h] at this

end Compare

end TauCeti.TemperleyLieb
