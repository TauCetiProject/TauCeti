/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.Join.Basic
import TauCeti.Computability.TypeTwo.Composition

/-!
# Iterated joins and unjoins of finitely many streams

This file iterates the binary stream join `TauCeti.TypeTwo.join` to combine finitely many
streams `xs : Fin m → ℕ → ℕ` into a single stream `joinFin xs : ℕ → ℕ`:

* for `m = 0`, `joinFin xs` is the constant-zero stream;
* for `m = 1`, `joinFin xs` is `xs 0`;
* for `m + 2`, `joinFin xs = join (xs 0) (joinFin (Fin.tail xs))`.

The extraction map `unjoinFin` repeatedly separates even and odd addresses (`fun k => x (2 * k)`
and `fun k => x (2 * k + 1)`). It is a left inverse to `joinFin` for every arity `m`, and a
two-sided inverse for every positive arity `1 ≤ m`, giving an equivalence
`joinFinEquiv : (Fin m → ℕ → ℕ) ≃ (ℕ → ℕ)` whenever `1 ≤ m`. We also record Type-2 computability
of `unjoinFin` projections and `joinFin`.

## Main definitions

* `TauCeti.TypeTwo.joinFin`: iterated join of a finite tuple of streams.
* `TauCeti.TypeTwo.unjoinFin`: repeated even/odd extraction of `m` streams from one stream
  (a left inverse to `joinFin` for every arity, and a two-sided inverse for `1 ≤ m`).
* `TauCeti.TypeTwo.joinFinEquiv`: equivalence `(Fin m → ℕ → ℕ) ≃ (ℕ → ℕ)` for `1 ≤ m`.

## Main results

* `TauCeti.TypeTwo.unjoinFin_joinFin` and `TauCeti.TypeTwo.joinFin_unjoinFin`: round-trip laws
  for `joinFin` and `unjoinFin`.
* `TauCeti.TypeTwo.joinFin_turingReducible_iff`: universal property of `joinFin` for Turing
  reducibility.
* `TauCeti.TypeTwo.type2Computable_unjoinFin_apply` and
  `TauCeti.TypeTwo.type2Computable_joinFin`: Type-2 computability of unjoin projections and
  finite joins.
-/

public section

open scoped Computability

namespace TauCeti.TypeTwo

/-! ### Iterated finite joins and unjoins -/

/-- Iterated join of `m` streams: `0` yields the constant-zero stream, `1` returns the sole
stream, and `m + 2` joins the head with the iterated join of the tail. -/
def joinFin : {m : ℕ} → (Fin m → ℕ → ℕ) → ℕ → ℕ
  | 0, _ => fun _ => 0
  | 1, xs => xs 0
  | _ + 2, xs => join (xs 0) (joinFin (Fin.tail xs))

/-- The iterated join of zero streams is the constant-zero stream. -/
@[simp]
theorem joinFin_zero (xs : Fin 0 → ℕ → ℕ) : joinFin xs = fun _ => 0 := (rfl)

/-- The iterated join of one stream is that stream. -/
@[simp]
theorem joinFin_one (xs : Fin 1 → ℕ → ℕ) : joinFin xs = xs 0 := (rfl)

/-- The iterated join of `m + 2` streams joins the first stream with the join of the tail. -/
theorem joinFin_add_two {m : ℕ} (xs : Fin (m + 2) → ℕ → ℕ) :
    joinFin xs = join (xs 0) (joinFin (Fin.tail xs)) := (rfl)

/-- At even addresses, `joinFin` of `m + 2` streams reads its first component. -/
@[simp]
theorem joinFin_two_mul {m : ℕ} (xs : Fin (m + 2) → ℕ → ℕ) (k : ℕ) :
    joinFin xs (2 * k) = xs 0 k := by
  rw [joinFin_add_two, join_two_mul]

/-- At odd addresses, `joinFin` of `m + 2` streams reads the iterated join of its tail. -/
@[simp]
theorem joinFin_two_mul_add_one {m : ℕ} (xs : Fin (m + 2) → ℕ → ℕ) (k : ℕ) :
    joinFin xs (2 * k + 1) = joinFin (Fin.tail xs) k := by
  rw [joinFin_add_two, join_two_mul_add_one]

/-- On a pair of streams, `joinFin` agrees with `join`. -/
@[simp]
theorem joinFin_pair (x y : ℕ → ℕ) : joinFin ![x, y] = join x y := by
  simp [joinFin_add_two]

/-- On `Fin.cons x xs` with a nonempty tail, `joinFin` joins `x` with `joinFin xs`. -/
@[simp]
theorem joinFin_cons_succ {m : ℕ} (x : ℕ → ℕ) (xs : Fin (m + 1) → ℕ → ℕ) :
    joinFin (Fin.cons x xs) = join x (joinFin xs) := by
  rw [joinFin_add_two]
  simp [Fin.tail_cons]

/-- Extracts `m` streams from a single stream by repeatedly splitting even and odd addresses.
It is a left inverse to `joinFin` for every arity `m`, and a two-sided inverse for `1 ≤ m`. -/
def unjoinFin : (m : ℕ) → (ℕ → ℕ) → Fin m → ℕ → ℕ
  | 0, _ => Fin.elim0
  | 1, x => ![x]
  | m + 2, x => Fin.cons (fun k => x (2 * k)) (unjoinFin (m + 1) (fun k => x (2 * k + 1)))

/-- Extracting zero streams yields the empty tuple. -/
@[simp]
theorem unjoinFin_zero (x : ℕ → ℕ) : unjoinFin 0 x = Fin.elim0 := (rfl)

/-- Extracting one stream yields the singleton tuple. -/
@[simp]
theorem unjoinFin_one (x : ℕ → ℕ) : unjoinFin 1 x = ![x] := (rfl)

/-- Extracting `m + 2` streams places the even addresses first and splits the odd addresses. -/
theorem unjoinFin_add_two (m : ℕ) (x : ℕ → ℕ) :
    unjoinFin (m + 2) x =
      Fin.cons (fun k => x (2 * k)) (unjoinFin (m + 1) (fun k => x (2 * k + 1))) := (rfl)

/-- The first component extracted by `unjoinFin (m + 2)` consists of the even addresses. -/
@[simp]
theorem unjoinFin_add_two_zero (m : ℕ) (x : ℕ → ℕ) :
    unjoinFin (m + 2) x 0 = fun k => x (2 * k) := by
  simp [unjoinFin_add_two]

/-- Subsequent components extracted by `unjoinFin (m + 2)` split the odd addresses. -/
@[simp]
theorem unjoinFin_add_two_succ (m : ℕ) (x : ℕ → ℕ) (i : Fin (m + 1)) :
    unjoinFin (m + 2) x i.succ = unjoinFin (m + 1) (fun k => x (2 * k + 1)) i := by
  simp [unjoinFin_add_two]

/-- `unjoinFin` is a left inverse to `joinFin`. -/
@[simp↓, simp]
theorem unjoinFin_joinFin {m : ℕ} (xs : Fin m → ℕ → ℕ) : unjoinFin m (joinFin xs) = xs := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    cases m with
    | zero =>
      funext i
      rw [Fin.eq_zero i, joinFin_one, unjoinFin_one, Matrix.cons_val_zero]
    | succ m =>
      rw [joinFin_add_two, unjoinFin_add_two]
      simp only [join_two_mul, join_two_mul_add_one, ih]
      exact Fin.cons_self_tail xs

/-- For `1 ≤ m`, `unjoinFin m` is a right inverse to `joinFin`. -/
@[simp]
theorem joinFin_unjoinFin {m : ℕ} (hm : 1 ≤ m) (x : ℕ → ℕ) : joinFin (unjoinFin m x) = x := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [unjoinFin_add_two, joinFin_cons_succ, ih (by omega), join_even_odd]

/-- For `1 ≤ m`, iterated stream joining is an equivalence between `Fin m → ℕ → ℕ` and `ℕ → ℕ`. -/
def joinFinEquiv {m : ℕ} (hm : 1 ≤ m) : (Fin m → ℕ → ℕ) ≃ (ℕ → ℕ) where
  toFun := joinFin
  invFun := unjoinFin m
  left_inv := unjoinFin_joinFin
  right_inv := joinFin_unjoinFin hm

/-- Applying `joinFinEquiv` computes `joinFin`. -/
@[simp]
theorem joinFinEquiv_apply {m : ℕ} (hm : 1 ≤ m) (xs : Fin m → ℕ → ℕ) :
    joinFinEquiv hm xs = joinFin xs := (rfl)

/-- Applying the inverse of `joinFinEquiv` computes `unjoinFin`. -/
@[simp]
theorem joinFinEquiv_symm_apply {m : ℕ} (hm : 1 ≤ m) (x : ℕ → ℕ) :
    (joinFinEquiv hm).symm x = unjoinFin m x := (rfl)

/-- The iterated join of finitely many streams is Turing reducible to `f` exactly when every
component stream is. For the empty tuple, the constant-zero stream reduces to every oracle. -/
theorem joinFin_turingReducible_iff {m : ℕ} {xs : Fin m → ℕ → ℕ} {f : ℕ →. ℕ} :
    (joinFin xs : ℕ →. ℕ) ≤ᵀ f ↔ ∀ i, (xs i : ℕ →. ℕ) ≤ᵀ f := by
  induction m with
  | zero =>
    simp only [joinFin_zero, IsEmpty.forall_iff, iff_true]
    exact (Computable.const 0).partrec.turingReducible
  | succ m ih =>
    cases m with
    | zero =>
      rw [joinFin_one]
      exact ⟨fun h i => by rwa [Fin.eq_zero i], fun h => h 0⟩
    | succ m =>
      rw [joinFin_add_two, join_turingReducible_iff, ih]
      exact (Fin.forall_fin_succ (P := fun i => (xs i : ℕ →. ℕ) ≤ᵀ f)).symm

/-! ### Type-2 computability of finite joins and unjoins -/

/-- Each component projection of `unjoinFin` is Type-2 computable. -/
theorem type2Computable_unjoinFin_apply (m : ℕ) (i : Fin m) :
    Type2Computable (fun x => unjoinFin m x i) := by
  match m with
  | 0 => exact Fin.elim0 i
  | 1 =>
    rw [Fin.eq_zero i]
    simpa only [unjoinFin_one, Matrix.cons_val_zero] using type2Computable_id
  | m + 2 =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [unjoinFin_add_two_zero] using type2Computable_even
    · simpa only [unjoinFin_add_two_succ, Function.comp_def] using
        (type2Computable_unjoinFin_apply (m + 1) j).comp type2Computable_odd

/-- The iterated join of a finite family of Type-2 computable maps is Type-2 computable. -/
theorem type2Computable_joinFin {m : ℕ} {F : Fin m → (ℕ → ℕ) → ℕ → ℕ}
    (hF : ∀ i, Type2Computable (F i)) :
    Type2Computable (fun x => joinFin (fun i => F i x)) := by
  induction m with
  | zero =>
    simpa only [joinFin_zero] using type2Computable_const_iff.2 (Computable.const 0)
  | succ m ih =>
    cases m with
    | zero => simpa only [joinFin_one] using hF 0
    | succ m =>
      simpa only [joinFin_add_two, Fin.tail_def] using
        type2Computable_join (hF 0) (ih fun i => hF i.succ)

end TauCeti.TypeTwo
