/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Denumerable
public import Mathlib.Computability.Primrec.List

/-!
# Primitive-recursive enumeration of finite tuples

This file defines primitive-recursive surjections from `ℕ` onto lists of natural numbers and
integers of any prescribed length `m` (including `m = 0`), using iterated `Nat.unpair` / `Nat.pair`
and `Denumerable.ofNat ℤ`:

* `TauCeti.enumTuple` and `TauCeti.encodeTuple`: decode and encode `List ℕ` of fixed length.
* `TauCeti.enumIntTuple`: decode `List ℤ` of fixed length via `enumTuple` and
  `Denumerable.ofNat ℤ`.
-/

public section

open Encodable

namespace TauCeti

/-- Decode the `k`-th `m`-tuple of natural numbers using iterated `Nat.unpair`. For `m = 0`, this
returns the empty list `[]`. -/
def enumTuple : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, k => k.unpair.1 :: enumTuple m k.unpair.2

@[simp] theorem enumTuple_zero (k : ℕ) : enumTuple 0 k = [] := (rfl)
@[simp] theorem enumTuple_succ (m k : ℕ) :
    enumTuple (m + 1) k = k.unpair.1 :: enumTuple m k.unpair.2 := (rfl)

/-- Encode a list of natural numbers into a single natural number using iterated `Nat.pair`. -/
def encodeTuple : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (encodeTuple l)

@[simp] theorem encodeTuple_nil : encodeTuple [] = 0 := (rfl)
@[simp] theorem encodeTuple_cons (a : ℕ) (l : List ℕ) :
    encodeTuple (a :: l) = Nat.pair a (encodeTuple l) := (rfl)

@[simp]
theorem length_enumTuple (m k : ℕ) : (enumTuple m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [enumTuple, ih]

@[simp]
theorem enumTuple_encodeTuple (l : List ℕ) : enumTuple l.length (encodeTuple l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Every list of natural numbers appears in `enumTuple` at its length. -/
theorem exists_enumTuple_eq (l : List ℕ) : ∃ k, enumTuple l.length k = l :=
  ⟨encodeTuple l, enumTuple_encodeTuple l⟩

/-- Every finite tuple `Fin m → ℕ` appears in `enumTuple m`. -/
theorem exists_enumTuple_ofFn {m : ℕ} (y : Fin m → ℕ) : ∃ k, enumTuple m k = List.ofFn y := by
  refine ⟨encodeTuple (List.ofFn y), ?_⟩
  simpa using enumTuple_encodeTuple (List.ofFn y)

/-- `enumTuple` is primitive recursive in the length and the code. -/
theorem primrec₂_enumTuple : Primrec₂ enumTuple := by
  have step : Primrec₂ fun (_ : ℕ) (p : List ℕ × ℕ) => (p.2.unpair.1 :: p.1, p.2.unpair.2) :=
    (Primrec.pair
      (Primrec.list_cons.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))).to₂
  have hiter : Primrec₂ fun (m k : ℕ) =>
      (Nat.rec (motive := fun _ => List ℕ × ℕ) ([], k)
        (fun _ p => (p.2.unpair.1 :: p.1, p.2.unpair.2)) m).1.reverse :=
    (Primrec.list_reverse.comp <|
      Primrec.fst.comp <|
        Primrec.nat_rec' Primrec.fst (Primrec.pair (Primrec.const []) Primrec.snd)
          (step.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂
  refine hiter.of_eq fun m k => ?_
  have aux (m : ℕ) (acc : List ℕ) (k : ℕ) :
      (Nat.rec (motive := fun _ => List ℕ × ℕ) (acc, k)
        (fun _ p => (p.2.unpair.1 :: p.1, p.2.unpair.2)) m).1 =
      (enumTuple m k).reverse ++ acc := by
    induction m generalizing acc k with
    | zero => simp [enumTuple]
    | succ m ih =>
      -- Shift one step from the end to the start of the `Nat.rec` iteration.
      have hshift (n : ℕ) (p : List ℕ × ℕ) :
          Nat.rec (motive := fun _ => List ℕ × ℕ) p
            (fun _ q => (q.2.unpair.1 :: q.1, q.2.unpair.2)) (n + 1) =
          Nat.rec (motive := fun _ => List ℕ × ℕ) (p.2.unpair.1 :: p.1, p.2.unpair.2)
            (fun _ q => (q.2.unpair.1 :: q.1, q.2.unpair.2)) n := by
        induction n with
        | zero => rfl
        | succ n ihn => exact congrArg (fun q => (q.2.unpair.1 :: q.1, q.2.unpair.2)) ihn
      rw [hshift, ih, enumTuple, List.reverse_cons, List.append_assoc, List.singleton_append]
  simp [aux]

/-- Decode the `k`-th `m`-tuple of integers using `enumTuple` and `Denumerable.ofNat ℤ`. -/
def enumIntTuple (m k : ℕ) : List ℤ :=
  (enumTuple m k).map (Denumerable.ofNat ℤ)

@[simp] theorem enumIntTuple_zero (k : ℕ) : enumIntTuple 0 k = [] := (rfl)
@[simp] theorem enumIntTuple_succ (m k : ℕ) :
    enumIntTuple (m + 1) k = Denumerable.ofNat ℤ k.unpair.1 :: enumIntTuple m k.unpair.2 := (rfl)

@[simp]
theorem length_enumIntTuple (m k : ℕ) : (enumIntTuple m k).length = m := by
  simp [enumIntTuple]

/-- Every list of integers appears in `enumIntTuple` at its length. -/
theorem exists_enumIntTuple_eq (l : List ℤ) : ∃ k, enumIntTuple l.length k = l := by
  refine ⟨encodeTuple (l.map encode), ?_⟩
  rw [enumIntTuple, ← List.length_map (f := encode), enumTuple_encodeTuple, List.map_map]
  have h : (Denumerable.ofNat ℤ ∘ encode) = id := funext fun z => Denumerable.ofNat_encode z
  rw [h, List.map_id]

/-- Every finite tuple `Fin m → ℤ` appears in `enumIntTuple m`. -/
theorem exists_enumIntTuple_ofFn {m : ℕ} (y : Fin m → ℤ) : ∃ k, enumIntTuple m k = List.ofFn y := by
  obtain ⟨k, hk⟩ := exists_enumIntTuple_eq (List.ofFn y)
  exact ⟨k, by simpa using hk⟩

/-- `enumIntTuple` is primitive recursive in the length and the code. -/
theorem primrec₂_enumIntTuple : Primrec₂ enumIntTuple :=
  (Primrec.list_map primrec₂_enumTuple
    ((Primrec.ofNat ℤ).comp Primrec.snd).to₂).to₂

end TauCeti
