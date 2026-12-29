/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Data.Nat.SeqBlock

/-!
# Families of multilinear maps indexed by the number of arguments

A family `act n : MultilinearMap σ (fun _ : Fin n => A) V`, one multilinear map in `n` arguments for
every `n`, such as the operations of an `A∞` module or the coefficient matrices of a type `DA`
bimodule, is applied to tuples whose length is often only propositionally equal to the expected
one. This file records that two such applications agree when the lengths are equal and the entries
agree along `Fin.cast` (`TauCeti.multilinearFamily_congr`), and likewise for a family indexed by
two lengths of maps multilinear in two tuples, such as the operations of an `A∞` bimodule
(`TauCeti.multilinearFamily_congr₂`). For tuples which are blocks of sequences
(`TauCeti.seqBlock`), the entries are compared along the sequences
(`TauCeti.multilinearFamily_congr_seqBlock`).
-/

public section

namespace TauCeti

variable {R S A V : Type*} [Semiring R] [Semiring S] {σ : R →+* S} [AddCommMonoid A] [Module R A]
  [AddCommMonoid V] [Module S V]

/-- A family of multilinear maps indexed by the length takes the same value on two tuples of equal
lengths with equal entries. -/
theorem multilinearFamily_congr (act : (n : ℕ) → MultilinearMap σ (fun _ : Fin n => A) V)
    {m n : ℕ} (h : m = n) {b : Fin m → A} {a : Fin n → A} (hab : ∀ l, b l = a (Fin.cast h l)) :
    act m b = act n a := by
  subst h
  exact congrArg _ (funext hab)

/-- A family of multilinear maps takes the same value on two blocks of equal lengths with equal
entries. The two lengths need not be syntactically equal. -/
theorem multilinearFamily_congr_seqBlock
    (act : (n : ℕ) → MultilinearMap σ (fun _ : Fin n => A) V) {b b' : ℕ → A}
    {i i' p q : ℕ} (h : p = q) (hb : ∀ l < p, b (i + l) = b' (i' + l)) :
    act p (seqBlock b i p) = act q (seqBlock b' i' q) :=
  multilinearFamily_congr act h fun l => by simpa using hb l l.isLt

/-- A family of maps multilinear in two tuples, indexed by their two lengths, takes the same value
on two pairs of tuples of equal lengths with equal entries. -/
theorem multilinearFamily_congr₂ {R C D V : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [AddCommMonoid D] [Module R D] [AddCommMonoid V] [Module R V]
    (act : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => C)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => D) V))
    {i i' j j' : ℕ} (hi : i = i') (hj : j = j') {c : Fin i → C} {c' : Fin i' → C} {e : Fin j → D}
    {e' : Fin j' → D} (hc : ∀ l, c l = c' (Fin.cast hi l)) (he : ∀ l, e l = e' (Fin.cast hj l)) :
    act i j c e = act i' j' c' e' := by
  subst hi hj
  exact congrArg₂ (fun c e => act i j c e) (funext hc) (funext he)

end TauCeti
