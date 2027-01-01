/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import TauCeti.Data.List.OfFn
public import TauCeti.LinearAlgebra.Multilinear.ContractNth

/-!
# Multilinear maps evaluated at lists

A multilinear map `T` in `n` variables of the same type is evaluated at a list of length `n`, by
taking the entries of the list for the variables. Lists of other lengths give zero, so that sums
over lists of varying lengths need no casts.

If a list `w` of elements of `ι` contains every element exactly once, then the value of `T` at the
list of the variables `c i`, for `i` in `w`, is multilinear in the family `c`. This is used to show
that sums over rearrangements of the variables are multilinear.

## Main definitions

* `MultilinearMap.evalList T w`: the value of `T` at the entries of the list `w`.
* `MultilinearMap.domDomCongrList T w`: the multilinear map `c ↦ T.evalList (w.map c)`, for a list
  `w` which contains every index exactly once.
-/

public section

noncomputable section

namespace MultilinearMap

open List

variable {R S ι N₁ N₂ : Type*} [Semiring R] [Semiring S] {σ : R →+* S} [AddCommMonoid N₁]
  [AddCommMonoid N₂] [Module R N₁] [Module S N₂] {n : ℕ}

/-- The value of a multilinear map in `n` variables at the entries of a list of length `n`, and zero
at the other lists. -/
def evalList (T : MultilinearMap σ (fun _ : Fin n ↦ N₁) N₂) (w : List N₁) : N₂ :=
  if h : w.length = n then T fun i ↦ w.get (i.cast h.symm) else 0

/-- The value at the list of entries of a tuple is the value at the tuple. -/
@[simp]
theorem evalList_ofFn (T : MultilinearMap σ (fun _ : Fin n ↦ N₁) N₂) (c : Fin n → N₁) :
    T.evalList (ofFn c) = T c := by
  rw [evalList, dite_eq_left length_ofFn]
  exact congrArg T (funext fun i ↦ by simp)

/-- A multilinear map in `n` variables is zero at the lists which do not have `n` entries. -/
theorem evalList_of_length_ne (T : MultilinearMap σ (fun _ : Fin n ↦ N₁) N₂) {w : List N₁}
    (h : w.length ≠ n) : T.evalList w = 0 :=
  dite_eq_right h

/-- Fixing the first variable of a multilinear map adds its value in front of the list. -/
@[simp]
theorem evalList_curryLeft {S : Type*} [CommSemiring S] {σ : R →+* S} [Module S N₂]
    (T : MultilinearMap σ (fun _ : Fin (n + 1) ↦ N₁) N₂) (x : N₁) (w : List N₁) :
    (T.curryLeft x).evalList w = T.evalList (x :: w) := by
  by_cases hn : w.length = n
  · obtain ⟨a, rfl⟩ := exists_ofFn_eq hn
    rw [evalList_ofFn, curryLeft_apply, ← ofFn_cons, evalList_ofFn]
  · rw [evalList_of_length_ne _ hn, evalList_of_length_ne _ (by simpa using hn)]

/-- Multiplying two adjacent variables of a multilinear map multiplies the corresponding entries of
the list, if the list has these two entries. -/
theorem evalList_compContractNth {A : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [Module R N₂]
    (T : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) N₂) (l : Fin n) {w : List A}
    (h : l + 1 < w.length) :
    (T.compContractNth l).evalList w = T.evalList (w.contractNth l (· * ·)) := by
  by_cases hn : w.length = n + 1
  · obtain ⟨a, rfl⟩ := exists_ofFn_eq hn
    rw [evalList_ofFn, compContractNth_apply, ← ofFn_contractNth, evalList_ofFn]
  · rw [evalList_of_length_ne _ hn,
      evalList_of_length_ne _ (by rw [length_contractNth_of_lt _ h]; omega)]

/-- The multilinear map in variables indexed by `ι` which evaluates `T` at the variables in the
order of the list `w`, if `w` has length `n` and contains every index exactly once. It is zero for
the other lists. -/
def domDomCongrList (T : MultilinearMap σ (fun _ : Fin n ↦ N₁) N₂) (w : List ι) :
    MultilinearMap σ (fun _ : ι ↦ N₁) N₂ :=
  open Classical in
  if h : w.Nodup ∧ (∀ i, i ∈ w) ∧ w.length = n then
    T.domDomCongr ((finCongr h.2.2.symm).trans (h.1.getEquivOfForallMemList w h.2.1))
  else 0

/-- The map `T.domDomCongrList w` evaluates `T` at the list of variables `w.map c`. -/
theorem domDomCongrList_apply (T : MultilinearMap σ (fun _ : Fin n ↦ N₁) N₂) {w : List ι}
    (hw : w.Nodup) (hw' : ∀ i, i ∈ w) (c : ι → N₁) :
    T.domDomCongrList w c = T.evalList (w.map c) := by
  by_cases hn : w.length = n
  · subst hn
    rw [domDomCongrList, dite_eq_left ⟨hw, hw', rfl⟩, evalList, dite_eq_left (by simp),
      domDomCongr_apply]
    exact congrArg T (funext fun i ↦ by simp)
  · rw [domDomCongrList, dite_eq_right (by tauto), evalList_of_length_ne _ (by simpa using hn),
      zero_apply]

/-- The map `T.domDomCongrList w` is zero unless `w` contains every index exactly once. -/
theorem domDomCongrList_eq_zero_of_not_nodup_and_forall_mem
    (T : MultilinearMap σ (fun _ : Fin n ↦ N₁) N₂) {w : List ι}
    (hw : ¬ (w.Nodup ∧ ∀ i, i ∈ w)) : T.domDomCongrList w = 0 :=
  dite_eq_right (by tauto)

end MultilinearMap
