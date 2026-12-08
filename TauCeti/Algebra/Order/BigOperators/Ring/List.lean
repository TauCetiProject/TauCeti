/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.List.Defs

/-!
# Endpoint differences along a list

The squared difference between the endpoints is bounded by the number of transitions times
the sum of their squared differences. Repeated transitions are counted with multiplicity.
-/

public section

namespace List

variable {α R : Type*}

private theorem map_consecutivePairs_closed [Sub R] (f : α → R) (a b : α) (m : List α) :
    ((a :: (m ++ [b])).consecutivePairs.map (fun e => f e.2 - f e.1)) =
      zipWith (· - ·) (m.map f ++ [f b]) (f a :: m.map f) := by
  induction m generalizing a with
  | nil => rfl
  | cons c m ih =>
    change (f c - f a) :: ((c :: (m ++ [b])).consecutivePairs.map _) =
      (f c - f a) :: zipWith (· - ·) (m.map f ++ [f b]) (f c :: m.map f)
    rw [ih]

/-- An endpoint difference is bounded by the squared increments along any list joining them. -/
theorem sub_sq_le_length_consecutivePairs_mul_sum
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (f : α → R) {l : List α} {a b : α}
    (ha : l.head? = some a) (hb : l.getLast? = some b) :
    (f b - f a) ^ 2 ≤ (l.consecutivePairs.length : R) *
      (l.consecutivePairs.map (fun e => (f e.2 - f e.1) ^ 2)).sum := by
  have hCS (v : List R) : v.sum ^ 2 ≤ (v.length : R) * (v.map (fun x => x ^ 2)).sum := by
    rw [← Fin.sum_univ_fun_getElem v (fun x => x ^ 2)]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin v.length))
      (fun _ => (1 : R)) (fun i => v[i.val])
  obtain ⟨t, rfl⟩ := head?_eq_some_iff.mp ha
  obtain ⟨s, hs⟩ := getLast?_eq_some_iff.mp hb
  cases s with
  | nil =>
    have hab : a = b := (List.cons.inj hs).1
    have ht : t = [] := (List.cons.inj hs).2
    simp [ht, hab, consecutivePairs]
  | cons c m =>
    have ht : t = m ++ [b] := (List.cons.inj hs).2
    subst t
    have hsum : ((a :: (m ++ [b])).consecutivePairs.map
        (fun e => f e.2 - f e.1)).sum = f b - f a := by
      rw [map_consecutivePairs_closed]
      exact sum_zipWith_sub_append_singleton_cons (f a) (f b) (m.map f)
    simpa only [hsum, length_map, map_map, Function.comp_def] using
      hCS
        ((a :: (m ++ [b])).consecutivePairs.map (fun e => f e.2 - f e.1))

end List
