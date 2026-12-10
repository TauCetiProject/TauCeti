/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Fin.CyclicArc
public import Mathlib.Algebra.BigOperators.Fin

import TauCeti.Algebra.BigOperators.Group.List
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Products over cyclic arcs

Selected positions starting at zero partition a finite ordinal into half-open arcs.
The product over the ordinal is the product over this partition.
-/

public section

open Fin.NatCast

/-- The product over `Fin m` is the product of the products over the arcs starting at the
selected positions. Each arc includes its starting position and excludes its final endpoint. -/
theorem OrderEmbedding.prod_univ_eq_prod_cyclicArc {m t : ℕ} [NeZero m] [NeZero t]
    {M : Type*} [CommMonoid M] (f : Fin t ↪o Fin m) (hf0 : f 0 = 0) (g : Fin m → M) :
    ∏ a : Fin m, g a = ∏ r : Fin t, ∏ s : Fin (f.cyclicArcLength r), g (f r + (s.val : Fin m)) := by
  let cut : Fin (t + 1) → Fin (m + 1) := Fin.snoc (fun r ↦ (f r).castSucc) (Fin.last m)
  have hcut (r : Fin (t + 1)) : (cut r).val = f.cyclicArcEnd r.val := by
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r, rfl⟩ | rfl
    · simp [cut, f.cyclicArcEnd_of_lt r.isLt]
    · simp [cut, f.cyclicArcEnd_of_le (q := t) le_rfl]
  have hlen (r : Fin t) : (cut r.succ : ℕ) - cut r.castSucc = f.cyclicArcLength r := by
    rw [hcut, hcut, Fin.val_succ, Fin.val_castSucc, f.cyclicArcLength_def,
      f.cyclicArcEnd_of_lt r.isLt]
  have hstep (r : Fin t) : cut r.castSucc ≤ cut r.succ := by
    have hpos := f.one_le_cyclicArcLength r
    rw [← hlen] at hpos
    exact Fin.le_def.mpr (by omega)
  have hprod := List.prod_ofFn_prod_ofFn_blocks g cut hstep (by simp [cut, hf0])
    (Fin.snoc_last _ _)
  simp only [List.prod_ofFn] at hprod
  rw [← hprod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  refine Fintype.prod_equiv (finCongr (hlen r)) _ _ fun j ↦ congrArg g (Fin.ext ?_)
  have hj : (finCongr (hlen r) j).val < f.cyclicArcLength r := (finCongr (hlen r) j).isLt
  rw [f.val_add_of_lt_cyclicArcLength r hj]
  simpa only [Fin.val_mk, finCongr_apply_coe] using
    congrArg (· + j.val) ((hcut r.castSucc).trans (f.cyclicArcEnd_of_lt r.isLt))
