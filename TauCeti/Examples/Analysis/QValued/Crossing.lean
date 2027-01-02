/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.QValued.Differentiability
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The crossing map is differentiable but not strongly differentiable

The two-valued map `x ↦ {x, -x}` on `ℝ` consists of two smooth sheets crossing at `0`. It is
differentiable at `0`, with first jet `{(0, id), (0, -id)}`, but not strongly differentiable there:
a common linear part `L` at the double value `0` would put both `x` and `-x` within `o(|x|)` of
`L x`. So the two notions of differentiability of a multiple-valued map differ, and the null set
excepted by Rademacher's theorem, which gives strong differentiability, can contain points where
smooth sheets cross.

## References

* C. De Lellis, E. N. Spadaro, *Q-valued functions revisited*, Mem. Amer. Math. Soc. 211 (2011),
  no. 991, Remark 1.10.
-/

public section

open Asymptotics Filter Sym
open scoped Topology

namespace TauCeti

/-- The crossing map `x ↦ {x, -x}` has the first jet `{(0, id), (0, -id)}` at `0`. -/
theorem hasQJetAt_crossing :
    HasQJetAt (fun x : ℝ ↦ ofFn ![x, -x])
      (ofFn ![(0, .id ℝ ℝ), (0, -.id ℝ ℝ)]) 0 := by
  have h := hasQJetWithinAt_ofFn (f := fun i x ↦ ![x, -x] i) (f' := ![.id ℝ ℝ, -.id ℝ ℝ])
    (s := Set.univ) (x := (0 : ℝ)) fun i ↦ by
      fin_cases i
      exacts [hasFDerivWithinAt_id _ _, (hasFDerivWithinAt_id _ _).neg]
  have hJ : (fun i ↦ (![(0 : ℝ), -0] i, ![ContinuousLinearMap.id ℝ ℝ, -.id ℝ ℝ] i)) =
      ![(0, .id ℝ ℝ), (0, -.id ℝ ℝ)] := by
    funext i
    fin_cases i <;> simp
  rwa [hJ, hasQJetWithinAt_univ] at h

/-- The crossing map `x ↦ {x, -x}` is not strongly differentiable at `0`. -/
theorem not_isQStronglyDifferentiableAt_crossing :
    ¬IsQStronglyDifferentiableAt (fun x : ℝ ↦ ofFn ![x, -x]) 0 := by
  rw [isQStronglyDifferentiableAt_iff]
  rintro ⟨a, A, ha, hA, ho⟩
  have ha0 (i : Fin 2) : a i = 0 := by
    have h : a i ∈ ofFn ![(0 : ℝ), -0] := ha ▸ mem_ofFn.2 ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := mem_ofFn.1 h
    fin_cases j <;> simpa using hj.symm
  have hA0 (i : Fin 2) : A i = A 0 := hA i 0 (by rw [ha0, ha0])
  have hconst (h : ℝ) : (ofFn fun j ↦ a j + A j h) = replicate 2 (A 0 h) := by
    simp only [ha0, hA0, zero_add, ofFn_const]
  simp only [zero_add, hconst] at ho
  obtain ⟨h, hh, hpos⟩ := ((ho.def (half_pos one_pos)).filter_mono nhdsWithin_le_nhds |>.and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  rw [Real.norm_of_nonneg (qDist_nonneg _ _), Real.norm_of_nonneg (le_of_lt hpos)] at hh
  -- both `h` and `-h` are within the matching distance of `A 0 h`
  have hd (c : ℝ) (hc : c ∈ ofFn ![h, -h]) :
      dist c (A 0 h) ≤ qDist (ofFn ![h, -h]) (replicate 2 (A 0 h)) := by
    obtain ⟨b, hb, hcb⟩ := Multiset.exists_mem_of_rel_of_mem (rel_dist_le_qDist _ _) hc
    rwa [(mem_replicate.1 hb).2] at hcb
  have h₁ := hd h (mem_ofFn.2 ⟨0, rfl⟩)
  have h₂ := hd (-h) (mem_ofFn.2 ⟨1, rfl⟩)
  have h₃ := dist_triangle_right h (-h) (A 0 h)
  rw [Real.dist_eq h (-h), sub_neg_eq_add, abs_of_pos (add_pos hpos hpos)] at h₃
  have : (0 : ℝ) < h := hpos
  linarith

end TauCeti
