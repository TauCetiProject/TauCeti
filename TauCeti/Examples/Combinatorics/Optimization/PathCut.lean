/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.BasePolytope
public import TauCeti.Combinatorics.Optimization.CutLovaszExtension
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The cut function of a path with two edges

Take the path `0 — 1 — 2` on `Fin 3`, Mathlib's `SimpleGraph.pathGraph 3`, with capacity `1` on
each of its two edges. Its cut function `cut` counts the edges with one end in `S` and the other
outside: it is `0` at `∅` and at `univ`, `1` at `{0}`, `{2}`, `{0, 1}` and `{1, 2}`, and `2` at
`{1}` and `{0, 2}`.

* `cut` is submodular, and its Lovász extension is `|w 0 - w 1| + |w 1 - w 2|`, which is therefore
  convex.
* The base polytope of `cut` is the square of the `x` with `x 0` and `x 2` in `[-1, 1]` and
  `x 0 + x 1 + x 2 = 0`, and the greatest value of `x ↦ ∑ i, w i * x i` on it is
  `|w 0 - w 1| + |w 1 - w 2|`.
* Adding the additive function with weights `-2, 3, -2` gives a submodular function
  `cutAddWeight` that vanishes at `∅` and has least value `-2`, attained only at `{0, 2}`. The two
  minimization theorems give `-2` as the least value of its Lovász extension on the unit cube,
  attained at the indicator of `{0, 2}`, and as the greatest sum of negative parts
  `∑ i, min (x i) 0` over its base polytope, attained at `x = (-1, 1, -1)`.
-/

public section

namespace TauCeti.Examples.PathCut

open Finset

/-! ## The cut function -/

/-- Capacity `1` on the edges `s(0, 1)` and `s(1, 2)` of the path on `Fin 3`, and `0` on the
other unordered pairs. -/
noncomputable def cap : Sym2 (Fin 3) → ℝ :=
  (SimpleGraph.pathGraph 3).edgeSet.indicator 1

/-- The cut function of the path: the number of its edges crossing a set. -/
noncomputable def cut : Finset (Fin 3) → ℝ :=
  pairCutCapacity cap

/-- A sum weighted by `cap` keeps the terms of the two edges of the path. -/
theorem sum_cap_mul (g : Sym2 (Fin 3) → ℝ) :
    ∑ p, cap p * g p = g s(0, 1) + g s(1, 2) := by
  rw [Fintype.sum_eq_add s(0, 1) s(1, 2) (by decide)]
  · simp [cap, SimpleGraph.pathGraph_adj]
  · rintro p ⟨h₀₁, h₁₂⟩
    induction p using Sym2.inductionOn with
    | _ x y =>
      fin_cases x <;> fin_cases y <;>
        simp_all [cap, SimpleGraph.pathGraph_adj, Sym2.eq_swap]

/-- The cut function counts the edges `s(0, 1)` and `s(1, 2)` of the path crossing `S`. -/
theorem cut_apply (S : Finset (Fin 3)) :
    cut S = (if (0 ∈ S ↔ 1 ∈ S) then 0 else 1) + (if (1 ∈ S ↔ 2 ∈ S) then 0 else 1) := by
  classical
  have h : cut S = ∑ p, cap p * if p.Crosses (S : Set (Fin 3)) then 1 else 0 := by
    rw [cut, pairCutCapacity_def]
    exact sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  rw [h, sum_cap_mul]
  by_cases h₀ : 0 ∈ S <;> by_cases h₁ : 1 ∈ S <;> by_cases h₂ : 2 ∈ S <;> simp [h₀, h₁, h₂]

example : cut {0} = 1 ∧ cut {1} = 2 ∧ cut {2} = 1 ∧ cut {0, 1} = 1 ∧ cut {0, 2} = 2 ∧
    cut {1, 2} = 1 := by
  norm_num [cut_apply]

/-- The cut function of the path is submodular. -/
theorem isSubmodular_cut : IsSubmodular cut :=
  isSubmodular_pairCutCapacity cap fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-! ## The Lovász extension -/

/-- The Lovász extension of the cut function of the path is the total variation of `w` along
the path. -/
theorem lovaszExtension_cut (w : Fin 3 → ℝ) :
    lovaszExtension cut w = |w 0 - w 1| + |w 1 - w 2| := by
  rw [cut, lovaszExtension_pairCutCapacity, sum_cap_mul, Sym2.lift_mk, Sym2.lift_mk]

example : lovaszExtension cut ![2, 0, 0] = 2 ∧ lovaszExtension cut ![1, 1, 1] = 0 ∧
    lovaszExtension cut ![-1, 3, 0] = 7 := by
  norm_num [lovaszExtension_cut]

-- By Lovász's theorem, the total variation along the path is convex.
example : ConvexOn ℝ Set.univ fun w : Fin 3 → ℝ ↦ |w 0 - w 1| + |w 1 - w 2| := by
  simpa only [funext lovaszExtension_cut] using convexOn_lovaszExtension isSubmodular_cut

/-! ## The base polytope -/

/-- The base polytope of the cut function of the path is a square: its points are the `x` with
`x 0` and `x 2` in `[-1, 1]` and `x 0 + x 1 + x 2 = 0`. -/
theorem mem_basePolytope_cut_iff (x : Fin 3 → ℝ) :
    x ∈ basePolytope cut ↔ x 0 ∈ Set.Icc (-1) 1 ∧ x 2 ∈ Set.Icc (-1) 1 ∧ x 0 + x 1 + x 2 = 0 := by
  rw [mem_basePolytope, Fin.sum_univ_three]
  constructor
  · rintro ⟨hS, huniv⟩
    have h₀ := hS {0}
    have h₂ := hS {2}
    have h₀₁ := hS {0, 1}
    have h₁₂ := hS {1, 2}
    simp only [cut_apply, sum_singleton, sum_pair (show (0 : Fin 3) ≠ 1 by decide),
      sum_pair (show (1 : Fin 3) ≠ 2 by decide)] at h₀ h₂ h₀₁ h₁₂ huniv
    norm_num at h₀ h₂ h₀₁ h₁₂ huniv
    refine ⟨⟨?_, h₀⟩, ⟨?_, h₂⟩, huniv⟩ <;> linarith
  · rintro ⟨⟨h₀, h₀'⟩, ⟨h₂, h₂'⟩, hsum⟩
    refine ⟨fun S ↦ ?_, by simpa [cut_apply] using hsum⟩
    fin_cases S <;>
      norm_num [cut_apply, Fin.sum_univ_three] <;> linarith

/-- The greatest value of `x ↦ ∑ i, w i * x i` on the base polytope of the cut function of the
path is `|w 0 - w 1| + |w 1 - w 2|`. -/
theorem isGreatest_image_basePolytope_cut (w : Fin 3 → ℝ) :
    IsGreatest ((fun x : Fin 3 → ℝ ↦ ∑ i, w i * x i) '' basePolytope cut)
      (|w 0 - w 1| + |w 1 - w 2|) := by
  rw [← lovaszExtension_cut]
  exact isGreatest_image_basePolytope isSubmodular_cut (by simp [cut]) w

/-! ## Minimization of the cut function plus an additive function -/

/-- The weights `-2, 3, -2` of the additive function. -/
def weight : Fin 3 → ℝ := ![-2, 3, -2]

/-- The cut function of the path plus the additive function with weights `weight`. -/
noncomputable def cutAddWeight : Finset (Fin 3) → ℝ :=
  cut + fun S ↦ ∑ i ∈ S, weight i

/-- The value of `cutAddWeight` at `S` is `cut S` plus the total weight of `S`. -/
theorem cutAddWeight_apply (S : Finset (Fin 3)) :
    cutAddWeight S = cut S + ∑ i ∈ S, weight i := (rfl)

/-- The function `cutAddWeight` vanishes at the empty set. -/
theorem cutAddWeight_empty : cutAddWeight ∅ = 0 := by
  simp [cutAddWeight_apply, cut]

/-- The function `cutAddWeight` is submodular, as the sum of a submodular and an additive
function. -/
theorem isSubmodular_cutAddWeight : IsSubmodular cutAddWeight :=
  isSubmodular_cut.add (isSubmodular_finsetSum weight)

/-- The function `cutAddWeight` takes the value `-2` only at `{0, 2}`. -/
theorem cutAddWeight_eq_neg_two_iff (S : Finset (Fin 3)) : cutAddWeight S = -2 ↔ S = {0, 2} := by
  fin_cases S <;>
    norm_num [cutAddWeight_apply, cut_apply, weight, Fin.sum_univ_three] <;> decide

/-- The least value of `cutAddWeight` is `-2`. -/
theorem isLeast_range_cutAddWeight : IsLeast (Set.range cutAddWeight) (-2) := by
  refine ⟨⟨{0, 2}, (cutAddWeight_eq_neg_two_iff _).2 rfl⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  fin_cases S <;>
    norm_num [cutAddWeight_apply, cut_apply, weight, Fin.sum_univ_three]

/-- By the first minimization theorem, the least value of the Lovász extension of `cutAddWeight`
on the unit cube is `-2`. -/
theorem isLeast_image_lovaszExtension_cutAddWeight :
    IsLeast (lovaszExtension cutAddWeight '' Set.Icc 0 1) (-2) :=
  (isLeast_image_lovaszExtension_iff cutAddWeight_empty).2 isLeast_range_cutAddWeight

-- The least value on the cube is attained at the indicator of `{0, 2}`.
example :
    lovaszExtension cutAddWeight ((({0, 2} : Finset (Fin 3)) : Set (Fin 3)).indicator 1) = -2 := by
  rw [lovaszExtension_indicator, cutAddWeight_empty, sub_zero, cutAddWeight_eq_neg_two_iff]

/-- By Edmonds' min–max theorem, the greatest sum of negative parts over the base polytope of
`cutAddWeight` is `-2`. -/
theorem isGreatest_image_sum_min_basePolytope_cutAddWeight :
    IsGreatest ((fun x : Fin 3 → ℝ ↦ ∑ i, min (x i) 0) '' basePolytope cutAddWeight) (-2) :=
  isGreatest_image_sum_min_basePolytope isSubmodular_cutAddWeight cutAddWeight_empty
    isLeast_range_cutAddWeight

-- The greatest sum of negative parts is attained at `(-1, 1, -1)`, which is `weight` plus the
-- point `(1, -2, 1)` of the base polytope of the cut function.
example : ![-1, 1, -1] ∈ basePolytope cutAddWeight ∧
    ∑ i, min ((![-1, 1, -1] : Fin 3 → ℝ) i) 0 = -2 := by
  have hcut : ![1, -2, 1] ∈ basePolytope cut := by
    rw [mem_basePolytope_cut_iff]
    norm_num
  refine ⟨mem_basePolytope.2 ⟨fun S ↦ ?_, ?_⟩, by norm_num [Fin.sum_univ_three]⟩
  · have h := (mem_basePolytope.1 hcut).1 S
    have hS : ∑ i ∈ S, (![-1, 1, -1] : Fin 3 → ℝ) i =
        ∑ i ∈ S, (![1, -2, 1] : Fin 3 → ℝ) i + ∑ i ∈ S, weight i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      fin_cases i <;> norm_num [weight]
    rw [hS, cutAddWeight_apply]
    linarith
  · norm_num [cutAddWeight_apply, cut_apply, weight, Fin.sum_univ_three]

end TauCeti.Examples.PathCut
