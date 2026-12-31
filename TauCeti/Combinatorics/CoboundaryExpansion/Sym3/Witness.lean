/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CoboundaryExpansion.Sym3.Complete
import TauCeti.Combinatorics.CoboundaryExpansion.Cochain.MovedNorm
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Explicit `Sym(3)` witnesses on five to eight vertices

`h1_complete_movedNorm_fin_three` in `Sym3/Complete.lean` gives
`h1 (complete V) (movedNorm (Fin 3)) = card V / 3` for every `3 ≤ card V`.
Beasley, Theorem 8 (the moved-point count, k/3 for every k ≥ 4) is that statement for
`4 ≤ card V`; the Lean theorem also covers `card V = 3`.
Beasley, Corollary 7, is the replicated-seed ratio in that module:
`defect_replicatedSeed`, `gaugeDist_replicatedSeed` and
`defect_div_gaugeDist_replicatedSeedOfCardEq`.

`Sym3.witness5`, `Sym3.witness6`, `Sym3.witness7` and `Sym3.witness8` are the Appendix A cochains,
each `Cochain.ofLt` of `Sym3.edge5` through `Sym3.edge8`. `defect_witness*` is the moved-point
defect and `cost_one_witness*` is the identity-gauge cost. `gaugeDist_witness*` is the gauge
distance, equal to that cost (`6`, `18`, `12` and `27`) and attained by the identity gauge.
`defect_div_gaugeDist_witness*_eq_h1` is `defect / gaugeDist = h1`.

## References

* Jeromie Beasley, *The Permutation Coboundary Constant of the Complete Complex Is k/3 for Every
  k≥4*, version 7, Zenodo, doi:10.5281/zenodo.23245792, Corollary 7, Theorem 4 and Theorem 8,
  with Appendix A.
* D. N. Kozlov, *The first Cheeger constant of a simplex*, arXiv:1610.07136, Definition 3.2.
* Jeromie Beasley, `coboundary-k3-lean` (MIT), https://github.com/dicipler-pixel/coboundary-k3-lean,
  commit `7f5f2c6`: `w5`, `w6`, `w7` and `w8` in `CoboundaryK3/Basic.lean`.
-/

public section

open Finset Equiv Equiv.Perm

namespace TauCeti

open TwoComplex

namespace Sym3

/-! ## Explicit witnesses for `k = 5, …, 8` -/

/-- Non-identity edges of the `k = 5` witness: `(0, 1)`, `(1, 2)` and `(2, 3)` carry `swap 0 1`. -/
def edge5 (u v : Fin 5) : Perm (Fin 3) :=
  if u = 0 ∧ v = 1 then swap 0 1 else if u = 1 ∧ v = 2 then swap 0 1
  else if u = 2 ∧ v = 3 then swap 0 1 else 1

/-- `edge5` sends `(0, 1)`, `(1, 2)` and `(2, 3)` to `swap 0 1`, and every other pair to `1`. -/
theorem edge5_apply (u v : Fin 5) : edge5 u v =
    if u = 0 ∧ v = 1 then swap 0 1 else if u = 1 ∧ v = 2 then swap 0 1
    else if u = 2 ∧ v = 3 then swap 0 1 else 1 :=
  (rfl)

/-- Non-identity edges of the `k = 6` witness: `(0, 1)` and `(1, 3)` carry `finRotate 3`, and
`(0, 3)`, `(0, 4)`, `(1, 5)` and `(4, 5)` carry its inverse. -/
def edge6 (u v : Fin 6) : Perm (Fin 3) :=
  if u = 0 ∧ v = 1 then finRotate 3 else if u = 1 ∧ v = 3 then finRotate 3
  else if u = 0 ∧ v = 3 then (finRotate 3)⁻¹ else if u = 0 ∧ v = 4 then (finRotate 3)⁻¹
  else if u = 1 ∧ v = 5 then (finRotate 3)⁻¹ else if u = 4 ∧ v = 5 then (finRotate 3)⁻¹ else 1

/-- `edge6` is the Appendix A labelling on `Fin 6`: two edges carry `finRotate 3` and four carry
its inverse. -/
theorem edge6_apply (u v : Fin 6) : edge6 u v =
    if u = 0 ∧ v = 1 then finRotate 3 else if u = 1 ∧ v = 3 then finRotate 3
    else if u = 0 ∧ v = 3 then (finRotate 3)⁻¹ else if u = 0 ∧ v = 4 then (finRotate 3)⁻¹
    else if u = 1 ∧ v = 5 then (finRotate 3)⁻¹ else if u = 4 ∧ v = 5 then (finRotate 3)⁻¹
    else 1 :=
  (rfl)

/-- Non-identity edges of the `k = 7` witness: `(0, 1)`, `(0, 3)`, `(0, 4)`, `(1, 2)`, `(1, 5)`
and `(2, 3)` carry `swap 0 1`. -/
def edge7 (u v : Fin 7) : Perm (Fin 3) :=
  if u = 0 ∧ v = 1 then swap 0 1 else if u = 0 ∧ v = 3 then swap 0 1
  else if u = 0 ∧ v = 4 then swap 0 1 else if u = 1 ∧ v = 2 then swap 0 1
  else if u = 1 ∧ v = 5 then swap 0 1 else if u = 2 ∧ v = 3 then swap 0 1 else 1

/-- `edge7` sends the six listed pairs to `swap 0 1` and every other pair to `1`. -/
theorem edge7_apply (u v : Fin 7) : edge7 u v =
    if u = 0 ∧ v = 1 then swap 0 1 else if u = 0 ∧ v = 3 then swap 0 1
    else if u = 0 ∧ v = 4 then swap 0 1 else if u = 1 ∧ v = 2 then swap 0 1
    else if u = 1 ∧ v = 5 then swap 0 1 else if u = 2 ∧ v = 3 then swap 0 1 else 1 :=
  (rfl)

/-- Non-identity edges of the `k = 8` witness, in four blocks: `(0, 1)`, `(0, 7)`, `(1, 2)`,
`(2, 5)` and `(2, 7)` carry `swap 1 2`; `(1, 3)`, `(1, 4)`, `(1, 6)` and `(3, 7)` carry
`swap 0 1`; `(0, 4)`, `(2, 3)` and `(2, 4)` carry `swap 0 2`; `(4, 7)` carries `(finRotate 3)⁻¹`. -/
def edge8 (u v : Fin 8) : Perm (Fin 3) :=
  if u = 0 ∧ v = 1 then swap 1 2 else if u = 0 ∧ v = 7 then swap 1 2
  else if u = 1 ∧ v = 2 then swap 1 2 else if u = 2 ∧ v = 5 then swap 1 2
  else if u = 2 ∧ v = 7 then swap 1 2 else if u = 1 ∧ v = 3 then swap 0 1
  else if u = 1 ∧ v = 4 then swap 0 1 else if u = 1 ∧ v = 6 then swap 0 1
  else if u = 3 ∧ v = 7 then swap 0 1 else if u = 0 ∧ v = 4 then swap 0 2
  else if u = 2 ∧ v = 3 then swap 0 2 else if u = 2 ∧ v = 4 then swap 0 2
  else if u = 4 ∧ v = 7 then (finRotate 3)⁻¹ else 1

/-- `edge8` is the thirteen-edge Appendix A labelling on `Fin 8`. -/
theorem edge8_apply (u v : Fin 8) : edge8 u v =
    if u = 0 ∧ v = 1 then swap 1 2 else if u = 0 ∧ v = 7 then swap 1 2
    else if u = 1 ∧ v = 2 then swap 1 2 else if u = 2 ∧ v = 5 then swap 1 2
    else if u = 2 ∧ v = 7 then swap 1 2 else if u = 1 ∧ v = 3 then swap 0 1
    else if u = 1 ∧ v = 4 then swap 0 1 else if u = 1 ∧ v = 6 then swap 0 1
    else if u = 3 ∧ v = 7 then swap 0 1 else if u = 0 ∧ v = 4 then swap 0 2
    else if u = 2 ∧ v = 3 then swap 0 2 else if u = 2 ∧ v = 4 then swap 0 2
    else if u = 4 ∧ v = 7 then (finRotate 3)⁻¹ else 1 :=
  (rfl)


/-- The Beasley Appendix A witness on `Fin 5`: `(0, 1)`, `(1, 2)` and `(2, 3)` carry `swap 0 1`,
and every other `u < v` carries `1`. -/
noncomputable def witness5 : Cochain (complete (Fin 5)) (Perm (Fin 3)) :=
  Cochain.ofLt (complete (Fin 5)) edge5

/-- `witness5` is the `Cochain.ofLt` cochain of `edge5`. -/
theorem witness5_def : witness5 = Cochain.ofLt (complete (Fin 5)) edge5 := (rfl)

/-- The Beasley Appendix A witness on `Fin 6`: `(0, 1)` and `(1, 3)` carry `finRotate 3`,
`(0, 3)`, `(0, 4)`, `(1, 5)` and `(4, 5)` carry its inverse, and every other `u < v` carries `1`. -/
noncomputable def witness6 : Cochain (complete (Fin 6)) (Perm (Fin 3)) :=
  Cochain.ofLt (complete (Fin 6)) edge6

/-- `witness6` is the `Cochain.ofLt` cochain of `edge6`. -/
theorem witness6_def : witness6 = Cochain.ofLt (complete (Fin 6)) edge6 := (rfl)

/-- The Beasley Appendix A witness on `Fin 7`: `(0, 1)`, `(0, 3)`, `(0, 4)`, `(1, 2)`, `(1, 5)`
and `(2, 3)` carry `swap 0 1`, and every other `u < v` carries `1`. -/
noncomputable def witness7 : Cochain (complete (Fin 7)) (Perm (Fin 3)) :=
  Cochain.ofLt (complete (Fin 7)) edge7

/-- `witness7` is the `Cochain.ofLt` cochain of `edge7`. -/
theorem witness7_def : witness7 = Cochain.ofLt (complete (Fin 7)) edge7 := (rfl)

/-- The Beasley Appendix A witness on `Fin 8`: the thirteen non-identity edges of `edge8`, and `1`
on every other `u < v`. -/
noncomputable def witness8 : Cochain (complete (Fin 8)) (Perm (Fin 3)) :=
  Cochain.ofLt (complete (Fin 8)) edge8

/-- `witness8` is the `Cochain.ofLt` cochain of `edge8`. -/
theorem witness8_def : witness8 = Cochain.ofLt (complete (Fin 8)) edge8 := (rfl)

/-- `witness5` has moved-point defect `10`. -/
theorem defect_witness5 : witness5.defect (movedNorm (Fin 3)) = 10 := by
  rw [witness5, Cochain.defect_ofLt_complete_movedNorm]
  exact_mod_cast
    (by decide +kernel : ∑ p ∈ univ.filter (fun p : Fin 5 × Fin 5 × Fin 5 =>
        p.1 < p.2.1 ∧ p.2.1 < p.2.2),
      (edge5 p.1 p.2.1 * edge5 p.2.1 p.2.2 * (edge5 p.1 p.2.2)⁻¹).supportFinset.card = 10)

/-- `witness6` has moved-point defect `36`. -/
theorem defect_witness6 : witness6.defect (movedNorm (Fin 3)) = 36 := by
  rw [witness6, Cochain.defect_ofLt_complete_movedNorm]
  exact_mod_cast
    (by decide +kernel : ∑ p ∈ univ.filter (fun p : Fin 6 × Fin 6 × Fin 6 =>
        p.1 < p.2.1 ∧ p.2.1 < p.2.2),
      (edge6 p.1 p.2.1 * edge6 p.2.1 p.2.2 * (edge6 p.1 p.2.2)⁻¹).supportFinset.card = 36)

/-- `witness7` has moved-point defect `28`. -/
theorem defect_witness7 : witness7.defect (movedNorm (Fin 3)) = 28 := by
  rw [witness7, Cochain.defect_ofLt_complete_movedNorm]
  exact_mod_cast
    (by decide +kernel : ∑ p ∈ univ.filter (fun p : Fin 7 × Fin 7 × Fin 7 =>
        p.1 < p.2.1 ∧ p.2.1 < p.2.2),
      (edge7 p.1 p.2.1 * edge7 p.2.1 p.2.2 * (edge7 p.1 p.2.2)⁻¹).supportFinset.card = 28)

/-- `witness8` has moved-point defect `72`. -/
theorem defect_witness8 : witness8.defect (movedNorm (Fin 3)) = 72 := by
  rw [witness8, Cochain.defect_ofLt_complete_movedNorm]
  exact_mod_cast
    (by decide +kernel : ∑ p ∈ univ.filter (fun p : Fin 8 × Fin 8 × Fin 8 =>
        p.1 < p.2.1 ∧ p.2.1 < p.2.2),
      (edge8 p.1 p.2.1 * edge8 p.2.1 p.2.2 * (edge8 p.1 p.2.2)⁻¹).supportFinset.card = 72)

/-- The identity gauge costs `6` against `witness5`. -/
theorem cost_one_witness5 : witness5.cost (movedNorm (Fin 3)) (fun _ => 1) = 6 := by
  rw [witness5, Cochain.cost_ofLt_complete_movedNorm]
  simp only [inv_one, one_mul, mul_one]
  exact_mod_cast
    (by decide +kernel : ∑ p ∈ univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2),
      (edge5 p.1 p.2).supportFinset.card = 6)

/-- The identity gauge costs `18` against `witness6`. -/
theorem cost_one_witness6 : witness6.cost (movedNorm (Fin 3)) (fun _ => 1) = 18 := by
  rw [witness6, Cochain.cost_ofLt_complete_movedNorm]
  simp only [inv_one, one_mul, mul_one]
  exact_mod_cast
    (by decide +kernel : ∑ p ∈ univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2),
      (edge6 p.1 p.2).supportFinset.card = 18)

/-- The identity gauge costs `12` against `witness7`. -/
theorem cost_one_witness7 : witness7.cost (movedNorm (Fin 3)) (fun _ => 1) = 12 := by
  rw [witness7, Cochain.cost_ofLt_complete_movedNorm]
  simp only [inv_one, one_mul, mul_one]
  exact_mod_cast
    (by decide +kernel : ∑ p ∈ univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2),
      (edge7 p.1 p.2).supportFinset.card = 12)

/-- The identity gauge costs `27` against `witness8`. -/
theorem cost_one_witness8 : witness8.cost (movedNorm (Fin 3)) (fun _ => 1) = 27 := by
  rw [witness8, Cochain.cost_ofLt_complete_movedNorm]
  simp only [inv_one, one_mul, mul_one]
  exact_mod_cast
    (by decide +kernel : ∑ p ∈ univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2),
      (edge8 p.1 p.2).supportFinset.card = 27)

end Sym3

namespace Sym3

/-! ## Gauge distance of the four witnesses

`gaugeDist_witness*` equates the gauge distance with the identity-gauge cost. For the matching lower
bound it is enough to consider gauges with value `1` at the vertex `0`, since the norm is
conjugation invariant; `costSearch` chooses the other values one vertex at a time. Each vertex still
without a value keeps, for every value it could take, the cost of its edges to the vertices already
done. The least of these costs, summed over the vertices, is a lower bound for what is still to be
paid, and a branch ends when it reaches what is left of the bound to be proved. -/

/-- A branch-and-bound search. Each vertex in `Fin k` gets a value from `elems`: the value `a` at
`i` costs `w i a`, and the values `a` at `i` and `b` at `j > i` cost `c i j a b` together. If the
search returns `true`, every choice of values from `elems` costs at least `D`
(`le_cost_of_costSearch`).

A step ends the branch if the least costs `min_a w i a` of the vertices sum to at least `D`.
Otherwise it tries every value at the vertex `0`, takes its cost off `D`, and adds the costs of the
edges at `0` to the costs of the other vertices. -/
private def costSearch {G : Type*} (elems : List G) :
    (k D : ℕ) → (Fin k → G → ℕ) → (Fin k → Fin k → G → G → ℕ) → Bool
  | 0, D, _, _ => D == 0
  | k + 1, D, w, c =>
    decide (D ≤ ∑ i, (elems.map (w i)).min?.getD 0) ||
      elems.all fun a => costSearch elems k (D - w 0 a)
        (fun j b => w j.succ b + c 0 j.succ a b) fun i j => c i.succ j.succ

/-- `costSearch` is sound: if it returns `true`, each choice `β` of values from `elems` costs at
least `D`. -/
private theorem le_cost_of_costSearch {G : Type*} {elems : List G} :
    ∀ {k D : ℕ} {w : Fin k → G → ℕ} {c : Fin k → Fin k → G → G → ℕ},
      costSearch elems k D w c = true → ∀ β : Fin k → G, (∀ i, β i ∈ elems) →
        D ≤ ∑ i, w i (β i) + ∑ i, ∑ j ∈ Ioi i, c i j (β i) (β j)
  | 0, D, w, c, h, β, _ => by simpa [costSearch] using h
  | k + 1, D, w, c, h, β, hβ => by
    simp only [costSearch, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with h | h
    · exact h.trans <| le_add_right <| sum_le_sum fun i _ =>
        List.min?_getD_le_of_mem (List.mem_map_of_mem (hβ i))
    · have := le_cost_of_costSearch (h (β 0) (hβ 0)) (fun i => β i.succ) fun i => hβ i.succ
      simp only [Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ, sum_add_distrib] at this ⊢
      omega

/-- The six permutations of `Fin 3`. -/
private def perms : List (Perm (Fin 3)) :=
  [1, swap 0 1, swap 1 2, swap 0 2, finRotate 3, (finRotate 3)⁻¹]

private theorem mem_perms (a : Perm (Fin 3)) : a ∈ perms := by
  simpa [perms] using fin_three_cases a

/-- The number of moved points of the edge `(u, v)` when the gauge is `a` at `u` and `b` at `v`. -/
private def edgeMoved {k : ℕ} (α : Fin k → Fin k → Perm (Fin 3)) (u v : Fin k)
    (a b : Perm (Fin 3)) : ℕ :=
  (a⁻¹ * α u v * b).supportFinset.card

/-- If the identity gauge costs `D` and the search over the gauges with value `1` at the vertex `0`
finds none that costs less, the gauge distance is `D`. -/
private theorem gaugeDist_ofLt_eq_of_costSearch {m : ℕ}
    (α : Fin (m + 1) → Fin (m + 1) → Perm (Fin 3)) (D : ℕ)
    (hc : (Cochain.ofLt (complete _) α).cost (movedNorm (Fin 3)) (fun _ => 1) = D)
    (hs : costSearch perms m D (fun j => edgeMoved α 0 j.succ 1)
      (fun i j => edgeMoved α i.succ j.succ) = true) :
    (Cochain.ofLt (complete _) α).gaugeDist (movedNorm (Fin 3)) = D := by
  refine le_antisymm (((Cochain.ofLt (complete _) α).gaugeDist_le_cost _ _).trans_eq hc) ?_
  refine (Cochain.le_gaugeDist_iff_apply_eq_one isConjInvariant_movedNorm _ 0).mpr fun β hβ => ?_
  have h := le_cost_of_costSearch hs (fun i => β i.succ) fun _ => mem_perms _
  rw [Cochain.cost_ofLt_complete_movedNorm, Nat.cast_le, ← univ_product_univ,
    sum_filter_product univ univ (· < ·)
      fun u v => ((β u)⁻¹ * α u v * β v).supportFinset.card]
  simpa [edgeMoved, filter_lt_eq_Ioi, Fin.sum_univ_succ, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ, hβ]
    using h

/-- `witness5` has gauge distance `6`, attained by the identity gauge. -/
theorem gaugeDist_witness5 : witness5.gaugeDist (movedNorm (Fin 3)) = 6 :=
  gaugeDist_ofLt_eq_of_costSearch edge5 6 cost_one_witness5 (by decide +kernel)

/-- `witness6` has gauge distance `18`, attained by the identity gauge. -/
theorem gaugeDist_witness6 : witness6.gaugeDist (movedNorm (Fin 3)) = 18 :=
  gaugeDist_ofLt_eq_of_costSearch edge6 18 cost_one_witness6 (by decide +kernel)

/-- `witness7` has gauge distance `12`, attained by the identity gauge. -/
theorem gaugeDist_witness7 : witness7.gaugeDist (movedNorm (Fin 3)) = 12 :=
  gaugeDist_ofLt_eq_of_costSearch edge7 12 cost_one_witness7 (by decide +kernel)

/-- `witness8` has gauge distance `27`, attained by the identity gauge. -/
theorem gaugeDist_witness8 : witness8.gaugeDist (movedNorm (Fin 3)) = 27 :=
  gaugeDist_ofLt_eq_of_costSearch edge8 27 cost_one_witness8 (by decide +kernel)

/-- `defect / gaugeDist` for `witness5` equals `h1 (complete (Fin 5)) (movedNorm (Fin 3))`. -/
theorem defect_div_gaugeDist_witness5_eq_h1 :
    witness5.defect (movedNorm (Fin 3)) / witness5.gaugeDist (movedNorm (Fin 3)) =
      h1 (complete (Fin 5)) (movedNorm (Fin 3)) := by
  rw [defect_witness5, gaugeDist_witness5,
    h1_complete_movedNorm_fin_three (V := Fin 5) (by simp)]
  norm_num

/-- `defect / gaugeDist` for `witness6` equals `h1 (complete (Fin 6)) (movedNorm (Fin 3))`. -/
theorem defect_div_gaugeDist_witness6_eq_h1 :
    witness6.defect (movedNorm (Fin 3)) / witness6.gaugeDist (movedNorm (Fin 3)) =
      h1 (complete (Fin 6)) (movedNorm (Fin 3)) := by
  rw [defect_witness6, gaugeDist_witness6,
    h1_complete_movedNorm_fin_three (V := Fin 6) (by simp)]
  norm_num

/-- `defect / gaugeDist` for `witness7` equals `h1 (complete (Fin 7)) (movedNorm (Fin 3))`. -/
theorem defect_div_gaugeDist_witness7_eq_h1 :
    witness7.defect (movedNorm (Fin 3)) / witness7.gaugeDist (movedNorm (Fin 3)) =
      h1 (complete (Fin 7)) (movedNorm (Fin 3)) := by
  rw [defect_witness7, gaugeDist_witness7,
    h1_complete_movedNorm_fin_three (V := Fin 7) (by simp)]
  norm_num

/-- `defect / gaugeDist` for `witness8` equals `h1 (complete (Fin 8)) (movedNorm (Fin 3))`. -/
theorem defect_div_gaugeDist_witness8_eq_h1 :
    witness8.defect (movedNorm (Fin 3)) / witness8.gaugeDist (movedNorm (Fin 3)) =
      h1 (complete (Fin 8)) (movedNorm (Fin 3)) := by
  rw [defect_witness8, gaugeDist_witness8,
    h1_complete_movedNorm_fin_three (V := Fin 8) (by simp)]
  norm_num

end Sym3

/-! ## Checks at small sizes

The replicated seed at `q = 2` and `witness8` are different cochains on eight vertices, with
defects and gauge distances `(64, 24)` and `(72, 27)` and the same ratio `8 / 3`. -/

example : (Sym3.replicatedSeed 1).defect (movedNorm (Fin 3)) = 8 ∧
    (Sym3.replicatedSeed 1).gaugeDist (movedNorm (Fin 3)) = 6 := by
  rw [Sym3.defect_replicatedSeed, Sym3.gaugeDist_replicatedSeed]
  norm_num

example : (Sym3.replicatedSeed 2).defect (movedNorm (Fin 3)) = 64 ∧
    (Sym3.replicatedSeed 2).gaugeDist (movedNorm (Fin 3)) = 24 := by
  rw [Sym3.defect_replicatedSeed, Sym3.gaugeDist_replicatedSeed]
  norm_num

example : (Sym3.replicatedSeed 3).defect (movedNorm (Fin 3)) = 216 ∧
    (Sym3.replicatedSeed 3).gaugeDist (movedNorm (Fin 3)) = 54 := by
  rw [Sym3.defect_replicatedSeed, Sym3.gaugeDist_replicatedSeed]
  norm_num

example : (Sym3.replicatedSeed 2).defect (movedNorm (Fin 3)) /
      (Sym3.replicatedSeed 2).gaugeDist (movedNorm (Fin 3)) = 8 / 3 ∧
    Sym3.witness8.defect (movedNorm (Fin 3)) / Sym3.witness8.gaugeDist (movedNorm (Fin 3)) =
      8 / 3 := by
  rw [Sym3.defect_replicatedSeed, Sym3.gaugeDist_replicatedSeed, Sym3.defect_witness8,
    Sym3.gaugeDist_witness8]
  norm_num

end TauCeti
