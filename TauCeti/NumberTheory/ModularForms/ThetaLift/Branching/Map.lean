/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.OfColCounts
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Branching
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Product
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The branching map of the definite theta-lift weights

At each place `τ` of `Φ`, the definite top and bottom weights are the Young diagrams
`TauCeti.ThetaLift.definiteTopDiagram` and `TauCeti.ThetaLift.definiteBottomDiagram` twisted by
the shift `TauCeti.ThetaLift.definiteShift` of the last lift. If at every place the kept column
counts are at most the top column counts at every positive height below the top rank, the
shortened and kept columns split the top diagram as in
`TauCeti.DualWeylModule.exists_int_prodBranchingMatrix`. This gives an integer matrix `br` with
`br ∘ ρ_top(diag(g, z)) = ∏_τ z_τ ^ n_τ • ρ_bottom(g) ∘ br`, `n_τ` the definite branching
exponent, with bounded Gram norm, whose complex multiples are all the maps equivariant for
`diag(u, 1)`, `u` unitary. A fixed such matrix is the *branching map*.

## Main definitions

* `TauCeti.ThetaLift.branchingCellBound`: an explicit bound for the cells counted in the norm
  bound.
* `TauCeti.ThetaLift.IsBranchingMap`: an integer matrix is a branching map.
* `TauCeti.ThetaLift.branching`: the branching map.

## Main results

* `TauCeti.ThetaLift.exists_isBranchingMap`: a branching map exists if at every place the kept
  column counts are at most the top column counts at every positive height below the top rank.
* `TauCeti.ThetaLift.isBranchingMap_branching`: the branching map is a branching map.
* `TauCeti.ThetaLift.IsBranchingMap.mul_prodSchurRep_diagonal_glBlockSucc`,
  `TauCeti.ThetaLift.IsBranchingMap.mul_prodSchurRep_glBlockSucc`: a branching map is
  equivariant for `diag(g, z)` and for `g ↦ diag(g, 1)` over commutative rings in any universe.
* `TauCeti.ThetaLift.sum_card_filter_cells_definiteBottomDiagram_le`: the cells counted in the
  norm bound are at most `TauCeti.ThetaLift.branchingCellBound`.
* `TauCeti.ThetaLift.pow_branchingCellBound_le_exp`: the resulting constant is at most
  `exp (x ^ 70)` under explicit size conditions on the parameters.
* `TauCeti.ThetaLift.IsBranchingMap.gram_le_of_pow_le`,
  `TauCeti.ThetaLift.IsBranchingMap.gram_le_exp`: the `exp (x ^ 70)` Gram bound under explicit
  size conditions on the parameters.

## Provenance

The predicate, its existence and the chosen map follow `New.Data.IsBranchingMap`,
`New.Data.exists_isBranchingMap` and `New.Data.branching` in [ShortProof], and the cell bound
follows `New.Data.exists_sum_columnsY_le_and_pow_le_exp`. Two deviations: the norm clause is the
one of `TauCeti.DualWeylModule.exists_int_prodBranchingMatrix`, in terms of any bound `L` for the
cells of the bottom diagrams in columns of height `k ≤ h < N`, with `exp(x ^ 70)` derived from
explicit size conditions; and the equivariance is stated over every commutative ring in `Type`,
then transported to every universe.

## References

* [ShortProof]: [grh-lean](https://github.com/lsernau/grh-lean),
  `grh/src/New/UpperBound/Objects/Columns.lean` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset Matrix YoungDiagram TauCeti.DualWeylModule

namespace TauCeti.ThetaLift

/-- The explicit bound `c * (N * (N * B))` for the cells counted in the norm bound of a branching
map, with `c` the number of places, `N = k + (m + 1) * (2 * step) - 1` the bottom rank and
`B = (m + 1) * (3 * (g - step))` the bound for the bottom column counts at the positive heights
`h ≥ k`. -/
def branchingCellBound (c k step m g : ℕ) : ℕ :=
  c * ((k + (m + 1) * (2 * step) - 1) *
    ((k + (m + 1) * (2 * step) - 1) * ((m + 1) * (3 * (g - step)))))

/-- The cell bound is `c * (N * (N * B))`, `N` the bottom rank and `B` the column bound. -/
theorem branchingCellBound_def (c k step m g : ℕ) :
    branchingCellBound c k step m g = c * ((k + (m + 1) * (2 * step) - 1) *
      ((k + (m + 1) * (2 * step) - 1) * ((m + 1) * (3 * (g - step))))) := (rfl)

/-- **The cell bound is small.** If `16 ≤ x`, `c ≤ x ^ 12`, the bottom rank
`N = k + (m + 1) * (2 * step) - 1` is at most `x ^ 6`, `m + 1 ≤ x` and `g ≤ x ^ 41`, then
`L = branchingCellBound c k step m g` satisfies `((L ^ L) ^ 3) ^ 2 ≤ exp (x ^ 70)`. -/
theorem pow_branchingCellBound_le_exp {c k step m g : ℕ} {x : ℝ} (hx : 16 ≤ x)
    (hc : (c : ℝ) ≤ x ^ 12) (hN : ((k + (m + 1) * (2 * step) - 1 : ℕ) : ℝ) ≤ x ^ 6)
    (hm : (m : ℝ) + 1 ≤ x) (hg : (g : ℝ) ≤ x ^ 41) :
    ((((branchingCellBound c k step m g : ℕ) : ℝ) ^ branchingCellBound c k step m g) ^ 3) ^ 2 ≤
      Real.exp (x ^ 70) := by
  -- `L ≤ 3 x ^ 66`, so `log (((L ^ L) ^ 3) ^ 2) = 6 L log L ≤ 1188 x ^ 67 ≤ x ^ 70`
  set L := branchingCellBound c k step m g with hLdef
  have hL : (L : ℝ) ≤ 3 * x ^ 66 := by
    have hg' : ((g - step : ℕ) : ℝ) ≤ x ^ 41 := (Nat.cast_le.mpr (Nat.sub_le g step)).trans hg
    rw [hLdef, branchingCellBound_def]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    calc _ ≤ x ^ 12 * (x ^ 6 * (x ^ 6 * (x * (3 * x ^ 41)))) := by gcongr
      _ = 3 * x ^ 66 := by ring
  rcases Nat.eq_zero_or_pos L with h0 | hpos
  · rw [h0, Nat.cast_zero, pow_zero, one_pow, one_pow]
    exact Real.one_le_exp (by positivity)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hpos
  have : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hpos)
  have hlog : Real.log L ≤ 66 * x := by
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have hx' := Real.log_le_sub_one_of_pos (show 0 < x by linarith)
    calc Real.log L ≤ Real.log (3 * x ^ 66) := Real.log_le_log hLpos hL
      _ = Real.log 3 + 66 * Real.log x := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
      _ ≤ 66 * x := by linarith
  rw [← pow_mul, ← pow_mul, ← Real.exp_log hLpos, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have hx3 : (16 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  push_cast
  calc (L : ℝ) * 6 * Real.log L ≤ 3 * x ^ 66 * 6 * (66 * x) := by gcongr
    _ = 1188 * x ^ 67 := by ring
    _ ≤ x ^ 3 * x ^ 67 := by gcongr; linarith
    _ = x ^ 70 := by ring

/-- The row `i` of the bottom diagram is the row `i + 1` of the diagram of the shortened columns
plus the row `i` of the diagram of the kept columns. -/
private theorem rowLen_definiteBottomDiagram_eq_dropRows (k step m a g κ₁ i : ℕ) :
    (definiteBottomDiagram k step m a g κ₁).rowLen i =
      ((ofColCounts (k + (m + 1) * (2 * step) - 1 + 1) fun h ↦
        definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h).dropRows 1).rowLen i +
      (ofColCounts (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteColumnCount k step (m + 1) 0 (g - step) (g - step))).rowLen i := by
  rw [rowLen_definiteBottomDiagram, rowLen_dropRows, rowLen_ofColCounts, rowLen_ofColCounts,
    add_comm 1 i]
  simp only [branchColumnCount_def, sum_add_distrib]
  rw [add_comm]
  congr 1
  · simpa only [Ico_add_one_left_eq_Ioo] using sum_Ico_add' (fun h ↦
      definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)) h -
        definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h) (i + 1)
          (k + (m + 1) * (2 * step) - 1) 1
  · refine sum_subset (Ioo_subset_Ioo_right (Nat.le_succ _)) fun h hh hout ↦ ?_
    -- the extra height is the bottom rank, which lies above `i`, so the final rank is positive
    simp only [mem_Ioo] at hh hout
    obtain rfl : h = k + (m + 1) * (2 * step) - 1 := by omega
    exact definiteColumnCount_pred_finalRank (by omega) _ _

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (k step m g : ℕ) (a κ₁ : Φ → ℕ)

omit [DecidableEq Φ] in
/-- **Explicit bound for the norm count.** Summed over the places, at most
`branchingCellBound |Φ| k step m g` cells of the bottom diagrams lie in columns of height
`k ≤ h < N`, `N = k + (m + 1) * (2 * step) - 1` the bottom rank. -/
theorem sum_card_filter_cells_definiteBottomDiagram_le :
    ∑ τ, ((definiteBottomDiagram k step m (a τ) g (κ₁ τ)).cells.filter fun x ↦
        k ≤ (definiteBottomDiagram k step m (a τ) g (κ₁ τ)).colLen x.2 ∧
          (definiteBottomDiagram k step m (a τ) g (κ₁ τ)).colLen x.2 <
            k + (m + 1) * (2 * step) - 1).card ≤
      branchingCellBound (Fintype.card Φ) k step m g := by
  rw [branchingCellBound_def, ← smul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun τ _ ↦ ?_
  rw [definiteBottomDiagram_def]
  exact card_filter_cells_ofColCounts_le fun h hk hh _ ↦ branchColumnCount_definite_le hk hh

variable [∀ τ, DecidableEq (BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
    (definiteTopDiagram k step m (a τ) g (κ₁ τ)))]
  [∀ τ, DecidableEq (BoundedSSYT (k + (m + 1) * (2 * step) - 1)
    (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))]

/-- An integer matrix `br` from the tableau coordinates of the top weights to those of the
bottom weights of the definite chains at the places `τ` is a **branching map** if its complex
points are nonzero; if over every commutative ring
`br ∘ ρ_top(diag(g, z)) = ∏_τ z_τ ^ n_τ • ρ_bottom(g) ∘ br`, with `n_τ` the definite branching
exponent; if its squared operator norm for the Gram norms is at most `((L ^ L) ^ 3) ^ 2`
whenever `L` bounds the total number of cells of the bottom diagrams lying in columns of height
`k ≤ h < N`, `N = k + (m + 1) * (2 * step) - 1` the bottom rank; and if every complex
matrix equivariant for `diag(u, 1)`, `u` unitary, is a complex multiple of `br`. -/
structure IsBranchingMap
    (br : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ) : Prop where
  /-- The complex points of a branching map are nonzero. -/
  ne_zero : br.map (Int.castRingHom ℂ) ≠ 0
  /-- Over every commutative ring `T` in `Type`, a branching map intertwines
  `ρ_top(diag(g, z))` with `∏_τ z_τ ^ n_τ • ρ_bottom(g)`. -/
  mul_prodSchurRep : ∀ (T : Type) [CommRing T]
      (x : Φ → GL (Fin (k + (m + 1) * (2 * step) - 1)) T) (z : Φ → Tˣ),
    br.map (Int.castRingHom T) *
        (prodSchurRep (R := T) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
          (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ))
          (fun τ ↦ GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) *
            glBlockSucc T _ (x τ)) : Matrix _ _ T) =
      (∏ τ, ((z τ ^ definiteBranchExponent k step m (a τ) g (κ₁ τ) : Tˣ) : T)) •
        ((prodSchurRep (R := T) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1)
          (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ)) x : Matrix _ _ T) *
          br.map (Int.castRingHom T))
  /-- If `L` bounds the cells of the bottom diagrams in columns of height `k ≤ h < N`, then the
  squared Gram norm of `br ξ` is at most `((L ^ L) ^ 3) ^ 2` times that of `ξ`. -/
  gram_le : ∀ L : ℕ, ∑ τ, ((definiteBottomDiagram k step m (a τ) g (κ₁ τ)).cells.filter fun x ↦
        k ≤ (definiteBottomDiagram k step m (a τ) g (κ₁ τ)).colLen x.2 ∧
          (definiteBottomDiagram k step m (a τ) g (κ₁ τ)).colLen x.2 <
            k + (m + 1) * (2 * step) - 1).card ≤ L →
    ∀ ξ : (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) → ℂ,
      (star (br.map (Int.castRingHom ℂ) *ᵥ ξ) ⬝ᵥ
          prodGramMatrix ℂ (fun _ ↦ k + (m + 1) * (2 * step) - 1)
            (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ)) *ᵥ
            (br.map (Int.castRingHom ℂ) *ᵥ ξ)).re ≤
        (((L : ℝ) ^ L) ^ 3) ^ 2 *
          (star ξ ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
            (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ)) *ᵥ ξ).re
  /-- Every complex matrix intertwining `ρ_top(diag(u, 1))` with `ρ_bottom(u)` for all unitary
  `u` is a complex multiple of a branching map. -/
  eq_smul_of_intertwines : ∀ M : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℂ,
    (∀ u : Φ → unitaryGroup (Fin (k + (m + 1) * (2 * step) - 1)) ℂ,
      M * (prodSchurRep (R := ℂ) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
          (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ))
          (fun τ ↦ glBlockSucc ℂ _ (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
        (prodSchurRep (R := ℂ) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1)
          (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ))
          (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * M) →
    ∃ c : ℂ, M = c • br.map (Int.castRingHom ℂ)

/-- **Existence of the branching map.** If at every place the kept columns fit within the top
columns at every positive height below the top rank, then there is a branching map for the
definite chains. -/
theorem exists_isBranchingMap
    (hle : ∀ τ, ∀ h ∈ Ioo 0 (k + (m + 1) * (2 * step) - 1 + 1),
      definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h ≤
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h) :
    ∃ br, IsBranchingMap k step m g a κ₁ br := by
  have hν (τ : Φ) (i : ℕ) : (definiteTopDiagram k step m (a τ) g (κ₁ τ)).rowLen i =
      (ofColCounts (k + (m + 1) * (2 * step) - 1 + 1) fun h ↦
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h).rowLen i +
      (ofColCounts (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteColumnCount k step (m + 1) 0 (g - step) (g - step))).rowLen i := by
    rw [rowLen_definiteTopDiagram, rowLen_ofColCounts, rowLen_ofColCounts, ← sum_add_distrib]
    exact sum_congr rfl fun h hh ↦
      (Nat.sub_add_cancel (hle τ h (Ioo_subset_Ioo_left (Nat.zero_le i) hh))).symm
  have hκ₀ (τ : Φ) := rowLen_definiteBottomDiagram_eq_dropRows k step m (a τ) g (κ₁ τ)
  -- the kept columns of full bottom height vanish if the bottom rank is positive, and otherwise
  -- the bottom weight is empty, so they never change the bottom weight
  have hz (b : ℕ → ℕ) (e : ℤ) (i : Fin (k + (m + 1) * (2 * step) - 1)) :
      columnHighestWeight (k + (m + 1) * (2 * step) - 1) b (e +
        definiteColumnCount k step (m + 1) 0 (g - step) (g - step)
          (k + (m + 1) * (2 * step) - 1)) i =
        columnHighestWeight (k + (m + 1) * (2 * step) - 1) b e i := by
    have hi := i.isLt
    rw [definiteColumnCount_pred_finalRank (by omega), Nat.cast_zero, add_zero]
  have hexp (τ : Φ) : definiteShift k step m g (κ₁ τ) +
      (((ofColCounts (k + (m + 1) * (2 * step) - 1 + 1) fun h ↦
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h).rowLen 0 : ℕ) : ℤ) =
        definiteBranchExponent k step m (a τ) g (κ₁ τ) := by
    have hsum := sum_columnHighestWeight_sub_sum_branchColumnCount (hle τ)
      ((k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ τ : ℤ) + m * (2 * (g : ℤ))))
    simp only [hz] at hsum
    rw [definiteShift_def, definiteBranchExponent_def]
    simp only [definiteTopWeight_apply, definiteBottomWeight_apply]
    rw [hsum, rowLen_ofColCounts, Nat.cast_sum]
  obtain ⟨br, hne, heq, hnorm, huniq⟩ := exists_int_prodBranchingMatrix (q := fun _ ↦ k)
    (N := fun _ ↦ k + (m + 1) * (2 * step) - 1) (fun τ ↦ definiteShift k step m g (κ₁ τ))
    hν hκ₀ (fun _ ↦ Nat.le_of_lt_succ (colLen_zero_ofColCounts_lt (Nat.succ_pos _) _))
    (fun _ ↦ Nat.le_of_lt_succ (colLen_zero_ofColCounts_lt (Nat.succ_pos _) _)) fun _ i _ ↦ by
      rw [rowLen_ofColCounts, rowLen_ofColCounts]
      exact sum_subset (Ioo_subset_Ioo_left (Nat.zero_le i)) fun h hh hout ↦
        definiteColumnCount_zero_of_lt (by simp only [mem_Ioo] at hh hout; omega)
  simp only [hexp] at heq
  exact ⟨br, ⟨hne, heq, hnorm, huniq⟩⟩

/-- **The branching map** of the definite chains: a fixed integer matrix satisfying
`IsBranchingMap`, when the kept columns fit within the top columns. -/
noncomputable def branching
    (hle : ∀ τ, ∀ h ∈ Ioo 0 (k + (m + 1) * (2 * step) - 1 + 1),
      definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h ≤
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h) :
    Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ :=
  Classical.choose (exists_isBranchingMap k step m g a κ₁ hle)

/-- The branching map is a branching map. -/
theorem isBranchingMap_branching
    (hle : ∀ τ, ∀ h ∈ Ioo 0 (k + (m + 1) * (2 * step) - 1 + 1),
      definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h ≤
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h) :
    IsBranchingMap k step m g a κ₁ (branching k step m g a κ₁ hle) :=
  Classical.choose_spec (exists_isBranchingMap k step m g a κ₁ hle)

variable {k step m g a κ₁} in
/-- **Base change to every universe.** A branching map intertwines
`ρ_top(diag(g, z))` with `∏_τ z_τ ^ n_τ • ρ_bottom(g)` over every commutative ring `T`, in any
universe. -/
theorem IsBranchingMap.mul_prodSchurRep_diagonal_glBlockSucc
    {br : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ}
    (hbr : IsBranchingMap k step m g a κ₁ br) (T : Type*) [CommRing T]
    (x : Φ → GL (Fin (k + (m + 1) * (2 * step) - 1)) T) (z : Φ → Tˣ) :
    br.map (Int.castRingHom T) *
        (prodSchurRep (R := T) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
          (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ))
          (fun τ ↦ GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) *
            glBlockSucc T _ (x τ)) : Matrix _ _ T) =
      (∏ τ, ((z τ ^ definiteBranchExponent k step m (a τ) g (κ₁ τ) : Tˣ) : T)) •
        ((prodSchurRep (R := T) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1)
          (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ)) x : Matrix _ _ T) *
          br.map (Int.castRingHom T)) := by
  let s : Set T :=
    (Set.range fun p : Φ × Fin _ × Fin _ ↦ (x p.1).val p.2.1 p.2.2) ∪
      (Set.range fun p : Φ × Fin _ × Fin _ ↦ (x p.1)⁻¹.val p.2.1 p.2.2) ∪
      (Set.range fun τ ↦ (z τ : T)) ∪ Set.range fun τ ↦ (((z τ)⁻¹ : Tˣ) : T)
  -- the entries of `x`, `x⁻¹`, `z` and `z⁻¹` generate a countable subring of `T`, which is
  -- isomorphic to a ring in `Type`, where the defining identity applies
  obtain ⟨R, _, φ, hφ, hs⟩ : ∃ (R : Type) (_ : CommRing R) (φ : R →+* T),
      Function.Injective φ ∧ s ⊆ φ.range := by
    have : Countable s := (((Set.countable_range _).union (Set.countable_range _)).union
      (Set.countable_range _)).union (Set.countable_range _)
    let e := Shrink.ringEquiv (Algebra.adjoin ℤ s)
    exact ⟨Shrink.{0} (Algebra.adjoin ℤ s), inferInstance,
      (Algebra.adjoin ℤ s).val.toRingHom.comp e.toRingHom, Subtype.val_injective.comp e.injective,
      fun t ht ↦ ⟨e.symm ⟨t, Algebra.subset_adjoin ht⟩, by simp⟩⟩
  choose y hy using fun τ ↦ (GeneralLinearGroup.mem_range_map_iff_of_injective (g := x τ) hφ).2
    ⟨fun i j ↦ hs (Or.inl (Or.inl (Or.inl ⟨(τ, i, j), rfl⟩))),
      fun i j ↦ hs (Or.inl (Or.inl (Or.inr ⟨(τ, i, j), rfl⟩)))⟩
  choose w hw using fun τ ↦ exists_units_map_eq_of_mem_range hφ (u := z τ)
    (hs (Or.inl (Or.inr ⟨τ, rfl⟩))) (hs (Or.inr ⟨τ, rfl⟩))
  clear hs s
  obtain rfl : x = fun τ ↦ GeneralLinearGroup.map φ (y τ) := funext fun τ ↦ (hy τ).symm
  obtain rfl : z = fun τ ↦ Units.map (φ : R →* T) (w τ) := funext fun τ ↦ (hw τ).symm
  have hgl : (fun τ ↦ GeneralLinearGroup.diagonal
      (Fin.snoc 1 (Units.map (φ : R →* T) (w τ))) *
      glBlockSucc T _ (GeneralLinearGroup.map φ (y τ))) = fun τ ↦ GeneralLinearGroup.map φ
        (GeneralLinearGroup.diagonal (Fin.snoc 1 (w τ)) * glBlockSucc _ _ (y τ)) :=
    funext fun τ ↦ by
      rw [map_mul, map_diagGL, RingHom.map_glBlockSucc, ← Function.comp_def (Units.map _),
        Fin.comp_snoc]
      simp only [map_comp_one]
  -- map the identity over `R` to `T`, then bring both sides to the same normal form
  have h := congrArg (fun M ↦ M.map φ) (hbr.mul_prodSchurRep R y w)
  simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul φ), map_map_intCastRingHom,
    map_prod] at h
  rw [hgl, prodSchurRep_map, prodSchurRep_map]
  simp only [GeneralLinearGroup.val_map_apply, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
  exact h

variable {k step m g a κ₁} in
/-- A branching map intertwines `g ↦ ρ_top(diag(g, 1))` with `ρ_bottom` over every commutative
ring, in any universe. -/
theorem IsBranchingMap.mul_prodSchurRep_glBlockSucc
    {br : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ}
    (hbr : IsBranchingMap k step m g a κ₁ br) (T : Type*) [CommRing T]
    (x : Φ → GL (Fin (k + (m + 1) * (2 * step) - 1)) T) :
    br.map (Int.castRingHom T) *
        (prodSchurRep (R := T) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
          (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ))
          (fun τ ↦ glBlockSucc T _ (x τ)) : Matrix _ _ T) =
      (prodSchurRep (R := T) (N := fun _ ↦ k + (m + 1) * (2 * step) - 1)
          (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ))
          (fun τ ↦ definiteShift k step m g (κ₁ τ)) x : Matrix _ _ T) *
        br.map (Int.castRingHom T) := by
  have hinit : Fin.init (1 : Fin (k + (m + 1) * (2 * step) - 1 + 1) → Tˣ) = 1 :=
    funext fun i ↦ by rw [Fin.init, Pi.one_apply, Pi.one_apply]
  have h1 : (Fin.snoc (1 : Fin (k + (m + 1) * (2 * step) - 1) → Tˣ) 1 :
      Fin (k + (m + 1) * (2 * step) - 1 + 1) → Tˣ) = 1 := by
    conv_rhs => rw [← Fin.snoc_init_self (1 : Fin (k + (m + 1) * (2 * step) - 1 + 1) → Tˣ)]
    rw [hinit, Pi.one_apply]
  simpa only [Pi.one_apply, h1, map_one, one_mul, _root_.one_zpow, Units.val_one, prod_const_one,
    one_smul] using hbr.mul_prodSchurRep_diagonal_glBlockSucc T x 1

variable {k step m g a κ₁} in
open scoped ComplexOrder in
/-- A branching map satisfies the Gram bound with any constant `C ≥ ((L ^ L) ^ 3) ^ 2`, where
`L = branchingCellBound |Φ| k step m g` is the explicit bound for the cells of its norm clause. -/
theorem IsBranchingMap.gram_le_of_pow_le
    {br : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ}
    (hbr : IsBranchingMap k step m g a κ₁ br) {C : ℝ}
    (hC : ((((branchingCellBound (Fintype.card Φ) k step m g : ℕ) : ℝ) ^
      branchingCellBound (Fintype.card Φ) k step m g) ^ 3) ^ 2 ≤ C)
    (ξ : (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) → ℂ) :
    (star (br.map (Int.castRingHom ℂ) *ᵥ ξ) ⬝ᵥ
        prodGramMatrix ℂ (fun _ ↦ k + (m + 1) * (2 * step) - 1)
          (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ)) *ᵥ
          (br.map (Int.castRingHom ℂ) *ᵥ ξ)).re ≤
      C * (star ξ ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
          (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ)) *ᵥ ξ).re :=
  (hbr.gram_le _ (sum_card_filter_cells_definiteBottomDiagram_le k step m g a κ₁) ξ).trans
    (mul_le_mul_of_nonneg_right hC
      ((posDef_prodGramMatrix_complex _).posSemidef.re_dotProduct_nonneg ξ))

variable {k step m g a κ₁} in
/-- **The `exp (x ^ 70)` Gram bound.** If `16 ≤ x`, `|Φ| ≤ x ^ 12`, the bottom rank
`k + (m + 1) * (2 * step) - 1` is at most `x ^ 6`, `m + 1 ≤ x` and the half-gap `g` is at most
`x ^ 41`, then the squared operator norm of a branching map for the Gram norms is at most
`exp (x ^ 70)`.

These hold for the sizes of admissible data in Section 2.2 of the source, where
`x ≥ (log b) ^ 100 ≥ 64 ^ 100`: the chain length is `m ≈ 2 ^ e ≤ 2 √x`, the initial rank
`k ≈ 3 ^ e' ≤ 3 x ^ 5`, the final rank at most `e ^ 12 x ^ 5.5`, the half-gap at most
`e ^ 25 x ^ 40`, and `|Φ|` is `2 ^ (22 e) = (2 ^ e) ^ 22 ≤ (2 √x) ^ 22` times factors bounded
by powers of `log b ≤ x ^ (1 / 100)`. -/
theorem IsBranchingMap.gram_le_exp
    {br : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ}
    (hbr : IsBranchingMap k step m g a κ₁ br) {x : ℝ} (hx : 16 ≤ x)
    (hΦ : (Fintype.card Φ : ℝ) ≤ x ^ 12)
    (hN : ((k + (m + 1) * (2 * step) - 1 : ℕ) : ℝ) ≤ x ^ 6) (hm : (m : ℝ) + 1 ≤ x)
    (hg : (g : ℝ) ≤ x ^ 41)
    (ξ : (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) → ℂ) :
    (star (br.map (Int.castRingHom ℂ) *ᵥ ξ) ⬝ᵥ
        prodGramMatrix ℂ (fun _ ↦ k + (m + 1) * (2 * step) - 1)
          (fun τ ↦ definiteBottomDiagram k step m (a τ) g (κ₁ τ)) *ᵥ
          (br.map (Int.castRingHom ℂ) *ᵥ ξ)).re ≤
      Real.exp (x ^ 70) * (star ξ ⬝ᵥ prodGramMatrix ℂ (fun _ ↦ k + (m + 1) * (2 * step) - 1 + 1)
          (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ)) *ᵥ ξ).re :=
  hbr.gram_le_of_pow_le (pow_branchingCellBound_le_exp hx hΦ hN hm hg) ξ

end TauCeti.ThetaLift
