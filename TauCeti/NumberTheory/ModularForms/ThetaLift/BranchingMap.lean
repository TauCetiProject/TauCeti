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

At each place `τ` of `Φ`, the definite top and bottom weights are the Young diagrams of their
columns twisted by the shift of the last lift. The shortened and kept columns split the top
diagram as in `TauCeti.DualWeylModule.exists_int_prodBranchingMatrix`, which gives an integer
matrix `br` with `br ∘ ρ_top(diag(g, z)) = ∏_τ z_τ ^ n_τ • ρ_bottom(g) ∘ br`, `n_τ` the definite
branching exponent, with bounded Gram norm, whose complex multiples are all the maps equivariant
for `diag(u, 1)`, `u` unitary. A fixed such matrix is the *branching map*.

## Main definitions

* `TauCeti.ThetaLift.definiteTopDiagram`, `TauCeti.ThetaLift.definiteBottomDiagram`: the Young
  diagrams of the definite weights.
* `TauCeti.ThetaLift.definiteShift`: the determinant shift of the last lift.
* `TauCeti.ThetaLift.branchingCellBound`: an explicit bound for the cells counted in the norm
  bound.
* `TauCeti.ThetaLift.IsBranchingMap`: an integer matrix is a branching map.
* `TauCeti.ThetaLift.branching`: the branching map.

## Main results

* `TauCeti.ThetaLift.rowLen_definiteTopDiagram` (and the bottom analogue): the rows of the
  diagrams.
* `TauCeti.ThetaLift.definiteTopWeight_eq_rowLen_definiteTopDiagram` (and the bottom analogue):
  the weights are the diagrams twisted by the shift.
* `TauCeti.ThetaLift.exists_isBranchingMap`: a branching map exists.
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

/-- The Young diagram of the top weight of a chain of `m + 1` definite theta lifts: it has the
definite column counts of `definiteTopWeight` as columns of height `h` below the top rank. -/
def definiteTopDiagram (k step m a g κ₁ : ℕ) : YoungDiagram :=
  ofColCounts (k + (m + 1) * (2 * step) - 1 + 1)
    (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))

/-- The Young diagram of the bottom weight: it has the kept and shortened column counts of
`definiteBottomWeight` as columns of height `h` below the corank-one rank. -/
def definiteBottomDiagram (k step m a g κ₁ : ℕ) : YoungDiagram :=
  ofColCounts (k + (m + 1) * (2 * step) - 1)
    (branchColumnCount
      (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))
      (definiteColumnCount k step (m + 1) 0 (g - step) (g - step)))

/-- The row `i` of the top diagram counts the top columns of height above `i`. -/
@[simp]
theorem rowLen_definiteTopDiagram (k step m a g κ₁ i : ℕ) :
    (definiteTopDiagram k step m a g κ₁).rowLen i =
      ∑ h ∈ Ioo i (k + (m + 1) * (2 * step) - 1 + 1),
        definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)) h := by
  rw [definiteTopDiagram, rowLen_ofColCounts]

/-- The row `i` of the bottom diagram counts the kept and shortened columns of height above `i`. -/
@[simp]
theorem rowLen_definiteBottomDiagram (k step m a g κ₁ i : ℕ) :
    (definiteBottomDiagram k step m a g κ₁).rowLen i =
      ∑ h ∈ Ioo i (k + (m + 1) * (2 * step) - 1),
        branchColumnCount
          (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))
          (definiteColumnCount k step (m + 1) 0 (g - step) (g - step)) h := by
  rw [definiteBottomDiagram, rowLen_ofColCounts]

/-- The top weight with determinant shift `e` is the top diagram twisted by `e`. -/
theorem definiteTopWeight_eq_rowLen_definiteTopDiagram (k step m a g κ₁ : ℕ) (e : ℤ)
    (i : Fin (k + (m + 1) * (2 * step) - 1 + 1)) :
    definiteTopWeight k step m a g κ₁ e i = (definiteTopDiagram k step m a g κ₁).rowLen i + e := by
  rw [definiteTopWeight_apply, columnHighestWeight_def, rowLen_definiteTopDiagram, Nat.cast_sum,
    add_comm]

/-- The bottom weight with determinant shift `e` is the bottom diagram twisted by `e`. -/
theorem definiteBottomWeight_eq_rowLen_definiteBottomDiagram (k step m a g κ₁ : ℕ) (e : ℤ)
    (i : Fin (k + (m + 1) * (2 * step) - 1)) :
    definiteBottomWeight k step m a g κ₁ e i =
      (definiteBottomDiagram k step m a g κ₁).rowLen i + e := by
  rw [definiteBottomWeight_apply, columnHighestWeight_def, rowLen_definiteBottomDiagram,
    Nat.cast_sum, add_comm]

/-- The determinant shift of the last of `m + 1` definite lifts: half the rank `k + 2 m step`
before the lift minus the last lift weight `κ₁ + 2 m g`. -/
def definiteShift (k step m g κ₁ : ℕ) : ℤ :=
  (k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ : ℤ) + m * (2 * (g : ℤ)))

/-- The determinant shift is half the old rank minus the last lift weight. -/
theorem definiteShift_def (k step m g κ₁ : ℕ) :
    definiteShift k step m g κ₁ =
      (k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ : ℤ) + m * (2 * (g : ℤ))) := (rfl)

/-- Without extra height-one columns, a definite column count vanishes below the initial rank. -/
private theorem definiteColumnCount_zero_of_lt {k step M first tail h : ℕ} (hh : h < k) :
    definiteColumnCount k step M 0 first tail h = 0 := by
  rw [definiteColumnCount_def, ite_self, zero_add]
  exact sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hj ↦ by omega

/-- At a positive height `h ≥ k` the bottom column count is at most
`(m + 1) * (3 * (g - step))`. -/
private theorem branchColumnCount_definite_le {k step m a g κ₁ h : ℕ} (hk : k ≤ h) (hh : 0 < h) :
    branchColumnCount
        (definiteColumnCount k step (m + 1) a (κ₁ - (k / 2 + step)) (2 * (g - step)))
        (definiteColumnCount k step (m + 1) 0 (g - step) (g - step)) h ≤
      (m + 1) * (3 * (g - step)) := by
  -- each lift keeps at most `g - step` columns of height `h` and shortens at most
  -- `2 * (g - step)` of height `h + 1`; the first lift and the height-one columns lie too low
  rw [branchColumnCount_def]
  refine (Nat.add_le_add_left (Nat.sub_le _ _) _).trans ?_
  have h1 : h + 1 ≠ 1 := by omega
  simp only [definiteColumnCount_def, h1, ↓reduceIte, ite_self, zero_add]
  calc _ ≤ #(range (m + 1)) • (g - step) + #(range (m + 1)) • (2 * (g - step)) :=
        add_le_add (sum_le_card_nsmul _ _ _ fun j _ ↦ by split_ifs <;> omega)
          (sum_le_card_nsmul _ _ _ fun j _ ↦ by
            split_ifs with h₁ h₂ <;> first | omega | (subst h₂; rw [zero_mul] at h₁; omega))
    _ = _ := by rw [card_range, smul_eq_mul, smul_eq_mul]; ring

/-- If the column counts `κ` are at most `B` at the positive heights `k ≤ h < n`, then at most
`n * (n * B)` cells of their diagram lie in columns of height `k ≤ h < n`. -/
private theorem card_filter_cells_ofColCounts_le {n k B : ℕ} {κ : ℕ → ℕ}
    (hB : ∀ h, k ≤ h → 0 < h → h < n → κ h ≤ B) :
    ((ofColCounts n κ).cells.filter fun x ↦
      k ≤ (ofColCounts n κ).colLen x.2 ∧ (ofColCounts n κ).colLen x.2 < n).card ≤
      n * (n * B) := by
  have hsub : ((ofColCounts n κ).cells.filter fun x ↦
      k ≤ (ofColCounts n κ).colLen x.2 ∧ (ofColCounts n κ).colLen x.2 < n) ⊆
      range n ×ˢ range ((ofColCounts n κ).rowLen (k - 1)) := by
    rintro ⟨i, j⟩ hx
    obtain ⟨hc, hk, hn⟩ := mem_filter.mp hx
    dsimp only at hk hn
    have hi : i < (ofColCounts n κ).colLen j := mem_iff_lt_colLen.mp hc
    exact mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (mem_iff_lt_rowLen.mp
        (mem_iff_lt_colLen.mpr (show k - 1 < _ by dsimp only; omega)))⟩
  refine (card_le_card hsub).trans ?_
  rw [card_product, card_range, card_range, rowLen_ofColCounts]
  refine Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ B fun h hh ↦ ?_).trans ?_)
  · simp only [mem_Ioo] at hh
    exact hB h (by omega) (by omega) hh.2
  · rw [smul_eq_mul, Nat.card_Ioo]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The explicit bound `c * (N * (N * B))` for the cells counted in the norm bound of a branching
map, with `c` the number of places, `N = k + (m + 1) * (2 * step) - 1` the bottom rank and
`B = (m + 1) * (3 * (g - step))` the bound for the bottom column counts at heights `h ≥ k`. -/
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
  rw [definiteBottomDiagram]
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
def IsBranchingMap
    (br : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ) : Prop :=
  br.map (Int.castRingHom ℂ) ≠ 0 ∧
  (∀ (T : Type) [CommRing T] (x : Φ → GL (Fin (k + (m + 1) * (2 * step) - 1)) T) (z : Φ → Tˣ),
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
          br.map (Int.castRingHom T))) ∧
  (∀ L : ℕ, ∑ τ, ((definiteBottomDiagram k step m (a τ) g (κ₁ τ)).cells.filter fun x ↦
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
            (fun τ ↦ definiteTopDiagram k step m (a τ) g (κ₁ τ)) *ᵥ ξ).re) ∧
  (∀ M : Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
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
    ∃ c : ℂ, M = c • br.map (Int.castRingHom ℂ))

/-- **Existence of the branching map.** If the final rank `k + (m + 1) * (2 * step)` is positive
and at every place the kept columns fit within the top columns, then there is a branching map for
the definite chains. -/
theorem exists_isBranchingMap (hrank : 0 < k + (m + 1) * (2 * step))
    (hle : ∀ τ, ∀ h ∈ Ioo 0 (k + (m + 1) * (2 * step) - 1 + 1),
      definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h ≤
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h) :
    ∃ br, IsBranchingMap k step m g a κ₁ br := by
  have hkept : definiteColumnCount k step (m + 1) 0 (g - step) (g - step)
      (k + (m + 1) * (2 * step) - 1) = 0 := definiteColumnCount_pred_finalRank hrank _ _
  have hν (τ : Φ) (i : ℕ) : (definiteTopDiagram k step m (a τ) g (κ₁ τ)).rowLen i =
      (ofColCounts (k + (m + 1) * (2 * step) - 1 + 1) fun h ↦
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h).rowLen i +
      (ofColCounts (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteColumnCount k step (m + 1) 0 (g - step) (g - step))).rowLen i := by
    rw [rowLen_definiteTopDiagram, rowLen_ofColCounts, rowLen_ofColCounts, ← sum_add_distrib]
    exact sum_congr rfl fun h hh ↦
      (Nat.sub_add_cancel (hle τ h (Ioo_subset_Ioo_left (Nat.zero_le i) hh))).symm
  have hκ₀ (τ : Φ) (i : ℕ) : (definiteBottomDiagram k step m (a τ) g (κ₁ τ)).rowLen i =
      ((ofColCounts (k + (m + 1) * (2 * step) - 1 + 1) fun h ↦
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h).dropRows 1).rowLen i +
      (ofColCounts (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteColumnCount k step (m + 1) 0 (g - step) (g - step))).rowLen i := by
    rw [rowLen_definiteBottomDiagram, rowLen_dropRows, rowLen_ofColCounts, rowLen_ofColCounts,
      add_comm 1 i]
    simp only [branchColumnCount_def, sum_add_distrib]
    rw [add_comm]
    congr 1
    · simpa only [Ico_add_one_left_eq_Ioo] using sum_Ico_add' (fun h ↦
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h) (i + 1)
            (k + (m + 1) * (2 * step) - 1) 1
    · refine sum_subset (Ioo_subset_Ioo_right (Nat.le_succ _)) fun h hh hout ↦ ?_
      obtain rfl : h = k + (m + 1) * (2 * step) - 1 := by simp only [mem_Ioo] at hh hout; omega
      exact hkept
  have hexp (τ : Φ) : definiteShift k step m g (κ₁ τ) +
      (((ofColCounts (k + (m + 1) * (2 * step) - 1 + 1) fun h ↦
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h -
          definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h).rowLen 0 : ℕ) : ℤ) =
        definiteBranchExponent k step m (a τ) g (κ₁ τ) := by
    have hsum := sum_columnHighestWeight_sub_sum_branchColumnCount (hle τ)
      ((k / 2 : ℕ) + (m : ℤ) * step - ((κ₁ τ : ℤ) + m * (2 * (g : ℤ))))
    rw [hkept, Nat.cast_zero, add_zero] at hsum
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
  exact ⟨br, by rw [IsBranchingMap]; exact ⟨hne, heq, hnorm, huniq⟩⟩

/-- **The branching map** of the definite chains: a fixed integer matrix satisfying
`IsBranchingMap`, when the final rank is positive and the kept columns fit within the top
columns. -/
noncomputable def branching (hrank : 0 < k + (m + 1) * (2 * step))
    (hle : ∀ τ, ∀ h ∈ Ioo 0 (k + (m + 1) * (2 * step) - 1 + 1),
      definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h ≤
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h) :
    Matrix (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1)
        (definiteBottomDiagram k step m (a τ) g (κ₁ τ)))
      (∀ τ, BoundedSSYT (k + (m + 1) * (2 * step) - 1 + 1)
        (definiteTopDiagram k step m (a τ) g (κ₁ τ))) ℤ :=
  Classical.choose (exists_isBranchingMap k step m g a κ₁ hrank hle)

/-- The branching map is a branching map. -/
theorem isBranchingMap_branching (hrank : 0 < k + (m + 1) * (2 * step))
    (hle : ∀ τ, ∀ h ∈ Ioo 0 (k + (m + 1) * (2 * step) - 1 + 1),
      definiteColumnCount k step (m + 1) 0 (g - step) (g - step) h ≤
        definiteColumnCount k step (m + 1) (a τ) (κ₁ τ - (k / 2 + step)) (2 * (g - step)) h) :
    IsBranchingMap k step m g a κ₁ (branching k step m g a κ₁ hrank hle) :=
  Classical.choose_spec (exists_isBranchingMap k step m g a κ₁ hrank hle)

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
  rw [hgl, prodSchurRep_map, prodSchurRep_map, GeneralLinearGroup.val_map_apply,
    GeneralLinearGroup.val_map_apply, ← Matrix.map_map_intCastRingHom φ br, ← Matrix.map_mul,
    ← Matrix.map_mul, hbr.2.1 _ y w, Matrix.map_smul' _ _ _ (map_mul φ), map_prod]
  simp only [← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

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
  have h1 : (Fin.snoc (1 : Fin (k + (m + 1) * (2 * step) - 1) → Tˣ) 1 :
      Fin (k + (m + 1) * (2 * step) - 1 + 1) → Tˣ) = 1 :=
    funext fun i ↦ by induction i using Fin.lastCases <;> simp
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
  (hbr.2.2.1 _ (sum_card_filter_cells_definiteBottomDiagram_le k step m g a κ₁) ξ).trans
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
`e ^ 25 x ^ 40`, and `|Φ|` is `2 ^ (22 e) ≤ (2 √x) ^ 22`, by `22 e ≤ 32 log x`, times factors
bounded by powers of `log b ≤ x ^ (1 / 100)`. Main does not yet attach the definite parameters to
admissible data. -/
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
