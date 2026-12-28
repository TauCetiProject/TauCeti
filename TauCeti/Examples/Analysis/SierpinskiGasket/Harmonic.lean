/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.CornerValues
public import TauCeti.Analysis.SierpinskiGasket.Energy.Limit
import TauCeti.Analysis.SierpinskiGasket.Dirichlet
import TauCeti.Examples.Analysis.SierpinskiGasket.Energy

/-!
# The harmonic function on the Sierpiński gasket with corner values `(1, 0, 0)`

Worked checks of the harmonic functions on the Sierpiński gasket, with corners `p₀, p₁, p₂`, side
midpoints `qᵢ = midpoint(pᵢ₊₁, pᵢ₊₂)`, cell maps `Fᵢ` and level energies `E_m`. Let `h` be a
harmonic function with corner values `(1, 0, 0)`; by the solution of the harmonic Dirichlet
problem there is one, and only one continuous on the gasket.

* *Values.* `h` takes the values `1/5, 2/5, 2/5` at `q₀, q₁, q₂` (`apply_midpoint`), so among the
  six vertices of level `1` it vanishes only at `p₁` and `p₂` (`eq_zero_iff_of_mem_vertices_one`).
* *Energy.* `E_m(h) = 2` for every `m`, so `E(h) = 2` (`energyLimit_eq_two`). The restrictions of
  `h` to the three cells of level `1` have energies `18/25, 6/25, 6/25`
  (`energyLimit_comp_cellMap`), in agreement with the self-similarity of the energy:
  `(5/3) (18/25 + 6/25 + 6/25) = 2`.
* *Level `1` does not suffice.* The function equal to `h` at the vertices of level `1` and to `0`
  elsewhere is harmonic in the network of level `1` off the corners (`harmonicAt_indicator`) and
  has `E₁ = E₀` (`energy_one_indicator`), but `E₂ > E₁` (`energy_one_indicator_lt`), so it is not
  harmonic on the gasket (`not_isHarmonic_indicator`).
* *Constants.* The harmonic function with corner values `(1, 1, 1)` is the constant `1` on the
  gasket (`harmonicCornerEquiv_symm_one`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Theorem 4.7 and Corollary 6.14.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eq. (6) and the `(2/5, 1/5)` law on p. 1200.
-/

public section

noncomputable section

namespace TauCeti.Examples.SierpinskiGasketHarmonic

open TauCeti SierpinskiGasket

variable {h : Plane → ℝ}

/-! ### Values on the vertices of level `1` -/

/-- A harmonic function with corner values `(1, 0, 0)` takes the values `1/5, 2/5, 2/5` at the
side midpoints `q₀, q₁, q₂`. -/
theorem apply_midpoint (hh : IsHarmonic h) (hb : h ∘ corner = ![1, 0, 0]) (i : Fin 3) :
    h (midpoint ℝ (corner (i + 1)) (corner (i + 2))) = ![1 / 5, 2 / 5, 2 / 5] i := by
  have hc (j : Fin 3) : h (corner j) = (![1, 0, 0] : Fin 3 → ℝ) j := congrFun hb j
  have := followsRule_iff.1 (isHarmonic_iff_followsRule.1 hh) [] i
  simp only [IFS.wordMap_nil, id, hc] at this
  rw [this]
  fin_cases i <;> norm_num

/-- The corner values of the restrictions of `h` to the three cells of level `1`:
`(1, 2/5, 2/5)`, `(2/5, 0, 1/5)` and `(2/5, 1/5, 0)`. -/
theorem apply_cellMap_corner (hh : IsHarmonic h) (hb : h ∘ corner = ![1, 0, 0]) (i j : Fin 3) :
    h (cellMap i (corner j)) =
      !![1, 2 / 5, 2 / 5; 2 / 5, 0, 1 / 5; 2 / 5, 1 / 5, 0] i j := by
  have := congrFun ((isHarmonic_iff_followsRule.1 hh).comp_cellMap_comp_corner i) j
  rw [ruleMatrix_mulVec_apply, hb] at this
  simp only [Function.comp_apply] at this
  rw [this]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three]

/-- Among the vertices of level `1`, a harmonic function with corner values `(1, 0, 0)` vanishes
only at the corners `p₁` and `p₂`. -/
theorem eq_zero_iff_of_mem_vertices_one (hh : IsHarmonic h) (hb : h ∘ corner = ![1, 0, 0])
    {x : Plane} (hx : x ∈ vertices 1) : h x = 0 ↔ x = corner 1 ∨ x = corner 2 := by
  constructor
  · obtain ⟨i, y, hy, rfl⟩ := mem_vertices_succ.1 hx
    obtain ⟨j, rfl⟩ := mem_vertices_zero.1 hy
    rw [apply_cellMap_corner hh hb]
    fin_cases i <;> fin_cases j <;> simp
  · rintro (rfl | rfl)
    · simpa using congrFun hb 1
    · simpa using congrFun hb 2

/-! ### Energy -/

/-- **The energy is `2`.** A harmonic function with corner values `(1, 0, 0)` has energy `2`. -/
theorem energyLimit_eq_two (hh : IsHarmonic h) (hb : h ∘ corner = ![1, 0, 0]) :
    energyLimit h = 2 := by
  have hc (j : Fin 3) : h (corner j) = (![1, 0, 0] : Fin 3 → ℝ) j := congrFun hb j
  simp only [energyLimit_def, (isHarmonic_iff h).1 hh, ciSup_const,
    SierpinskiGasketEnergy.energy_zero_eq_two (hc 0) (hc 1) (hc 2)]
  norm_num

/-- The restrictions of `h` to the three cells of level `1` have energies `18/25, 6/25, 6/25`,
which add up to `3/5` of the energy of `h`. -/
theorem energyLimit_comp_cellMap (hh : IsHarmonic h) (hb : h ∘ corner = ![1, 0, 0])
    (i : Fin 3) :
    energyLimit (h ∘ cellMap i) = ENNReal.ofReal (![18 / 25, 6 / 25, 6 / 25] i) := by
  have hi : IsHarmonic (h ∘ cellMap i) :=
    isHarmonic_iff_followsRule.2 ((isHarmonic_iff_followsRule.1 hh).comp_cellMap i)
  simp only [energyLimit_def, (isHarmonic_iff _).1 hi, ciSup_const, energy_zero, Fin.sum_univ_three,
    Function.comp_apply, apply_cellMap_corner hh hb]
  fin_cases i <;> norm_num

/-! ### Harmonicity at level `1` does not imply harmonicity

The function equal to `h` at the vertices of level `1` and to `0` at every other point is
`(vertices 1 : Set Plane).indicator h`. -/

/-- If `h` is harmonic, then the function equal to `h` at the vertices of level `1` and to `0`
elsewhere is harmonic in the network of level `1` at each of its vertices other than the
corners. -/
theorem harmonicAt_indicator (hh : IsHarmonic h) (x : ↥(vertices 1)) (hx : x.val ∉ vertices 0) :
    (levelNetwork 1).HarmonicAt (fun y ↦ (vertices 1 : Set Plane).indicator h y) x := by
  rw [funext fun y : ↥(vertices 1) ↦ Set.indicator_of_mem (Finset.mem_coe.2 y.property) h]
  exact isHarmonic_def.1 hh 1 x hx

/-- If `h` is harmonic, then the function equal to `h` at the vertices of level `1` and to `0`
elsewhere has `E₁ = E₀`. -/
theorem energy_one_indicator (hh : IsHarmonic h) :
    energy 1 ((vertices 1 : Set Plane).indicator h) =
      energy 0 ((vertices 1 : Set Plane).indicator h) :=
  (harmonicAt_levelNetwork_iff_energy_eq 1 _).1 (harmonicAt_indicator hh)

/-- **The energy jumps at level `2`.** For `h` harmonic with corner values `(1, 0, 0)`, the
function equal to `h` at the vertices of level `1` and to `0` elsewhere has `E₁ < E₂`. -/
theorem energy_one_indicator_lt (hh : IsHarmonic h) (hb : h ∘ corner = ![1, 0, 0]) :
    energy 1 ((vertices 1 : Set Plane).indicator h) <
      energy 2 ((vertices 1 : Set Plane).indicator h) := by
  refine (energy_le_energy_succ 1 _).lt_of_ne fun he ↦ ?_
  -- The rule fails at the midpoint of the side opposite `p₁` in the cell `F₀`.
  have hr := (energy_succ_eq_iff 1 _).1 he.symm ![0] 1
  have hv (j : Fin 3) :
      (vertices 1 : Set Plane).indicator h (cellMap 0 (corner j)) = ![1, 2 / 5, 2 / 5] j := by
    rw [Set.indicator_of_mem (cellMap_mem_vertices_succ 0 (corner_mem_vertices 0 j)),
      apply_cellMap_corner hh hb]
    fin_cases j <;> rfl
  rw [Set.indicator_of_notMem (wordMap_midpoint_notMem_vertices ![0] 1)] at hr
  simp only [List.ofFn_succ, List.ofFn_zero, IFS.wordMap_cons, IFS.wordMap_nil, Function.comp_apply,
    id, sierpinskiIFS_apply, Matrix.cons_val_zero, hv] at hr
  norm_num at hr

/-- For `h` harmonic with corner values `(1, 0, 0)`, the function equal to `h` at the vertices of
level `1` and to `0` elsewhere is not harmonic on the gasket. -/
theorem not_isHarmonic_indicator (hh : IsHarmonic h) (hb : h ∘ corner = ![1, 0, 0]) :
    ¬IsHarmonic ((vertices 1 : Set Plane).indicator h) := fun ht ↦
  (energy_one_indicator_lt hh hb).ne
    (((isHarmonic_iff _).1 ht 1).trans ((isHarmonic_iff _).1 ht 2).symm)

/-! ### Constants -/

/-- The harmonic function on the gasket with corner values `(1, 1, 1)` is the constant `1`. -/
theorem harmonicCornerEquiv_symm_one {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K) :
    (harmonicCornerEquiv hK).symm 1 = ⟨1, one_mem_harmonicSubmodule K⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  ext i
  simp

end TauCeti.Examples.SierpinskiGasketHarmonic
