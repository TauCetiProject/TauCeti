/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy

/-!
# Effective resistance on the level networks of the Sierpiński gasket

The level-`0` network `levelNetwork 0` is the triangle on the corners `p₀, p₁, p₂` with unit
conductances, so its Dirichlet energy is the sum of the squared differences along the three sides
(`dirichletEnergy_levelNetwork_zero`). A potential equal to `1` at `pᵢ` and `0` at `pⱼ`, with value
`t` at the third corner, has energy `1 + t^2 + (1 - t)^2 ≥ 3/2`, with equality at `t = 1/2`. By
Dirichlet's principle the effective conductance between two corners is `3/2`, so the effective
resistance between them is `2/3` (`effResistance_levelNetwork_zero_corner`).

The conductance factor `(5/3)^m` of `levelNetwork m` is the one for which the least level-`(m+1)`
energy of an extension of a function on `V_m` is its level-`m` energy, so `2/3` is the effective
resistance between two corners in every level network (Strichartz, p. 1203). The comparison
principles of the network library turn such energy statements into statements about effective
resistances: `TauCeti.ElectricalNetwork.effResistance_eq_of_isLeast_dirichletEnergy` gives equal
effective resistances from the least energy of an extension, and
`TauCeti.ElectricalNetwork.mul_effResistance_le_of_mul_dirichletEnergy_comp_le` turns a lower bound
`E_n(f) ≥ c E₀(f ∘ F_w)` into the bound `c R_n(F_w pᵢ, F_w pⱼ) ≤ 2/3` between two corners of a cell.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  p. 1203.
-/

public section

noncomputable section

namespace TauCeti.SierpinskiGasket

/-- The Dirichlet energy of a potential on the level-`0` network is the sum of its squared
differences along the three sides of the triangle. -/
theorem dirichletEnergy_levelNetwork_zero (u : ↥(vertices 0) → ℝ) :
    (levelNetwork 0).dirichletEnergy u =
      ∑ i : Fin 3, (u ⟨corner i, corner_mem_vertices 0 i⟩ -
        u ⟨corner (i + 1), corner_mem_vertices 0 (i + 1)⟩) ^ 2 := by
  classical
  -- Extend `u` by `0` off the vertices, and use the level energy of the extension.
  have h := energy_zero fun x ↦ if hx : x ∈ vertices 0 then u ⟨x, hx⟩ else 0
  simp only [corner_mem_vertices, dite_true] at h
  rw [← h, energy_def]
  congr 1
  funext x
  simp [x.property]

/-- Values `1` and `0` at two corners of the triangle and `t` at the third give squared
differences along the sides summing to `1 + t ^ 2 + (1 - t) ^ 2 ≥ 3 / 2`. -/
private theorem three_div_two_le_sum_sq_sub {c : Fin 3 → ℝ} {i j : Fin 3} (hij : i ≠ j)
    (hi : c i = 1) (hj : c j = 0) : 3 / 2 ≤ ∑ l : Fin 3, (c l - c (l + 1)) ^ 2 := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three] <;>
    nlinarith [sq_nonneg (2 * c 0 - 1), sq_nonneg (2 * c 1 - 1), sq_nonneg (2 * c 2 - 1)]

/-- **The effective resistance between two corners of the level-`0` network** is `2/3`. -/
theorem effResistance_levelNetwork_zero_corner {i j : Fin 3} (hij : i ≠ j) :
    (levelNetwork 0).effResistance ⟨corner i, corner_mem_vertices 0 i⟩
      ⟨corner j, corner_mem_vertices 0 j⟩ = 2 / 3 := by
  classical
  set a : ↥(vertices 0) := ⟨corner i, corner_mem_vertices 0 i⟩
  set z : ↥(vertices 0) := ⟨corner j, corner_mem_vertices 0 j⟩
  have ha : a ≠ z := by
    fin_cases i <;> fin_cases j <;> simp_all [a, z]
  -- The least energy of a potential equal to `1` at `a` and `0` at `z` is `3/2`.
  have hmin : IsLeast ((levelNetwork 0).dirichletEnergy '' {f | f a = 1 ∧ f z = 0}) (3 / 2) := by
    refine ⟨⟨fun x ↦ if x = a then 1 else if x = z then 0 else 1 / 2, ⟨by simp, by simp [ha.symm]⟩,
      ?_⟩, ?_⟩
    · rw [dirichletEnergy_levelNetwork_zero]
      fin_cases i <;> fin_cases j <;> simp_all [a, z, Fin.sum_univ_three] <;> norm_num
    · rintro _ ⟨f, ⟨hfa, hfz⟩, rfl⟩
      rw [dirichletEnergy_levelNetwork_zero]
      exact three_div_two_le_sum_sq_sub (c := fun l ↦ f ⟨corner l, corner_mem_vertices 0 l⟩) hij
        hfa hfz
  have h := ((levelNetwork 0).isLeast_dirichletEnergy (connected_levelNetwork 0).preconnected
    ha).unique hmin
  rw [inv_eq_iff_eq_inv] at h
  rw [h]
  norm_num

end TauCeti.SierpinskiGasket
