/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Network
public import TauCeti.Combinatorics.ElectricalNetwork.Complete

/-!
# Effective resistance on the level networks of the Sierpiński gasket

The level-`0` network `levelNetwork 0` is the triangle on the corners `p₀, p₁, p₂` with unit
conductances, the complete graph on three vertices. On the complete graph on `n` vertices with
unit conductances two distinct vertices have effective resistance `2/n`
(`SimpleGraph.effResistance_unitNetwork_top`), so the effective resistance between two corners
is `2/3` (`effResistance_levelNetwork_zero_corner`).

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

/-- **The effective resistance between two corners of the level-`0` network** is `2/3`. -/
theorem effResistance_levelNetwork_zero_corner {i j : Fin 3} (hij : i ≠ j) :
    (levelNetwork 0).effResistance ⟨corner i, corner_mem_vertices 0 i⟩
      ⟨corner j, corner_mem_vertices 0 j⟩ = 2 / 3 := by
  classical
  have hcard : Fintype.card ↥(vertices 0) = 3 := by
    rw [Fintype.card_coe, show vertices 0 = Finset.univ.image corner by ext; simp,
      Finset.card_image_of_injective _ corner_injective, Finset.card_univ, Fintype.card_fin]
  rw [levelNetwork_zero,
    SimpleGraph.effResistance_unitNetwork_top (by simpa using corner_injective.ne hij), hcard]
  norm_num

end TauCeti.SierpinskiGasket
