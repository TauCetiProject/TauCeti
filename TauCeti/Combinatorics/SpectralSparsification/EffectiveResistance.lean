/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SpectralSparsification.Network

/-!
# Spectral approximation preserves effective resistances

Let `H` be an `ε`-approximation of a network `N`. A potential of zero energy in `N` has zero
energy in `H`, and for `ε < 1` conversely. A potential has zero energy exactly when it is constant
along every edge, so applying this to the indicator of the vertices reachable from a given vertex
(`TauCeti.ElectricalNetwork.reachable_of_forall_dirichletEnergy_eq_zero`) shows that two vertices
joined by a walk in `H` are joined by one in `N`
(`TauCeti.SpectralSparsification.IsApprox.reachable`), and that for `ε < 1` the two networks have
the same reachability relation (`TauCeti.SpectralSparsification.IsApprox.reachable_iff`), so `H`
is preconnected exactly when `N` is (`TauCeti.SpectralSparsification.IsApprox.preconnected_iff`).

By Dirichlet's principle (`TauCeti.ElectricalNetwork.isLeast_dirichletEnergy`) the effective
conductance `1 / R(a ↔ z)` of a preconnected network is the least energy of a potential equal to
`1` at `a` and `0` at `z`. Comparing the energies potential by potential gives
`(1 - ε) / R_N(a ↔ z) ≤ 1 / R_H(a ↔ z) ≤ (1 + ε) / R_N(a ↔ z)`, and inverting gives
`R_N(a ↔ z) / (1 + ε) ≤ R_H(a ↔ z) ≤ R_N(a ↔ z) / (1 - ε)`
(`TauCeti.SpectralSparsification.effResistance_le_of_isApprox`). On a network that is not
preconnected every effective resistance is `0`, so the bounds hold there too, `H` being then not
preconnected either.

The hypothesis `ε < 1` is needed: the network without conductances on three vertices is a
`1`-approximation of the triangle with unit conductances, its effective resistances are `0`, and
the lower bound would claim `1 / 3 ≤ 0`.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, 2019, §32.2, item 1, and
  Theorem 12.3.1 with its proof.
-/

public section

namespace TauCeti.SpectralSparsification

open ElectricalNetwork

variable {V : Type*} [Fintype V] {ε : ℝ} {N H : ElectricalNetwork V}

/-- Vertices joined by a walk in an `ε`-approximation `H` of `N` are joined by a walk in `N`. -/
theorem IsApprox.reachable (h : IsApprox ε N H) {x y : V} (hxy : H.graph.Reachable x y) :
    N.graph.Reachable x y :=
  N.reachable_of_forall_dirichletEnergy_eq_zero (fun f hf => le_antisymm
    (((isApprox_iff_dirichletEnergy.1 h f).2).trans_eq (by rw [hf, mul_zero]))
    (H.dirichletEnergy_nonneg f)) hxy

/-- For `ε < 1`, an `ε`-approximation `H` of `N` has the same reachability relation as `N`. -/
theorem IsApprox.reachable_iff (h : IsApprox ε N H) (hε : ε < 1) {x y : V} :
    H.graph.Reachable x y ↔ N.graph.Reachable x y := by
  refine ⟨h.reachable, H.reachable_of_forall_dirichletEnergy_eq_zero fun f hf => ?_⟩
  have := (isApprox_iff_dirichletEnergy.1 h f).1
  rw [hf] at this
  nlinarith [N.dirichletEnergy_nonneg f]

/-- For `ε < 1`, an `ε`-approximation `H` of `N` is preconnected exactly when `N` is. -/
theorem IsApprox.preconnected_iff (h : IsApprox ε N H) (hε : ε < 1) :
    H.graph.Preconnected ↔ N.graph.Preconnected :=
  forall₂_congr fun _ _ => h.reachable_iff hε

/-- **An `ε`-approximation preserves effective resistances.** If `ε < 1` and `H` is an
`ε`-approximation of `N`, then for all vertices `a` and `z`,
`R_N(a ↔ z) / (1 + ε) ≤ R_H(a ↔ z) ≤ R_N(a ↔ z) / (1 - ε)`. When `N` is not preconnected neither
is `H`, and all these effective resistances are `0`. -/
theorem effResistance_le_of_isApprox [DecidableEq V] (hε : ε < 1) (h : IsApprox ε N H)
    (a z : V) :
    N.effResistance a z / (1 + ε) ≤ H.effResistance a z ∧
      H.effResistance a z ≤ N.effResistance a z / (1 - ε) := by
  by_cases hN : N.graph.Preconnected
  swap
  · have hH : ¬H.graph.Connected := fun hH => hN ((h.preconnected_iff hε).1 hH.preconnected)
    simp [N.effResistance_eq_zero_of_not_connected fun hc => hN hc.preconnected,
      H.effResistance_eq_zero_of_not_connected hH]
  rcases eq_or_ne a z with rfl | ha
  · simp
  have hH := (h.preconnected_iff hε).2 hN
  have hE := isApprox_iff_dirichletEnergy.1 h
  have hRN := N.effResistance_pos hN ha
  have hRH := H.effResistance_pos hH ha
  -- Dirichlet's principle in `N` and in `H`, compared through the minimizers.
  obtain ⟨⟨fN, hfN, hfNE⟩, hNmin⟩ := N.isLeast_dirichletEnergy hN ha
  obtain ⟨⟨fH, hfH, hfHE⟩, hHmin⟩ := H.isLeast_dirichletEnergy hH ha
  have hlow : (1 - ε) * (N.effResistance a z)⁻¹ ≤ (H.effResistance a z)⁻¹ :=
    (mul_le_mul_of_nonneg_left (hNmin ⟨fH, hfH, rfl⟩) (by linarith)).trans
      ((hE fH).1.trans_eq hfHE)
  have hup : (H.effResistance a z)⁻¹ ≤ (1 + ε) * (N.effResistance a z)⁻¹ :=
    (hHmin ⟨fN, hfN, rfl⟩).trans ((hE fN).2.trans_eq (by rw [hfNE]))
  have hε' : 0 < 1 + ε := pos_of_mul_pos_left ((inv_pos.2 hRH).trans_le hup) (inv_pos.2 hRN).le
  -- Invert both bounds on the effective conductance `1 / R_H(a ↔ z)`.
  constructor
  · rwa [← inv_le_inv₀ hRH (div_pos hRN hε'), inv_div, div_eq_mul_inv]
  · rwa [← inv_le_inv₀ (div_pos hRN (sub_pos.2 hε)) hRH, inv_div, div_eq_mul_inv]

end TauCeti.SpectralSparsification
