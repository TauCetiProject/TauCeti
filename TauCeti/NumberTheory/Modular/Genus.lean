/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
public import TauCeti.NumberTheory.Modular.CuspOrbits
public import TauCeti.NumberTheory.Modular.EllipticOrbits

/-!
# The genus of the modular triple is the genus of the modular curve

Let `Γ' ≤ PSL(2, ℤ)` have a coset numbering `e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n`. The genus
`(TauCeti.ModularGroup.modularTriple Γ' e).genus` is defined combinatorially, from the Euler
characteristic `#cycles(σ0) + #cycles(σ1) + #cycles(σinf) - n = 2 - 2 g` of the coset
permutations. This file proves that it is the topological genus of the modular curve `X(Γ')`, the
compactified quotient of `ℍ` by the effective image of the full preimage `±Γ' = Γ'.liftSL` in
`PSL(2, ℝ)`.

Both genera satisfy the same genus formula `12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + n`: the
combinatorial one by counting cycles (`TauCeti.ModularGroup.genus_formula`), the topological one
by the Riemann–Hurwitz formula for `X(Γ') → X(1)`
(`Subgroup.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add`). The terms other than the
genus agree: the degree of `X(Γ') → X(1)` is the index `n`, the cycles of `σinf` are the cusps
(`TauCeti.ModularGroup.cuspCount_eq_card_cuspOrbit`), and the fixed points of `σ1` and `σ0` are
the elliptic points of periods two and three
(`TauCeti.ModularGroup.ellipticTwo_eq_card_orderTwoElliptic`,
`TauCeti.ModularGroup.ellipticThree_eq_card_orderThreeElliptic`).

## Main results

* `TauCeti.ModularGroup.genus_modularTriple_eq_genus_compactifiedQuotient`: the genus of the
  modular triple is the genus of `X(Γ')`.
* `TauCeti.ModularGroup.genus_modularTriple_Gamma0Projective_eleven`: the image of `Γ₀(11)` in
  `PSL(2, ℤ)` has genus `1`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer 2005, Theorem 3.1.1.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press 1971, Proposition 1.40.
-/

open scoped MatrixGroups

public section

namespace TauCeti.ModularGroup

variable {n : ℕ} (Γ' : Subgroup PSL(2, ℤ))

/-- **The genus of the modular triple is the genus of the modular curve**: the genus read off the
coset permutations of `Γ'` is the topological genus of the compactified quotient of `ℍ` by the
effective image of `±Γ'` in `PSL(2, ℝ)`. -/
theorem genus_modularTriple_eq_genus_compactifiedQuotient [Γ'.FiniteIndex]
    (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n) :
    (modularTriple Γ' e).genus =
      RiemannSurface.genus (Γ'.liftSL.map sl2zToPSL2R).CompactifiedQuotient := by
  have h := Γ'.liftSL.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [← ellipticTwo_eq_card_orderTwoElliptic Γ' e, ← ellipticThree_eq_card_orderThreeElliptic Γ' e,
    ← cuspCount_eq_card_cuspOrbit Γ' e, Subgroup.withCenter_eq_self_iff.mpr Γ'.center_le_liftSL,
    Subgroup.index_liftSL, Subgroup.index_eq_card, Nat.card_congr e, Nat.card_fin] at h
  have := genus_formula Γ' e
  omega

/-- **The image of `Γ₀(11)` in `PSL(2, ℤ)` has genus `1`**, read off its coset permutations. -/
theorem genus_modularTriple_Gamma0Projective_eleven
    (e : PSL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0Projective 11 ≃ Fin n) :
    (modularTriple (CongruenceSubgroup.Gamma0Projective 11) e).genus = 1 := by
  rw [genus_modularTriple_eq_genus_compactifiedQuotient]
  -- the lift is `Γ₀(11)`; it is substituted under the finite-index instance the genus depends on
  have key : ∀ (H : Subgroup SL(2, ℤ)) [H.FiniteIndex], H = CongruenceSubgroup.Gamma0 11 →
      RiemannSurface.genus (H.map sl2zToPSL2R).CompactifiedQuotient = 1 := by
    rintro H _ rfl
    exact CongruenceSubgroup.genus_compactifiedQuotient_Gamma0_eleven
  exact key _ (CongruenceSubgroup.liftSL_Gamma0Projective 11)

end TauCeti.ModularGroup
