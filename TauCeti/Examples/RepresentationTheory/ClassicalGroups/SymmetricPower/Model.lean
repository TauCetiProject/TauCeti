/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Model

/-!
# The first symmetric powers of `V ⊕ Λ²V`

Checks of `TauCeti.finrank_intertwiningMap_schurFunctor_symmetricPower_modelRep` for `U = V ⊕ Λ²V`,
where `V = ℂⁿ`:

* for `n ≥ 2`, `U` contains the Schur modules of shapes `(1)` and `(1,1)` once each;
* for `n ≥ 4`, `Sym² U` contains the Schur modules of shapes `(2)`, `(2,1)`, `(1,1,1)`, `(2,2)` and
  `(1,1,1,1)` once each. For `n = 4` its dimension is `55`, the sum of the dimensions `10`, `20`,
  `4`, `20` and `1` of these five modules;
* for `n ≥ 2`, `Sym² U` does not contain the Schur modules of shapes `(3)` and `(1,1)`;
* for `n = 1` the only polynomial irreducible in `Sym^d U` is `t ↦ t ^ d`, and `t ↦ t⁻¹` does not
  occur.
-/

open YoungDiagram Representation

namespace TauCeti.Examples

variable {n : ℕ}

/-- For `n ≥ 2`, `U = V ⊕ Λ²V` contains `V`, of shape `(1)`, and `Λ²V`, of shape `(1,1)`, once
each. -/
example (hn : 2 ≤ n) :
    Module.finrank ℂ (IntertwiningMap (schurFunctor n (ofRowLens [1] (by decide))).ρ
      ((modelRep ℂ n).symmetricPower 1)) = 1 ∧
    Module.finrank ℂ (IntertwiningMap (schurFunctor n (ofRowLens [1, 1] (by decide))).ρ
      ((modelRep ℂ n).symmetricPower 1)) = 1 := by
  constructor <;>
  · rw [finrank_intertwiningMap_schurFunctor_symmetricPower_modelRep]
    · simp only [oddColumnCount_def, rowLen_eq_card, colLen_eq_card]
      decide
    · refine le_trans ?_ hn
      rw [colLen_eq_card]
      decide

/-- For `n ≥ 4`, `Sym² U` contains the Schur modules of shapes `(2)`, `(2,1)`, `(1,1,1)`, `(2,2)`
and `(1,1,1,1)` once each. -/
example (hn : 4 ≤ n) (μ : YoungDiagram)
    (hμ : μ = ofRowLens [2] (by decide) ∨ μ = ofRowLens [2, 1] (by decide) ∨
      μ = ofRowLens [1, 1, 1] (by decide) ∨ μ = ofRowLens [2, 2] (by decide) ∨
      μ = ofRowLens [1, 1, 1, 1] (by decide)) :
    Module.finrank ℂ (IntertwiningMap (schurFunctor n μ).ρ
      ((modelRep ℂ n).symmetricPower 2)) = 1 := by
  rcases hμ with rfl | rfl | rfl | rfl | rfl <;>
  · rw [finrank_intertwiningMap_schurFunctor_symmetricPower_modelRep]
    · simp only [oddColumnCount_def, rowLen_eq_card, colLen_eq_card]
      decide
    · refine le_trans ?_ hn
      rw [colLen_eq_card]
      decide

/-- For `n ≥ 2`, the Schur modules of shapes `(3)` and `(1,1)` do not occur in `Sym² U`: they occur
in `Sym³ U` and in `U`. -/
example (hn : 2 ≤ n) (μ : YoungDiagram)
    (hμ : μ = ofRowLens [3] (by decide) ∨ μ = ofRowLens [1, 1] (by decide)) :
    Module.finrank ℂ (IntertwiningMap (schurFunctor n μ).ρ
      ((modelRep ℂ n).symmetricPower 2)) = 0 := by
  rcases hμ with rfl | rfl <;>
  · rw [finrank_intertwiningMap_schurFunctor_symmetricPower_modelRep]
    · simp only [oddColumnCount_def, rowLen_eq_card, colLen_eq_card]
      decide
    · refine le_trans ?_ hn
      rw [colLen_eq_card]
      decide

open scoped TensorProduct in
/-- For `n = 4` the dimension of `Sym² U` is `55 = 10 + 20 + 4 + 20 + 1`. -/
example : Module.finrank ℂ (Sym[ℂ]^2 ((Fin 4 → ℂ) × ⋀[ℂ]^2 (Fin 4 → ℂ))) = 55 := by
  rw [SymmetricPower.finrank_eq, Module.finrank_prod, exteriorPower.finrank_eq,
    Module.finrank_fin_fun, Nat.multichoose_eq]
  decide

/-- For `n = 1` a Schur module of nonzero dimension has shape `(m)`, and occurs in `Sym^d U`
exactly when `m = d`. -/
example (d : ℕ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 1) :
    Module.finrank ℂ (IntertwiningMap (schurFunctor 1 μ).ρ ((modelRep ℂ 1).symmetricPower d)) =
      if d = μ.card then 1 else 0 := by
  -- Every column has length zero or one, so all cells lie in columns of odd length.
  have hc : μ.oddColumnCount = μ.card := by
    rw [oddColumnCount_def, Finset.card_filter, ← μ.sum_colLen_eq_card le_rfl,
      Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := μ.colLen_anti 0 j j.zero_le
    split_ifs with h <;> grind
  rw [finrank_intertwiningMap_schurFunctor_symmetricPower_modelRep d hμ, hc]
  exact if_congr (by omega) rfl rfl

/-- For `n = 1` the character `t ↦ t⁻¹` does not occur in any `Sym^d U`. -/
example (d : ℕ) (l : DominantWeight 1) (hl : l.val 0 = -1) :
    Module.finrank ℂ (IntertwiningMap (rationalWeylFDRep ℂ 1 l).ρ
      ((modelRep ℂ 1).symmetricPower d)) = 0 :=
  finrank_intertwiningMap_rationalWeylFDRep_symmetricPower_modelRep_eq_zero d fun h ↦ by
    have := l.isPolynomial_def.mp h 0
    omega

end TauCeti.Examples
