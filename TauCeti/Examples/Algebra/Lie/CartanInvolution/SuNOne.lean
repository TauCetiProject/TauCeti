/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.IndefiniteUnitary.RankOne
import TauCeti.Algebra.Lie.IndefiniteUnitary.RealRank

/-!
# Check: the restricted roots of `𝔰𝔲(n, 1)`

For `n ≥ 2`, take
`𝔰𝔲(1, n) = TauCeti.specialIndefiniteUnitaryLieAlgebra Unit (Option (Fin (n - 1)))`
(isomorphic to `𝔰𝔲(n, 1)` by negating the form) with the Cartan involution `θ X = -Xᴴ`, and
`𝔞 = ℝ(E_(0, 0') + E_(0', 0))`. Then `𝔞` is maximal abelian in `𝔭`, `Σ = {±λ, ±2λ}` (type `BC₁`),
`m_{±λ} = 2(n - 1)` and `m_{±2λ} = 1`. The real rank of `𝔰𝔲(n, 1)` is `1`, and that of `𝔰𝔲(2, 2)` is
`2`.
-/

public section

open LieAlgebra Module

namespace TauCeti.Examples.RestrictedRootSuNOne

variable (n : ℕ) (hn : 2 ≤ n)

/-- `X ↦ -Xᴴ` is a Cartan involution of `𝔰𝔲(1, n)`. -/
example : ((specialIndefiniteUnitaryLieAlgebra Unit (Option (Fin (n - 1)))).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra).IsCartanInvolution :=
  isCartanInvolution_restrictNegConjTranspose_specialIndefiniteUnitaryLieAlgebra

/-- `𝔞 = ℝ(E_(0, 0') + E_(0', 0))` is maximal abelian in `𝔭`. -/
example : ((specialIndefiniteUnitaryLieAlgebra Unit (Option (Fin (n - 1)))).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra).IsMaximalAbelianInP
      (rankOneSuCartan (Fin (n - 1))) :=
  isMaximalAbelianInP_rankOneSuCartan

include hn in
/-- `Σ = {±λ, ±2λ}` for `𝔰𝔲(n, 1)`, `n ≥ 2`. -/
example : (rankOneSuCartan (Fin (n - 1))).restrictedRoots =
    {rankOneSuRestrictedRoot _, -rankOneSuRestrictedRoot _, (2 : ℝ) • rankOneSuRestrictedRoot _,
      -((2 : ℝ) • rankOneSuRestrictedRoot _)} :=
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  restrictedRoots_rankOneSuCartan

/-- `m_λ = 2(n - 1)`. -/
example : finrank ℝ ((rankOneSuCartan (Fin (n - 1))).restrictedRootSpace
    (rankOneSuRestrictedRoot _)) = 2 * (n - 1) := by
  rw [finrank_restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_one (by simp), Fintype.card_fin]

/-- `m_{-λ} = 2(n - 1)`. -/
example : finrank ℝ ((rankOneSuCartan (Fin (n - 1))).restrictedRootSpace
    (-rankOneSuRestrictedRoot _)) = 2 * (n - 1) := by
  rw [finrank_restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_one (by simp), Fintype.card_fin]

/-- `m_{2λ} = 1`. -/
example : finrank ℝ ((rankOneSuCartan (Fin (n - 1))).restrictedRootSpace
    ((2 : ℝ) • rankOneSuRestrictedRoot _)) = 1 :=
  finrank_restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_four (by simp; norm_num)

/-- `m_{-2λ} = 1`. -/
example : finrank ℝ ((rankOneSuCartan (Fin (n - 1))).restrictedRootSpace
    (-((2 : ℝ) • rankOneSuRestrictedRoot _))) = 1 :=
  finrank_restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_four (by simp; norm_num)

include hn in
/-- `𝔰𝔲(n, 1)` has real rank `1`. -/
example : realRank (specialIndefiniteUnitaryLieAlgebra (Fin n) Unit) = 1 := by
  rw [realRank_specialIndefiniteUnitaryLieAlgebra, Fintype.card_fin, Fintype.card_unit]
  omega

/-- `𝔰𝔲(2, 2)` has real rank `2`. -/
example : realRank (specialIndefiniteUnitaryLieAlgebra (Fin 2) (Fin 2)) = 2 := by
  simp [realRank_specialIndefiniteUnitaryLieAlgebra]

end TauCeti.Examples.RestrictedRootSuNOne
