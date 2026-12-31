/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary.RankOne
import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary.RealRank

/-!
# Check: the restricted roots of `𝔰𝔭(n, 1)`

For `n ≥ 2`, take `𝔰𝔭(1, n) = TauCeti.quaternionicUnitaryLieAlgebra Unit (Option (Fin (n - 1)))`
(isomorphic to `𝔰𝔭(n, 1)` by negating the form) with the Cartan involution `θ X = -Xᴴ`, and
`𝔞 = ℝH`. Then `𝔞` is maximal abelian in `𝔭`, `Σ = {±λ, ±2λ}`, `m_{±λ} = 4(n - 1)` and
`m_{±2λ} = 3`. The real rank of `𝔰𝔭(n, 1)` is `1`.
-/

public section

open LieAlgebra Module

namespace TauCeti.Examples.RestrictedRootSpNOne

variable (n : ℕ) (hn : 2 ≤ n)

/-- `X ↦ -Xᴴ` is a Cartan involution of `𝔰𝔭(1, n)`. -/
example : ((quaternionicUnitaryLieAlgebra Unit (Option (Fin (n - 1)))).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_quaternionicUnitaryLieAlgebra).IsCartanInvolution :=
  isCartanInvolution_restrictNegConjTranspose_quaternionicUnitaryLieAlgebra _ _

/-- `𝔞 = ℝH` is maximal abelian in `𝔭`. -/
example : ((quaternionicUnitaryLieAlgebra Unit (Option (Fin (n - 1)))).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_quaternionicUnitaryLieAlgebra).IsMaximalAbelianInP
      (rankOneSpCartan (Fin (n - 1))) :=
  isMaximalAbelianInP_rankOneSpCartan

include hn in
/-- `Σ = {±λ, ±2λ}` for `𝔰𝔭(n, 1)`, `n ≥ 2`. -/
example : (rankOneSpCartan (Fin (n - 1))).restrictedRoots =
    {rankOneSpRestrictedRoot _, -rankOneSpRestrictedRoot _, (2 : ℝ) • rankOneSpRestrictedRoot _,
      -((2 : ℝ) • rankOneSpRestrictedRoot _)} :=
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  restrictedRoots_rankOneSpCartan

/-- `m_λ = 4(n - 1)`. -/
example : finrank ℝ ((rankOneSpCartan (Fin (n - 1))).restrictedRootSpace
    (rankOneSpRestrictedRoot _)) = 4 * (n - 1) := by
  rw [finrank_restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_one (by simp), Fintype.card_fin]

/-- `m_{-λ} = 4(n - 1)`. -/
example : finrank ℝ ((rankOneSpCartan (Fin (n - 1))).restrictedRootSpace
    (-rankOneSpRestrictedRoot _)) = 4 * (n - 1) := by
  rw [finrank_restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_one (by simp), Fintype.card_fin]

/-- `m_{2λ} = 3`. -/
example : finrank ℝ ((rankOneSpCartan (Fin (n - 1))).restrictedRootSpace
    ((2 : ℝ) • rankOneSpRestrictedRoot _)) = 3 :=
  finrank_restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_four (by simp; norm_num)

/-- `m_{-2λ} = 3`. -/
example : finrank ℝ ((rankOneSpCartan (Fin (n - 1))).restrictedRootSpace
    (-((2 : ℝ) • rankOneSpRestrictedRoot _))) = 3 :=
  finrank_restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_four (by simp; norm_num)

include hn in
/-- `𝔰𝔭(n, 1)` has real rank `1`. -/
example : realRank (quaternionicUnitaryLieAlgebra (Fin n) Unit) = 1 := by
  rw [realRank_quaternionicUnitaryLieAlgebra, Fintype.card_fin, Fintype.card_unit]
  omega

end TauCeti.Examples.RestrictedRootSpNOne
