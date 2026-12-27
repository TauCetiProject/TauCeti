/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The unitary pair action of the diagonal tori on polynomial vectors

For a finite type `T` of places, families `s_τ` and `t_τ` of complex numbers of modulus one, indexed
by the rows `R` and the columns `C`, give diagonal points `diag s_τ ∈ U(ε)` and `diag t_τ ∈ U(ε')`
(`TauCeti.Fock.diagTorus`). Their pair acts on the Fock vector of a polynomial `P` in the variables
`X_{τ,r,c}` by rescaling: `X_{τ,r,c}` is multiplied by `s_{τ,r} t_{τ,c}⁻¹` if `ε r = ε' c` and by
`s_{τ,r}⁻¹ t_{τ,c}` otherwise, and the vector by a product of powers of the `s_{τ,r}` and `t_{τ,c}`.
So the vectors of monomials are weight vectors for the tori.

## Main results

* `TauCeti.Fock.piPairWeil_diagTorus_polyVector`: the action of a pair of families of diagonal
  points on polynomial vectors.

## Attribution

Generalizes `New.Rows.frameTorus_polyVector_eq` in
`src/New/Determinant/Exchange/ExplicitMatching.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from <https://github.com/lsernau/grh-lean>.
The source treats one circle in the torus; here the diagonal points are arbitrary.
-/

public section

open Matrix MvPolynomial
open scoped MatrixGroups

namespace TauCeti.Fock

variable {T R C : Type*} [Fintype T] [DecidableEq T] [Fintype R] [DecidableEq R]
  [Fintype C] [DecidableEq C]

/-- **Diagonal points on polynomial vectors.** The pair of the families `diag s_τ ∈ U(ε)` and
`diag t_τ ∈ U(ε')` sends the Fock vector of `P` to the product over `τ` of
`∏ r, s_{τ,r} ^ (γ_τ - #{c | ε' c = -ε r}) * ∏ c, t_{τ,c} ^ (γ'_τ + #{r | ε r = -ε' c})` times the
Fock vector of `P` with each `X_{τ,r,c}` multiplied by `s_{τ,r} t_{τ,c}⁻¹` if `ε r = ε' c` and by
`s_{τ,r}⁻¹ t_{τ,c}` otherwise. -/
theorem piPairWeil_diagTorus_polyVector (ε : R → ℤˣ) (ε' : C → ℤˣ) (γ γ' : T → ℤ)
    (s : T → R → Circle) (t : T → C → Circle) (P : MvPolynomial (T × R × C) ℂ) :
    piPairWeil ε ε' T γ γ' (fun τ ↦ diagTorus ε (s τ), fun τ ↦ diagTorus ε' (t τ))
        (polyVector _ P) =
      (∏ τ, (∏ r, (s τ r : ℂ) ^ (γ τ - Fintype.card {c // ε' c = -ε r})) *
          ∏ c, (t τ c : ℂ) ^ (γ' τ + Fintype.card {r // ε r = -ε' c})) •
        polyVector _ (aeval (fun x : T × R × C ↦
          ((if ε x.2.1 = ε' x.2.2 then s x.1 x.2.1 * (t x.1 x.2.2)⁻¹
            else (s x.1 x.2.1)⁻¹ * t x.1 x.2.2 : Circle) : ℂ) • X (R := ℂ) x) P) := by
  rw [piPairWeil_polyVector_of_signBlocks]
  · congr 1
    · refine Finset.prod_congr rfl fun τ _ ↦ ?_
      simp only [val_diagTorus, Finset.prod_mul_distrib]
      exact congrArg₂ (· * ·)
        (prod_det_toSquareBlock_diagonal_zpow ε (fun r ↦ (s τ r : ℂ))
          fun σ ↦ γ τ - Fintype.card {c // ε' c = -σ})
        (prod_det_toSquareBlock_diagonal_zpow ε' (fun c ↦ (t τ c : ℂ))
          fun σ ↦ γ' τ + Fintype.card {r // ε r = -σ})
    · have hs (τ : T) := inv_diagonal_of_ne_zero fun r ↦ Circle.coe_ne_zero (s τ r)
      have ht (τ : T) := inv_diagonal_of_ne_zero fun c ↦ Circle.coe_ne_zero (t τ c)
      congr 1
      refine AlgHom.congr_fun (algHom_ext fun x ↦ ?_) P
      rw [linearSubst_X, aeval_X, Finset.sum_eq_single x]
      · split_ifs <;> simp_all [smul_eq_C_mul]
      · intro x' _ hx
        by_cases h₁ : x.1 = x'.1
        · by_cases h₂ : x.2.1 = x'.2.1
          · have h₃ : x.2.2 ≠ x'.2.2 := fun h₃ ↦ hx (Prod.ext h₁ (Prod.ext h₂ h₃)).symm
            simp [hs, ht, h₃, h₃.symm]
          · simp [hs, ht, h₂, Ne.symm h₂]
        · simp [h₁]
      · simp
  · intro τ i i' h
    rw [val_diagTorus, diagonal_apply_ne _ fun h' ↦ h (congrArg ε h')]
  · intro τ i i' h
    rw [val_diagTorus, diagonal_apply_ne _ fun h' ↦ h (congrArg ε' h')]

end TauCeti.Fock
