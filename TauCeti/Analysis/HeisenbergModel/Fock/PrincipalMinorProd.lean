/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd

/-!
# Products of principal minors on the indefinite unitary group `U(ε)`

For a sign vector `ε : ι → ℤˣ`, the indefinite unitary group `U(ε) = TauCeti.Fock.unitaryGroup ε`
preserves the nondegenerate diagonal form `signMatrix ε = diagonal (fun i ↦ (ε i : ℂ))`. By the
general symmetries of `Matrix.principalMinorProd` on `Matrix.unitaryGroupOf (Matrix.diagonal d)`,
both matrix inversion and weight negation act on `m_w(g)` by complex conjugation.

## Main results

* `TauCeti.Fock.principalMinorProd_inv_coe`: `m_w(g⁻¹) = conj (m_w(g))` for `g ∈ U(ε)`.
* `TauCeti.Fock.principalMinorProd_neg_coe`: `m_{-w}(g) = conj (m_w(g))` for `g ∈ U(ε)`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from `New.weightMinors_unitary_inv` and
  `New.weightMinors_unitary_neg` in `src/Lib/DiscreteSeries/FlenstedJensen/PsiKTypes.lean`.
-/

public section

open Matrix
open scoped ComplexConjugate

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- For `g ∈ U(ε)` and a weight `w`, `m_w(g⁻¹) = conj (m_w(g))`. -/
@[simp]
theorem principalMinorProd_inv_coe (g : unitaryGroup ε) (w : ι → ℤ) :
    (((g : GL ι ℂ) : Matrix ι ι ℂ)⁻¹).principalMinorProd w =
      conj (((g : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) := by
  have hd (i : ι) : ((ε i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (ε i).ne_zero
  have hg : (g : GL ι ℂ) ∈ unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : ℂ)) := by
    simpa only [← signMatrix_eq_diagonal] using g.property
  rw [principalMinorProd_inv_of_mem_unitaryGroupOf_diagonal hd hg, Complex.star_def]

/-- For `g ∈ U(ε)` and a weight `w`, negating `w` conjugates `m_w(g)`. -/
@[simp]
theorem principalMinorProd_neg_coe (g : unitaryGroup ε) (w : ι → ℤ) :
    ((g : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (-w) =
      conj (((g : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) := by
  rw [principalMinorProd_neg, principalMinorProd_inv_coe]

end TauCeti.Fock
