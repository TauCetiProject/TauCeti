/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Character

import TauCeti.LinearAlgebra.Charpoly.DirectSum
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.RepresentationTheory.Character.Charpoly.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Rational.Charpoly

/-!
# Eigenvalues and characters of a rational representation at every element

Let `ρ` be a finite-dimensional rational representation of `GL n ℂ`, and let `θ₁, …, θₙ` be the
eigenvalues of `g : GL n ℂ`, with multiplicity. The eigenvalues of `ρ g` are the monomials
`θ ^ l = θ₁ ^ l₁ ⋯ θₙ ^ lₙ`, for `l` running over the weights of `ρ`, each repeated
`dim (weightSpace ρ l)` times:

`charpoly (ρ g) = ∏ₗ (X - θ ^ l) ^ dim (weightSpace ρ l)`.

Consequently the character of `ρ` at `g` is `∑ₗ dim (weightSpace ρ l) * θ ^ l`. The element `g` need
not be diagonalizable. So the weight multiplicities determine the character of `ρ` on the whole
group, and not only on the diagonal torus.

For `g` in the diagonal torus both formulas hold because `g` acts on the weight space of `l` as the
scalar `θ ^ l`. The general case reduces to this one: the characteristic polynomial of `ρ g`
depends only on that of `g` (`Representation.charpoly_apply_eq_of_charpoly_eq`).

## Main results

* `Representation.charpoly_diagonal_eq_finprod_finrank_weightSpace`: the characteristic polynomial
  at a point of the diagonal torus, over any field over which the weight characters are distinct and
  the weight spaces span.
* `TauCeti.IsRationalRep.charpoly_eq_finprod`: the characteristic polynomial at every element.
* `TauCeti.IsRationalRep.character_eq_finsum`: the character at every element.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Appendix 2 to Chapter 7, Proposition A2.3 and (A2.153), pp. 441–442.
* The statements, and the reduction to the diagonal torus followed by a count along the weight
  spaces, are adapted from the Lean formalization AxiomMath/EnumerativeCombinatorics (Apache-2.0,
  Copyright (c) 2026 Colin Defant), file
  `EnumerativeCombinatorics/GLRepresentation/Character/WeightMultiset.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `exists_isWeightMultiset_count_eq_finrank` and
  `laurentEval_charLaurent_eq_trace`. There the reduction to the torus triangularizes `g` and
  deforms the triangular matrix to its diagonal; here it is Chevalley restriction for `gl_n`.
-/

public section

open Matrix Polynomial TauCeti TauCeti.Matrix.GeneralLinearGroup

universe u v

namespace Representation

variable {K : Type u} [Field K] {n : ℕ} {W : Type v} [AddCommGroup W] [Module K W]
  [Module.Finite K W]

/-- **The characteristic polynomial on the diagonal torus.** Let `ρ` be a finite-dimensional
representation of `GL n K`. If the weight characters are distinct and the weight spaces of `ρ` span,
then the characteristic polynomial of `ρ` at `diag(t)` is the product over the weights `l` of
`X - t ^ l`, raised to the dimension of the weight space of `l`. -/
theorem charpoly_diagonal_eq_finprod_finrank_weightSpace (ρ : Representation K (GL (Fin n) K) W)
    (hchar : Function.Injective (weightChar K (κ := Fin n)))
    (hρ : ⨆ l : Fin n → ℤ, weightSpace ρ l = ⊤) (t : Fin n → Kˣ) :
    (ρ (GeneralLinearGroup.diagonal t)).charpoly =
      ∏ᶠ l : Fin n → ℤ, (X - C (weightCharHom K l t)) ^ Module.finrank K (weightSpace ρ l) := by
  classical
  rw [LinearMap.charpoly_eq_prod_charpoly_restrict'
    (isInternal_weightSpace_of_iSup_eq_top hchar hρ) (finite_setOf_weightSpace_ne_bot hchar ρ)
    (ρ.mapsTo_diagonal_weightSpace · t)]
  simp only [restrict_diagonal_weightSpace, weightCharHom_apply, LinearMap.charpoly_smul_one]
  refine (finprod_eq_prod_of_mulSupport_subset _ fun l hl => ?_).symm
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  rintro hbot
  exact hl (by simp only [Submodule.finrank_eq_zero.mpr hbot, pow_zero])

end Representation

namespace TauCeti.IsRationalRep

variable {n : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- **Eigenvalues at every element** (Stanley, Proposition A2.3). Let `ρ` be a finite-dimensional
rational representation of `GL n ℂ`, and let `θ` list the eigenvalues of `g`, with multiplicity.
The characteristic polynomial of `ρ g` is the product over the weights `l` of `X - ∏ i, θᵢ ^ lᵢ`,
raised to the dimension of the weight space of `l`. The element `g` need not be diagonalizable. -/
theorem charpoly_eq_finprod [FiniteDimensional ℂ W] (h : IsRationalRep ρ) (g : GL (Fin n) ℂ)
    (θ : Fin n → ℂˣ)
    (hθ : (g : Matrix (Fin n) (Fin n) ℂ).charpoly = ∏ i, (X - C (θ i : ℂ))) :
    (ρ g).charpoly = ∏ᶠ l : Fin n → ℤ, (X - C ((∏ i, θ i ^ l i : ℂˣ) : ℂ)) ^
      Module.finrank ℂ (weightSpace ρ l) := by
  rw [ρ.charpoly_apply_eq_of_charpoly_eq h.dual_apply_mem_rationalFunctions
      (h := GeneralLinearGroup.diagonal θ) (by simp [hθ, Matrix.charpoly_diagonal]),
    ρ.charpoly_diagonal_eq_finprod_finrank_weightSpace weightChar_injective
      h.iSup_weightSpace_eq_top]
  simp only [weightCharHom_apply, weightChar_apply, torusCharacter_def]

/-- **The character at every element** (Stanley, (A2.153)). Let `ρ` be a rational representation of
`GL n ℂ`, and let `θ` list the eigenvalues of `g`, with multiplicity. The character of `ρ` at `g` is
the sum over the weights `l` of `∏ i, θᵢ ^ lᵢ`, times the dimension of the weight space of `l`. The
element `g` need not be diagonalizable. -/
theorem character_eq_finsum (h : IsRationalRep ρ) (g : GL (Fin n) ℂ) (θ : Fin n → ℂˣ)
    (hθ : (g : Matrix (Fin n) (Fin n) ℂ).charpoly = ∏ i, (X - C (θ i : ℂ))) :
    ρ.character g = ∑ᶠ l : Fin n → ℤ, (Module.finrank ℂ (weightSpace ρ l) : ℂ) *
      ((∏ i, θ i ^ l i : ℂˣ) : ℂ) := by
  have := h.finite
  have hchar : ρ.character g = ρ.character (GeneralLinearGroup.diagonal θ) := by
    simpa only [pow_one] using Representation.character_pow_eq_of_charpoly_eq
      (ρ.charpoly_apply_eq_of_charpoly_eq h.dual_apply_mem_rationalFunctions
        (h := GeneralLinearGroup.diagonal θ) (by simp [hθ, Matrix.charpoly_diagonal])) 1
  rw [hchar, ρ.character_diagGL_eq_finsum_finrank_weightSpace weightChar_injective
    h.iSup_weightSpace_eq_top]
  simp only [weightCharHom_apply, weightChar_apply, torusCharacter_def]

end TauCeti.IsRationalRep
