/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RingTheory.DiscreteValuationRing.UnramifiedCharacter

/-!
# Unramified characters of the upper triangular group

Let `R` be a discrete valuation ring with fraction field `K` and uniformizer `ϖ`. A representation
of the upper triangular group of `GL_m(K)` on its coefficient ring `A` is unramified if it is
trivial on the matrices in the image of `GL_m(R)`. This file shows that the values of such a
representation at the matrices `ϖ ^ a`, for `a : m → ℤ`, can be prescribed by any character of
`ℤ ^ m` with values in the units of `A`.

## Main results

* `Representation.exists_apply_diagonalHom_zpow_eq`: the statement above.

## References

* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §3.
-/

public section

open Matrix TauCeti HeckeRing.GLn

namespace Representation

variable {R K A : Type*} (m : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Fintype m] [LinearOrder m] [CommSemiring A] {ϖ : R} {π : Kˣ}

/-- **Unramified characters of the upper triangular group.** Every character `ψ` of `ℤ ^ m` is the
function `a ↦ σ (ϖ ^ a)` for a representation `σ` of the upper triangular group on the coefficient
ring which is trivial on the integral matrices. -/
theorem exists_apply_diagonalHom_zpow_eq (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (ψ : Multiplicative (m → ℤ) →* Aˣ) :
    ∃ σ : Representation A (upperTriangularGroup m K) A,
      (∀ b : upperTriangularGroup m K, (b : GL m K) ∈ integralGL R K m → σ b = 1) ∧
        ∀ a : m → ℤ, σ (UpperTriangularGroup.diagonalHom fun i ↦ π ^ a i) 1 = ψ (.ofAdd a) := by
  obtain ⟨χ, hχ, hχψ⟩ := IsDiscreteValuationRing.exists_monoidHom_apply_zpow_eq hϖ hπ ψ
  refine ⟨ofLinearCharacter (χ.comp UpperTriangularGroup.diag), fun b hb ↦ ?_, fun a ↦ ?_⟩
  · refine (ofLinearCharacter_apply_eq_one_iff _).2 ?_
    obtain ⟨g, hg⟩ := hb
    have hgT : g ∈ upperTriangularGroup m R := UpperTriangularGroup.mem_iff.2 fun i j hij ↦
      FaithfulSMul.algebraMap_injective R K <| by
        rw [map_zero, ← GeneralLinearGroup.map_apply, hg]
        exact UpperTriangularGroup.isUpperTriangular b hij
    rw [MonoidHom.comp_apply, ← hχ (UpperTriangularGroup.diag ⟨g, hgT⟩)]
    refine congrArg χ (funext fun i ↦ Units.ext ?_)
    rw [Units.coe_map, MonoidHom.coe_ofClass, UpperTriangularGroup.diag_apply_val,
      UpperTriangularGroup.diag_apply_val, ← hg, GeneralLinearGroup.map_apply]
  · simp [hχψ]

end Representation
