/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Map
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Unital
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.UnitalComparison
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SwindleK1
import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Swindle

/-!
# The K-theory of adjointable operators on an infinite Hilbert sum

Let `F` be a Hilbert C⋆-module which is unitarily equivalent to the Hilbert direct sum
`ℓ²(ℕ, F)` of countably many copies of itself. Then both K-groups of the algebra `L(F)` of
adjointable operators on `F` vanish, by the Eilenberg swindle. The countable ampliation
`T ↦ T ⊕ T ⊕ ⋯` is an endomorphism `φ` of `L(F)`, and splitting off the first copy writes
`φ(T) = s T s* + t φ(T) t*` with isometries `s` and `t` with orthogonal ranges. So
`φ_* = id + φ_*` on K-theory.

This applies to `F = ℓ²(ℕ, E)` for every Hilbert module `E`, because
`ℓ²(ℕ, ℓ²(ℕ, E)) ≅ ℓ²(ℕ, E)`; in particular to the standard module `H_A = ℓ²(ℕ, A)`. No
completeness or countable generation is assumed.

## Main statements

* `TauCeti.AdjointableMap.exists_starAlgHom_eq_add`: the splitting of the ampliation.
* `TauCeti.ProjectionKZero.subsingleton_adjointableMap`,
  `TauCeti.UnitizationKZero.subsingleton_adjointableMap`: `K₀(L(F)) = 0`.
* `TauCeti.AlgebraicK1.subsingleton_adjointableMap`,
  `TauCeti.UnitizationKOne.subsingleton_adjointableMap`: `K₁(L(F)) = 0`.
* `TauCeti.hilbertSum.natUnitary`: the unitary `ℓ²(ℕ, ℓ²(ℕ, E)) ≅ ℓ²(ℕ, E)`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Proposition 12.2.1 and Corollary 12.2.3.
* J. Roe, *Lectures on K-Theory and Operator Algebras*, Proposition 12.15.
-/

public section

noncomputable section

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section Swindle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- If `F` is unitarily equivalent to the Hilbert direct sum of countably many copies of itself,
there is a unital star endomorphism of `L(F)` which splits as the sum of the identity and of itself
in orthogonal isometric corners. -/
theorem AdjointableMap.exists_starAlgHom_eq_add
    (U : CStarModuleUnitary A (hilbertSum A fun _ : ℕ ↦ F) F) :
    ∃ (φ : AdjointableMap A F F →⋆ₐ[ℂ] AdjointableMap A F F) (s t : AdjointableMap A F F),
      star s * s = 1 ∧ star t * t = 1 ∧ star s * t = 0 ∧
      ∀ T, φ T = s * T * star s + t * φ T * star t := by
  let s : AdjointableMap A F F := U.toAdjointableMap.comp (hilbertSum.single A (fun _ : ℕ ↦ F) 0)
  let t : AdjointableMap A F F := U.conjStarAlgEquiv (hilbertSum.shift A fun _ : ℕ ↦ F)
  let φ : AdjointableMap A F F →⋆ₐ[ℂ] AdjointableMap A F F :=
    U.conjStarAlgEquiv.toStarAlgHom.comp (hilbertSum.ampliationStarAlgHom A ℕ F)
  have ht' : star t = U.conjStarAlgEquiv (hilbertSum.shift A fun _ : ℕ ↦ F).adjoint :=
    (map_star _ _).symm
  refine ⟨φ, s, t, ?_, ?_, ?_, fun T ↦ ?_⟩
  · ext x
    simp [s, AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def]
  · rw [ht', ← map_mul, AdjointableMap.mul_def, hilbertSum.adjoint_shift_comp_shift,
      ← AdjointableMap.one_def, map_one]
  · ext x
    simp [s, t, AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def]
  · ext x
    refine U.symm.injective (hilbertSum.ext fun n ↦ ?_)
    cases n <;>
      simp [φ, s, t, ht', AdjointableMap.star_eq_adjoint, AdjointableMap.mul_def]

/-- **`K₀(L(F)) = 0`** when `F` is the Hilbert direct sum of countably many copies of itself. -/
theorem ProjectionKZero.subsingleton_adjointableMap
    (U : CStarModuleUnitary A (hilbertSum A fun _ : ℕ ↦ F) F) :
    Subsingleton (ProjectionKZero (AdjointableMap A F F)) := by
  obtain ⟨φ, s, t, hs, ht, hst, hφ⟩ := AdjointableMap.exists_starAlgHom_eq_add U
  exact subsingleton_of_isometries (φ := NonUnitalStarRingHom.ofClass φ) hs ht hst hφ

/-- **`K₀(L(F)) = 0`** when `F` is the Hilbert direct sum of countably many copies of itself, for
operator `K₀` defined through the unitization. -/
theorem UnitizationKZero.subsingleton_adjointableMap
    (U : CStarModuleUnitary A (hilbertSum A fun _ : ℕ ↦ F) F) :
    Subsingleton (UnitizationKZero ℂ (AdjointableMap A F F)) :=
  (unitalEquiv ℂ (AdjointableMap A F F)).toEquiv.subsingleton_congr.mpr
    (ProjectionKZero.subsingleton_adjointableMap U)

/-- The algebraic `K₁` of `L(F)` is trivial when `F` is the Hilbert direct sum of countably many
copies of itself. -/
theorem AlgebraicK1.subsingleton_adjointableMap
    (U : CStarModuleUnitary A (hilbertSum A fun _ : ℕ ↦ F) F) :
    Subsingleton (AlgebraicK1 (AdjointableMap A F F)) := by
  obtain ⟨φ, s, t, hs, ht, -, hφ⟩ := AdjointableMap.exists_starAlgHom_eq_add U
  exact subsingleton_of_eq_add (φ := (φ : AdjointableMap A F F →+* AdjointableMap A F F)) hs ht hφ

/-- **`K₁(L(F)) = 0`** when `F` is the Hilbert direct sum of countably many copies of itself. -/
theorem UnitizationKOne.subsingleton_adjointableMap
    (U : CStarModuleUnitary A (hilbertSum A fun _ : ℕ ↦ F) F) :
    Subsingleton (UnitizationKOne ℂ (AdjointableMap A F F)) :=
  have := AlgebraicK1.subsingleton_adjointableMap U
  have : Subsingleton (StableComponentGroup (AdjointableMap A F F)) :=
    AlgebraicK1.toStableComponentGroup_surjective.subsingleton
  inferInstance

end Swindle

section HilbertSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

variable (A E) in
/-- The Hilbert direct sum of countably many copies of `ℓ²(ℕ, E)` is `ℓ²(ℕ, E)`, through the pairing
function `ℕ × ℕ ≃ ℕ`. -/
def hilbertSum.natUnitary :
    CStarModuleUnitary A (hilbertSum A fun _ : ℕ ↦ hilbertSum A fun _ : ℕ ↦ E)
      (hilbertSum A fun _ : ℕ ↦ E) :=
  (sigmaUnitary A fun _ _ : ℕ ↦ E).symm.trans
    (reindex A (fun _ : Σ _ : ℕ, ℕ ↦ E) ((Equiv.sigmaEquivProd ℕ ℕ).trans Nat.pairEquiv))

/-- `K₀(L(ℓ²(ℕ, E))) = 0`. -/
instance UnitizationKZero.subsingleton_adjointableMap_hilbertSum :
    Subsingleton (UnitizationKZero ℂ
      (AdjointableMap A (hilbertSum A fun _ : ℕ ↦ E) (hilbertSum A fun _ : ℕ ↦ E))) :=
  subsingleton_adjointableMap (hilbertSum.natUnitary A E)

/-- `K₁(L(ℓ²(ℕ, E))) = 0`. -/
instance UnitizationKOne.subsingleton_adjointableMap_hilbertSum :
    Subsingleton (UnitizationKOne ℂ
      (AdjointableMap A (hilbertSum A fun _ : ℕ ↦ E) (hilbertSum A fun _ : ℕ ↦ E))) :=
  subsingleton_adjointableMap (hilbertSum.natUnitary A E)

end HilbertSum

end TauCeti
