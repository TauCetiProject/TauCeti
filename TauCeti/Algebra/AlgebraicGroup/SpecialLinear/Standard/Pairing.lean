/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.DetPairing

/-!
# The self-duality of the standard representation of `SL₂`

The standard representation `R²` of `SL₂` over a commutative ring `R` is self-dual in the category
of finitely generated representations, by the invariant vector `e₁ ⊗ e₀ - e₀ ⊗ e₁` and the
determinant form `v ⊗ w ↦ v₀ w₁ - v₁ w₀`. Its closed circle is `-2`. So `-2` is the loop value
for a functor from the Temperley–Lieb category to the representations of `SL₂` which sends the
generating object to the standard representation with this self-duality.

## Main definitions

* `TauCeti.SpecialLinear.standardPairing`: the self-duality.

## Main results

* `TauCeti.SpecialLinear.standardPairing_circle`: its closed circle is `-2`.

## References

* V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, Chapter XII.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] standardComodule

/-- **The standard representation of `SL₂` is self-dual**, by the invariant vector
`e₁ ⊗ e₀ - e₀ ⊗ e₁` and the determinant form `v ⊗ w ↦ v₀ w₁ - v₁ w₀`. -/
@[instance_reducible]
noncomputable def standardPairing :
    ExactPairing
      (FGComoduleCat.of (Fin 2 → R) : FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))
      (FGComoduleCat.of (Fin 2 → R)) :=
  FGComoduleCat.detPairing (det_coefficientMatrix_basisFun R 2)

/-- The self-duality of the standard representation of `SL₂` is the determinant pairing of the
standard basis. -/
theorem standardPairing_eq_detPairing :
    standardPairing R = FGComoduleCat.detPairing (det_coefficientMatrix_basisFun R 2) :=
  (rfl)

/-- The coevaluation of the standard representation of `SL₂` with itself. -/
theorem standardPairing_coevaluation_apply (r : R) :
    @ExactPairing.coevaluation _ _ _ _ _ (standardPairing R) r =
      r • ((Pi.single 1 1 : Fin 2 → R) ⊗ₜ[R] (Pi.single 0 1 : Fin 2 → R) -
        (Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] (Pi.single 1 1 : Fin 2 → R)) :=
  (FGComoduleCat.detPairing_coevaluation_apply (det_coefficientMatrix_basisFun R 2) r).trans <| by
    rw [Pi.basisFun_apply, Pi.basisFun_apply]

/-- The evaluation of the standard representation of `SL₂` with itself is the determinant form. -/
theorem standardPairing_evaluation_tmul (v w : Fin 2 → R) :
    @ExactPairing.evaluation _ _ _ _ _ (standardPairing R) (v ⊗ₜ[R] w) = v 0 * w 1 - v 1 * w 0 :=
  (FGComoduleCat.detPairing_evaluation_tmul (det_coefficientMatrix_basisFun R 2) v w).trans <| by
    rw [Pi.basisFun_repr, Pi.basisFun_repr, Pi.basisFun_repr, Pi.basisFun_repr]

/-- The evaluation of the standard representation of `SL₂` with itself is surjective, over every
commutative ring. -/
theorem standardPairing_evaluation_surjective :
    Function.Surjective (@ExactPairing.evaluation _ _ _ _ _ (standardPairing R)) := fun c ↦
  ⟨(Pi.single 0 1 : Fin 2 → R) ⊗ₜ[R] (Pi.single 1 c : Fin 2 → R),
    (standardPairing_evaluation_tmul R _ _).trans <| by simp⟩

/-- The closed circle of the standard representation of `SL₂` is `-2`. -/
theorem standardPairing_circle :
    @ExactPairing.coevaluation _ _ _ _ _ (standardPairing R) ≫
        @ExactPairing.evaluation _ _ _ _ _ (standardPairing R) =
      (-2 : R) • 𝟙 (𝟙_ (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))) :=
  FGComoduleCat.detPairing_circle _

end TauCeti.SpecialLinear
