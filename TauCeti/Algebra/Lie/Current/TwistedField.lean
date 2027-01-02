/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Field
public import TauCeti.Algebra.Lie.Current.Substitution
public import TauCeti.Algebra.Vertex.CoordinateChange

/-!
# Current fields of actions twisted by a change of coordinate

Let `σ` be a smooth action of the currents `L ⊗ R⸨t⸩` of a Lie algebra `L` on a module `M`, with the
commutator relations of the affine Lie algebra of an invariant form `Φ` at the central value `a`. A
change of coordinate `φ` twists it to the action of `x ⊗ f` through `x ⊗ (f ∘ φ)`. The twist is
again smooth, and has the same form and the same central value
(`TauCeti.CurrentAlgebra.comp_substLieEquiv_mul_sub_mul`).

The field `J^x(z) = ∑ₙ xₙ z⁻ⁿ⁻¹` of a current, smeared by a Laurent series `f`, is the action of
`x ⊗ f` (`TauCeti.CurrentAlgebra.smear_currentField`). Hence the current fields of the
twisted action are the transforms of the original ones by `φ`, in the sense of
`VertexOperator.coordinateChange`. Together with the formula
`VertexOperator.nthProduct_coordinateChange` for the products of transformed fields, this computes
the products of the current fields of the twisted action from those of `σ`.

## Main results

* `TauCeti.CurrentAlgebra.isSmooth_comp_substLieEquiv`: the twisted action is smooth.
* `TauCeti.CurrentAlgebra.currentField_comp_substLieEquiv`: the current fields of the twisted
  action.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.5.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §6.5.
-/

public section

noncomputable section

open scoped TensorProduct LaurentSeries VertexOperator
open VertexOperator

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  {σ : currentAlgebra R L →ₗ[R] Module.End R M} (φ : FormalCoordinate R)

/-- The twist of a smooth action by a change of coordinate is smooth. -/
theorem isSmooth_comp_substLieEquiv (hσ : IsSmooth σ) :
    IsSmooth (σ ∘ₗ (substLieEquiv (L := L) φ).toLinearMap) :=
  isSmooth_iff.2 fun m ↦ (isSmooth_iff.1 hσ m).imp fun _ hN _ hu ↦
    hN _ (substLieEquiv_mem_orderSubmodule φ hu)

/-- The current fields of the action twisted by a change of coordinate are the transformed current
fields. -/
theorem currentField_comp_substLieEquiv (hσ : IsSmooth σ) (x : L) :
    currentField _ (isSmooth_comp_substLieEquiv φ hσ) x =
      coordinateChange φ (currentField σ hσ x) :=
  ext_ncoeff fun n ↦ by
    rw [ncoeff_coordinateChange, smear_currentField, ncoeff_currentField]
    simp

end TauCeti.CurrentAlgebra
