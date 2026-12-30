/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftDual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Left duals of finite projective comodules over a Hopf algebra with bijective antipode

Let `H` be a Hopf algebra over a commutative semiring `k` whose antipode `S` is bijective. A finite
projective comodule `M` then has a left dual in the monoidal category `FGComoduleCat k H`: the
linear dual `leftDual hS M` with the coaction twisted by `S⁻¹`. This is the contravariant dual
`TauCeti.Comodule.contravariantDual` for the coalgebra morphism `S⁻²`. The evaluation
`M ⊗ ᘁM ⟶ 𝟙_` is `m ⊗ φ ↦ φ m`. With the right duals, which exist for each Hopf algebra,
all finite comodules form a rigid category over a semisimple commutative ring.
The algebra `H` need not be commutative.

The triangle identities come from the right duality of `leftDual hS M`, by
`exactPairingCongrRight` along the evaluation isomorphism of `M` with the right dual of
`leftDual hS M`. The rigid structures depend on the hypothesis `hS` that `S` is bijective, so they
are definitions and not instances.

## Main declarations

* `TauCeti.FGComoduleCat.leftDualEvaluation`, `TauCeti.FGComoduleCat.leftDualCoevaluation`:
  evaluation and coevaluation as morphisms of comodules.
* `TauCeti.FGComoduleCat.leftExactPairing`: `leftDual hS M` is a left dual of `M`.
* `TauCeti.FGComoduleCat.rigidCategory`: over a semisimple commutative ring, finite
  comodules form a rigid category when the antipode is bijective.
* `TauCeti.FGComoduleCat.whiskerLeft_leftDualIsoDual_evaluation`: over a commutative Hopf algebra,
  `leftDualIsoDual` carries the braided evaluation to `leftDualEvaluation`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Sections 2.10 and 5.3.

The structure follows the module version in `TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v

attribute [local instance] Comodule.dual

section Projective

variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [HopfAlgebra k H]
variable (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))

variable (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M]

/-- The evaluation `m ⊗ φ ↦ φ m` of the left dual, as a morphism of comodules. -/
def leftDualEvaluation : M ⊗ leftDual hS M ⟶ 𝟙_ (FGComoduleCat.{u, v, u} k H) :=
  (leftDualEvalIso hS M).hom ▷ leftDual hS M ≫ dualEvaluation k H (leftDual hS M)

/-- The evaluation of the left dual applies the functional to the vector. -/
@[simp]
theorem leftDualEvaluation_apply (m : M) (φ : leftDual hS M) :
    leftDualEvaluation hS M (m ⊗ₜ[k] φ) = leftDualEquiv hS M φ m := by
  rw [leftDualEvaluation, ConcreteCategory.comp_apply, whiskerRight_tmul, dualEvaluation_apply,
    leftDualEvalIso_hom_apply]

/-- The coevaluation of the left dual, as a morphism of comodules. -/
def leftDualCoevaluation : 𝟙_ (FGComoduleCat.{u, v, u} k H) ⟶ leftDual hS M ⊗ M :=
  dualCoevaluation k H (leftDual hS M) ≫ leftDual hS M ◁ (leftDualEvalIso hS M).inv

/-- The coevaluation of the left dual sends `r` to `r` times the coevaluation tensor of `M` with
the factors swapped. -/
@[simp]
theorem leftDualCoevaluation_apply (r : k) :
    leftDualCoevaluation hS M r = r • (leftDualEquiv hS M).symm.toLinearMap.rTensor M
      (TensorProduct.comm k _ _ (coevaluationTensor k M)) := by
  rw [leftDualCoevaluation, ConcreteCategory.comp_apply, dualCoevaluation_apply]
  rw [← hom_toLinearMap_apply, whiskerLeft_toLinearMap, ← LinearMap.lTensor_def]
  exact leftDualEvalIso_inv_coevaluationTensor hS M r

/-- The linear dual with the coaction twisted by the inverse antipode is a left dual of a finite
projective comodule. -/
@[instance_reducible]
def leftExactPairing : ExactPairing (leftDual hS M) M :=
  exactPairingCongrRight (leftDualEvalIso hS M)

/-- The evaluation of `leftExactPairing` is `leftDualEvaluation`. -/
@[simp]
theorem leftExactPairing_evaluation :
    letI := leftExactPairing hS M
    ε_ (leftDual hS M) M = leftDualEvaluation hS M :=
  (exactPairingCongrRight_evaluation (leftDualEvalIso hS M)).trans (by
    rw [evaluation_dual, leftDualEvaluation])

/-- The coevaluation of `leftExactPairing` is `leftDualCoevaluation`. -/
@[simp]
theorem leftExactPairing_coevaluation :
    letI := leftExactPairing hS M
    η_ (leftDual hS M) M = leftDualCoevaluation hS M :=
  (exactPairingCongrRight_coevaluation (leftDualEvalIso hS M)).trans (by
    rw [coevaluation_dual, leftDualCoevaluation])

end Projective

section Semisimple

variable {k : Type u} [CommRing k] [IsSemisimpleRing k]

attribute [local instance] Module.projective_of_isSemisimpleRing

/-- Over a semisimple commutative ring, every finite comodule is projective as a module.
For a Hopf algebra with bijective antipode, these comodules form a rigid monoidal category. -/
-- Expose the body, so that `rigidCategory_evaluation` type checks: its left side is a morphism on
-- `ᘁM` and its right side a morphism on `leftDual hS M`.
@[expose, instance_reducible]
def rigidCategory {H : Type v} [Semiring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    RigidCategory (FGComoduleCat.{u, v, u} k H) where
  rightDual M := instHasRightDual k H M
  leftDual M := { leftDual := leftDual hS M, exact := leftExactPairing hS M }

/-- The chosen left dual of `rigidCategory` is `leftDual`. -/
@[simp]
theorem rigidCategory_leftDual {H : Type v} [Semiring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (M : FGComoduleCat.{u, v, u} k H) :
    letI := rigidCategory hS
    (ᘁM) = leftDual hS M :=
  (rfl)

/-- The evaluation of the chosen left dual of `rigidCategory` is `leftDualEvaluation`. -/
@[simp]
theorem rigidCategory_evaluation {H : Type v} [Semiring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (M : FGComoduleCat.{u, v, u} k H) :
    letI := rigidCategory hS
    ε_ (ᘁM) M = leftDualEvaluation hS M :=
  leftExactPairing_evaluation hS M

/-- The coevaluation of the chosen left dual of `rigidCategory` is `leftDualCoevaluation`. -/
@[simp]
theorem rigidCategory_coevaluation {H : Type v} [Semiring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (M : FGComoduleCat.{u, v, u} k H) :
    letI := rigidCategory hS
    η_ (ᘁM) M = leftDualCoevaluation hS M :=
  leftExactPairing_coevaluation hS M

end Semisimple

variable {k : Type u} [CommSemiring k]

/-- Over a commutative Hopf algebra, `leftDualIsoDual` identifies the evaluation of `leftDual hS M`
with the evaluation obtained from the right dual of a finite projective comodule by braiding. -/
theorem whiskerLeft_leftDualIsoDual_evaluation {H : Type v} [CommSemiring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] :
    letI : HasLeftDual M := BraidedCategory.hasLeftDualOfHasRightDual
    M ◁ (leftDualIsoDual hS M HopfAlgebra.antipode_antipode).hom ≫ ε_ (ᘁM) M =
      leftDualEvaluation hS M := by
  let : HasLeftDual M := BraidedCategory.hasLeftDualOfHasRightDual
  apply hom_ext_toLinearMap
  apply TensorProduct.ext'
  intro m φ
  have h : ε_ (ᘁM) M = (β_ M (dual k H M)).hom ≫ dualEvaluation k H M :=
    (TauCeti.exactPairing_swap_evaluation M (dual k H M)).trans
      (congrArg _ (evaluation_dual k H M))
  have h' : (M ◁ (leftDualIsoDual hS M HopfAlgebra.antipode_antipode).hom ≫
      (β_ M (dual k H M)).hom ≫ dualEvaluation k H M) (m ⊗ₜ[k] φ) =
        leftDualEvaluation hS M (m ⊗ₜ[k] φ) := by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, whiskerLeft_tmul,
      braiding_hom_apply, dualEvaluation_apply, leftDualEvaluation_apply]
    exact LinearMap.congr_fun (LinearMap.congr_fun
      (leftDualIsoDual_hom_toLinearMap hS M HopfAlgebra.antipode_antipode) φ) m
  rw [h, hom_toLinearMap_apply, hom_toLinearMap_apply]
  exact h'

end TauCeti.FGComoduleCat
