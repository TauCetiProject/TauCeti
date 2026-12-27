/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Rigid
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Left duals of finite projective comodules over a Hopf algebra with bijective antipode

Let `H` be a Hopf algebra over a commutative semiring `k` whose antipode `S` is bijective. A finite
projective comodule `M` then has a left dual in the monoidal category `FGComoduleCat k H`: the
linear dual `leftDual hS M` with the coaction twisted by `S⁻¹`. This is the contravariant dual
`TauCeti.Comodule.contravariantDual` for the coalgebra morphism `S⁻²`. The evaluation
`M ⊗ ᘁM ⟶ 𝟙_` is `m ⊗ φ ↦ φ m`. With the right duals, which exist for each Hopf algebra, the
finite projective comodules form a rigid category, and over a field all finite-dimensional
comodules do. The algebra `H` need not be commutative.

The triangle identities come from the right duality of `leftDual hS M`, by
`exactPairingCongrRight` along the evaluation isomorphism of `M` with the right dual of
`leftDual hS M`. The rigid structures depend on the hypothesis `hS` that `S` is bijective, so they
are definitions and not instances.

## Main declarations

* `TauCeti.FGComoduleCat.leftDual`: the linear dual with the coaction twisted by `S⁻¹`.
* `TauCeti.FGComoduleCat.leftDualEvaluation`, `TauCeti.FGComoduleCat.leftDualCoevaluation`:
  evaluation and coevaluation as morphisms of comodules.
* `TauCeti.FGComoduleCat.leftExactPairing`: `leftDual hS M` is a left dual of `M`.
* `TauCeti.FGComoduleCat.rigidCategory`: over a field and for bijective antipode, the
  finite-dimensional comodules form a rigid category.
* `TauCeti.FGComoduleCat.projectiveRigidCategory`: over a commutative semiring and for bijective
  antipode, the finite projective comodules form a rigid category.
* `TauCeti.FGComoduleCat.leftDualIsoDual`: for involutive antipode, the identity of the linear dual
  is an isomorphism from `leftDual hS M` to `dual k H M`. For commutative `H` over a field, it
  identifies the evaluation with the one of `TauCeti.FGComoduleCat.instRigidCategory`
  (`TauCeti.FGComoduleCat.whiskerLeft_leftDualIsoDual_evaluation`).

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

/-- The linear dual of a finite projective comodule, with the coaction twisted by the inverse of
the antipode. It is the contravariant dual for the coalgebra morphism `S⁻²`. -/
-- Not an `abbrev`, so that instance search does not find the other coaction on the linear dual.
-- `leftDualEquiv` reads its elements as functionals.
def leftDual (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M] :
    FGComoduleCat.{u, v, u} k H :=
  letI := Comodule.contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)
  of (R := k) (C := H) (Module.Dual k M)

variable (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M]

/-- The identification of the module underlying `leftDual hS M` with the linear dual. -/
def leftDualEquiv : leftDual hS M ≃ₗ[k] Module.Dual k M :=
  LinearEquiv.refl k (Module.Dual k M)

/-- The coaction of the left dual is characterized by `Σ φ₀(m) φ₁ = S⁻¹(c(φ, m))`, where `c(φ, m)`
is the matrix coefficient of `M`. -/
theorem dualTensorHom_map_leftDualEquiv_coact (φ : leftDual hS M) (m : M) :
    dualTensorHom k M H (TensorProduct.map (leftDualEquiv hS M).toLinearMap LinearMap.id
        (Comodule.coact (R := k) (C := H) φ)) m =
      HopfAlgebra.inverseAntipode hS
        (Comodule.matrixCoefficient (C := H) (leftDualEquiv hS M φ) m) := by
  have h (ψ : Module.Dual k M) :
      dualTensorHom k M H (TensorProduct.map LinearMap.id LinearMap.id
          ((Comodule.contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)).coact ψ)) m =
        HopfAlgebra.inverseAntipode hS (Comodule.matrixCoefficient (C := H) ψ m) := by
    rw [TensorProduct.map_id, LinearMap.id_apply,
      Comodule.dualTensorHom_contravariantDual_coact_apply, HopfAlgebra.inverseAntipodeSq_apply,
      HopfAlgebra.inverseAntipode_antipode]
  exact h φ

/-- The module underlying `leftDual hS M` is projective. -/
instance instProjectiveLeftDual : Module.Projective k (leftDual hS M) :=
  .of_equiv (leftDualEquiv hS M).symm

/-- Evaluation identifies a finite projective comodule with the antipode-twisted dual of its
inverse-antipode-twisted dual. -/
def leftDualEvalIso : M ≅ dual k H (leftDual hS M) :=
  isoOfLinearEquiv (N := dual k H (leftDual hS M)) (Module.evalEquiv k M) <| by
    let _ : Comodule k H (Module.Dual k M) :=
      Comodule.contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)
    -- The outer dual is the contravariant dual for the identity.
    have h := Comodule.map_eval_coact_contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)
      (CoalgHom.id k H) fun a ↦ by simp
    rw [Comodule.contravariantDual_id, Comodule.dual_coact] at h
    rw [dual_coact]
    exact h

/-- The evaluation isomorphism sends a vector `m` to the functional `φ ↦ φ m`. -/
@[simp]
theorem leftDualEvalIso_hom_apply (m : M) (φ : leftDual hS M) :
    (leftDualEvalIso hS M).hom m φ = leftDualEquiv hS M φ m :=
  (rfl)

/-- The inverse of the evaluation isomorphism sends `x` to the vector at which each functional `φ`
has the value `x φ`. -/
@[simp]
theorem leftDualEquiv_leftDualEvalIso_inv_apply (x : dual k H (leftDual hS M))
    (φ : leftDual hS M) : leftDualEquiv hS M φ ((leftDualEvalIso hS M).inv x) = x φ := by
  rw [← leftDualEvalIso_hom_apply, Iso.inv_hom_id_apply]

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
  have h : (Module.evalEquiv k M).symm.toLinearMap.lTensor (Module.Dual k M)
      (r • coevaluationTensor k (Module.Dual k M)) =
        r • (LinearMap.id : Module.Dual k M →ₗ[k] _).rTensor M
          (TensorProduct.comm k _ _ (coevaluationTensor k M)) := by
    rw [map_smul, coevaluationTensor_dual, ← LinearMap.lTensor_comp_apply,
      ← Module.evalEquiv_toLinearMap, LinearEquiv.symm_comp, LinearMap.lTensor_id_apply,
      LinearMap.rTensor_id_apply]
  rw [leftDualCoevaluation, ConcreteCategory.comp_apply, dualCoevaluation_apply]
  -- The map on the second factor is `(Module.evalEquiv k M).symm`, by the definition of
  -- `leftDualEvalIso`, and `leftDualEquiv` is the identity.
  exact h

/-- The linear dual with the coaction twisted by the inverse antipode is a left dual of a finite
projective comodule. -/
@[instance_reducible]
def leftExactPairing : ExactPairing (leftDual hS M) M where
  evaluation' := leftDualEvaluation hS M
  coevaluation' := leftDualCoevaluation hS M
  evaluation_coevaluation' :=
    (exactPairingCongrRight (leftDualEvalIso hS M)).evaluation_coevaluation'
  coevaluation_evaluation' :=
    (exactPairingCongrRight (leftDualEvalIso hS M)).coevaluation_evaluation'

/-- The evaluation of `leftExactPairing` is `leftDualEvaluation`. -/
theorem leftExactPairing_evaluation :
    letI := leftExactPairing hS M
    ε_ (leftDual hS M) M = leftDualEvaluation hS M :=
  (rfl)

/-- The coevaluation of `leftExactPairing` is `leftDualCoevaluation`. -/
theorem leftExactPairing_coevaluation :
    letI := leftExactPairing hS M
    η_ (leftDual hS M) M = leftDualCoevaluation hS M :=
  (rfl)

/-- Finite projective comodules over a Hopf algebra with bijective antipode form a rigid monoidal
category. The left duals are twisted by the inverse antipode, the right duals by the antipode. -/
-- Expose the body, so that the evaluations of `ᘁM` and `leftDual hS M.obj` can be compared.
@[expose, instance_reducible]
def projectiveRigidCategory : RigidCategory (isProjective.{u, v, u} k H).FullSubcategory where
  toRightRigidCategory := instRightRigidCategoryProjective k H
  leftDual M :=
    { leftDual := ⟨leftDual hS M.obj, (isProjective_iff _).mpr (instProjectiveLeftDual hS M.obj)⟩
      exact :=
        letI : ExactPairing (leftDual hS M.obj) M.obj := leftExactPairing hS M.obj
        ObjectProperty.exactPairingFullSubcategory _ _ }

/-- The comodule underlying the chosen left dual of a finite projective comodule is `leftDual`. -/
@[simp]
theorem projectiveRigidCategory_leftDual_obj
    (M : (isProjective.{u, v, u} k H).FullSubcategory) :
    letI := projectiveRigidCategory hS
    (ᘁM).obj = leftDual hS M.obj :=
  (rfl)

/-- If the antipode is involutive, the identity of the linear dual is an isomorphism between the
two duals of a finite projective comodule. -/
def leftDualIsoDual (hinv : Function.Involutive (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    leftDual hS M ≅ dual k H M :=
  isoOfLinearEquiv (N := dual k H M) (leftDualEquiv hS M) <| by
    have h : TensorProduct.map (LinearMap.id : Module.Dual k M →ₗ[k] _) LinearMap.id ∘ₗ
          (Comodule.contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)).coact =
        (Comodule.dual k H M).coact ∘ₗ LinearMap.id := by
      rw [HopfAlgebra.inverseAntipodeSq_eq_id_of_involutive hinv hS, Comodule.contravariantDual_id,
        TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
    -- `leftDualEquiv` is the identity, by definition.
    exact h

/-- The isomorphism `leftDualIsoDual` is `leftDualEquiv` on the underlying modules. -/
@[simp]
theorem leftDualIsoDual_hom_toLinearMap
    (hinv : Function.Involutive (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    (leftDualIsoDual hS M hinv).hom.hom.toLinearMap = (leftDualEquiv hS M).toLinearMap :=
  (rfl)

/-- The inverse of `leftDualIsoDual` is the inverse of `leftDualEquiv` on the underlying modules. -/
@[simp]
theorem leftDualIsoDual_inv_toLinearMap
    (hinv : Function.Involutive (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    (leftDualIsoDual hS M hinv).inv.hom.toLinearMap = (leftDualEquiv hS M).symm.toLinearMap :=
  (rfl)

end Projective

section Field

variable {k : Type u} [Field k]

/-- Finite-dimensional comodules over a Hopf algebra with bijective antipode form a rigid monoidal
category. The left duals are twisted by the inverse antipode, the right duals by the antipode. -/
-- Expose the body, so that `rigidCategory_evaluation` type checks: its left side is a morphism on
-- `ᘁM` and its right side a morphism on `leftDual hS M`.
@[expose, instance_reducible]
def rigidCategory {H : Type v} [Semiring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    RigidCategory (FGComoduleCat.{u, v, u} k H) where
  toRightRigidCategory := instRightRigidCategory k H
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
theorem rigidCategory_evaluation {H : Type v} [Semiring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (M : FGComoduleCat.{u, v, u} k H) :
    letI := rigidCategory hS
    ε_ (ᘁM) M = leftDualEvaluation hS M :=
  (rfl)

/-- The coevaluation of the chosen left dual of `rigidCategory` is `leftDualCoevaluation`. -/
theorem rigidCategory_coevaluation {H : Type v} [Semiring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (M : FGComoduleCat.{u, v, u} k H) :
    letI := rigidCategory hS
    η_ (ᘁM) M = leftDualCoevaluation hS M :=
  (rfl)

/-- Over a commutative Hopf algebra, `leftDualIsoDual` identifies the evaluation of `leftDual hS M`
with the evaluation of the left dual that `instRigidCategory` chooses. -/
theorem whiskerLeft_leftDualIsoDual_evaluation {H : Type v} [CommSemiring H] [HopfAlgebra k H]
    (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (M : FGComoduleCat.{u, v, u} k H) :
    M ◁ (leftDualIsoDual hS M HopfAlgebra.antipode_antipode).hom ≫ ε_ (ᘁM) M =
      leftDualEvaluation hS M := by
  apply hom_ext_toLinearMap
  apply TensorProduct.ext'
  intro m φ
  -- `instRigidCategory` obtains the left dual from the right dual by the braiding.
  have h : ε_ (ᘁM) M = (β_ M (dual k H M)).hom ≫ dualEvaluation k H M := rfl
  have h' : (M ◁ (leftDualIsoDual hS M HopfAlgebra.antipode_antipode).hom ≫
      (β_ M (dual k H M)).hom ≫ dualEvaluation k H M) (m ⊗ₜ[k] φ) =
        leftDualEvaluation hS M (m ⊗ₜ[k] φ) := by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, whiskerLeft_tmul,
      braiding_hom_apply, dualEvaluation_apply, leftDualEvaluation_apply]
    exact LinearMap.congr_fun (LinearMap.congr_fun
      (leftDualIsoDual_hom_toLinearMap hS M HopfAlgebra.antipode_antipode) φ) m
  rw [h]
  exact h'

end Field

end TauCeti.FGComoduleCat
