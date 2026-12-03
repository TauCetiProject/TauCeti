/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# The right comodule algebra of a smash product

`IsRightComoduleAlgebra` asserts that a given `Comodule` coaction preserves the unit and
multiplication. For a `LeftModuleAlgebra` action of `H` on `A`, `SmashProduct.rightCoaction`
transports the cofree coaction on `A ⊗[R] H` to the smash product. This coaction is compatible
with the smash multiplication (Qi, *Hopfological algebra*, Definition 2.4).
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra TensorProduct

namespace TauCeti

/-- A specified right coaction `ρ` on an algebra preserves the unit and multiplication
of the tensor-product algebra. -/
structure IsRightComoduleAlgebra {R C A : Type*} [CommSemiring R] [Semiring C]
    [Algebra R C] [Coalgebra R C] [Semiring A] [Algebra R A] (ρ : Comodule R C A) : Prop where
  /-- The coaction preserves the unit. -/
  coact_one : ρ.coact 1 = 1
  /-- The coaction preserves multiplication. -/
  coact_mul (a b : A) : ρ.coact (a * b) = ρ.coact a * ρ.coact b

namespace LeftModuleAlgebra.SmashProduct

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] {μ : LeftModuleAlgebra R H A}

/-- The right `H`-coaction of the smash product, transported from the cofree comodule
`A ⊗[R] H` via `linearEquivTensor`. -/
@[implicit_reducible]
noncomputable def rightCoaction (μ : LeftModuleAlgebra R H A) : Comodule R H (SmashProduct μ) :=
  letI := Comodule.cofree R H A
  Comodule.Transport (linearEquivTensor μ).symm

/-- On `a # h`, the right coaction comultiplies `h`, then identifies the first two
tensor factors with the smash product. -/
theorem rightCoaction_pure (a : A) (h : H) :
    (rightCoaction μ).coact (pure a h) =
      TensorProduct.map (linearEquivTensor μ).symm.toLinearMap LinearMap.id
        ((TensorProduct.assoc R A H H).symm (a ⊗ₜ[R] comul h)) := by
  let := Comodule.cofree R H A
  rw [rightCoaction, Comodule.transport_coact_apply, LinearEquiv.symm_symm,
    linearEquivTensor_pure, Comodule.cofree_coact_tmul]

/-- The right coaction on `a # h` is the sum of `(a # h₁) ⊗ₜ h₂` over a representation
of the comultiplication of `h`. -/
theorem _root_.Coalgebra.Repr.rightCoaction_pure {h : H} {ι : Type*} (r : Repr R h ι) (a : A) :
    (rightCoaction μ).coact (pure a h) =
      ∑ i ∈ r.index, pure (μ := μ) a (r.left i) ⊗ₜ[R] r.right i := by
  rw [SmashProduct.rightCoaction_pure, ← r.eq]
  simp only [tmul_sum, map_sum, assoc_symm_tmul, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, linearEquivTensor_symm_tmul, LinearMap.id_apply]

/-- The left inclusion of `A` and the comultiplication of `H`, followed by
the inclusion into `SmashProduct μ ⊗[R] H`, satisfy the smash-product relation. -/
theorem smashCompatible_includeLeft_comul :
    μ.SmashCompatible (Algebra.TensorProduct.includeLeft.comp (includeA (μ := μ)))
      ((Algebra.TensorProduct.map (includeH (μ := μ)) (AlgHom.id R H)).comp
        (Bialgebra.comulAlgHom R H)) := by
  rw [smashCompatible_iff]
  intro h a
  let eval : H →ₗ[R] A := LinearMap.applyₗ a ∘ₗ μ.action.toLinearMap
  let F : (H ⊗[R] H) ⊗[R] H →ₗ[R] SmashProduct μ ⊗[R] H :=
    TensorProduct.map ((linearEquivTensor μ).symm.toLinearMap ∘ₗ
      TensorProduct.map eval LinearMap.id) LinearMap.id
  have hcoassoc :
      F (comul.rTensor H (comul h)) =
        F ((TensorProduct.assoc R H H H).symm (comul.lTensor H (comul h))) :=
    congrArg F (Coalgebra.coassoc_symm_apply h).symm
  simp only [← (ℛ R _).eq, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    sum_tmul, tmul_sum, assoc_symm_tmul, F, eval, TensorProduct.map_tmul, LinearMap.comp_apply,
    LinearMap.id_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.applyₗ_apply_apply, linearEquivTensor_symm_tmul] at hcoassoc
  simpa only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    Algebra.TensorProduct.includeLeft_apply, ← (ℛ R _).eq, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, includeH_mul_includeA (ℛ R _),
    sum_tmul, Finset.mul_sum, includeA_mul_includeH] using hcoassoc

/-- The algebra homomorphism extending the left inclusion of `A` and the
comultiplication of `H` into `SmashProduct μ ⊗[R] H`. -/
noncomputable def rightCoactionAlgHom (μ : LeftModuleAlgebra R H A) :
    SmashProduct μ →ₐ[R] SmashProduct μ ⊗[R] H :=
  lift (μ := μ) _ _ smashCompatible_includeLeft_comul

/-- The algebra homomorphism underlying the right coaction agrees with the transported coaction. -/
@[simp]
theorem rightCoactionAlgHom_apply (x : SmashProduct μ) :
    rightCoactionAlgHom μ x = (rightCoaction μ).coact x := by
  induction x using SmashProduct.inductionOn with
  | pure a h =>
    rw [rightCoactionAlgHom, lift_pure]
    simp only [AlgHom.comp_apply,
      Bialgebra.comulAlgHom_apply, Algebra.TensorProduct.includeLeft_apply, ← (ℛ R h).eq,
      map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, includeA_mul_includeH,
      (ℛ R h).rightCoaction_pure]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The canonical right coaction of the smash product preserves the unit and multiplication. -/
theorem isRightComoduleAlgebra_rightCoaction : IsRightComoduleAlgebra (rightCoaction μ) where
  coact_one := by rw [← rightCoactionAlgHom_apply, map_one]
  coact_mul a b := by simp only [← rightCoactionAlgHom_apply, map_mul]

end LeftModuleAlgebra.SmashProduct

end TauCeti
