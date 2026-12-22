/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# The right comodule algebra of a smash product

For a `LeftModuleAlgebra` action of `H` on `A`, `SmashProduct.rightCoaction` transports the
cofree coaction on `A ⊗[R] H` to the smash product. The resulting `ComoduleAlgebra` structure
is compatible with the smash multiplication (Qi, *Hopfological algebra*, Definition 2.4).
-/

public section

open scoped TensorProduct Coalgebra
open Coalgebra TensorProduct

namespace TauCeti

namespace LeftModuleAlgebra.SmashProduct

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] {μ : LeftModuleAlgebra R H A}

/-- The right `H`-coaction of the smash product, transported from the cofree comodule
`A ⊗[R] H` via `linearEquivTensor`. On pure tensors it is given by `rightCoaction_coact_pure`. -/
@[implicit_reducible]
noncomputable def rightCoaction (μ : LeftModuleAlgebra R H A) : Comodule R H (SmashProduct μ) :=
  letI := Comodule.cofree R H A
  Comodule.Transport (linearEquivTensor μ).symm

/-- On a pure tensor, the right coaction applies comultiplication to the `H` factor
and pairs the first output with `a` in the smash product. -/
@[simp↓]
theorem rightCoaction_coact_pure (a : A) (h : H) :
    (rightCoaction μ).coact (pure a h) =
      TensorProduct.map ((linearEquivTensor μ).symm.toLinearMap ∘ₗ TensorProduct.mk R A H a)
        LinearMap.id (Coalgebra.comul h) := by
  simp only [Comodule.transport_coact_apply, LinearEquiv.symm_symm, linearEquivTensor_pure,
    Comodule.cofree_coact_tmul]
  generalize Coalgebra.comul (R := R) h = z
  induction z using TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
      TensorProduct.mk_apply]
  | add z₁ z₂ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]

/-- The right coaction on `a # h` is the sum of `(a # h₁) ⊗ₜ h₂` over a representation
of the comultiplication of `h`. -/
theorem _root_.Coalgebra.Repr.smashProduct_rightCoaction_coact_pure {h : H} {ι : Type*}
    (r : Repr R h ι) (a : A) :
    (rightCoaction μ).coact (pure a h) =
      ∑ i ∈ r.index, pure (μ := μ) a (r.left i) ⊗ₜ[R] r.right i := by
  simp only [rightCoaction_coact_pure, ← r.eq, map_sum, TensorProduct.map_tmul,
    LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap,
    linearEquivTensor_symm_tmul, LinearMap.id_apply]

/-- Multiplying the left inclusion of `a` by the included comultiplication of `h`
gives the sum of pure smash tensors determined by `r`. -/
private theorem includeLeft_includeA_mul_map_comul {h : H} {ι : Type*}
    (r : Repr R h ι) (a : A) :
    Algebra.TensorProduct.includeLeft (S := R) (B := H) (includeA (μ := μ) a) *
        Algebra.TensorProduct.map (includeH (μ := μ)) (AlgHom.id R H)
          (Bialgebra.comulAlgHom R H h) =
      ∑ i ∈ r.index, pure (μ := μ) a (r.left i) ⊗ₜ[R] r.right i := by
  simp only [Bialgebra.comulAlgHom_apply, Algebra.TensorProduct.includeLeft_apply, ← r.eq,
    map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, includeA_mul_includeH]

/-- The left inclusion of `A` and the comultiplication of `H`, followed by
the inclusion into `SmashProduct μ ⊗[R] H`, satisfy the smash-product relation. -/
private theorem smashCompatible_includeLeft_comul :
    μ.SmashCompatible (Algebra.TensorProduct.includeLeft.comp (includeA (μ := μ)))
      ((Algebra.TensorProduct.map (includeH (μ := μ)) (AlgHom.id R H)).comp
        (Bialgebra.comulAlgHom R H)) := by
  rw [smashCompatible_iff (ℛ R)]
  intro h a
  let r := ℛ R h
  let eval : H →ₗ[R] A := LinearMap.applyₗ a ∘ₗ μ.action.toLinearMap
  let F : H ⊗[R] (H ⊗[R] H) →ₗ[R] SmashProduct μ ⊗[R] H :=
    TensorProduct.map ((linearEquivTensor μ).symm.toLinearMap ∘ₗ
      TensorProduct.map eval LinearMap.id) LinearMap.id ∘ₗ
        (TensorProduct.assoc R H H H).symm.toLinearMap
  -- Applying F to coassociativity evaluates its first leg on a and puts the
  -- second leg into the smash product, giving the two sides of the smash relation.
  have hcoassoc := congrArg F
    (Coalgebra.sum_tmul_tmul_eq r (fun i => ℛ R (r.left i)) (fun i => ℛ R (r.right i)))
  simp only [map_sum, F, eval, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
    linearEquivTensor_symm_tmul] at hcoassoc
  simp only [AlgHom.comp_apply]
  simp_rw [includeLeft_includeA_mul_map_comul (ℛ R _)]
  simpa only [Bialgebra.comulAlgHom_apply, Algebra.TensorProduct.includeLeft_apply,
    ← r.eq, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, includeH_mul_includeA (ℛ R _),
    sum_tmul, includeA_mul_includeH] using hcoassoc

/-- The algebra homomorphism extending the left inclusion of `A` and the
comultiplication of `H` into `SmashProduct μ ⊗[R] H`. -/
private noncomputable def rightCoactionAlgHom (μ : LeftModuleAlgebra R H A) :
    SmashProduct μ →ₐ[R] SmashProduct μ ⊗[R] H :=
  lift (μ := μ) _ _ smashCompatible_includeLeft_comul

/-- The algebra homomorphism underlying the right coaction agrees with the transported coaction. -/
@[local simp]
private theorem rightCoactionAlgHom_apply (x : SmashProduct μ) :
    rightCoactionAlgHom μ x = (rightCoaction μ).coact x := by
  induction x using SmashProduct.inductionOn with
  | pure a h =>
    rw [rightCoactionAlgHom, lift_pure]
    simp only [AlgHom.comp_apply, includeLeft_includeA_mul_map_comul (ℛ R h),
      (ℛ R h).smashProduct_rightCoaction_coact_pure]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The `ComoduleAlgebra` on the smash product with `rightCoaction` as its underlying
comodule structure. -/
@[implicit_reducible]
noncomputable def rightCoactionComoduleAlgebra : ComoduleAlgebra R H (SmashProduct μ) where
  toComodule := rightCoaction μ
  coact_one := (rightCoactionAlgHom_apply (μ := μ) 1).symm.trans (map_one _)
  coact_mul a b := (rightCoactionAlgHom_apply (a * b)).symm.trans
    ((map_mul (rightCoactionAlgHom μ) a b).trans
      (congrArg₂ (· * ·) (rightCoactionAlgHom_apply a) (rightCoactionAlgHom_apply b)))

/-- The comodule underlying `rightCoactionComoduleAlgebra` is `rightCoaction`. -/
@[simp]
theorem rightCoactionComoduleAlgebra_toComodule :
    (rightCoactionComoduleAlgebra (μ := μ)).toComodule = rightCoaction μ := (rfl)

end LeftModuleAlgebra.SmashProduct

end TauCeti
