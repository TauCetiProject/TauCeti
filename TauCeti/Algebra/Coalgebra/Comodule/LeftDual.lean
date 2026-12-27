/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Dual
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Left duals of finite projective comodules

Let `M` be a finite projective right comodule over a Hopf algebra `H` with bijective antipode `S`.
The linear dual of `M` has two coactions. The one of `TauCeti.Comodule.dual` is twisted by `S`. This
file constructs the other one, which is twisted by the inverse of `S` and is characterized by

```text
Σ φ₀(m) φ₁ = S⁻¹(c(φ, m)),
```

where `c(φ, m)` is the matrix coefficient. It is the corestriction of `TauCeti.Comodule.dual` along
the coalgebra morphism `S⁻²`. The two twists cancel, so evaluation identifies `M` with the
`S`-twisted dual of its `S⁻¹`-twisted dual. The algebra `H` need not be commutative, and the
bijectivity of `S` is an explicit hypothesis `hS`.

## Main declarations

* `TauCeti.Comodule.leftDual`: the explicit, non-global comodule structure on the linear dual,
  twisted by `S⁻¹`.
* `TauCeti.Comodule.dualTensorHom_leftDual_coact_apply`: its characteristic equation.
* `TauCeti.Comodule.matrixCoefficient_leftDual_eval`: its matrix coefficients.
* `TauCeti.Comodule.map_eval_coact_leftDual`: evaluation is colinear from `M` to the `S`-twisted
  dual of its `S⁻¹`-twisted dual.
* `TauCeti.Comodule.leftDual_eq_dual_of_involutive`: the two coactions agree if `S` is involutive.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Section 5.3.

The structure follows the module version in `TauCeti.Algebra.HopfAlgebra.Module.LeftDual`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]
variable (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))

/-- The right-comodule structure on the linear dual of a finite projective right comodule that is
twisted by the inverse of a bijective antipode.

Like `Comodule.dual`, this is not a global instance: the linear dual carries both coactions. -/
@[instance_reducible]
noncomputable def leftDual : Comodule R H (Module.Dual R M) :=
  letI := dual R H M
  Corestrict (HopfAlgebra.inverseAntipodeSq hS)

variable {M}

/-- The characteristic equation of the coaction of `leftDual`: `Σ φ₀(m) φ₁ = S⁻¹(c(φ, m))`. -/
-- Not a `simp` lemma: `simp` unfolds the coaction of `leftDual` to a corestriction.
theorem dualTensorHom_leftDual_coact_apply (φ : Module.Dual R M) (m : M) :
    dualTensorHom R M H ((leftDual M hS).coact φ) m =
      HopfAlgebra.inverseAntipode hS (matrixCoefficient (C := H) φ m) := by
  let := dual R H M
  rw [leftDual, corestrict_coact_apply, dual_coact, ← LinearMap.lTensor_def,
    dualTensorHom_lTensor_dualCoact_apply, HopfAlgebra.inverseAntipodeSq_toLinearMap,
    LinearMap.comp_apply, HopfAlgebra.inverseAntipode_antipode]

/-- The matrix coefficient of `leftDual` at evaluation in `m` and at `φ` is the inverse antipode of
the matrix coefficient of `M` at `φ` and `m`. -/
-- Not a `simp` lemma: `simp` proves it from `CoalgHom.matrixCoefficient_corestrict`.
theorem matrixCoefficient_leftDual_eval (φ : Module.Dual R M) (m : M) :
    (letI := leftDual M hS
     matrixCoefficient (C := H) (Module.Dual.eval R M m) φ) =
      HopfAlgebra.inverseAntipode hS (matrixCoefficient (C := H) φ m) := by
  let := dual R H M
  rw [leftDual, CoalgHom.matrixCoefficient_corestrict, matrixCoefficient_dual_eval,
    HopfAlgebra.inverseAntipodeSq_apply, HopfAlgebra.inverseAntipode_antipode]

variable (M) in
/-- Evaluation from `M` to its double dual commutes with the coactions, if the inner dual carries
the coaction twisted by `S⁻¹` and the outer dual the one twisted by `S`. -/
theorem map_eval_coact_leftDual :
    TensorProduct.map (Module.Dual.eval R M) LinearMap.id ∘ₗ coact (R := R) (C := H) (M := M) =
      (letI := leftDual M hS
       dualCoact (R := R) (H := H) (M := Module.Dual R M)) ∘ₗ Module.Dual.eval R M := by
  let := leftDual M hS
  have h (t : M ⊗[R] H) (φ : Module.Dual R M) :
      dualTensorHom R (Module.Dual R M) H
        (TensorProduct.map (Module.Dual.eval R M) LinearMap.id t) φ =
          TensorProduct.lid R H (TensorProduct.map φ LinearMap.id t) := by
    induction t using TensorProduct.inductionOn with
    | tmul x a => simp
    | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
  ext m
  apply dualTensorHom_bijective.1
  ext φ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, dualTensorHom_dualCoact_apply,
    matrixCoefficient_leftDual_eval, HopfAlgebra.antipode_inverseAntipode, matrixCoefficient_def]

variable (M) in
/-- If the antipode is involutive, for example if `H` is commutative, then the two coactions on the
linear dual agree. -/
theorem leftDual_eq_dual_of_involutive
    (h : Function.Involutive (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    leftDual M hS = dual R H M := by
  apply Comodule.ext
  ext φ
  apply dualTensorHom_bijective.1
  ext m
  rw [dualTensorHom_leftDual_coact_apply,
    HopfAlgebra.inverseAntipode_eq_antipode_of_involutive h hS, dual_coact,
    dualTensorHom_dualCoact_apply]

end TauCeti.Comodule
