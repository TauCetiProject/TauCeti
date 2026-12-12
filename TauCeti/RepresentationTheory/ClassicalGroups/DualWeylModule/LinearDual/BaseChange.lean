/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.BaseChange
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.LinearDual

/-!
# Base change of the Weyl module and matrix actions

For column degrees given by the row lengths of a Young diagram with at most `n` rows,
the dual Weyl comparison intertwines matrix actions. The Weyl module, its linear dual,
also commutes with scalar extension, compatibly with matrix actions and evaluation forms.
The dual construction uses Mathlib's `IsBaseChange.toDual` and `IsBaseChange.dual`.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti.DualWeylModule

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {N n : ℕ}
  {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)

/-- The tensor comparison commutes with substitution by rectangular matrices. -/
theorem baseChangeEquiv_comp_baseChange_mulLeftMap {N' : ℕ}
    (z : Matrix (Fin N') (Fin N) R) :
    (baseChangeEquiv R S N hμ).toLinearMap ∘ₗ
        (mulLeftMap (d := fun s : Fin n => μ.rowLen s) z).baseChange S =
      mulLeftMap (z.map (algebraMap R S)) ∘ₗ (baseChangeEquiv R S N' hμ).toLinearMap := by
  rw [baseChangeEquiv_toLinearMap, baseChangeEquiv_toLinearMap]
  apply LinearMap.liftBaseChange_comp_baseChange S
  ext1 f
  exact baseChangeMap_mulLeftMap (S := S) z f

/-- **The base change isomorphism is equivariant**: it carries the base change of the action of
a square matrix `a` over `R` to the action of the image of `a` over `S`. -/
theorem baseChangeEquiv_comp_baseChange_dualWeylRep (a : Matrix (Fin N) (Fin N) R) :
    (baseChangeEquiv R S N hμ).toLinearMap ∘ₗ
        (dualWeylRep R N (fun s : Fin n => μ.rowLen s) a).baseChange S =
      dualWeylRep S N _ (a.map (algebraMap R S)) ∘ₗ (baseChangeEquiv R S N hμ).toLinearMap := by
  simpa only [dualWeylRep_apply, Matrix.transpose_map] using
    baseChangeEquiv_comp_baseChange_mulLeftMap (S := S) hμ aᵀ

variable (R S N)

/-- **Change of coefficients on the Weyl module**: a linear form `φ` on the dual Weyl module over
`R`, for column degrees the row lengths of a Young diagram `μ` with at most `n` rows,
extends uniquely to an `S`-linear form on the dual Weyl module over `S` taking the value
`algebraMap R S (φ f)` at the image of `f`
(`TauCeti.DualWeylModule.weylBaseChangeMap_apply_baseChangeMap`). -/
noncomputable def weylBaseChangeMap :
    Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s) →ₗ[R]
      Module.Dual S (dualWeylModule S N fun s : Fin n => μ.rowLen s) :=
  (isBaseChange_baseChangeMap R S N hμ).toDual

variable {R S N}

@[simp]
theorem weylBaseChangeMap_apply_baseChangeMap
    (φ : Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s))
    (f : dualWeylModule R N fun s : Fin n => μ.rowLen s) :
    weylBaseChangeMap R S N hμ φ (baseChangeMap R S N _ f) = algebraMap R S (φ f) :=
  IsBaseChange.toDual_comp_apply _ φ f

variable (R S N) in
/-- **Base change of the Weyl module.** The Weyl module `W_S = Module.Dual S ∇_S` of the polynomial
model of the row lengths of a Young diagram `μ` with at most `n` rows, over an `R`-algebra `S`
is the base change of `W_R`. For `R = ℤ`: the Weyl module over every
commutative ring is the base change of the Weyl lattice. -/
theorem isBaseChange_weylBaseChangeMap : IsBaseChange S (weylBaseChangeMap R S N hμ) :=
  haveI := Module.Free.of_basis (standardBasis R N hμ)
  haveI := Module.Finite.of_basis (standardBasis R N hμ)
  (isBaseChange_baseChangeMap R S N hμ).dual

/-- Extension of forms commutes with the dual of rectangular substitution. -/
theorem weylBaseChangeMap_dualMap_mulLeftMap {N' : ℕ}
    (z : Matrix (Fin N') (Fin N) R)
    (φ : Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s)) :
    weylBaseChangeMap R S N' hμ ((mulLeftMap z).dualMap φ) =
      (mulLeftMap (z.map (algebraMap R S))).dualMap (weylBaseChangeMap R S N hμ φ) := by
  refine (isBaseChange_baseChangeMap R S N' hμ).algHom_ext _ _ fun f => ?_
  simp only [LinearMap.dualMap_apply, ← baseChangeMap_mulLeftMap,
    weylBaseChangeMap_apply_baseChangeMap]

/-- The change of coefficients on the Weyl modules carries the action of a square matrix `g` over
`R` to the action of its image over `S`. -/
theorem weylBaseChangeMap_polynomialWeylRep (g : Matrix (Fin N) (Fin N) R)
    (φ : Module.Dual R (dualWeylModule R N fun s : Fin n => μ.rowLen s)) :
    weylBaseChangeMap R S N hμ (polynomialWeylRep R N _ g φ) =
      polynomialWeylRep S N _ (g.map (algebraMap R S)) (weylBaseChangeMap R S N hμ φ) := by
  simpa only [polynomialWeylRep_apply] using weylBaseChangeMap_dualMap_mulLeftMap hμ g φ

/-- The Weyl tensor comparison intertwines scalar extensions of square matrix actions. -/
theorem weylBaseChangeEquiv_comp_baseChange_polynomialWeylRep
    (g : Matrix (Fin N) (Fin N) R) :
    (isBaseChange_weylBaseChangeMap R S N hμ).equiv.toLinearMap ∘ₗ
        (polynomialWeylRep R N (fun s : Fin n => μ.rowLen s) g).baseChange S =
      polynomialWeylRep S N _ (g.map (algebraMap R S)) ∘ₗ
        (isBaseChange_weylBaseChangeMap R S N hμ).equiv.toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun s φ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
    IsBaseChange.equiv_tmul, weylBaseChangeMap_polynomialWeylRep, map_smul]

/-- The change of coefficients on the Weyl modules sends the evaluation form at a matrix `y` over
`R` to the evaluation form at its image over `S`. -/
@[simp]
theorem weylBaseChangeMap_evalForm (y : Matrix (Fin N) (Fin n) R) :
    weylBaseChangeMap R S N hμ (evalForm y) = evalForm (y.map (algebraMap R S)) := by
  refine (isBaseChange_baseChangeMap R S N hμ).algHom_ext _ _ fun f => ?_
  rw [weylBaseChangeMap_apply_baseChangeMap, evalForm_map_baseChangeMap]

end TauCeti.DualWeylModule
