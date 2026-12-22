/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Dual

/-!
# Base change of hermitian vector bundles commutes with duals

Let `L/K` be an extension of fields and `E` a hermitian vector bundle over `Spec 𝓞 K`. Base change
to `𝓞 L` commutes with the dual: the scalar-extended evaluation
`TauCeti.Module.Dual.baseChangeEvaluationEquiv`,
`𝓞 L ⊗_{𝓞 K} Hom(E, 𝓞 K) ≅ Hom_{𝓞 L}(𝓞 L ⊗_{𝓞 K} E, 𝓞 L)`, `a ⊗ f ↦ (b ⊗ x ↦ a b f(x))`, an
equivalence because `E` is finitely generated projective, is an isometry from `(E^∨)_{𝓞 L}` to
`(E_{𝓞 L})^∨` (`TauCeti.HermitianMetric.isometryEquivBaseChangeDual`,
`TauCeti.HermitianBundle.isometryEquivBaseChangeDual`) (Bost, Appendice A.2–A.3).

At a complex embedding `τ` of `L` with restriction `σ = τ|K`, both fibres are identified with the
fibre of `E` at `σ` (`TauCeti.HermitianMetric.baseChangeFiberEquiv`), and under these
identifications the pairing of the dual of the base change with the base change is the pairing of
`E^∨` with `E` at `σ` (`TauCeti.HermitianMetric.dualPairing_baseChangeEvaluation`). So the Riesz
vectors of the base-changed metric are the Riesz vectors of `h_σ`
(`TauCeti.HermitianMetric.baseChangeFiberEquiv_dualVector_baseChange`), and both dual forms are
`h^∨_σ`.

## Main declarations

* `TauCeti.HermitianMetric.isometryEquivBaseChangeDual`: the isometry
  `(E^∨)_{𝓞 L} ≅ (E_{𝓞 L})^∨` of hermitian metrics, with its value
  `isometryEquivBaseChangeDual_tmul_tmul`.
* `TauCeti.HermitianBundle.isometryEquivBaseChangeDual`: the same for hermitian vector bundles,
  with its value `TauCeti.HermitianBundle.isometryEquivBaseChangeDual_tmul_tmul`.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.2–A.3, p. 147
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti

open NumberField NumberField.ComplexEmbedding

namespace HermitianMetric

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {E : Type*} [AddCommGroup E] [Module (𝓞 K) E]

/-- Under the fibre identifications of `TauCeti.HermitianMetric.baseChangeFiberEquiv`, the pairing
at `τ` of the base change of `E^∨` with the base change of `E`, through the scalar-extended
evaluation, is the pairing of `E^∨` with `E` at `τ|K`. -/
theorem dualPairing_baseChangeEvaluation (τ : L →+* ℂ)
    (z : Codomain τ ⊗[𝓞 L] (𝓞 L ⊗[𝓞 K] Module.Dual (𝓞 K) E))
    (v : Codomain τ ⊗[𝓞 L] (𝓞 L ⊗[𝓞 K] E)) :
    dualPairing (𝓞 L ⊗[𝓞 K] E) τ
        ((TauCeti.Module.Dual.baseChangeEvaluation (R := 𝓞 K) (M := E) (A := 𝓞 L)).lTensor
          (Codomain τ) z) v =
      dualPairing E (τ.comp (algebraMap K L)) (baseChangeFiberEquiv K (Module.Dual (𝓞 K) E) τ z)
        (baseChangeFiberEquiv K E τ v) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul c w =>
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁, h₂]
    | tmul a f =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul d u =>
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | tmul b x =>
          simp [TauCeti.Module.Dual.baseChangeEvaluation_tmul, RingOfIntegers.coe_eq_algebraMap,
            ← IsScalarTower.algebraMap_apply]
          ring

variable [Module.Finite (𝓞 K) E] (h : HermitianMetric K E)

/-- The Riesz vector, for the base-changed metric, of the image of `z` under the scalar-extended
evaluation is, through the fibre identification, the Riesz vector for `h_{τ|K}` of the image of
`z`. -/
theorem baseChangeFiberEquiv_dualVector_baseChange (τ : L →+* ℂ)
    (z : Codomain τ ⊗[𝓞 L] (𝓞 L ⊗[𝓞 K] Module.Dual (𝓞 K) E)) :
    baseChangeFiberEquiv K E τ (h.baseChange.dualVector τ
        ((TauCeti.Module.Dual.baseChangeEvaluation (R := 𝓞 K) (M := E) (A := 𝓞 L)).lTensor
          (Codomain τ) z)) =
      h.dualVector (τ.comp (algebraMap K L))
        (baseChangeFiberEquiv K (Module.Dual (𝓞 K) E) τ z) := by
  rw [← LinearEquiv.eq_symm_apply, dualVector_eq_iff]
  ext v
  rw [baseChange_form_apply, LinearEquiv.apply_symm_apply, form_dualVector,
    dualPairing_baseChangeEvaluation]

variable [Module.Projective (𝓞 K) E]

/-- **Base change commutes with duals**: the isometry `(E^∨)_{𝓞 L} ≅ (E_{𝓞 L})^∨`,
`a ⊗ f ↦ (b ⊗ x ↦ a b f(x))`. -/
def isometryEquivBaseChangeDual :
    IsometryEquiv (h.dual.baseChange (L := L)) h.baseChange.dual where
  toLinearEquiv := TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := 𝓞 K) (M := E) (A := 𝓞 L)
  form_tmul τ x y := by
    have hx := h.baseChangeFiberEquiv_dualVector_baseChange τ (1 ⊗ₜ x)
    have hy := h.baseChangeFiberEquiv_dualVector_baseChange τ (1 ⊗ₜ y)
    rw [LinearMap.lTensor_tmul] at hx hy
    rw [TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
      TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply, dual_form_apply, baseChange_form_apply,
      hx, hy, baseChange_form_apply, dual_form_apply]

@[simp]
theorem toLinearEquiv_isometryEquivBaseChangeDual :
    (h.isometryEquivBaseChangeDual (L := L)).toLinearEquiv =
      TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := 𝓞 K) (M := E) (A := 𝓞 L) :=
  (rfl)

/-- The isometry sends `a ⊗ f` to the functional `b ⊗ x ↦ a b f(x)`. -/
@[simp]
theorem isometryEquivBaseChangeDual_tmul_tmul (a b : 𝓞 L) (f : Module.Dual (𝓞 K) E) (x : E) :
    h.isometryEquivBaseChangeDual (a ⊗ₜ f) (b ⊗ₜ x) = a * b * algebraMap (𝓞 K) (𝓞 L) (f x) := by
  rw [← IsometryEquiv.coe_toLinearEquiv, toLinearEquiv_isometryEquivBaseChangeDual,
    TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
    TauCeti.Module.Dual.baseChangeEvaluation_tmul]

end HermitianMetric

namespace HermitianBundle

universe u u' v

variable {K : Type u} {L : Type u'} [Field K] [Field L] [Algebra K L]

/-- **Base change commutes with duals** of hermitian vector bundles:
`(E^∨)_{𝓞 L} ≅ (E_{𝓞 L})^∨` isometrically. -/
def isometryEquivBaseChangeDual (E : HermitianBundle.{u, v} K) :
    HermitianMetric.IsometryEquiv (E.dual.baseChange (L := L)).metric
      (E.baseChange (L := L)).dual.metric :=
  E.metric.isometryEquivBaseChangeDual

@[simp]
theorem toLinearEquiv_isometryEquivBaseChangeDual (E : HermitianBundle.{u, v} K) :
    (E.isometryEquivBaseChangeDual (L := L)).toLinearEquiv =
      TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := 𝓞 K) (M := E) (A := 𝓞 L) :=
  (rfl)

/-- The isometry sends `a ⊗ f` to the functional `b ⊗ x ↦ a b f(x)`. The image, an element of the
carrier of `(E_{𝓞 L})^∨`, is applied as an element of `Module.Dual`. -/
@[simp]
theorem isometryEquivBaseChangeDual_tmul_tmul (E : HermitianBundle.{u, v} K) (a b : 𝓞 L)
    (f : Module.Dual (𝓞 K) E) (x : E) :
    DFunLike.coe (F := Module.Dual (𝓞 L) (𝓞 L ⊗[𝓞 K] E)) (E.isometryEquivBaseChangeDual (a ⊗ₜ f))
        (b ⊗ₜ x) =
      a * b * algebraMap (𝓞 K) (𝓞 L) (f x) :=
  E.metric.isometryEquivBaseChangeDual_tmul_tmul a b f x

end HermitianBundle

end TauCeti
