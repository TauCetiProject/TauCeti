/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Prod

/-!
# Base change of hermitian vector bundles commutes with orthogonal sums

Let `L/K` be an extension of fields and `E`, `F` hermitian vector bundles over `Spec 𝓞 K`. Base
change to `𝓞 L` commutes with the orthogonal sum: Mathlib's `TensorProduct.prodRight`,
`𝓞 L ⊗_{𝓞 K} (E × F) ≅ (𝓞 L ⊗_{𝓞 K} E) × (𝓞 L ⊗_{𝓞 K} F)`, `a ⊗ (x, y) ↦ (a ⊗ x, a ⊗ y)`, is an
isometry from `(E ⊕ F)_{𝓞 L}` to `E_{𝓞 L} ⊕ F_{𝓞 L}`
(`TauCeti.HermitianMetric.isometryEquivBaseChangeProd`,
`TauCeti.HermitianBundle.isometryEquivBaseChangeProd`): at a complex embedding `τ` of `L` both
forms are the orthogonal sum of `h_{τ|K}` and `h'_{τ|K}` (Bost, Appendice A.2–A.3).

## Main declarations

* `TauCeti.HermitianMetric.isometryEquivBaseChangeProd`: the isometry
  `(E ⊕ F)_{𝓞 L} ≅ E_{𝓞 L} ⊕ F_{𝓞 L}` of hermitian metrics, with its value
  `isometryEquivBaseChangeProd_tmul` and that of its inverse
  `isometryEquivBaseChangeProd_symm_tmul`.
* `TauCeti.HermitianBundle.isometryEquivBaseChangeProd`: the same for hermitian vector bundles,
  with the values `isometryEquivBaseChangeProd_tmul` and `isometryEquivBaseChangeProd_symm_tmul`.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.2–A.3, p. 147
-/

public noncomputable section

open scoped TensorProduct ComplexConjugate

namespace TauCeti

open NumberField

namespace HermitianMetric

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]
variable (h : HermitianMetric K E) (h' : HermitianMetric K F)

/-- **Base change commutes with orthogonal sums**: the isometry
`(E ⊕ F)_{𝓞 L} ≅ E_{𝓞 L} ⊕ F_{𝓞 L}`, `a ⊗ (x, y) ↦ (a ⊗ x, a ⊗ y)`. -/
def isometryEquivBaseChangeProd :
    IsometryEquiv ((h.prod h').baseChange (L := L)) (h.baseChange.prod h'.baseChange) where
  toLinearEquiv := TensorProduct.prodRight (𝓞 K) (𝓞 L) (𝓞 L) E F
  form_tmul τ z w := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, h₁, h₂]
    | tmul a m =>
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
      | tmul b m' =>
        obtain ⟨x, y⟩ := m
        obtain ⟨x', y'⟩ := m'
        simp only [TensorProduct.prodRight_tmul, prod_form_tmul, baseChange_form_tmul_tmul]
        ring

@[simp]
theorem isometryEquivBaseChangeProd_tmul (a : 𝓞 L) (m : E × F) :
    h.isometryEquivBaseChangeProd h' (a ⊗ₜ m) = (a ⊗ₜ m.1, a ⊗ₜ m.2) :=
  TensorProduct.prodRight_tmul _ _ _ _ _ _ _

/-- The inverse isometry sends `(a ⊗ x, a ⊗ y)` to `a ⊗ (x, y)`. -/
@[simp]
theorem isometryEquivBaseChangeProd_symm_tmul (a : 𝓞 L) (x : E) (y : F) :
    (h.isometryEquivBaseChangeProd h').symm (a ⊗ₜ x, a ⊗ₜ y) = a ⊗ₜ (x, y) :=
  (IsometryEquiv.symm_apply_eq _).2 (h.isometryEquivBaseChangeProd_tmul h' a (x, y)).symm

end HermitianMetric

namespace HermitianBundle

universe u u' v

variable {K : Type u} {L : Type u'} [Field K] [Field L] [Algebra K L]

/-- **Base change commutes with orthogonal sums** of hermitian vector bundles:
`(E ⊕ F)_{𝓞 L} ≅ E_{𝓞 L} ⊕ F_{𝓞 L}` isometrically. -/
def isometryEquivBaseChangeProd (E F : HermitianBundle.{u, v} K) :
    HermitianMetric.IsometryEquiv ((E.prod F).baseChange (L := L)).metric
      ((E.baseChange (L := L)).prod (F.baseChange (L := L))).metric :=
  E.metric.isometryEquivBaseChangeProd F.metric

/-- The isometry `(E ⊕ F)_{𝓞 L} ≅ E_{𝓞 L} ⊕ F_{𝓞 L}` sends `a ⊗ (x, y)` to `(a ⊗ x, a ⊗ y)`. -/
@[simp]
theorem isometryEquivBaseChangeProd_tmul (E F : HermitianBundle.{u, v} K) (a : 𝓞 L) (m : E × F) :
    E.isometryEquivBaseChangeProd F (a ⊗ₜ m) = (a ⊗ₜ m.1, a ⊗ₜ m.2) :=
  E.metric.isometryEquivBaseChangeProd_tmul F.metric a m

/-- The inverse isometry `E_{𝓞 L} ⊕ F_{𝓞 L} ≅ (E ⊕ F)_{𝓞 L}` sends `(a ⊗ x, a ⊗ y)` to
`a ⊗ (x, y)`. -/
@[simp]
theorem isometryEquivBaseChangeProd_symm_tmul (E F : HermitianBundle.{u, v} K) (a : 𝓞 L) (x : E)
    (y : F) : (E.isometryEquivBaseChangeProd F).symm (a ⊗ₜ x, a ⊗ₜ y) = a ⊗ₜ (x, y) :=
  E.metric.isometryEquivBaseChangeProd_symm_tmul F.metric a x y

end HermitianBundle

end TauCeti
