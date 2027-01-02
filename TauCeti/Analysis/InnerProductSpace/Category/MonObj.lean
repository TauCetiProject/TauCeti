/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Category.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.PairMonoid.Bimod

/-!
# Monoid objects in finite-dimensional Hilbert spaces

An associative and unital bilinear product on a finite-dimensional Hilbert space makes it a monoid
object of `TauCeti.FDHilbertCat 𝕜`. No compatibility of the product with the inner product is
needed, since every linear map between finite-dimensional spaces is continuous. This file describes
monoid objects by their products of vectors, also for the monoid object `X ⊗ X*` of the standard
duality of `X` and for rescaled monoid objects, and the two actions of `X ⊗ X*` on `X` and `X*`.

## Main declarations

* `TauCeti.FDHilbertCat.monObjOfBilin`: the monoid object of a bilinear product, with
  multiplication `TauCeti.FDHilbertCat.monObjOfBilin_mul_hom_tmul` and unit
  `TauCeti.FDHilbertCat.monObjOfBilin_one_hom_apply_one`.
* `TauCeti.FDHilbertCat.isMonHom_iff`: morphisms of monoid objects, on vectors.
* `TauCeti.FDHilbertCat.rescale_one_hom_apply`, `TauCeti.FDHilbertCat.rescale_mul_hom_apply`: the
  unit and the multiplication of a rescaled monoid object, on vectors.
* `TauCeti.FDHilbertCat.exactPairing_monObj_mul_hom_tmul`: the product of `X ⊗ X*` is
  `(v ⊗ φ) (w ⊗ ψ) = φ w • v ⊗ ψ`.
* `TauCeti.FDHilbertCat.exactPairing_leftBimod_actLeft_hom_tmul`,
  `TauCeti.FDHilbertCat.exactPairing_rightBimod_actRight_hom_tmul`: the actions of `X ⊗ X*` on `X`
  and on `X*`, and the same for the rescaled duality.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped MonObj

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] {X Y : FDHilbertCat.{u, u} 𝕜}

/-- An associative bilinear product `m` with unit `e` on a finite-dimensional Hilbert space makes it
a monoid object. -/
@[instance_reducible]
def monObjOfBilin (m : X →ₗ[𝕜] X →ₗ[𝕜] X) (e : X) (one_mul : ∀ x, m e x = x)
    (mul_one : ∀ x, m x e = x) (mul_assoc : ∀ x y z, m (m x y) z = m x (m y z)) : MonObj X where
  one := ObjectProperty.homMk (ContinuousLinearMap.toSpanSingleton 𝕜 e)
  mul := ObjectProperty.homMk (LinearMap.toContinuousLinearMap (TensorProduct.lift m))
  one_mul := by
    ext1
    simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerRight_hom,
      leftUnitor_hom_hom]
    refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun (r : 𝕜) x ↦ ?_)
    have h : m (r • e) x = r • x := by rw [map_smul, LinearMap.smul_apply, one_mul]
    -- The two sides are evaluated by `rTensor_tmul`, `toSpanSingleton_apply`, `lift.tmul` and
    -- `lid_tmul`, which do not rewrite here: the types in the goal are carriers of objects.
    exact h
  mul_one := by
    ext1
    simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerLeft_hom,
      rightUnitor_hom_hom]
    refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x (r : 𝕜) ↦ ?_)
    have h : m x (r • e) = r • x := by rw [map_smul, mul_one]
    -- As in `one_mul`, with `lTensor_tmul` and `rid_tmul`.
    exact h
  mul_assoc := by
    ext1
    simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerRight_hom,
      whiskerLeft_hom, associator_hom_hom]
    -- Both sides are evaluated on pure tensors, as in `one_mul`, with `assoc_tmul`.
    exact ContinuousLinearMap.coe_injective (TensorProduct.ext_threefold mul_assoc)

section

variable (m : X →ₗ[𝕜] X →ₗ[𝕜] X) (e : X) (one_mul : ∀ x, m e x = x)
  (mul_one : ∀ x, m x e = x) (mul_assoc : ∀ x y z, m (m x y) z = m x (m y z))

/-- The multiplication of `monObjOfBilin` sends `x ⊗ y` to the product `m x y`. -/
@[simp] theorem monObjOfBilin_mul_hom_tmul (x y : X) :
    ((monObjOfBilin m e one_mul mul_one mul_assoc).mul.hom : X ⊗[𝕜] X →L[𝕜] X) (x ⊗ₜ y) =
      m x y :=
  TensorProduct.lift.tmul x y

/-- The unit of `monObjOfBilin` sends `1` to `e`. -/
@[simp] theorem monObjOfBilin_one_hom_apply_one :
    ((monObjOfBilin m e one_mul mul_one mul_assoc).one.hom : 𝕜 →L[𝕜] X) 1 = e :=
  (ContinuousLinearMap.toSpanSingleton_apply 𝕜 e 1).trans (one_smul 𝕜 e)

end

/-- A morphism `f` between monoid objects in finite-dimensional Hilbert spaces is a morphism of
monoid objects exactly when it preserves the units and the products of vectors. -/
theorem isMonHom_iff [MonObj X] [MonObj Y] (f : X ⟶ Y) :
    IsMonHom f ↔ (f.hom : X →L[𝕜] Y) ((η[X].hom : 𝕜 →L[𝕜] X) 1) = (η[Y].hom : 𝕜 →L[𝕜] Y) 1 ∧
      ∀ x y : X, (f.hom : X →L[𝕜] Y) ((μ[X].hom : X ⊗[𝕜] X →L[𝕜] X) (x ⊗ₜ y)) =
        (μ[Y].hom : Y ⊗[𝕜] Y →L[𝕜] Y)
          ((f.hom : X →L[𝕜] Y) x ⊗ₜ (f.hom : X →L[𝕜] Y) y) := by
  constructor
  · intro h
    have h1 := congrArg InducedCategory.Hom.hom h.one_hom
    have h2 := congrArg InducedCategory.Hom.hom h.mul_hom
    -- The composites and `f ⊗ₘ f` are evaluated by definition, as in
    -- `ContinuousLinearMap.comp_apply` and `TensorProduct.map_tmul`. The same
    -- holds in the other direction.
    exact ⟨congr($h1 (1 : 𝕜)), fun x y ↦ congr($h2 (x ⊗ₜ y))⟩
  · rintro ⟨h1, h2⟩
    constructor
    · ext1
      exact ContinuousLinearMap.ext_ring h1
    · ext1
      exact ContinuousLinearMap.coe_injective (TensorProduct.ext' h2)

/-- Rescaling a monoid object by `c` multiplies its unit vector by `c`. -/
theorem rescale_one_hom_apply (h : MonObj X) (c : 𝕜ˣ) (r : 𝕜) :
    ((h.rescale c).one.hom : 𝕜 →L[𝕜] X) r = (c : 𝕜) • (h.one.hom : 𝕜 →L[𝕜] X) r := by
  rw [MonObj.rescale_one, smul_hom_apply]

/-- Rescaling a monoid object by `c` multiplies its products by `c⁻¹`. -/
theorem rescale_mul_hom_apply (h : MonObj X) (c : 𝕜ˣ) (x : X ⊗[𝕜] X) :
    ((h.rescale c).mul.hom : X ⊗[𝕜] X →L[𝕜] X) x =
      (↑c⁻¹ : 𝕜) • (h.mul.hom : X ⊗[𝕜] X →L[𝕜] X) x := by
  rw [MonObj.rescale_mul, smul_hom_apply]

/-- The product of `X ⊗ X*`, for the standard duality of `X`, evaluates the two inner factors:
`(v ⊗ φ) (w ⊗ ψ) = φ w • v ⊗ ψ`. -/
@[simp] theorem exactPairing_monObj_mul_hom_tmul (X : FDHilbertCat.{u, u} 𝕜) (v w : X)
    (φ ψ : StrongDual 𝕜 X) :
    ((exactPairing X).monObj.mul.hom : (X ⊗[𝕜] StrongDual 𝕜 X) ⊗[𝕜] (X ⊗[𝕜] StrongDual 𝕜 X) →L[𝕜]
      X ⊗[𝕜] StrongDual 𝕜 X) ((v ⊗ₜ φ) ⊗ₜ (w ⊗ₜ ψ)) = φ w • (v ⊗ₜ ψ) := by
  rw [ExactPairing.monObj_mul]
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerRight_hom,
    whiskerLeft_hom, associator_hom_hom, associator_inv_hom, leftUnitor_hom_hom]
  -- By `assoc_tmul`, `lTensor_tmul`, `assoc_symm_tmul`, `rTensor_tmul` and `lid_tmul` the composite
  -- sends the tensor to `v ⊗ (ε (φ ⊗ w) • ψ)`. These lemmas hold by definition, but do not rewrite
  -- here: the types in the goal are carriers of objects, not tensor products.
  refine Eq.trans (b := v ⊗ₜ[𝕜] (((ε_ X (dual X)).hom : StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] 𝕜)
    (φ ⊗ₜ w) • ψ)) rfl ?_
  rw [StrongDual.evaluation_hom_tmul, TensorProduct.tmul_smul]

/-! ### The bimodules of the standard duality -/

/-- The left action of `X ⊗ X*` on `X`, for the standard duality of `X`, sends `(v ⊗ φ) ⊗ w` to
`φ w • v`. -/
@[simp↓]
theorem exactPairing_leftBimod_actLeft_hom_tmul (X : FDHilbertCat.{u, u} 𝕜) (v w : X)
    (φ : StrongDual 𝕜 X) :
    ((exactPairing X).leftBimod.actLeft.hom : (X ⊗[𝕜] StrongDual 𝕜 X) ⊗[𝕜] X →L[𝕜] X)
      ((v ⊗ₜ φ) ⊗ₜ w) = φ w • v := by
  rw [ExactPairing.leftBimod_actLeft]
  simp only [ObjectProperty.FullSubcategory.comp_hom, HilbertCat.comp_eq_comp, whiskerLeft_hom,
    associator_hom_hom, rightUnitor_hom_hom]
  -- By `assoc_tmul`, `lTensor_tmul` and `rid_tmul`, which hold by definition but do not rewrite
  -- here: the goal applies the maps through `ConcreteCategory.hom`.
  refine Eq.trans (b := ((ε_ X (dual X)).hom : StrongDual 𝕜 X ⊗[𝕜] X →L[𝕜] 𝕜) (φ ⊗ₜ w) • v) rfl ?_
  rw [StrongDual.evaluation_hom_tmul]

/-- The right action of `X ⊗ X*` on `X*`, for the standard duality of `X`, sends `φ ⊗ (v ⊗ ψ)` to
`φ v • ψ`. -/
@[simp↓]
theorem exactPairing_rightBimod_actRight_hom_tmul (X : FDHilbertCat.{u, u} 𝕜) (v : X)
    (φ ψ : StrongDual 𝕜 X) :
    ((exactPairing X).rightBimod.actRight.hom :
      StrongDual 𝕜 X ⊗[𝕜] (X ⊗[𝕜] StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 X)
      (φ ⊗ₜ (v ⊗ₜ ψ)) = φ v • ψ := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [hom_tmul_apply_of_whiskerRight_evaluation
    (exactPairing X).rightBimod_actRight_whiskerRight_comp_evaluation,
    exactPairing_leftBimod_actLeft_hom_tmul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
    mul_comm]

/-- The left action on `X` for the standard duality of `X` rescaled by `c` sends `(v ⊗ φ) ⊗ w` to
`(c⁻¹ * φ w) • v`. -/
@[simp↓]
theorem exactPairing_rescale_leftBimod_actLeft_hom_tmul (X : FDHilbertCat.{u, u} 𝕜) (c : 𝕜ˣ)
    (v w : X) (φ : StrongDual 𝕜 X) :
    (((exactPairing X).rescale c).leftBimod.actLeft.hom :
      (X ⊗[𝕜] StrongDual 𝕜 X) ⊗[𝕜] X →L[𝕜] X) ((v ⊗ₜ φ) ⊗ₜ w) = ((↑c⁻¹ : 𝕜) * φ w) • v := by
  rw [ExactPairing.rescale_leftBimod_actLeft, smul_hom_apply,
    exactPairing_leftBimod_actLeft_hom_tmul, mul_smul]

/-- The right action on `X*` for the standard duality of `X` rescaled by `c` sends `φ ⊗ (v ⊗ ψ)` to
`(c⁻¹ * φ v) • ψ`. -/
@[simp↓]
theorem exactPairing_rescale_rightBimod_actRight_hom_tmul (X : FDHilbertCat.{u, u} 𝕜) (c : 𝕜ˣ)
    (v : X) (φ ψ : StrongDual 𝕜 X) :
    (((exactPairing X).rescale c).rightBimod.actRight.hom :
      StrongDual 𝕜 X ⊗[𝕜] (X ⊗[𝕜] StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 X)
      (φ ⊗ₜ (v ⊗ₜ ψ)) = ((↑c⁻¹ : 𝕜) * φ v) • ψ := by
  rw [ExactPairing.rescale_rightBimod_actRight, smul_hom_apply,
    exactPairing_rightBimod_actRight_hom_tmul, mul_smul]

end TauCeti.FDHilbertCat
