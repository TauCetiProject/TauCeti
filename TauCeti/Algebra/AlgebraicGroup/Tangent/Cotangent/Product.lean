/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.Bialgebra.TensorProduct
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The cotangent space of a product

The cotangent space at the identity of a product `G₁ × G₂` of affine monoids is the product of the
cotangent spaces of `G₁` and `G₂`. This holds over every commutative ring, without finiteness
assumptions. Hence finiteness of the cotangent space passes to products, and the differentials of
the two projections are jointly bijective on tangent spaces, written as duals of cotangent spaces.
For tangent spaces as spaces of derivations see `Derivation.tensorProductLieEquiv`.

## Main declarations

* `TauCeti.Bialgebra.cotangentSpaceTensorProductEquiv`: the cotangent space of a product is the
  product of the cotangent spaces.
* `TauCeti.Bialgebra.finite_cotangentSpace_tensorProduct`: finiteness of the cotangent space passes
  to products.
* `Derivation.bijective_dualCotangentMap_includeLeft_prod_includeRight`: the differentials of the
  two projections are jointly bijective.
-/

public section

open TensorProduct

variable {R H₁ H₂ : Type*} [CommRing R] [CommRing H₁] [CommRing H₂]
variable [Bialgebra R H₁] [Bialgebra R H₂]

namespace TauCeti.Bialgebra

/-- **The cotangent space of a product** is the product of the cotangent spaces. The components are
the pullbacks along the inclusions of the two factors `Gᵢ → G₁ × G₂`, and the inverse adds the
pullbacks along the two projections. -/
noncomputable def cotangentSpaceTensorProductEquiv :
    CotangentSpace R (H₁ ⊗[R] H₂) ≃ₗ[R] CotangentSpace R H₁ × CotangentSpace R H₂ :=
  .ofLinearMap
    ((cotangentSpaceMap TensorProduct.projectLeft).prod
      (cotangentSpaceMap TensorProduct.projectRight))
    ((cotangentSpaceMap TensorProduct.includeLeft).coprod
      (cotangentSpaceMap TensorProduct.includeRight))
    (by
      refine LinearMap.ext fun ⟨u, v⟩ ↦ ?_
      obtain ⟨a, rfl⟩ := cotangentMap_surjective R H₁ u
      obtain ⟨b, rfl⟩ := cotangentMap_surjective R H₂ v
      simp)
    (by
      refine LinearMap.ext fun z ↦ ?_
      obtain ⟨a, rfl⟩ := cotangentMap_surjective R (H₁ ⊗[R] H₂) z
      induction a with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | tmul x y =>
        have h := cotangentMap_mul R (H₁ ⊗[R] H₂) (x ⊗ₜ 1) (1 ⊗ₜ y)
        simpa [add_comm] using h.symm)

/-- The components of `cotangentSpaceTensorProductEquiv` are the pullbacks along the inclusions of
the two factors. -/
@[simp]
theorem cotangentSpaceTensorProductEquiv_apply (z : CotangentSpace R (H₁ ⊗[R] H₂)) :
    cotangentSpaceTensorProductEquiv z =
      (cotangentSpaceMap TensorProduct.projectLeft z,
        cotangentSpaceMap TensorProduct.projectRight z) :=
  (rfl)

/-- The inverse of `cotangentSpaceTensorProductEquiv` adds the pullbacks along the two
projections. -/
@[simp]
theorem cotangentSpaceTensorProductEquiv_symm_apply
    (p : CotangentSpace R H₁ × CotangentSpace R H₂) :
    cotangentSpaceTensorProductEquiv.symm p =
      cotangentSpaceMap TensorProduct.includeLeft p.1 +
        cotangentSpaceMap TensorProduct.includeRight p.2 :=
  (rfl)

/-- The cotangent space of a product of two groups with finite cotangent spaces is finite. -/
instance finite_cotangentSpace_tensorProduct [Module.Finite R (CotangentSpace R H₁)]
    [Module.Finite R (CotangentSpace R H₂)] :
    Module.Finite R (CotangentSpace R (H₁ ⊗[R] H₂)) :=
  .equiv cotangentSpaceTensorProductEquiv.symm

end TauCeti.Bialgebra

open TauCeti

/-- The differentials of the two projections of a product are jointly bijective. -/
theorem Derivation.bijective_dualCotangentMap_includeLeft_prod_includeRight :
    Function.Bijective
      ((dualCotangentMap
          (Bialgebra.TensorProduct.includeLeft (R := R) (H₁ := H₁) (H₂ := H₂))).prod
        (dualCotangentMap
          (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := H₁) (H₂ := H₂)))) := by
  let e := Bialgebra.cotangentSpaceTensorProductEquiv (R := R) (H₁ := H₁) (H₂ := H₂)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ LinearMap.ext fun z ↦ ?_
    obtain ⟨p, rfl⟩ := e.symm.surjective z
    have h₁ : dualCotangentMap _ φ = 0 := congrArg Prod.fst hφ
    have h₂ : dualCotangentMap _ φ = 0 := congrArg Prod.snd hφ
    rw [dualCotangentMap_eq_dualMap] at h₁ h₂
    have h₁' := LinearMap.congr_fun h₁ p.1
    have h₂' := LinearMap.congr_fun h₂ p.2
    rw [LinearMap.dualMap_apply] at h₁' h₂'
    rw [Bialgebra.cotangentSpaceTensorProductEquiv_symm_apply, map_add, h₁', h₂']
    simp
  · rintro ⟨a, b⟩
    refine ⟨a.coprod b ∘ₗ e.toLinearMap, Prod.ext ?_ ?_⟩
    · refine LinearMap.ext fun u ↦ ?_
      obtain ⟨x, rfl⟩ := Bialgebra.cotangentMap_surjective R H₁ u
      simp [e, dualCotangentMap_eq_dualMap]
    · refine LinearMap.ext fun v ↦ ?_
      obtain ⟨y, rfl⟩ := Bialgebra.cotangentMap_surjective R H₂ v
      simp [e, dualCotangentMap_eq_dualMap]
