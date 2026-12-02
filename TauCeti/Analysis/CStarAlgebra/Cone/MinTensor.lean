/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Scalar
import Mathlib.Topology.Order.IsLocallyClosed

/-!
# Cones and suspensions as minimal tensor products

The cone and the suspension of a C⋆-algebra `A` are minimal tensor products with the cone and
the suspension of `ℂ` (Blackadar, *Operator Algebras*, II.5.5.10 and II.9.4.4; CStarAlgebras
roadmap C5.5, tensor comparisons):

* `TauCeti.CStarCone.minTensorEquiv A : CStarCone ℂ ⊗min A ≃⋆ₐ[ℂ] CStarCone A`, `f ⊗ a ↦ f(·) • a`;
* `TauCeti.CStarSuspension.minTensorEquiv A : CStarSuspension ℂ ⊗min A ≃⋆ₐ[ℂ] CStarSuspension A`.

Both are instances of `TauCeti.MinTensorProduct.zeroAtInftyEquiv`. They are natural in `A`
(`CStarCone.minTensorEquiv_comp_map_right`, `CStarSuspension.minTensorEquiv_comp_map_right`), and
they carry the cone extension `0 → Sℂ → Cℂ → ℂ → 0`, tensored with `A`, to the cone extension
`0 → SA → CA → A → 0` of `A`: the inclusion by `CStarCone.minTensorEquiv_comp_map_toCone` and the
quotient map by `CStarCone.evalOne_minTensorEquiv`, where `ℂ ⊗min A` is identified with `A` by
`TauCeti.MinTensorProduct.lidCLM`.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.5.5.10 and II.9.4.4.
-/

public section

noncomputable section

open Set
open scoped TensorProduct ZeroAtInfty

namespace TauCeti

/-- A bounded half-open real interval `(a, b]` is locally compact, being locally closed in `ℝ`. -/
instance instLocallyCompactSpaceIocReal (a b : ℝ) : LocallyCompactSpace (Ioc a b) :=
  IsLocallyClosed.locallyCompactSpace isLocallyClosed_Ioc

/-- A bounded open real interval `(a, b)` is locally compact, being open in `ℝ`. -/
instance instLocallyCompactSpaceIooReal (a b : ℝ) : LocallyCompactSpace (Ioo a b) :=
  isOpen_Ioo.locallyCompactSpace

namespace CStarCone

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- **The cone as a minimal tensor product**, `C₀((0, 1]) ⊗min A ≅ C₀((0, 1], A)`,
`f ⊗ a ↦ (t ↦ f t • a)`. -/
def minTensorEquiv : MinTensorProduct (CStarCone ℂ) A ≃⋆ₐ[ℂ] CStarCone A :=
  MinTensorProduct.zeroAtInftyEquiv (Ioc (0 : ℝ) 1) A

variable {A}

theorem minTensorEquiv_of_tmul_apply (f : CStarCone ℂ) (a : A) (t : Ioc (0 : ℝ) 1) :
    minTensorEquiv A (CStarTensorProduct.of (minCStarTensorNorm (CStarCone ℂ) A) (f ⊗ₜ a)) t =
      f t • a :=
  MinTensorProduct.zeroAtInftyEquiv_of_tmul_apply f a t

/-- Naturality of `CStarCone.minTensorEquiv` in `A`. -/
theorem minTensorEquiv_comp_map_right {B : Type*} [NonUnitalCStarAlgebra B]
    (ψ : A →⋆ₙₐ[ℂ] B) :
    (minTensorEquiv B).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.map (.id ℂ (CStarCone ℂ)) ψ) =
      (map ψ).comp (minTensorEquiv A).toNonUnitalStarAlgHom :=
  NonUnitalStarAlgHom.ext fun u ↦ ZeroAtInftyContinuousMap.ext fun t ↦ by
    simpa [map_apply, minTensorEquiv] using MinTensorProduct.zeroAtInftyEquiv_map_right ψ u t

/-- The cone quotient map `CStarCone.evalOne`, transported along `CStarCone.minTensorEquiv`, is
`evalOne ⊗ id` followed by the identification `ℂ ⊗min A ≅ A`. -/
theorem evalOne_minTensorEquiv (u : MinTensorProduct (CStarCone ℂ) A) :
    evalOne (minTensorEquiv A u) =
      MinTensorProduct.lidCLM A (MinTensorProduct.map evalOne (.id ℂ A) u) := by
  let f : MinTensorProduct (CStarCone ℂ) A →L[ℂ] A :=
    (evalOne (A := A)).toContinuousLinearMap.comp
      (minTensorEquiv A).toNonUnitalStarAlgHom.toContinuousLinearMap
  let g : MinTensorProduct (CStarCone ℂ) A →L[ℂ] A :=
    (MinTensorProduct.lidCLM A).comp
      (MinTensorProduct.map (evalOne (A := ℂ)) (.id ℂ A)).toContinuousLinearMap
  have hfg : f = g := CStarTensorProduct.continuousLinearMap_ext fun h a ↦ by
    simp [f, g, minTensorEquiv_of_tmul_apply]
  simpa [f, g] using DFunLike.congr_fun hfg u

end CStarCone

namespace CStarSuspension

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- **The suspension as a minimal tensor product**, `C₀((0, 1)) ⊗min A ≅ C₀((0, 1), A)`,
`f ⊗ a ↦ (t ↦ f t • a)`. -/
def minTensorEquiv : MinTensorProduct (CStarSuspension ℂ) A ≃⋆ₐ[ℂ] CStarSuspension A :=
  MinTensorProduct.zeroAtInftyEquiv (Ioo (0 : ℝ) 1) A

variable {A}

theorem minTensorEquiv_of_tmul_apply (f : CStarSuspension ℂ) (a : A) (t : Ioo (0 : ℝ) 1) :
    minTensorEquiv A
        (CStarTensorProduct.of (minCStarTensorNorm (CStarSuspension ℂ) A) (f ⊗ₜ a)) t =
      f t • a :=
  MinTensorProduct.zeroAtInftyEquiv_of_tmul_apply f a t

/-- Naturality of `CStarSuspension.minTensorEquiv` in `A`. -/
theorem minTensorEquiv_comp_map_right {B : Type*} [NonUnitalCStarAlgebra B]
    (ψ : A →⋆ₙₐ[ℂ] B) :
    (minTensorEquiv B).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.map (.id ℂ (CStarSuspension ℂ)) ψ) =
      (map ψ).comp (minTensorEquiv A).toNonUnitalStarAlgHom :=
  NonUnitalStarAlgHom.ext fun u ↦ ZeroAtInftyContinuousMap.ext fun t ↦ by
    simpa [map_apply, minTensorEquiv] using MinTensorProduct.zeroAtInftyEquiv_map_right ψ u t

end CStarSuspension

namespace CStarCone

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The inclusion `CStarSuspension.toCone` of the suspension into the cone, transported along the
tensor identifications, is `toCone ⊗ id`. -/
theorem minTensorEquiv_comp_map_toCone :
    (minTensorEquiv A).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.map (CStarSuspension.toCone (A := ℂ)) (.id ℂ A)) =
      CStarSuspension.toCone.comp (CStarSuspension.minTensorEquiv A).toNonUnitalStarAlgHom := by
  have h₁ : CStarSuspension.toCone (A := ℂ) =
      ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom ℂ ℂ
        isOpenEmbedding_inclusion_Ioo_Ioc_zero_one :=
    NonUnitalStarAlgHom.ext fun f ↦ by simp [CStarSuspension.coe_toCone]
  have h₂ : CStarSuspension.toCone (A := A) =
      ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom ℂ A
        isOpenEmbedding_inclusion_Ioo_Ioc_zero_one :=
    NonUnitalStarAlgHom.ext fun f ↦ by simp [CStarSuspension.coe_toCone]
  rw [h₁, h₂]
  exact MinTensorProduct.zeroAtInftyEquiv_comp_map_extendZeroNonUnitalStarAlgHom _

end CStarCone

end TauCeti
