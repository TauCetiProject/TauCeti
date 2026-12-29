/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Basic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Assoc
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Comm
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Scalar
import TauCeti.Topology.Order.Interval.LocallyCompact

/-!
# Cones and suspensions as minimal tensor products

The cone and the suspension of a C⋆-algebra `A` are minimal tensor products with the cone and
the suspension of `ℂ` (Blackadar, *Operator Algebras*, II.5.5.10 and II.9.4.4):

* `TauCeti.CStarCone.minTensorEquiv A : CStarCone ℂ ⊗min A ≃⋆ₐ[ℂ] CStarCone A`, `f ⊗ a ↦ f(·) • a`;
* `TauCeti.CStarSuspension.minTensorEquiv A : CStarSuspension ℂ ⊗min A ≃⋆ₐ[ℂ] CStarSuspension A`.

Both are instances of `TauCeti.MinTensorProduct.zeroAtInftyEquiv`. They are natural in `A`
(`CStarCone.minTensorEquiv_comp_map_right`, `CStarSuspension.minTensorEquiv_comp_map_right`), and
they carry the cone extension `0 → Sℂ → Cℂ → ℂ → 0`, tensored with `A`, to the cone extension
`0 → SA → CA → A → 0` of `A`: the inclusion by `CStarCone.minTensorEquiv_comp_map_toCone` and the
quotient map by `CStarCone.evalOne_minTensorEquiv`, where `ℂ ⊗min A` is identified with `A` by
`TauCeti.MinTensorProduct.lidCLM`.

More generally, a suspension coordinate can be moved out of either factor of a minimal tensor
product:

* `TauCeti.CStarSuspension.minTensorLeftEquiv A B : SA ⊗min B ≃⋆ₐ[ℂ] S(A ⊗min B)`,
  `f ⊗ b ↦ (t ↦ f t ⊗ b)`;
* `TauCeti.CStarSuspension.minTensorRightEquiv A B : A ⊗min SB ≃⋆ₐ[ℂ] S(A ⊗min B)`,
  `a ⊗ f ↦ (t ↦ a ⊗ f t)`.

Both are natural in `A` and `B` (`CStarSuspension.minTensorLeftEquiv_comp_map`,
`CStarSuspension.minTensorRightEquiv_comp_map`), and compatible with the associators
(`CStarSuspension.minTensorLeftEquiv_assoc`,
`CStarSuspension.minTensorLeftEquiv_minTensorRightEquiv_assoc`,
`CStarSuspension.minTensorRightEquiv_assoc`).

## References

* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.5.5.10 and II.9.4.4.
-/

public section

noncomputable section

open Set
open scoped TensorProduct ZeroAtInfty

namespace TauCeti

namespace CStarCone

variable (A : Type*) [NonUnitalCStarAlgebra A]

/-- **The cone as a minimal tensor product**, `C₀((0, 1]) ⊗min A ≅ C₀((0, 1], A)`,
`f ⊗ a ↦ (t ↦ f t • a)`. -/
def minTensorEquiv : MinTensorProduct (CStarCone ℂ) A ≃⋆ₐ[ℂ] CStarCone A :=
  MinTensorProduct.zeroAtInftyEquiv (Ioc (0 : ℝ) 1) A

variable {A}

@[simp]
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

@[simp]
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

section Factor

open CStarTensorProduct

variable (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **A suspension coordinate in the left factor**, `SA ⊗min B ≅ S(A ⊗min B)`,
`f ⊗ b ↦ (t ↦ f t ⊗ b)`. -/
def minTensorLeftEquiv :
    MinTensorProduct (CStarSuspension A) B ≃⋆ₐ[ℂ] CStarSuspension (MinTensorProduct A B) :=
  (MinTensorProduct.congr (minTensorEquiv A).symm (.refl ℂ B)).trans
    ((MinTensorProduct.assoc (CStarSuspension ℂ) A B).trans (minTensorEquiv _))

/-- `CStarSuspension.minTensorLeftEquiv` is the associator of `Sℂ ⊗min A ⊗min B`, when `SA` and
`S(A ⊗min B)` are written as minimal tensor products with `Sℂ`. -/
theorem minTensorLeftEquiv_comp_map_minTensorEquiv :
    (minTensorLeftEquiv A B).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.map (minTensorEquiv A).toNonUnitalStarAlgHom (.id ℂ B)) =
      (minTensorEquiv (MinTensorProduct A B)).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.assoc (CStarSuspension ℂ) A B).toNonUnitalStarAlgHom :=
  starAlgHom_ext fun u b ↦ by simp [minTensorLeftEquiv]

variable {A B}

@[simp]
theorem minTensorLeftEquiv_of_tmul_apply (f : CStarSuspension A) (b : B) (t : Ioo (0 : ℝ) 1) :
    minTensorLeftEquiv A B (of (minCStarTensorNorm (CStarSuspension A) B) (f ⊗ₜ b)) t =
      of (minCStarTensorNorm A B) (f t ⊗ₜ b) := by
  obtain ⟨u, rfl⟩ := (minTensorEquiv A).surjective f
  have h : (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ _ t).comp
      ((minTensorEquiv (MinTensorProduct A B)).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.assoc (CStarSuspension ℂ) A B).toNonUnitalStarAlgHom) =
      MinTensorProduct.map ((ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t).comp
        (minTensorEquiv A).toNonUnitalStarAlgHom) (.id ℂ B) :=
    starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun f a b ↦ by
      simp [← TensorProduct.smul_tmul']
  simpa [minTensorLeftEquiv] using DFunLike.congr_fun h (of _ (u ⊗ₜ b))

/-- Naturality of `CStarSuspension.minTensorLeftEquiv`. -/
theorem minTensorLeftEquiv_comp_map {A' B' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B'] (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') :
    (minTensorLeftEquiv A' B').toNonUnitalStarAlgHom.comp (MinTensorProduct.map (map φ) ψ) =
      (map (MinTensorProduct.map φ ψ)).comp (minTensorLeftEquiv A B).toNonUnitalStarAlgHom :=
  starAlgHom_ext fun f b ↦ by ext t; simp

variable (A B) in
/-- **A suspension coordinate in the right factor**, `A ⊗min SB ≅ S(A ⊗min B)`,
`a ⊗ f ↦ (t ↦ a ⊗ f t)`. -/
def minTensorRightEquiv :
    MinTensorProduct A (CStarSuspension B) ≃⋆ₐ[ℂ] CStarSuspension (MinTensorProduct A B) :=
  (comm minCStarTensorNorm_comm).trans ((minTensorLeftEquiv B A).trans
    (.ofNonUnitalStarAlgHom (map (commHom minCStarTensorNorm_comm))
      (map (commHom minCStarTensorNorm_comm)) (by rw [← map_comp]; simp)
      (by rw [← map_comp]; simp)))

@[simp]
theorem minTensorRightEquiv_of_tmul_apply (a : A) (f : CStarSuspension B) (t : Ioo (0 : ℝ) 1) :
    minTensorRightEquiv A B (of (minCStarTensorNorm A (CStarSuspension B)) (a ⊗ₜ f)) t =
      of (minCStarTensorNorm A B) (a ⊗ₜ f t) := by
  simp [minTensorRightEquiv]

/-- Naturality of `CStarSuspension.minTensorRightEquiv`. -/
theorem minTensorRightEquiv_comp_map {A' B' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B'] (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') :
    (minTensorRightEquiv A' B').toNonUnitalStarAlgHom.comp (MinTensorProduct.map φ (map ψ)) =
      (map (MinTensorProduct.map φ ψ)).comp (minTensorRightEquiv A B).toNonUnitalStarAlgHom :=
  starAlgHom_ext fun a f ↦ by ext t; simp

/-! The next three statements compare the two ways of moving a suspension coordinate out of a
threefold minimal tensor product. -/

section Assoc

variable (A B) (C : Type*) [NonUnitalCStarAlgebra C]

/-- Moving a suspension coordinate out of the first factor of `SA ⊗min B ⊗min C` is compatible with
the associators. -/
theorem minTensorLeftEquiv_assoc :
    (map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom).comp
        ((minTensorLeftEquiv _ C).toNonUnitalStarAlgHom.comp
          (MinTensorProduct.map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom (.id ℂ C))) =
      (minTensorLeftEquiv A _).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.assoc (CStarSuspension A) B C).toNonUnitalStarAlgHom :=
  starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun f b c ↦ by ext t; simp

/-- Moving a suspension coordinate out of the middle factor of `A ⊗min SB ⊗min C` is compatible with
the associators. -/
theorem minTensorLeftEquiv_minTensorRightEquiv_assoc :
    (map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom).comp
        ((minTensorLeftEquiv _ C).toNonUnitalStarAlgHom.comp
          (MinTensorProduct.map (minTensorRightEquiv A B).toNonUnitalStarAlgHom (.id ℂ C))) =
      ((minTensorRightEquiv A _).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.map (.id ℂ A) (minTensorLeftEquiv B C).toNonUnitalStarAlgHom)).comp
        (MinTensorProduct.assoc A (CStarSuspension B) C).toNonUnitalStarAlgHom :=
  starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun a f c ↦ by ext t; simp

/-- Moving a suspension coordinate out of the last factor of `A ⊗min B ⊗min SC` is compatible with
the associators. -/
theorem minTensorRightEquiv_assoc :
    (map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom).comp
        (minTensorRightEquiv _ C).toNonUnitalStarAlgHom =
      ((minTensorRightEquiv A _).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.map (.id ℂ A) (minTensorRightEquiv B C).toNonUnitalStarAlgHom)).comp
        (MinTensorProduct.assoc A B (CStarSuspension C)).toNonUnitalStarAlgHom :=
  starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun a b f ↦ by ext t; simp

end Assoc

end Factor

end CStarSuspension

namespace CStarCone

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The inclusion `CStarSuspension.toCone` of the suspension into the cone, transported along the
tensor identifications, is `toCone ⊗ id`. -/
theorem minTensorEquiv_comp_map_toCone :
    (minTensorEquiv A).toNonUnitalStarAlgHom.comp
        (MinTensorProduct.map (CStarSuspension.toCone (A := ℂ)) (.id ℂ A)) =
      CStarSuspension.toCone.comp (CStarSuspension.minTensorEquiv A).toNonUnitalStarAlgHom := by
  rw [CStarSuspension.toCone_eq_extendZeroNonUnitalStarAlgHom,
    CStarSuspension.toCone_eq_extendZeroNonUnitalStarAlgHom]
  exact MinTensorProduct.zeroAtInftyEquiv_comp_map_extendZeroNonUnitalStarAlgHom _

end CStarCone

end TauCeti
