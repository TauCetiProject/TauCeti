/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Corner
public import TauCeti.Algebra.TensorProduct.External.Basic
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.Algebra.Module.GradedModule.FormalCharacter

/-!
# Outer tensor products of graded modules

Let `A` and `B` be graded algebras over a commutative ring `k`. The outer tensor product `M ⊠ N`
of a graded `A`-module `M` and a graded `B`-module `N` is `M ⊗[k] N`, with `a ⊗ b` acting by
`(a ⊗ b) • (m ⊗ n) = am ⊗ bn`, graded by total degree. It is a graded module over `A ⊗[k] B`,
with its ordinary multiplication and its total degree; no Koszul signs occur.

Over a field, elements `e ∈ A` and `f ∈ B` of degree zero satisfy
`(e ⊗ f)(M ⊠ N) = eM ⊗ fN`, so `gdim (e ⊗ f)(M ⊠ N) = gdim eM · gdim fN` for finite-dimensional
`M` and `N`.

## Main definitions

* `TauCeti.GradedModuleCat.outerTensorObj`: the graded `A ⊗[k] B`-module `M ⊠ N`.

## Main results

* `TauCeti.GradedModuleCat.map_tensorProduct_smulGrading_piece`: for `e` and `f` of degree zero,
  the homogeneous pieces of `(e ⊗ f)(M ⊠ N)` are the images of those of `eM ⊗ fN`.
* `TauCeti.GradedModuleCat.smulGradedDimension_outerTensorObj`:
  `gdim (e ⊗ f)(M ⊠ N) = gdim eM · gdim fN`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, for outer tensor products of graded modules over quiver Hecke algebras.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open scoped TensorProduct Pointwise TauCeti.Algebra.TensorProduct.External

universe v w

variable {k A B : Type*} [Ring A] [Ring B]

section Ring

variable [CommRing k] [Algebra k A] [Algebra k B]

variable {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]

/-- **The outer tensor product** `M ⊠ N` of a graded `A`-module and a graded `B`-module: the
module `M ⊗[k] N` over `A ⊗[k] B`, graded by total degree. -/
abbrev outerTensorObj (M : GradedModuleCat.{v} 𝒜) (N : GradedModuleCat.{w} ℬ) :
    GradedModuleCat.{max v w} (outerGrading 𝒜 ℬ) where
  carrier := M ⊗[k] N
  grading := M.grading.tensorProduct N.grading
  gradedSMul := by
    have : SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).piece M.grading.piece := by
      rw [InternalGrading.ofDecomposition_piece]
      exact M.gradedSMul
    have : SetLike.GradedSMul (InternalGrading.ofDecomposition ℬ).piece N.grading.piece := by
      rw [InternalGrading.ofDecomposition_piece]
      exact N.gradedSMul
    exact ⟨fun {_ _ _ _} hc hx ↦ by
      rw [BialgebraModule.smul_eq_tensorPairAction]
      exact InternalGrading.tensorPairAction_mem_tensorProduct _ _ _ _ hc hx⟩

instance (M : GradedModuleCat.{v} 𝒜) (N : GradedModuleCat.{w} ℬ) [Module.Finite k M]
    [Module.Finite k N] : Module.Finite k (outerTensorObj M N) :=
  inferInstanceAs (Module.Finite k (M ⊗[k] N))

variable {e : A} {f : B} (M : GradedModuleCat.{v} 𝒜) (N : GradedModuleCat.{w} ℬ)

/-- The outer tensor product is graded by total degree. -/
theorem outerTensorObj_grading :
    (outerTensorObj M N).grading = M.grading.tensorProduct N.grading := (rfl)

/-- For `e` and `f` of degree zero, the degree-`p` piece of `(e ⊗ f)(M ⊠ N)` is the image of that
of `eM ⊗ fN`. -/
theorem map_tensorProduct_smulGrading_piece (he₀ : e ∈ 𝒜 0) (hf₀ : f ∈ ℬ 0) (p : ℤ) :
    (((smulGrading he₀ M).tensorProduct (smulGrading hf₀ N)).piece p).map
        (TensorProduct.map (e • (⊤ : Submodule k M)).subtype (f • (⊤ : Submodule k N)).subtype) =
      (e ⊗ₜ[k] f) • (outerTensorObj M N).grading.piece p := by
  have hef : DistribSMul.toLinearMap k (outerTensorObj M N) (e ⊗ₜ[k] f) =
      TensorProduct.map (DistribSMul.toLinearMap k M e) (DistribSMul.toLinearMap k N f) :=
    TensorProduct.ext' fun m n ↦ by
      rw [DistribSMul.toLinearMap_apply, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply,
        DistribSMul.toLinearMap_apply, Algebra.TensorProduct.External.tmul_smul_tmul]
  have hef₀ : e ⊗ₜ[k] f ∈ outerGrading 𝒜 ℬ 0 := by
    simpa only [add_zero] using
      InternalGrading.tmul_mem_tensorProduct_ofDecomposition 𝒜 ℬ he₀ hf₀
  have hincl := (M.grading.isHomogeneous_subtype _ (isHomogeneous_smul_top he₀ M)).tensorProduct
    (N.grading.isHomogeneous_subtype _ (isHomogeneous_smul_top hf₀ N))
  rw [add_zero] at hincl
  -- Both sides are the elements of degree `p` in the image of `eM ⊗ fN`.
  rw [smul_grading_piece_eq_inf hef₀, hincl.map_piece_eq_inf_range_of_degree_zero,
    TensorProduct.range_map, Submodule.range_subtype, Submodule.range_subtype,
    Submodule.pointwise_smul_def (a := e ⊗ₜ[k] f), hef, Submodule.map_top, TensorProduct.range_map,
    ← Submodule.map_top, ← Submodule.map_top, ← Submodule.pointwise_smul_def,
    ← Submodule.pointwise_smul_def]

end Ring

variable [Field k] [Algebra k A] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] {e : A} {f : B}
  (M : GradedModuleCat.{v} 𝒜) (N : GradedModuleCat.{w} ℬ)

/-- **Graded dimensions are multiplicative on outer tensor products**: for elements `e ∈ A` and
`f ∈ B` of degree zero, `gdim (e ⊗ f)(M ⊠ N) = gdim eM · gdim fN`. -/
theorem smulGradedDimension_outerTensorObj (he₀ : e ∈ 𝒜 0) (hf₀ : f ∈ ℬ 0) [Module.Finite k M]
    [Module.Finite k N] :
    (outerTensorObj M N).smulGradedDimension (e ⊗ₜ[k] f) =
      M.smulGradedDimension e * N.smulGradedDimension f := by
  rw [smulGradedDimension_eq_gradedDimension he₀, smulGradedDimension_eq_gradedDimension hf₀,
    ← InternalGrading.gradedDimension_tensorProduct]
  ext p
  rw [coeff_smulGradedDimension, coeff_gradedDimension,
    ← map_tensorProduct_smulGrading_piece M N he₀ hf₀,
    ← (Submodule.equivMapOfInjective _ (TensorProduct.map_injective_of_flat_flat _ _
      (Submodule.subtype_injective _) (Submodule.subtype_injective _)) _).finrank_eq]

end TauCeti.GradedModuleCat
