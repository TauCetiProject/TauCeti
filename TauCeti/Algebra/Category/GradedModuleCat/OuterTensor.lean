/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.GradedDimension
public import TauCeti.Algebra.TensorProduct.External.Basic
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Module.GradedModule.FormalCharacter

/-!
# Outer tensor products of graded modules

Let `A` and `B` be graded algebras over a commutative ring `k`. The outer tensor product `M ⊠ N`
of a graded `A`-module `M` and a graded `B`-module `N` is `M ⊗[k] N`, with `a ⊗ b` acting by
`(a ⊗ b) • (m ⊗ n) = am ⊗ bn`, graded by total degree. It is a graded module over `A ⊗[k] B`,
with its ordinary multiplication and its total degree; no Koszul signs occur.

Over a field, homogeneous elements `e ∈ A` and `f ∈ B` satisfy `(e ⊗ f)(M ⊠ N) = eM ⊗ fN`, so
`gdim (e ⊗ f)(M ⊠ N) = gdim eM · gdim fN` for finite-dimensional `M` and `N`, where `gdim eM`
denotes `∑ₚ dim(eMₚ) qᵖ`.

## Main definitions

* `TauCeti.GradedModuleCat.outerTensorObj`: the graded `A ⊗[k] B`-module `M ⊠ N`.

## Main results

* `TauCeti.GradedModuleCat.map_tensorProduct_smulGrading_piece`: for homogeneous `e` and `f`,
  the images under `e ⊗ f` of the homogeneous pieces of `M ⊠ N` are those of the pieces of
  `eM ⊗ fN`.
* `TauCeti.GradedModuleCat.smulGradedDimension_outerTensorObj`:
  `gdim (e ⊗ f)(M ⊠ N) = gdim eM · gdim fN`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, for outer tensor products of graded modules over quiver Hecke algebras.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open LaurentPolynomial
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
@[simp]
theorem outerTensorObj_grading :
    (outerTensorObj M N).grading = M.grading.tensorProduct N.grading := (rfl)

/-- For `e` of degree `s` and `f` of degree `t`, `(e ⊗ f)` carries the degree-`p` piece of `M ⊠ N`
onto the image of the degree-`(p + (s + t))` piece of `eM ⊗ fN`. -/
theorem map_tensorProduct_smulGrading_piece {s t : ℤ} (he : e ∈ 𝒜 s) (hf : f ∈ ℬ t) (p : ℤ) :
    (((smulGrading he M).tensorProduct (smulGrading hf N)).piece (p + (s + t))).map
        (TensorProduct.mapIncl (e • (⊤ : Submodule k M)) (f • (⊤ : Submodule k N))) =
      (e ⊗ₜ[k] f) • (outerTensorObj M N).grading.piece p := by
  -- The action on `M ⊠ N` is `tensorPairAction` by definition, as `smul_eq_tensorPairAction`
  -- records, and `Algebra.lsmul` is defined by the same maps as `DistribSMul.toLinearMap`.
  have hef : DistribSMul.toLinearMap k (outerTensorObj M N) (e ⊗ₜ[k] f) =
      TensorProduct.map (DistribSMul.toLinearMap k M e) (DistribSMul.toLinearMap k N f) :=
    BialgebraModule.tensorPairAction_tmul_eq_map k M N e f
  have hincl := (M.grading.isHomogeneous_subtype _ (isHomogeneous_smul_top he M)).tensorProduct
    (N.grading.isHomogeneous_subtype _ (isHomogeneous_smul_top hf N))
  rw [add_zero] at hincl
  -- Both sides are the elements of degree `p + (s + t)` in the image of `eM ⊗ fN`.
  rw [smul_grading_piece_eq_inf
      (InternalGrading.tmul_mem_tensorProduct_ofDecomposition 𝒜 ℬ he hf),
    hincl.map_piece_eq_inf_range_of_degree_zero]
  simp only [Submodule.pointwise_smul_def, hef, Submodule.map_top, TensorProduct.range_map,
    Submodule.range_subtype]

end Ring

variable [Field k] [Algebra k A] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] {e : A} {f : B}
  (M : GradedModuleCat.{v} 𝒜) (N : GradedModuleCat.{w} ℬ)

/-- **Graded dimensions are multiplicative on outer tensor products**: for homogeneous elements
`e ∈ A` and `f ∈ B`, of any degrees, `gdim (e ⊗ f)(M ⊠ N) = gdim eM · gdim fN`. Here `gdim eM`
counts the dimension of `eMₚ` in degree `p`. -/
theorem smulGradedDimension_outerTensorObj {s t : ℤ} (he : e ∈ 𝒜 s) (hf : f ∈ ℬ t)
    [Module.Finite k M] [Module.Finite k N] :
    (outerTensorObj M N).smulGradedDimension (e ⊗ₜ[k] f) =
      M.smulGradedDimension e * N.smulGradedDimension f := by
  rw [smulGradedDimension_eq_T_mul_gradedDimension M he,
    smulGradedDimension_eq_T_mul_gradedDimension N hf, mul_mul_mul_comm, ← T_add, ← neg_add,
    ← InternalGrading.gradedDimension_tensorProduct, ← gradedDimension_reindex_add]
  ext p
  rw [coeff_smulGradedDimension, coeff_gradedDimension,
    ← map_tensorProduct_smulGrading_piece M N he hf,
    ← (Submodule.equivMapOfInjective _
      (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _) _).finrank_eq]

end TauCeti.GradedModuleCat
