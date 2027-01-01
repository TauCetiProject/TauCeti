/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.GradedDimension
public import TauCeti.Algebra.TensorProduct.External.Basic
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct
import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Corner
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

* `TauCeti.GradedModuleCat.outerGrading`: the total-degree grading of `A ⊗[k] B`.
* `TauCeti.GradedModuleCat.outerTensorObj`: the graded `A ⊗[k] B`-module `M ⊠ N`.

## Main results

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

/-- The total-degree grading of `A ⊗[k] B`, with no Koszul signs: its degree-`d` piece is spanned
by the tensors `a ⊗ b` of homogeneous elements whose degrees add up to `d`. -/
abbrev outerGrading (𝒜 : ℤ → Submodule k A) (ℬ : ℤ → Submodule k B)
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ] : ℤ → Submodule k (A ⊗[k] B) :=
  ((InternalGrading.ofDecomposition 𝒜).tensorProduct (InternalGrading.ofDecomposition ℬ)).piece

/-- The total-degree grading of `A ⊗[k] B` is a grading of its ordinary algebra structure. -/
scoped instance (𝒜 : ℤ → Submodule k A) (ℬ : ℤ → Submodule k B) [GradedAlgebra 𝒜]
    [GradedAlgebra ℬ] : GradedAlgebra (outerGrading 𝒜 ℬ) :=
  tensorProductGradedAlgebra 𝒜 ℬ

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
    exact ⟨fun {_ _ _ _} hc hx ↦ InternalGrading.tensorPairAction_mem_tensorProduct _ _ _ _ hc hx⟩

instance (M : GradedModuleCat.{v} 𝒜) (N : GradedModuleCat.{w} ℬ) [Module.Finite k M]
    [Module.Finite k N] : Module.Finite k (outerTensorObj M N) :=
  inferInstanceAs (Module.Finite k (M ⊗[k] N))

variable {e : A} {f : B} (M : GradedModuleCat.{v} 𝒜) (N : GradedModuleCat.{w} ℬ)

omit [DirectSum.Decomposition 𝒜] in
/-- The grading of `eM`, for `e` of degree zero. -/
private abbrev smulGrading (he₀ : e ∈ 𝒜 0) :
    InternalGrading k ↥(e • (⊤ : Submodule k M)) ℤ :=
  M.grading.submodule _ (isHomogeneous_smul_top he₀ M)

/-- The degree-`p` piece of `(e ⊗ f)(M ⊠ N)` is the image of that of `eM ⊗ fN`. -/
private theorem map_tensorProduct_smulGrading_piece (he₀ : e ∈ 𝒜 0) (hf₀ : f ∈ ℬ 0) (p : ℤ) :
    (((smulGrading M he₀).tensorProduct (smulGrading N hf₀)).piece p).map
        (TensorProduct.map (e • (⊤ : Submodule k M)).subtype (f • (⊤ : Submodule k N)).subtype) =
      (e ⊗ₜ[k] f) • (outerTensorObj M N).grading.piece p := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 ?_) ?_
  · refine InternalGrading.tensorProduct_piece_le_of_add_eq _ _ fun i j hij x hx y hy ↦ ?_
    have hx' := map_subtype_submodule_smul_top_piece he₀ M i ▸ Submodule.mem_map_of_mem hx
    have hy' := map_subtype_submodule_smul_top_piece hf₀ N j ▸ Submodule.mem_map_of_mem hy
    obtain ⟨m, hm, hmx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx'
    obtain ⟨n, hn, hny⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy'
    rw [Submodule.mem_comap, TensorProduct.map_tmul, ← hmx, ← hny,
      ← Algebra.TensorProduct.External.tmul_smul_tmul, ← hij]
    exact Submodule.smul_mem_pointwise_smul _ _ _
      (M.grading.tmul_mem_tensorProduct N.grading hm hn)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    rw [BialgebraModule.smul_eq_tensorPairAction]
    refine M.grading.tensorProduct_piece_le_of_add_eq N.grading
      (C := (((smulGrading M he₀).tensorProduct (smulGrading N hf₀)).piece p).map
        (TensorProduct.map (e • (⊤ : Submodule k M)).subtype
          (f • (⊤ : Submodule k N)).subtype) |>.comap
        (BialgebraModule.tensorPairAction k M N (e ⊗ₜ[k] f))) (fun i j hij m hm n hn ↦ ?_) hy
    have hm' := Submodule.smul_mem_pointwise_smul _ e _ hm
    have hn' := Submodule.smul_mem_pointwise_smul _ f _ hn
    rw [← map_subtype_submodule_smul_top_piece he₀ M] at hm'
    rw [← map_subtype_submodule_smul_top_piece hf₀ N] at hn'
    obtain ⟨x, hx, hxm⟩ := hm'
    obtain ⟨y, hy, hyn⟩ := hn'
    rw [Submodule.mem_comap, BialgebraModule.tensorPairAction_tmul, ← hxm, ← hyn, ← hij]
    exact ⟨x ⊗ₜ[k] y, InternalGrading.tmul_mem_tensorProduct _ _ hx hy, TensorProduct.map_tmul ..⟩

end Ring

variable [Field k] [Algebra k A] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  {e : A} {f : B} (M : GradedModuleCat.{v} 𝒜) (N : GradedModuleCat.{w} ℬ)

private theorem smulGradedDimension_eq_gradedDimension [Module.Finite k M] (he₀ : e ∈ 𝒜 0) :
    M.smulGradedDimension e = gradedDimension k (fun p ↦ (smulGrading M he₀).piece p)
      (smulGrading M he₀).hasFiniteLaurentSupport := by
  ext p
  rw [coeff_smulGradedDimension, coeff_gradedDimension,
    ← map_subtype_submodule_smul_top_piece he₀ M p, Submodule.finrank_map_subtype_eq]

variable [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]

/-- **Graded dimensions are multiplicative on outer tensor products**: for elements `e ∈ A` and
`f ∈ B` of degree zero, `gdim (e ⊗ f)(M ⊠ N) = gdim eM · gdim fN`. -/
theorem smulGradedDimension_outerTensorObj (he₀ : e ∈ 𝒜 0) (hf₀ : f ∈ ℬ 0) [Module.Finite k M]
    [Module.Finite k N] :
    (outerTensorObj M N).smulGradedDimension (e ⊗ₜ[k] f) =
      M.smulGradedDimension e * N.smulGradedDimension f := by
  rw [smulGradedDimension_eq_gradedDimension M he₀, smulGradedDimension_eq_gradedDimension N hf₀,
    ← InternalGrading.gradedDimension_tensorProduct]
  ext p
  rw [coeff_smulGradedDimension, coeff_gradedDimension,
    ← map_tensorProduct_smulGrading_piece M N he₀ hf₀,
    ← (Submodule.equivMapOfInjective _ (TensorProduct.map_injective_of_flat_flat _ _
      (Submodule.subtype_injective _) (Submodule.subtype_injective _)) _).finrank_eq]

end TauCeti.GradedModuleCat
