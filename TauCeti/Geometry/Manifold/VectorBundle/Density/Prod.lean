/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.LinearAlgebra.Density.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Analysis.Normed.Module.TensorProduct.Associator
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic

/-!
# Densities on product manifolds

A density `μ` at a point `x` of a manifold `M` and a density `ν` at `y ∈ N` have a product
`TauCeti.DensityBundle.prod μ ν`, a density at `(x, y)` on `M × N`: the product of densities of
`TauCeti.Density.prod` on `T_x M × T_y N`, read on the tangent space of the product through
`TauCeti.Manifold.tangentSpaceProdEquiv`. On a pair of tuples of tangent vectors to the two
factors it is the product of the values of `μ` and `ν`
(`TauCeti.DensityBundle.prod_apply_append`). It is bilinear, and it vanishes only when a factor
does (`TauCeti.DensityBundle.prod_eq_zero_iff`).

The product of two `C^n` density sections is a `C^n` density section on `M × N`
(`TauCeti.DensityBundle.contMDiff_prod`; pointwise, `TauCeti.DensityBundle.contMDiffAt_prod`).
In the preferred local frames the product reads as the product of the two factor readings, up to
a constant depending only on the model spaces
(`TauCeti.DensityBundle.prod_apply_trivializationAt_symm`), since the inverse tangent
trivialization of a product is the product of the inverse trivializations of the factors.

On each fibre, the product of densities identifies the external tensor product
`|Λ|_M ⊠ |Λ|_N` of the density bundles of the factors with the density bundle `|Λ|_{M × N}` of
the product (`TauCeti.DensityBundle.externalTensorEquiv`). This identification is a smooth
isomorphism of line bundles. In the preferred frames at a point `p₀`, induced on `|Λ|_M ⊠ |Λ|_N` by
those of `|Λ|_M` at `p₀.1` and of `|Λ|_N` at `p₀.2`, it is multiplication by the constant
`TauCeti.DensityBundle.prodFrameConstant E E'`, a nonzero number depending only on the model
spaces (`TauCeti.DensityBundle.externalTensorEquiv_inFrame`; on a pure tensor `a ⊗ b`,
`TauCeti.DensityBundle.externalTensorEquiv_tmul_inFrame`). So it and its inverse are smooth maps
of total spaces (`TauCeti.DensityBundle.contMDiff_externalTensorEquiv`,
`TauCeti.DensityBundle.contMDiff_externalTensorEquiv_symm`). This is what carries kernels on
`M × N` of operators between densities on `M` and `N` to distributions on `M × N`
(`TauCeti.BundleTest.densityExternalTensorEquiv`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16, Densities.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (density bundles and kernels on products of manifolds).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.DensityBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- The **product** of a density `μ` at `x ∈ M` and a density `ν` at `y ∈ N`: the density at
`(x, y)` on `M × N` given on `T_{(x, y)} (M × N) ≃ T_x M × T_y N` by the product of densities
`TauCeti.Density.prod`. -/
def prod {x : M} {y : N} (μ : DensityBundle I M x) (ν : DensityBundle J N y) :
    DensityBundle (I.prod J) (M × N) (x, y) :=
  (Manifold.tangentSpaceProdEquiv (I := I) (J := J) (x, y)).symm.toLinearEquiv.mapCharDensity
    (Density.prod μ ν)

/-- The product density reads a tuple of tangent vectors to `M × N` through
`T_{(x, y)} (M × N) ≃ T_x M × T_y N`. -/
theorem prod_apply {x : M} {y : N} (μ : DensityBundle I M x) (ν : DensityBundle J N y)
    (v : Fin (finrank ℝ (E × E')) → TangentSpace (I.prod J) (x, y)) :
    prod μ ν v =
      Density.prod μ ν (Manifold.tangentSpaceProdEquiv (I := I) (J := J) (x, y) ∘ v) := by
  simp [prod]

/-- The product of densities is bilinear. -/
theorem add_prod {x : M} {y : N} (μ μ' : DensityBundle I M x) (ν : DensityBundle J N y) :
    prod (μ + μ') ν = prod μ ν + prod μ' ν := by
  simp [prod, Density.add_prod]

theorem prod_add {x : M} {y : N} (μ : DensityBundle I M x) (ν ν' : DensityBundle J N y) :
    prod μ (ν + ν') = prod μ ν + prod μ ν' := by
  simp [prod, Density.prod_add]

theorem smul_prod {x : M} {y : N} (a : ℝ) (μ : DensityBundle I M x) (ν : DensityBundle J N y) :
    prod (a • μ) ν = a • prod μ ν := by
  simp [prod, Density.smul_prod]

theorem prod_smul {x : M} {y : N} (a : ℝ) (μ : DensityBundle I M x) (ν : DensityBundle J N y) :
    prod μ (a • ν) = a • prod μ ν := by
  simp [prod, Density.prod_smul]

/-- The product of densities changes sign with its first factor. -/
@[simp]
theorem neg_prod {x : M} {y : N} (μ : DensityBundle I M x) (ν : DensityBundle J N y) :
    prod (-μ) ν = -prod μ ν := by
  simpa using smul_prod (-1) μ ν

/-- The product of densities changes sign with its second factor. -/
@[simp]
theorem prod_neg {x : M} {y : N} (μ : DensityBundle I M x) (ν : DensityBundle J N y) :
    prod μ (-ν) = -prod μ ν := by
  simpa using prod_smul (-1) μ ν

@[simp]
theorem zero_prod {x : M} {y : N} (ν : DensityBundle J N y) :
    prod (0 : DensityBundle I M x) ν = 0 := by
  simp [prod]

@[simp]
theorem prod_zero {x : M} {y : N} (μ : DensityBundle I M x) :
    prod μ (0 : DensityBundle J N y) = 0 := by
  simp [prod]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- A product of densities vanishes only when one of its factors does. -/
@[simp]
theorem prod_eq_zero_iff {x : M} {y : N} {μ : DensityBundle I M x} {ν : DensityBundle J N y} :
    prod μ ν = 0 ↔ μ = 0 ∨ ν = 0 := by
  rw [prod, LinearEquiv.map_eq_zero_iff]
  exact Density.prod_eq_zero_iff (TauCeti.finrank_tangentSpace x) (TauCeti.finrank_tangentSpace y)
    finrank_prod.symm

/-- **The product density on product frames.** On tangent vectors `(v i, 0)` followed by
`(0, w j)`, the product of densities `μ` at `x` and `ν` at `y` takes the value `μ v * ν w`. -/
theorem prod_apply_append {x : M} {y : N} (μ : DensityBundle I M x) (ν : DensityBundle J N y)
    (v : Fin (finrank ℝ E) → TangentSpace I x) (w : Fin (finrank ℝ E') → TangentSpace J y) :
    prod μ ν (fun r ↦ (Manifold.tangentSpaceProdEquiv (I := I) (J := J) (x, y)).symm
      (Fin.append (fun i ↦ (v i, 0)) (fun j ↦ (0, w j)) (Fin.cast finrank_prod r))) =
      μ v * ν w := by
  rw [prod_apply]
  simp only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply]
  exact Density.prod_apply_append μ ν (TauCeti.finrank_tangentSpace x)
    (TauCeti.finrank_tangentSpace y) finrank_prod.symm v w

/-- **The density line of a product manifold.** At `p ∈ M × N`, the fibre of the external tensor
product `|Λ|_M ⊠ |Λ|_N` of the density bundles of the factors is identified with the density line
of `M × N` by the product of densities. -/
def externalTensorEquiv (p : M × N) :
    ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N) p ≃ₗ[ℝ]
      DensityBundle (I.prod J) (M × N) p :=
  Density.prodTensorEquiv (V := TangentSpace I p.1) (W := TangentSpace J p.2)
      (TauCeti.finrank_tangentSpace p.1) (TauCeti.finrank_tangentSpace p.2) finrank_prod.symm ≪≫ₗ
    (Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).symm.toLinearEquiv.mapCharDensity

@[simp]
theorem externalTensorEquiv_tmul (p : M × N) (μ : DensityBundle I M p.1)
    (ν : DensityBundle J N p.2) :
    externalTensorEquiv p (μ ⊗ₜ ν : ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N) p) =
      prod μ ν := by
  -- The fibres of `|Λ|_M ⊠ |Λ|_N` are tensor products of pullback fibres, which are the density
  -- lines at `p.1` and `p.2` by definition; `p` and `(p.1, p.2)` agree by eta for pairs.
  exact congrArg
    ((Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).symm.toLinearEquiv.mapCharDensity)
    (Density.prodTensorEquiv_tmul (TauCeti.finrank_tangentSpace p.1)
      (TauCeti.finrank_tangentSpace p.2) finrank_prod.symm μ ν)

/-- The inverse of `TauCeti.DensityBundle.externalTensorEquiv` on a product of densities. -/
@[simp]
theorem externalTensorEquiv_symm_prod (p : M × N) (μ : DensityBundle I M p.1)
    (ν : DensityBundle J N p.2) :
    (externalTensorEquiv p).symm (prod μ ν) =
      (μ ⊗ₜ ν : ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N) p) := by
  rw [LinearEquiv.symm_apply_eq, externalTensorEquiv_tmul]

variable (E E') in
/-- The constant relating the preferred frames of densities on a product to those of its factors:
the absolute determinant of the standard basis of `E × E'` in the product of the standard bases of
`E` and `E'` (`TauCeti.DensityBundle.prod_apply_trivializationAt_symm`). -/
noncomputable def prodFrameConstant : ℝ :=
  |(((finBasis ℝ E).prod (finBasis ℝ E')).reindex
    (finSumFinEquiv.trans (finCongr finrank_prod.symm))).det (finBasis ℝ (E × E'))|

variable (E E') in
/-- The value of `TauCeti.DensityBundle.prodFrameConstant E E'`: the absolute determinant of the
standard basis of `E × E'` in the product of the standard bases of `E` and `E'`. -/
theorem prodFrameConstant_def : prodFrameConstant E E' =
    |(((finBasis ℝ E).prod (finBasis ℝ E')).reindex
      (finSumFinEquiv.trans (finCongr finrank_prod.symm))).det (finBasis ℝ (E × E'))| :=
  (rfl)

theorem prodFrameConstant_pos : 0 < prodFrameConstant E E' :=
  abs_pos.2 (Basis.isUnit_det _ _).ne_zero

theorem prodFrameConstant_ne_zero : prodFrameConstant E E' ≠ 0 :=
  prodFrameConstant_pos.ne'

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- **The product density in the preferred frames.** Near `p₀`, the product of densities at
`p.1` and `p.2`, evaluated on the inverse local frame of the tangent bundle of `M × N` at `p₀`, is
the product of their values on the inverse local frames of `M` at `p₀.1` and of `N` at `p₀.2`,
times the absolute determinant `TauCeti.DensityBundle.prodFrameConstant E E'` of the standard basis
of `E × E'` in the product of the standard bases of `E` and `E'`. -/
theorem prod_apply_trivializationAt_symm {p₀ p : M × N}
    (hp : p ∈ (chartAt (ModelProd H H') p₀).source) (μ : DensityBundle I M p.1)
    (ν : DensityBundle J N p.2) :
    prod μ ν (fun i ↦ (trivializationAt (E × E') (TangentSpace (I.prod J)) p₀).symm p
        (finBasis ℝ (E × E') i)) =
      prodFrameConstant E E' *
        (μ (fun i ↦ (trivializationAt E (TangentSpace I) p₀.1).symm p.1 (finBasis ℝ E i)) *
          ν (fun j ↦ (trivializationAt E' (TangentSpace J) p₀.2).symm p.2 (finBasis ℝ E' j))) := by
  have hp' : p.1 ∈ (chartAt H p₀.1).source ∧ p.2 ∈ (chartAt H' p₀.2).source := by
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using hp
  have h₀ : p ∈ (trivializationAt (E × E') (TangentSpace (I.prod J)) p₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have h₁ : p.1 ∈ (trivializationAt E (TangentSpace I) p₀.1).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hp'.1
  have h₂ : p.2 ∈ (trivializationAt E' (TangentSpace J) p₀.2).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hp'.2
  -- The inverse trivializations of the factors at `p`, as linear equivalences.
  set A := ((trivializationAt E (TangentSpace I) p₀.1).continuousLinearEquivAt ℝ p.1 h₁).symm
  set B := ((trivializationAt E' (TangentSpace J) p₀.2).continuousLinearEquivAt ℝ p.2 h₂).symm
  -- The inverse frame of the product is the image of the standard basis of `E × E'` under the
  -- product of the inverse trivializations of the factors.
  have hframe : Manifold.tangentSpaceProdEquiv (I := I) (J := J) p ∘
      (fun i ↦ (trivializationAt (E × E') (TangentSpace (I.prod J)) p₀).symm p
        (finBasis ℝ (E × E') i)) =
      (A.toLinearEquiv.prodCongr B.toLinearEquiv) ∘ finBasis ℝ (E × E') := by
    funext i
    rw [Function.comp_apply, ← Trivialization.symmL_apply (R := ℝ) _ h₀,
      Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hp]
    simp [A, B, Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) _ h₁,
      Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) _ h₂]
  have hA : (fun i ↦ (trivializationAt E (TangentSpace I) p₀.1).symm p.1 (finBasis ℝ E i)) =
      A ∘ finBasis ℝ E := by
    funext i
    simp [A, Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) _ h₁,
      Trivialization.symmL_apply (R := ℝ) _ h₁]
  have hB : (fun j ↦ (trivializationAt E' (TangentSpace J) p₀.2).symm p.2 (finBasis ℝ E' j)) =
      B ∘ finBasis ℝ E' := by
    funext j
    simp [B, Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) _ h₂,
      Trivialization.symmL_apply (R := ℝ) _ h₂]
  -- Pull the inverse trivializations of the factors out of the product, then evaluate the product
  -- through the standard bases of `E` and `E'`.
  rw [prod_apply, hframe, LinearEquiv.density_prod_apply_prodCongr_comp,
    Density.prod_apply_eq_abs_det_mul _ _ (finBasis ℝ E) (finBasis ℝ E') finrank_prod.symm, hA, hB]
  simp only [LinearEquiv.mapCharDensity_apply, LinearEquiv.symm_symm,
    ContinuousLinearEquiv.coe_toLinearEquiv, prodFrameConstant_def]

variable {n : WithTop ℕ∞}

/-- **Products of smooth densities are smooth.** If the density sections `μ` on `M` and `ν` on
`N` are `C^n` at `p₀.1` and at `p₀.2`, then `(x, y) ↦ prod (μ x) (ν y)` is a density section on
`M × N` that is `C^n` at `p₀`. -/
theorem contMDiffAt_prod {μ : ∀ x, DensityBundle I M x} {ν : ∀ y, DensityBundle J N y}
    {p₀ : M × N} (hμ : ContMDiffAt I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (μ x)) p₀.1)
    (hν : ContMDiffAt J (J.prod 𝓘(ℝ)) n (fun y ↦ TotalSpace.mk' ℝ y (ν y)) p₀.2) :
    ContMDiffAt (I.prod J) ((I.prod J).prod 𝓘(ℝ)) n
      (fun p : M × N ↦
        TotalSpace.mk' ℝ (E := DensityBundle (I.prod J) (M × N)) p (prod (μ p.1) (ν p.2))) p₀ := by
  refine (CharDensity.contMDiffAt_section_iff (F := E × E') (V := TangentSpace (I.prod J))
    (s := fun p : M × N ↦ (prod (μ p.1) (ν p.2) : DensityBundle (I.prod J) (M × N) p)) p₀).2 ?_
  have h₁ := ((CharDensity.contMDiffAt_section_iff p₀.1).1 hμ).comp p₀
    (contMDiffAt_fst (I := I) (J := J))
  have h₂ := ((CharDensity.contMDiffAt_section_iff p₀.2).1 hν).comp p₀
    (contMDiffAt_snd (I := I) (J := J))
  -- In the preferred frames the product density is a constant times the product of the two
  -- factor readings; the constant is the one of `prod_apply_trivializationAt_symm`, read off by
  -- unification rather than written out again.
  exact (contMDiffAt_const.mul (h₁.mul h₂)).congr_of_eventuallyEq <|
    Filter.eventually_of_mem
      ((chartAt (ModelProd H H') p₀).open_source.mem_nhds (mem_chart_source _ p₀))
      fun p hp ↦ prod_apply_trivializationAt_symm hp (μ p.1) (ν p.2)

/-- **Products of smooth densities are smooth.** If `μ` and `ν` are `C^n` density sections on `M`
and on `N`, then `(x, y) ↦ prod (μ x) (ν y)` is a `C^n` density section on `M × N`. -/
theorem contMDiff_prod {μ : ∀ x, DensityBundle I M x} {ν : ∀ y, DensityBundle J N y}
    (hμ : ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (μ x)))
    (hν : ContMDiff J (J.prod 𝓘(ℝ)) n (fun y ↦ TotalSpace.mk' ℝ y (ν y))) :
    ContMDiff (I.prod J) ((I.prod J).prod 𝓘(ℝ)) n
      (fun p : M × N ↦
        TotalSpace.mk' ℝ (E := DensityBundle (I.prod J) (M × N)) p (prod (μ p.1) (ν p.2))) :=
  fun p₀ ↦ contMDiffAt_prod (hμ p₀.1) (hν p₀.2)

/-! ### The density line of a product as a smooth line bundle -/

/-- The preferred trivialization of `|Λ|_M ⊠ |Λ|_N` at `p₀` is the one induced by the preferred
trivializations of `|Λ|_M` at `p₀.1` and of `|Λ|_N` at `p₀.2`, so its base set is the source of the
chart of `M × N` at `p₀`. -/
theorem baseSet_trivializationAt_externalTensor (p₀ : M × N) :
    (trivializationAt (ProjectiveTensor ℝ ℝ ℝ)
      (ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N)) p₀).baseSet =
      (chartAt (ModelProd H H') p₀).source := by
  rw [ExternalTensor.trivializationAt_eq, Trivialization.baseSet_externalTensor,
    CharDensity.baseSet_trivializationAt, CharDensity.baseSet_trivializationAt,
    prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source]

/-- **The density line of a product in the preferred frames.** Near `p₀`, in the preferred frames
at `p₀` of `|Λ|_M ⊠ |Λ|_N`, with model fibre `ℝ ⊗ ℝ`, and of `|Λ|_{M × N}`, with model fibre `ℝ`,
the identification `TauCeti.DensityBundle.externalTensorEquiv` is `a ⊗ b ↦ c a b` for the constant
`c = TauCeti.DensityBundle.prodFrameConstant E E'`. -/
theorem externalTensorEquiv_inFrame {p₀ p : M × N}
    (hp : p ∈ (chartAt (ModelProd H H') p₀).source)
    (u : ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N) p) :
    (trivializationAt ℝ (DensityBundle (I.prod J) (M × N)) p₀
        ⟨p, externalTensorEquiv p u⟩).2 =
      prodFrameConstant E E' *
        ProjectiveTensor.lid ℝ ℝ
          (trivializationAt (ProjectiveTensor ℝ ℝ ℝ)
            (ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N)) p₀ ⟨p, u⟩).2 := by
  have hb := (baseSet_trivializationAt_externalTensor (I := I) (J := J) p₀).symm ▸ hp
  have hb' := (CharDensity.baseSet_trivializationAt (J := I.prod J) absHom p₀).symm ▸ hp
  have hp' : p ∈ (trivializationAt ℝ (DensityBundle I M) p₀.1).baseSet ×ˢ
      (trivializationAt ℝ (DensityBundle J N) p₀.2).baseSet := by
    rwa [ExternalTensor.trivializationAt_eq, Trivialization.baseSet_externalTensor] at hb
  -- Both sides are linear in `u`, through the fibrewise linear maps of the two trivializations.
  rw [← congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) _ hb') (externalTensorEquiv p u),
    ← congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) _ hb) u]
  induction u using TensorProduct.inductionOn with
  | tmul μ ν =>
    rw [Trivialization.coe_linearMapAt_of_mem _ hb', Trivialization.coe_linearMapAt_of_mem _ hb]
    dsimp only
    -- The trivialization of `|Λ|_M ⊠ |Λ|_N` at `p₀` reads `μ ⊗ ν` as the tensor of the readings
    -- of `μ` and `ν`, and the product density is read by `prod_apply_trivializationAt_symm`. The
    -- `show` restates `externalTensorEquiv_tmul` for `μ` and `ν` typed as vectors of the pullback
    -- fibres of `|Λ|_M ⊠ |Λ|_N`, which are the density lines at `p.1` and `p.2` by definition.
    rw [show externalTensorEquiv p (μ ⊗ₜ[ℝ] ν) = prod (I := I) (J := J) μ ν from
        externalTensorEquiv_tmul p μ ν, ExternalTensor.trivializationAt_eq,
      Trivialization.externalTensor_apply_mk_tmul hp' μ ν]
    simp only [CharDensity.trivializationAt_eq, Trivialization.charDensity_apply]
    rw [ProjectiveTensor.lid_tmul, smul_eq_mul]
    -- `p` and `(p.1, p.2)` agree by eta for pairs.
    exact prod_apply_trivializationAt_symm hp μ ν
  | add u v hu hv => simp only [map_add, hu, hv, mul_add]

/-- **The product of two densities in the preferred frames.** Near `p₀`, the preferred frame of
`|Λ|_{M × N}` at `p₀` reads the product of `a ∈ |Λ|_M p.1` and `b ∈ |Λ|_N p.2` as `c` times the
product of the readings of `a` and `b` in the preferred frames at `p₀.1` and `p₀.2`, for the
constant `c = TauCeti.DensityBundle.prodFrameConstant E E'`. -/
theorem externalTensorEquiv_tmul_inFrame {p₀ p : M × N}
    (hp : p ∈ (chartAt (ModelProd H H') p₀).source) (a : DensityBundle I M p.1)
    (b : DensityBundle J N p.2) :
    (trivializationAt ℝ (DensityBundle (I.prod J) (M × N)) p₀
        ⟨p, externalTensorEquiv p (a ⊗ₜ[ℝ] b)⟩).2 =
      prodFrameConstant E E' * ((trivializationAt ℝ (DensityBundle I M) p₀.1 ⟨p.1, a⟩).2 *
        (trivializationAt ℝ (DensityBundle J N) p₀.2 ⟨p.2, b⟩).2) := by
  have hp' : p ∈ (trivializationAt ℝ (DensityBundle I M) p₀.1).baseSet ×ˢ
      (trivializationAt ℝ (DensityBundle J N) p₀.2).baseSet := by
    rw [CharDensity.baseSet_trivializationAt, CharDensity.baseSet_trivializationAt]
    exact hp
  rw [externalTensorEquiv_inFrame hp, ExternalTensor.trivializationAt_eq,
    Trivialization.externalTensor_apply_mk_tmul hp', ProjectiveTensor.lid_tmul, smul_eq_mul]

/-- **The inverse identification in the preferred frames.** Near `p₀`, in the preferred frames at
`p₀`, the inverse of `TauCeti.DensityBundle.externalTensorEquiv` is `a ↦ c⁻¹ a (1 ⊗ 1)` for the
constant `c = TauCeti.DensityBundle.prodFrameConstant E E'`. -/
theorem externalTensorEquiv_symm_inFrame {p₀ p : M × N}
    (hp : p ∈ (chartAt (ModelProd H H') p₀).source) (μ : DensityBundle (I.prod J) (M × N) p) :
    (trivializationAt (ProjectiveTensor ℝ ℝ ℝ)
        (ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N)) p₀
          ⟨p, (externalTensorEquiv p).symm μ⟩).2 =
      (prodFrameConstant E E')⁻¹ • (ProjectiveTensor.lid ℝ ℝ).symm
        (trivializationAt ℝ (DensityBundle (I.prod J) (M × N)) p₀ ⟨p, μ⟩).2 := by
  rw [← map_smul, smul_eq_mul, LinearIsometryEquiv.eq_symm_apply,
    ← (externalTensorEquiv p).apply_symm_apply μ, externalTensorEquiv_inFrame hp,
    LinearEquiv.apply_symm_apply, inv_mul_cancel_left₀ prodFrameConstant_ne_zero]

/-- **The product of densities is smooth.** The identification
`TauCeti.DensityBundle.externalTensorEquiv` of `|Λ|_M ⊠ |Λ|_N` with `|Λ|_{M × N}` is a smooth map
of total spaces. -/
theorem contMDiff_externalTensorEquiv :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℝ ℝ ℝ)) ((I.prod J).prod 𝓘(ℝ)) n
      (fun q : TotalSpace (ProjectiveTensor ℝ ℝ ℝ)
          (ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N)) ↦
        TotalSpace.mk' ℝ (E := DensityBundle (I.prod J) (M × N)) q.proj
          (externalTensorEquiv q.proj q.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun p ↦ externalTensorEquiv p)
    (prodFrameConstant E E' •
      (ProjectiveTensor.lid ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap)
    fun p₀ _ hp _ ↦ (externalTensorEquiv_inFrame
      ((baseSet_trivializationAt_externalTensor (I := I) (J := J) p₀) ▸ hp.1) _).trans (by simp)

/-- **The splitting of densities on a product is smooth.** The inverse of the identification
`TauCeti.DensityBundle.externalTensorEquiv` of `|Λ|_M ⊠ |Λ|_N` with `|Λ|_{M × N}` is a smooth map
of total spaces. -/
theorem contMDiff_externalTensorEquiv_symm :
    ContMDiff ((I.prod J).prod 𝓘(ℝ)) ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℝ ℝ ℝ)) n
      (fun q : TotalSpace ℝ (DensityBundle (I.prod J) (M × N)) ↦
        TotalSpace.mk' (ProjectiveTensor ℝ ℝ ℝ)
          (E := ExternalTensor ℝ (DensityBundle I M) (DensityBundle J N)) q.proj
          ((externalTensorEquiv q.proj).symm q.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun p ↦ (externalTensorEquiv p).symm)
    ((prodFrameConstant E E')⁻¹ •
      (ProjectiveTensor.lid ℝ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    fun p₀ _ hp _ ↦ (externalTensorEquiv_symm_inFrame
      ((CharDensity.baseSet_trivializationAt (J := I.prod J) absHom p₀) ▸ hp.1) _).trans (by simp)

end TauCeti.DensityBundle
