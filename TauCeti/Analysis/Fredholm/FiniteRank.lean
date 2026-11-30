/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-rank perturbations and index of Fredholm operators

That a finite-rank perturbation of a Fredholm operator is again Fredholm is Mathlib's
`ContinuousLinearMap.IsFredholm.add_hasFiniteRange`. This file records the corresponding index
statement (`ContinuousLinearMap.index_add_of_hasFiniteRange`), which follows by restricting both
operators to the kernel of the perturbation, and shows that every index-zero Fredholm operator
becomes invertible after adding a finite-rank operator
(`ContinuousLinearMap.IsFredholm.exists_isInvertible_sub_hasFiniteRange_of_index_eq_zero`).

Finiteness of the rank is spelled with Mathlib's `LinearMap.HasFiniteRange`, matching the
hypothesis of `ContinuousLinearMap.IsFredholm.add_hasFiniteRange`.

## Main declarations

* `ContinuousLinearMap.index_add_of_hasFiniteRange`: over a complete nontrivially normed
  field, adding an operator of finite rank between Hausdorff topological vector spaces preserves
  the Fredholm index.
* `ContinuousLinearMap.IsFredholm.exists_isInvertible_sub_hasFiniteRange_of_index_eq_zero`: an
  index-zero Fredholm operator between Hausdorff topological vector spaces over a complete
  nontrivially normed field admits an invertible finite-rank perturbation.
-/

public section

namespace ContinuousLinearMap

open Module

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
variable [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [T2Space F]
variable {T K : E →L[𝕜] F}


/-- Finite-rank perturbations of Fredholm operators between Hausdorff topological vector spaces
over a complete nontrivially normed field preserve the index. -/
theorem index_add_of_hasFiniteRange
    (hT : IsFredholm T)
    (hK : LinearMap.HasFiniteRange (K : E →ₗ[𝕜] F)) :
    index (T + K) = index T := by
  set ι := (LinearMap.ker (K : E →ₗ[𝕜] F)).subtypeL with hι
  have := hK.cofg_ker
  have hιF : IsFredholm ι := K.ker.isFredholm_subtypeL K.isClosed_ker
  have hcomp : (T + K).comp ι = T.comp ι := by
    ext x
    have hx : K (x : E) = 0 := LinearMap.mem_ker.mp x.property
    simp [hι, hx]
  have h₁ : index ((T + K).comp ι) =
      index (T + K) + index ι :=
    index_comp (hT.add_hasFiniteRange hK) hιF
  have h₂ : index (T.comp ι) =
      index T + index ι :=
    index_comp hT hιF
  rw [hcomp, h₂] at h₁
  omega

/-- An index-zero Fredholm operator between Hausdorff topological vector spaces over a complete
nontrivially normed field can be made invertible by a finite-rank perturbation. -/
theorem IsFredholm.exists_isInvertible_sub_hasFiniteRange_of_index_eq_zero
    (hT : T.IsFredholm) (hind : T.index = 0) :
    ∃ C : E →L[𝕜] F,
      C.IsInvertible ∧ LinearMap.HasFiniteRange ((C - T : E →L[𝕜] F) : E →ₗ[𝕜] F) := by
  obtain ⟨pkg⟩ := hT.nonempty_fredholmPackage
  let := pkg.decDom.finite_X₀
  let := pkg.decCodom.finite_X₀
  have hcoker : Module.finrank 𝕜 (F ⧸ pkg.decCodom.X₁) =
      Module.finrank 𝕜 pkg.decCodom.X₀ :=
    (pkg.decCodom.X₁.quotientEquivOfIsTopCompl pkg.decCodom.X₀
      pkg.decCodom.isTopCompl).toLinearEquiv.finrank_eq
  have hdim : Module.finrank 𝕜 pkg.decDom.X₀ = Module.finrank 𝕜 pkg.decCodom.X₀ := by
    rw [ContinuousLinearMap.index_def, LinearMap.index_eq_finrank_sub,
      pkg.ker_eq, pkg.range_eq, hcoker] at hind
    omega
  let e₀ : pkg.decDom.X₀ ≃L[𝕜] pkg.decCodom.X₀ :=
    ContinuousLinearEquiv.ofFinrankEq hdim
  let dE : (pkg.decDom.X₁ × pkg.decDom.X₀) ≃L[𝕜] E :=
    pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl
  let dF : (pkg.decCodom.X₁ × pkg.decCodom.X₀) ≃L[𝕜] F :=
    pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl
  let C : E ≃L[𝕜] F := dE.symm.trans ((pkg.equiv.prodCongr e₀).trans dF)
  let P₀ : E →L[𝕜] pkg.decDom.X₀ :=
    pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm
  let K : E →L[𝕜] F := pkg.decCodom.X₀.subtypeL.comp (e₀.toContinuousLinearMap.comp P₀)
  have hK : LinearMap.HasFiniteRange (K : E →ₗ[𝕜] F) :=
    (LinearMap.HasFiniteRange.of_finite_dom
      (f := (pkg.decCodom.X₀.subtypeL : pkg.decCodom.X₀ →ₗ[𝕜] F))).comp_right
      (e₀.toContinuousLinearMap.comp P₀ : E →ₗ[𝕜] pkg.decCodom.X₀)
  have hCT : (C : E →L[𝕜] F) - T = K := by
    ext x
    have hTx : T x = (pkg.equiv (pkg.decDom.proj x) : F) :=
      DFunLike.congr_fun pkg.eq_equiv x
    simp only [sub_apply, hTx, C, dE, dF,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      Submodule.prodEquivOfIsTopCompl_symm_apply, ContinuousLinearEquiv.prodCongr_apply,
      Submodule.prodEquivOfIsTopCompl_apply]
    simp [K, P₀, FredholmDecomposition.proj]
  refine ⟨C, ⟨C, rfl⟩, ?_⟩
  rwa [hCT]

end ContinuousLinearMap

end
