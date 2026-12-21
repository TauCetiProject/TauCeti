/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Normed.Module.ContinuousInverse
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.GeneralizedInverse
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

/-!
# Operators with a generalized inverse

A generalized inverse of a continuous linear map `T : E →L[𝕜] F` is a continuous linear map
`S : F →L[𝕜] E` with `T ∘L S ∘L T = T` (`ContinuousLinearMap.HasGeneralizedInverse`). This file
shows that Fredholm operators and operators of finite rank have one.

## Main results

* `ContinuousLinearMap.FredholmPackage.hasGeneralizedInverse`,
  `ContinuousLinearMap.IsFredholm.hasGeneralizedInverse`: a Fredholm operator between topological
  vector spaces over a complete nontrivially normed field has a generalized inverse, the
  quasi-inverse `ContinuousLinearMap.FredholmPackage.quasiInverse` of a Fredholm package
  (`ContinuousLinearMap.FredholmPackage.comp_quasiInverse_comp`).
* `ContinuousLinearMap.FredholmPackage.isTopCompl_ker_decDom_X₁`,
  `ContinuousLinearMap.FredholmPackage.isTopCompl_decCodom_X₀_range`: the essential domain summand
  and the inessential codomain summand of a Fredholm package are topological complements of the
  kernel and of the range, in the form the generalized inverse
  `ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse` attached to two such complements
  takes them.
* `ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_codomain`: over any complete
  nontrivially normed field, a continuous linear map into a finite-dimensional Hausdorff
  topological vector space has a generalized inverse. Neither `ℝ` or `ℂ` nor local convexity is
  needed here.

Operators of finite rank, in particular those out of a finite-dimensional space, are covered over
`ℝ` or `ℂ` by `ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_range` in
`TauCeti.Analysis.Normed.Module.ContinuousInverse`, which this file imports publicly.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2: Definition 2.9 and the remark after it for
  Fredholm operators, Lemma 2.2 (the case `P = {0}`) for operators of finite rank.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

section Fredholm

namespace FredholmPackage

variable {T : E →L[𝕜] F}

/-- An operator with a Fredholm package has a generalized inverse, the quasi-inverse of the
package. -/
theorem hasGeneralizedInverse (pkg : FredholmPackage T) : T.HasGeneralizedInverse :=
  ⟨pkg.quasiInverse, pkg.comp_quasiInverse_comp⟩

/-- The essential domain summand of a Fredholm package of `T` is a topological complement of the
kernel of `T`. -/
theorem isTopCompl_ker_decDom_X₁ [ContinuousSub E] (pkg : FredholmPackage T) :
    T.ker.IsTopCompl pkg.decDom.X₁ := by
  rw [pkg.ker_eq]
  exact pkg.decDom.isTopCompl.symm

/-- The inessential codomain summand of a Fredholm package of `T` is a topological complement of
the range of `T`. -/
theorem isTopCompl_decCodom_X₀_range [ContinuousSub F] (pkg : FredholmPackage T) :
    pkg.decCodom.X₀.IsTopCompl T.range := by
  rw [pkg.range_eq]
  exact pkg.decCodom.isTopCompl.symm

end FredholmPackage

/-- A Fredholm operator between topological vector spaces over a complete nontrivially normed
field has a generalized inverse. -/
theorem IsFredholm.hasGeneralizedInverse [CompleteSpace 𝕜] [IsTopologicalAddGroup E]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] {T : E →L[𝕜] F} (hT : T.IsFredholm) :
    T.HasGeneralizedInverse :=
  let ⟨pkg⟩ := hT.nonempty_fredholmPackage
  pkg.hasGeneralizedInverse

end Fredholm

/-- Over a complete nontrivially normed field, a continuous linear map from a topological vector
space into a finite-dimensional Hausdorff topological vector space has a generalized inverse. -/
theorem hasGeneralizedInverse_of_finiteDimensional_codomain [CompleteSpace 𝕜]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [T2Space F] [FiniteDimensional 𝕜 F] (T : E →L[𝕜] F) : T.HasGeneralizedInverse := by
  -- An algebraic pseudo-inverse is continuous, since its domain `F` is finite-dimensional.
  obtain ⟨S, hS⟩ := (T : E →ₗ[𝕜] F).exists_comp_comp_eq_self
  refine ⟨LinearMap.toContinuousLinearMap S, ext fun x ↦ ?_⟩
  simpa using LinearMap.congr_fun hS x

end ContinuousLinearMap
