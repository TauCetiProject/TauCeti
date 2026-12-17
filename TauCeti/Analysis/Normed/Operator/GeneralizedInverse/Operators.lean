/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Normed.Module.ContinuousInverse
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.GeneralizedInverse
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

/-!
# Operators with a generalized inverse

A generalized inverse of a continuous linear map `T : E →L[𝕜] F` is a continuous linear map
`S : F →L[𝕜] E` with `T ∘L S ∘L T = T` (`ContinuousLinearMap.HasGeneralizedInverse`). This file
shows that Fredholm operators and operators of finite rank have one.

## Main results

* `ContinuousLinearMap.FredholmPackage.comp_quasiInverse_comp`: the quasi-inverse
  `ContinuousLinearMap.FredholmPackage.quasiInverse` of a Fredholm package of `T` is a generalized
  inverse of `T`. Mathlib's `ContinuousLinearMap.FredholmPackage.isQuasiInverse` only says that it
  inverts `T` up to maps of finite rank.
* `ContinuousLinearMap.FredholmPackage.hasGeneralizedInverse`,
  `ContinuousLinearMap.IsFredholm.hasGeneralizedInverse`: a Fredholm operator between topological
  vector spaces over a complete nontrivially normed field has a generalized inverse.
* `ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_range`: over `ℝ` or `ℂ`, a
  continuous linear map of finite rank into a Hausdorff locally convex space has a generalized
  inverse. This is `ContinuousLinearMap.exists_comp_comp_eq_self`, stated with the predicate.
* `ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_domain`: the same for a map out
  of a finite-dimensional space.
* `ContinuousLinearMap.hasGeneralizedInverse_of_finiteDimensional_codomain`: over any complete
  nontrivially normed field, a continuous linear map into a finite-dimensional Hausdorff
  topological vector space has a generalized inverse. Neither `ℝ` or `ℂ` nor local convexity is
  needed here.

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

/-- The quasi-inverse `decDom.X₁.subtypeL ∘L equiv.symm ∘L decCodom.proj` of a Fredholm package
of `T` is a generalized inverse of `T`. -/
theorem comp_quasiInverse_comp (pkg : FredholmPackage T) : T ∘L pkg.quasiInverse ∘L T = T := by
  have hT (x : E) : T x = pkg.equiv (pkg.decDom.proj x) := by
    simpa using DFunLike.congr_fun pkg.eq_equiv x
  ext x
  simp only [quasiInverse, comp_apply, hT, Submodule.subtypeL_apply,
    Submodule.projectionOntoL_apply_left, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

/-- An operator with a Fredholm package has a generalized inverse, the quasi-inverse of the
package. -/
theorem hasGeneralizedInverse (pkg : FredholmPackage T) : T.HasGeneralizedInverse :=
  ⟨pkg.quasiInverse, pkg.comp_quasiInverse_comp⟩

end FredholmPackage

/-- A Fredholm operator between topological vector spaces over a complete nontrivially normed
field has a generalized inverse. -/
theorem IsFredholm.hasGeneralizedInverse [CompleteSpace 𝕜] [IsTopologicalAddGroup E]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] {T : E →L[𝕜] F} (hT : T.IsFredholm) :
    T.HasGeneralizedInverse :=
  let ⟨pkg⟩ := hT.nonempty_fredholmPackage
  pkg.hasGeneralizedInverse

end Fredholm

section FiniteRank

variable [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- Over `ℝ` or `ℂ`, a continuous linear map of finite rank from a topological vector space into a
Hausdorff locally convex space has a generalized inverse. -/
theorem hasGeneralizedInverse_of_finiteDimensional_range [IsRCLikeNormedField 𝕜] [T2Space F]
    [PolynormableSpace 𝕜 F] (T : E →L[𝕜] F) [FiniteDimensional 𝕜 T.range] :
    T.HasGeneralizedInverse :=
  T.exists_comp_comp_eq_self

/-- Over `ℝ` or `ℂ`, a continuous linear map out of a finite-dimensional topological vector space
into a Hausdorff locally convex space has a generalized inverse. -/
theorem hasGeneralizedInverse_of_finiteDimensional_domain [IsRCLikeNormedField 𝕜] [T2Space F]
    [PolynormableSpace 𝕜 F] [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    T.HasGeneralizedInverse :=
  T.hasGeneralizedInverse_of_finiteDimensional_range

/-- Over a complete nontrivially normed field, a continuous linear map from a topological vector
space into a finite-dimensional Hausdorff topological vector space has a generalized inverse. -/
theorem hasGeneralizedInverse_of_finiteDimensional_codomain [CompleteSpace 𝕜]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]
    (T : E →L[𝕜] F) : T.HasGeneralizedInverse := by
  -- An algebraic pseudo-inverse is continuous, since its domain `F` is finite-dimensional.
  obtain ⟨S, hS⟩ := (T : E →ₗ[𝕜] F).exists_comp_comp_eq_self
  refine ⟨LinearMap.toContinuousLinearMap S, ext fun x ↦ ?_⟩
  simpa using LinearMap.congr_fun hS x

end FiniteRank

end ContinuousLinearMap
