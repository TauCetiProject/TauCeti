/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# The orthogonal Fredholm package of a Fredholm operator between Hilbert spaces

A Fredholm operator `T : E → F` between Hilbert spaces has a canonical Fredholm package: Mathlib's
`ContinuousLinearMap.IsFredholm.fredholmPackage` for the orthogonal decompositions
`E = (ker T)ᗮ ⊕ ker T` and `F = range T ⊕ (range T)ᗮ`, in which `T` is the isomorphism
`(ker T)ᗮ ≃ range T` it induces (`ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage`). Its
finite-dimensional codomain summand is `(range T)ᗮ = ker T†`, and the projections of its
decompositions are the orthogonal projections. Operators near `T` are then put in triangular
normal form relative to `ker T` and `ker T†` (see
`TauCeti/Analysis/Fredholm/NormalForm/Triangular.lean`).

## Main definitions

* `ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage`: the Fredholm package of a Fredholm
  operator between Hilbert spaces given by orthogonal complements.

## Main results

* `ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage_decCodom_X₀_eq_ker_adjoint`: the
  finite-dimensional codomain summand is the kernel of the adjoint.
* `ContinuousLinearMap.IsFredholm.coe_orthogonalFredholmPackage_decDom_proj_apply`,
  `ContinuousLinearMap.IsFredholm.coe_orthogonalFredholmPackage_decCodom_proj_apply` and their
  `projectionOntoL` siblings: the projections of the package are the orthogonal projections.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators. I*, Ann. of Math. 87 (1968),
  484–530, §1.
* D. S. Freed, *The Atiyah–Singer index theorem*, Bull. Amer. Math. Soc. 58 (2021), 517–566, §3.
-/

public section

open Submodule

namespace ContinuousLinearMap.IsFredholm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] {T : E →L[𝕜] F}

/-- The **orthogonal Fredholm package** of a Fredholm operator `T` between Hilbert spaces: Mathlib's
`ContinuousLinearMap.IsFredholm.fredholmPackage` for the decompositions `E = (ker T)ᗮ ⊕ ker T` and
`F = range T ⊕ (range T)ᗮ`, in which `T` is the isomorphism `(ker T)ᗮ ≃ range T` it induces. -/
noncomputable def orthogonalFredholmPackage (hT : T.IsFredholm) : T.FredholmPackage :=
  have : CompleteSpace (T : E →ₗ[𝕜] F).range := hT.isClosed_range.completeSpace_coe
  hT.fredholmPackage (T : E →ₗ[𝕜] F).ker.isTopCompl_orthogonal
    (T : E →ₗ[𝕜] F).range.isTopCompl_orthogonal

variable (hT : T.IsFredholm)

@[simp]
theorem orthogonalFredholmPackage_decDom_X₀ :
    hT.orthogonalFredholmPackage.decDom.X₀ = (T : E →ₗ[𝕜] F).ker :=
  (rfl)

@[simp]
theorem orthogonalFredholmPackage_decDom_X₁ :
    hT.orthogonalFredholmPackage.decDom.X₁ = (T : E →ₗ[𝕜] F).kerᗮ :=
  (rfl)

@[simp]
theorem orthogonalFredholmPackage_decCodom_X₁ :
    hT.orthogonalFredholmPackage.decCodom.X₁ = (T : E →ₗ[𝕜] F).range :=
  (rfl)

@[simp]
theorem orthogonalFredholmPackage_decCodom_X₀ :
    hT.orthogonalFredholmPackage.decCodom.X₀ = (T : E →ₗ[𝕜] F).rangeᗮ :=
  (rfl)

/-- The finite-dimensional codomain summand of the orthogonal package is the kernel of the adjoint
`T†`. -/
theorem orthogonalFredholmPackage_decCodom_X₀_eq_ker_adjoint :
    hT.orthogonalFredholmPackage.decCodom.X₀ = (adjoint T : F →ₗ[𝕜] E).ker := by
  rw [orthogonalFredholmPackage_decCodom_X₀, orthogonal_range]

/-- The isomorphism `(ker T)ᗮ ≃ range T` of the orthogonal package acts by `T`. -/
@[simp]
theorem coe_orthogonalFredholmPackage_equiv_apply
    (x : hT.orthogonalFredholmPackage.decDom.X₁) :
    (hT.orthogonalFredholmPackage.equiv x : F) = T x := by
  have h := DFunLike.congr_fun hT.orthogonalFredholmPackage.eq_equiv (x : E)
  simp only [coe_comp, Function.comp_apply, coe_subtypeL, Submodule.coe_subtype,
    FredholmDecomposition.proj, projectionOntoL_apply_left] at h
  exact h.symm

/-- The domain projection of the orthogonal package is the orthogonal projection onto
`(ker T)ᗮ`. -/
theorem coe_orthogonalFredholmPackage_decDom_proj_apply (x : E) :
    (hT.orthogonalFredholmPackage.decDom.proj x : E) = (T : E →ₗ[𝕜] F).kerᗮ.starProjection x := by
  have hdec := hT.orthogonalFredholmPackage.decDom.isTopCompl
  exact (eq_starProjection_of_mem_orthogonal' (K := (T : E →ₗ[𝕜] F).kerᗮ)
    (hT.orthogonalFredholmPackage.decDom.proj x).property
    ((T : E →ₗ[𝕜] F).ker.le_orthogonal_orthogonal
      ((T : E →ₗ[𝕜] F).ker.projectionOntoL (T : E →ₗ[𝕜] F).kerᗮ hdec.symm x).property)
    (projection_add_projection_eq_self hdec.isCompl x).symm).symm

/-- The projection of the orthogonal package onto its finite-dimensional domain summand `ker T`
is the orthogonal projection onto `ker T`. -/
theorem coe_orthogonalFredholmPackage_decDom_projectionOntoL_apply (x : E) :
    (hT.orthogonalFredholmPackage.decDom.X₀.projectionOntoL
        hT.orthogonalFredholmPackage.decDom.X₁
        hT.orthogonalFredholmPackage.decDom.isTopCompl.symm x : E) =
      (T : E →ₗ[𝕜] F).ker.starProjection x := by
  have hdec := hT.orthogonalFredholmPackage.decDom.isTopCompl
  exact (eq_starProjection_of_mem_orthogonal' (K := (T : E →ₗ[𝕜] F).ker)
    ((T : E →ₗ[𝕜] F).ker.projectionOntoL (T : E →ₗ[𝕜] F).kerᗮ hdec.symm x).property
    (hT.orthogonalFredholmPackage.decDom.proj x).property
    ((add_comm _ _).trans (projection_add_projection_eq_self hdec.isCompl x)).symm).symm

/-- The codomain projection of the orthogonal package is the orthogonal projection onto the range
of `T`. -/
theorem coe_orthogonalFredholmPackage_decCodom_proj_apply
    [(T : E →ₗ[𝕜] F).range.HasOrthogonalProjection] (y : F) :
    (hT.orthogonalFredholmPackage.decCodom.proj y : F) =
      (T : E →ₗ[𝕜] F).range.starProjection y := by
  have hdec := hT.orthogonalFredholmPackage.decCodom.isTopCompl
  exact (eq_starProjection_of_mem_orthogonal' (K := (T : E →ₗ[𝕜] F).range)
    (hT.orthogonalFredholmPackage.decCodom.proj y).property
    ((T : E →ₗ[𝕜] F).rangeᗮ.projectionOntoL (T : E →ₗ[𝕜] F).range hdec.symm y).property
    (projection_add_projection_eq_self hdec.isCompl y).symm).symm

/-- The projection of the orthogonal package onto its finite-dimensional codomain summand
`(range T)ᗮ = ker T†` is the orthogonal projection onto `(range T)ᗮ`. -/
theorem coe_orthogonalFredholmPackage_decCodom_projectionOntoL_apply
    [(T : E →ₗ[𝕜] F).range.HasOrthogonalProjection] (y : F) :
    (hT.orthogonalFredholmPackage.decCodom.X₀.projectionOntoL
        hT.orthogonalFredholmPackage.decCodom.X₁
        hT.orthogonalFredholmPackage.decCodom.isTopCompl.symm y : F) =
      (T : E →ₗ[𝕜] F).rangeᗮ.starProjection y := by
  have hdec := hT.orthogonalFredholmPackage.decCodom.isTopCompl
  exact (eq_starProjection_of_mem_orthogonal' (K := (T : E →ₗ[𝕜] F).rangeᗮ)
    ((T : E →ₗ[𝕜] F).rangeᗮ.projectionOntoL (T : E →ₗ[𝕜] F).range hdec.symm y).property
    ((T : E →ₗ[𝕜] F).range.le_orthogonal_orthogonal
      (hT.orthogonalFredholmPackage.decCodom.proj y).property)
    ((add_comm _ _).trans (projection_add_projection_eq_self hdec.isCompl y)).symm).symm

end ContinuousLinearMap.IsFredholm
