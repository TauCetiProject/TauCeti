/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RelativeEigenvalues.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.HermitianForm

/-!
# The trace of a real (1,1)-form relative to a Hermitian inner product

Let `E` be a finite-dimensional complex inner product space, whose inner product `h` plays the
role of a Hermitian metric, and let `α` be a real two-form on `E` of type (1,1), that is,
invariant under multiplication by `i`. Its Hermitian form `H_α(u, v) = α(u, i v) + i·α(u, v)`
(`ContinuousAlternatingMap.hermitianSesqForm`) is Hermitian, and its relative eigenvalue vector
`λ[α] = λ[H_α]` (`LinearMap.IsSymm.relEigenvalues`) is defined. This file proves

`Σ_j λ_j[α] = Σ_k α(u_k, i u_k)`

for every `h`-orthonormal basis `u`: the sum of the eigenvalues of `α` relative to `h` is the trace
`tr_ω α`, computed on the real frame `(u_k, i u_k)`. The right side is the sum that the
wedge-product form of the trace identity, `n·α ∧ ω^{n−1} = (tr_ω α)·ω^n`, produces on such a
frame. Since `α ↦ H_α` is real linear on (1,1)-forms, the relative eigenvalues of a combination
`a α + b β` are the eigenvalues of the operator `a A_α + b A_β`.

## Main results

* `ContinuousAlternatingMap.sum_relEigenvalues_hermitianSesqForm`: `Σ_j λ_j[α] = Σ_k α(b_k, i b_k)`
  for an orthonormal basis `b` of `E`.
* `ContinuousAlternatingMap.sum_relEigenvalues_hermitianSesqForm_of_orthonormal`: the same for an
  orthonormal family `u` indexed by `Fin n`, `n = dim E`.
* `ContinuousAlternatingMap.apply_relEigenvectorBasis_eq_zero`,
  `ContinuousAlternatingMap.apply_relEigenvectorBasis_I_smul`: on the eigenbasis `u` of `H_α`,
  `α(uᵢ, uⱼ) = 0` and `α(uᵢ, i uⱼ) = λᵢ[α] δᵢⱼ`, so `α` is diagonal on the real frame `(uᵢ, i uᵢ)`.
* `ContinuousAlternatingMap.relEigenvalues_hermitianSesqForm_nonneg`: a positive (1,1)-form,
  `α(u, i u) ≥ 0`, has nonnegative eigenvalues.
* `ContinuousAlternatingMap.apply_relEigenvectorBasis_ofComplexModule`: the same diagonal values
  with the complex structure `TauCeti.AlmostComplexStructure.ofComplexModule E` in place of `i`.
* `TauCeti.AlmostComplexStructure.relEigenvalues_smul_add_smul`: `λ[a α + b β]` are the
  eigenvalues of `a A_α + b A_β`.

## References

* G. Székelyhidi, *Fully non-linear elliptic equations on compact Hermitian manifolds*,
  J. Differential Geom. 109 (2018), Section 2.
-/

public section

open Complex Module

namespace ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {α : E [⋀^Fin 2]→L[ℝ] ℝ} (hα : ∀ u v : E, α ![I • u, I • v] = α ![u, v]) {n : ℕ}

include hα

/-- **The trace of a (1,1)-form.** For a real two-form `α` of type (1,1) on a finite-dimensional
complex inner product space, the eigenvalues of `H_α` relative to the inner product sum to
`Σ_k α(b_k, i b_k)` for any orthonormal basis `b`. -/
theorem sum_relEigenvalues_hermitianSesqForm {ι : Type*} [Fintype ι] (hn : finrank ℂ E = n)
    (b : OrthonormalBasis ι ℂ E) :
    ∑ j, (isSymm_hermitianSesqForm hα).relEigenvalues hn j = ∑ k, α ![b k, I • b k] := by
  rw [LinearMap.IsSymm.sum_relEigenvalues_eq_sum_re_apply _ hn b]
  simp [re_hermitianForm]

/-- **The trace of a (1,1)-form on an orthonormal frame.** For a real two-form `α` of type (1,1)
on a complex inner product space of dimension `n` and an orthonormal family `u` of `n` vectors,
`Σ_j λ_j[α] = Σ_k α(u_k, i u_k)`. -/
theorem sum_relEigenvalues_hermitianSesqForm_of_orthonormal (hn : finrank ℂ E = n)
    {u : Fin n → E} (hu : Orthonormal ℂ u) :
    ∑ j, (isSymm_hermitianSesqForm hα).relEigenvalues hn j = ∑ k, α ![u k, I • u k] := by
  rw [sum_relEigenvalues_hermitianSesqForm hα hn
    (OrthonormalBasis.mk hu (hu.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp [hn])).ge)]
  simp

/-- **A (1,1)-form vanishes on its eigenbasis.** On the orthonormal eigenbasis `u` of `H_α`
relative to the inner product, `α(uᵢ, uⱼ) = Im H_α(uᵢ, uⱼ) = 0`. -/
theorem apply_relEigenvectorBasis_eq_zero (hn : finrank ℂ E = n) (i j : Fin n) :
    α ![(isSymm_hermitianSesqForm hα).relEigenvectorBasis hn i,
      (isSymm_hermitianSesqForm hα).relEigenvectorBasis hn j] = 0 := by
  have h := congrArg Complex.im ((isSymm_hermitianSesqForm hα).apply_relEigenvectorBasis hn i j)
  simpa [hermitianSesqForm_apply, im_hermitianForm, apply_ite] using h

/-- **A (1,1)-form is diagonal on its eigenbasis.** On the orthonormal eigenbasis `u` of `H_α`
relative to the inner product, `α(uᵢ, i uⱼ) = Re H_α(uᵢ, uⱼ) = λᵢ[α] δᵢⱼ`. -/
theorem apply_relEigenvectorBasis_I_smul (hn : finrank ℂ E = n) (i j : Fin n) :
    α ![(isSymm_hermitianSesqForm hα).relEigenvectorBasis hn i,
      I • (isSymm_hermitianSesqForm hα).relEigenvectorBasis hn j] =
      if i = j then (isSymm_hermitianSesqForm hα).relEigenvalues hn i else 0 := by
  have h := congrArg Complex.re ((isSymm_hermitianSesqForm hα).apply_relEigenvectorBasis hn i j)
  simpa [hermitianSesqForm_apply, re_hermitianForm, apply_ite] using h

/-- **A positive (1,1)-form has nonnegative eigenvalues.** If `α(u, i u) ≥ 0` for every `u`, the
eigenvalues of `H_α` relative to the inner product are nonnegative: `λⱼ[α] = α(uⱼ, i uⱼ)` on the
eigenbasis `u`. -/
theorem relEigenvalues_hermitianSesqForm_nonneg (hn : finrank ℂ E = n)
    (hpos : ∀ u : E, 0 ≤ α ![u, I • u]) (j : Fin n) :
    0 ≤ (isSymm_hermitianSesqForm hα).relEigenvalues hn j := by
  have h := apply_relEigenvectorBasis_I_smul hα hn j j
  simp only [↓reduceIte] at h
  exact h ▸ hpos _

/-- **A (1,1)-form is diagonal on its eigenbasis**, with the complex structure
`J = TauCeti.AlmostComplexStructure.ofComplexModule E` of multiplication by `i`: on the
orthonormal eigenbasis `u` of `H_α`, `α(uᵢ, J uⱼ) = λᵢ[α] δᵢⱼ`. -/
theorem apply_relEigenvectorBasis_ofComplexModule (hn : finrank ℂ E = n) (i j : Fin n) :
    α ![(isSymm_hermitianSesqForm hα).relEigenvectorBasis hn i,
      TauCeti.AlmostComplexStructure.ofComplexModule E
        ((isSymm_hermitianSesqForm hα).relEigenvectorBasis hn j)] =
      if i = j then (isSymm_hermitianSesqForm hα).relEigenvalues hn i else 0 := by
  simpa using apply_relEigenvectorBasis_I_smul hα hn i j

end ContinuousAlternatingMap

namespace TauCeti.AlmostComplexStructure

open ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **The relative eigenvalues of a combination of (1,1)-forms.** For real (1,1)-forms `α`, `β`
and real `a`, `b`, the relative eigenvalues `λ[a α + b β]` are the eigenvalues of `a A_α + b A_β`,
where `A_γ` is the symmetric operator of the Hermitian form `H_γ`. -/
theorem relEigenvalues_smul_add_smul {n : ℕ} (hn : finrank ℂ E = n) (α β : realOneOneForms E)
    (a b : ℝ) :
    (isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul (a • α + b • β))).relEigenvalues hn =
      (((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul α)).isSymmetric_toSesqForm_symm
          |>.smul (RCLike.conj_ofReal a)).add
        ((isSymm_hermitianSesqForm (realOneOneForms_apply_I_smul β)).isSymmetric_toSesqForm_symm
          |>.smul (RCLike.conj_ofReal b))).eigenvalues hn := by
  rw [LinearMap.IsSymm.relEigenvalues_def]
  congr 1
  rw [hermitianSesqForm_add, hermitianSesqForm_smul, hermitianSesqForm_smul, map_add, map_smul,
    map_smul]
  -- `IsSymmetric.smul` scales by `algebraMap ℝ ℂ a`; `map_smul` produces the coercion `(a : ℂ)`.
  simp only [Complex.coe_smul, Complex.coe_algebraMap]

end TauCeti.AlmostComplexStructure
