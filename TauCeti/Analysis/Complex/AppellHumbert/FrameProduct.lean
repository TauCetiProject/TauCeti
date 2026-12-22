/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.RiemannRelation
public import TauCeti.Analysis.Complex.AppellHumbert.StarDotProduct
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Theta products along a tight frame

Let the rows `r i` of a matrix `A : Matrix ι n ℂ` form a scaled tight frame with weights `m i`:
`c • (Aᴴ * diagonal m * A) = 1`. Then the standard Hermitian form `u* z` on `ℂⁿ` is the sum of the
pull-backs along the rows of the one-variable forms `c * m i * (conj x * y)`. So the rows are a
Riemann tuple, and a product of one-variable theta functions of degrees `m i` along the rows is a
theta function for the standard form. When both sides use canonical semicharacters, defined by a
common scalar endomorphism, the semicharacters match automatically.

## Main results

* `TauCeti.IsRiemannTuple.of_smul_conjTranspose_mul_diagonal_mul_eq_one`: the rows of a scaled
  tight frame are a Riemann tuple from the forms of degree `m i` to the standard form `u* z`.
* `TauCeti.AppellHumbertData.prod_mulVec_mem_thetaSpace_of_tightFrame`: theta products along a
  scaled tight frame, through
  `TauCeti.IsRiemannTuple.prod_mem_thetaSpace_of_semichar_eq_circleExp`.

The weighted frame identity is
`Matrix.star_dotProduct_eq_sum_of_smul_conjTranspose_mul_diagonal_mul_eq_one`. It and the product
statement correspond to
`New.Parameters.sum_pullForm_resolutionLinearForm_apply` and
`New.Parameters.normalizedShift_prod_comp_of_mem_lattice` in [lsernau/grh-lean][tight-frames]
(Apache 2.0, Copyright 2026 Anthropic, PBC). Adapted from TauCetiProject/TauCeti#50680 by
sqrt-of-2.

[tight-frames]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Vacuum/TightFrames.lean
-/

public section

open Complex Finset Matrix
open scoped Real ComplexConjugate

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {K : Type*} [Fintype K]

/-- **The rows of a scaled tight frame are a Riemann tuple.** If `c • (Aᴴ * diagonal m * A) = 1`
and the one-variable form is `c * (conj x * y)`, then the rows of `A` are a Riemann tuple, with zero
vectors, from the forms of the degree-`m i` data `m i • E` to the standard form `u* z`. -/
theorem IsRiemannTuple.of_smul_conjTranspose_mul_diagonal_mul_eq_one {ι n : Type*} [Fintype ι]
    [Fintype n] [DecidableEq ι] [DecidableEq n] {M : Submodule ℤ ℂ} (E : AppellHumbertData M)
    {A : Matrix ι n ℂ} {m : ι → ℕ} {c : ℂ} (hA : c • (Aᴴ * diagonal (fun i ↦ (m i : ℂ)) * A) = 1)
    (hE : ∀ x y, E.form x y = c * (conj x * y)) :
    IsRiemannTuple (fun i ↦ (m i • E).form) (Fock.starDotProductForm n)
      (fun i ↦ (ContinuousLinearMap.proj i).comp (Matrix.mulVecCLM A)) 0 := by
  refine ⟨fun x y ↦ ?_, fun _ ↦ by simp⟩
  simp only [AppellHumbertData.form_nsmul, _root_.smul_apply, hE, Fock.starDotProductForm_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, Matrix.mulVecCLM_apply,
    ContinuousLinearMap.proj_apply,
    star_dotProduct_eq_sum_of_smul_conjTranspose_mul_diagonal_mul_eq_one hA x y]
  exact sum_congr rfl fun i _ ↦ by rw [nsmul_eq_mul, Complex.star_def]; ring

namespace AppellHumbertData

/-- **Theta products along a scaled tight frame.** Pull back one-variable theta functions of
degrees `m i` along the rows of `A`, where `c • (Aᴴ * diagonal m * A) = 1` and the one-variable
form is `c * (conj x * y)`. If the rows carry the periods into the one-variable period subgroup,
and both sides use the canonical semicharacters for multiplication by `a`, the product is a theta
function for the standard form `u* z`. -/
theorem prod_mulVec_mem_thetaSpace_of_tightFrame {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq ι] [DecidableEq n] {L : Submodule ℤ (n → ℂ)} {M : Submodule ℤ ℂ}
    (D : AppellHumbertData L) (E : AppellHumbertData M) (A : Matrix ι n ℂ)
    (m : ι → ℕ) (c a : ℂ) {f : ι → ℂ → ℂ} (hf : ∀ i, f i ∈ (m i • E).thetaSpace)
    (hL : ∀ i, ∀ l ∈ L, (A *ᵥ l) i ∈ M)
    (hA : c • (Aᴴ * diagonal (fun i ↦ (m i : ℂ)) * A) = 1)
    (hD : D.form = Fock.starDotProductForm n)
    (hE : ∀ x y, E.form x y = c * (conj x * y))
    (hχD : ∀ l : L, D.semichar l = Circle.exp (π * D.riemannForm l (a • (l : n → ℂ))))
    (hχE : ∀ l : M, E.semichar l = Circle.exp (π * E.riemannForm l (a * (l : ℂ)))) :
    (fun z ↦ ∏ i, f i ((A *ᵥ z) i)) ∈ D.thetaSpace := by
  -- The rows of `A` as continuous linear functionals.
  let r (i : ι) : (n → ℂ) →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp A.mulVecCLM
  have htuple : IsRiemannTuple (fun i ↦ (m i • E).form) D.form r 0 := by
    rw [hD]
    exact .of_smul_conjTranspose_mul_diagonal_mul_eq_one E hA hE
  have h := htuple.prod_mem_thetaSpace_of_semichar_eq_circleExp
    (fun i l hl ↦ by simpa [r] using hL i l hl)
    (a • ContinuousLinearMap.id ℂ _) (fun _ ↦ a • ContinuousLinearMap.id ℂ _)
    (fun i l _ ↦ by simp) (by simpa using hχD) (fun i l ↦ ?_) hf
  · simpa [r] using h
  · rw [semichar_nsmul, Pi.pow_apply, hχE, ← Circle.exp_nsmul]
    simp [smul_eq_mul, nsmul_eq_mul, mul_left_comm, r]

end AppellHumbertData

end TauCeti
