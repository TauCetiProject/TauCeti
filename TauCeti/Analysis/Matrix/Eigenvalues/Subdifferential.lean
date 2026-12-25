/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Convex.SupportFunction
public import TauCeti.Analysis.Matrix.SelfAdjoint
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Subdifferential.SupportFunction
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.Eigenvalues.Variational
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.Matrix.DotProduct

/-!
# The subdifferential of the largest eigenvalue

Let `𝕜` be `ℝ` or `ℂ`, let `n` be a nonempty finite type, and let `λ_max X = ⨆ i, λᵢ X` be the
largest eigenvalue of a Hermitian matrix `X : Matrix n n 𝕜`. The Hermitian matrices form a real
Hilbert space for the Frobenius inner product `⟪P, X⟫ = re tr (X P)`, on which `λ_max` is the
support function of the set of rank-one projections `v v*` with `v* v = 1`. Its subdifferential at
`A` is the convex hull of the projections `v v*` onto the lines spanned by unit eigenvectors `v` of
`A` for the eigenvalue `λ_max A`. For `𝕜 = ℝ` these are the real symmetric matrices, and
`v v* = v vᵀ`.

The index type must be nonempty: on the zero space of `0 × 0` matrices the subdifferential of any
real-valued function is a point, while there are no unit vectors.

## Main results

* `Matrix.supportFunction_vecMulVec_self_star`: the largest eigenvalue is the support function of
  the set of matrices `v v*` with `v* v = 1`.
* `Matrix.subdifferential_iSup_eigenvalues`: the subdifferential of the largest eigenvalue.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms I*,
  Grundlehren der mathematischen Wissenschaften 305, Springer 1993, Chapter VI.
* A. S. Lewis, *Convex analysis on the Hermitian matrices*, SIAM J. Optim. 6 (1996), 164–177.
-/

public section

open TauCeti
open scoped ComplexOrder Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

local notation "Hermitian" => selfAdjoint.submodule ℝ (Matrix n n 𝕜)

/-- The real Frobenius inner product of `v v*` with a Hermitian matrix `X` is `re (v* X v)`. -/
theorem inner_eq_re_star_dotProduct_mulVec_of_coe_eq_vecMulVec {P : Hermitian} {v : n → 𝕜}
    (hP : (P : Matrix n n 𝕜) = vecMulVec v (star v)) (X : Hermitian) :
    ⟪P, X⟫ = RCLike.re (star v ⬝ᵥ (X : Matrix n n 𝕜) *ᵥ v) := by
  rw [selfAdjoint.inner_eq_rclike_re_trace_mul, hP, trace_mul_comm,
    dotProduct_mulVec_eq_trace_vecMulVec_mul]

/-- The matrices `v v*` with `v* v = 1` form a compact set of Hermitian matrices. -/
theorem isCompact_setOf_coe_eq_vecMulVec_self_star :
    IsCompact {P : Hermitian | ∃ v : n → 𝕜, star v ⬝ᵥ v = 1 ∧
      (P : Matrix n n 𝕜) = vecMulVec v (star v)} := by
  let φ (w : EuclideanSpace 𝕜 n) : Hermitian :=
    ⟨vecMulVec w.ofLp (star w.ofLp),
      (posSemidef_vecMulVec_self_star w.ofLp).isHermitian.isSelfAdjoint⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    have hw : Continuous fun w : EuclideanSpace 𝕜 n ↦ w.ofLp := PiLp.continuous_ofLp 2 _
    exact hw.matrix_vecMulVec hw.star
  have hnorm (w : EuclideanSpace 𝕜 n) : star w.ofLp ⬝ᵥ w.ofLp = 1 ↔ ‖w‖ = 1 := by
    rw [EuclideanSpace.star_dotProduct_self_eq_norm_sq]
    norm_cast
    exact pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero
  convert (isCompact_sphere (0 : EuclideanSpace 𝕜 n) 1).image hφ using 1
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨v, hv, hP⟩
    exact ⟨WithLp.toLp 2 v, (hnorm _).1 hv, Subtype.ext hP.symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.ofLp, (hnorm w).2 hw, rfl⟩

variable [DecidableEq n] [Nonempty n]

/-- **The largest eigenvalue as a support function.** For the Frobenius inner product on Hermitian
matrices, the largest eigenvalue is the support function of the set of matrices `v v*` with
`v* v = 1`. -/
theorem supportFunction_vecMulVec_self_star (X : Hermitian) :
    supportFunction (innerₗ Hermitian) {P : Hermitian | ∃ v : n → 𝕜, star v ⬝ᵥ v = 1 ∧
      (P : Matrix n n 𝕜) = vecMulVec v (star v)} X =
        ((⨆ i, X.property.isHermitian.eigenvalues i : ℝ) : EReal) := by
  obtain ⟨⟨v, hv, hmax⟩, hle⟩ := X.property.isHermitian.isGreatest_re_star_dotProduct_mulVec
  refine le_antisymm ((supportFunction_le_iff _).2 ?_) ?_
  · rintro P ⟨w, hw, hP⟩
    rw [innerₗ_apply_apply, inner_eq_re_star_dotProduct_mulVec_of_coe_eq_vecMulVec hP]
    exact EReal.coe_le_coe (hle ⟨w, hw, rfl⟩)
  · let P : Hermitian :=
      ⟨vecMulVec v (star v), (posSemidef_vecMulVec_self_star v).isHermitian.isSelfAdjoint⟩
    rw [hmax, ← inner_eq_re_star_dotProduct_mulVec_of_coe_eq_vecMulVec (P := P) rfl]
    have hP : P ∈ {P : Hermitian | ∃ v : n → 𝕜, star v ⬝ᵥ v = 1 ∧
        (P : Matrix n n 𝕜) = vecMulVec v (star v)} := ⟨v, hv, rfl⟩
    exact le_supportFunction (innerₗ Hermitian) hP X

/-- **The subdifferential of the largest eigenvalue.** For the Frobenius inner product on Hermitian
matrices, the subdifferential of the largest eigenvalue at `A` is the convex hull of the matrices
`v v*` over the vectors `v` with `v* v = 1` that are eigenvectors of `A` for its largest
eigenvalue. -/
theorem subdifferential_iSup_eigenvalues (A : Hermitian) :
    subdifferential (innerₗ Hermitian)
        (fun X ↦ ((⨆ i, X.property.isHermitian.eigenvalues i : ℝ) : EReal)) A =
      convexHull ℝ {P : Hermitian | ∃ v : n → 𝕜, star v ⬝ᵥ v = 1 ∧
        (A : Matrix n n 𝕜) *ᵥ v = (⨆ i, A.property.isHermitian.eigenvalues i) • v ∧
        (P : Matrix n n 𝕜) = vecMulVec v (star v)} := by
  have hA := A.property.isHermitian
  have hRay (y : n → 𝕜) : RCLike.re (star y ⬝ᵥ (A : Matrix n n 𝕜) *ᵥ y) ≤
      (⨆ i, hA.eigenvalues i) * RCLike.re (star y ⬝ᵥ y) := by
    rw [hA.iSup_eigenvalues_eq_eigenvalues₀]
    exact (hA.re_star_dotProduct_mulVec_mem_Icc y).2
  -- Equality in the Rayleigh bound at a unit vector characterizes the top eigenvectors.
  have heig (v : n → 𝕜) (hv : star v ⬝ᵥ v = 1) :
      RCLike.re (star v ⬝ᵥ (A : Matrix n n 𝕜) *ᵥ v) = ⨆ i, hA.eigenvalues i ↔
        (A : Matrix n n 𝕜) *ᵥ v = (⨆ i, hA.eigenvalues i) • v := by
    rw [← hA.re_star_dotProduct_mulVec_eq_mul_iff_of_forall_le hRay v, hv, RCLike.one_re, mul_one]
  simp_rw [← supportFunction_vecMulVec_self_star]
  rw [subdifferential_innerₗ_supportFunction_innerₗ_eq_convexHull
    isCompact_setOf_coe_eq_vecMulVec_self_star.convexHull.isClosed,
    supportFunction_vecMulVec_self_star]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq, innerₗ_apply_apply, EReal.coe_eq_coe_iff]
  constructor
  · rintro ⟨⟨v, hv, hP⟩, h⟩
    rw [inner_eq_re_star_dotProduct_mulVec_of_coe_eq_vecMulVec hP] at h
    exact ⟨v, hv, (heig v hv).1 h, hP⟩
  · rintro ⟨v, hv, hAv, hP⟩
    refine ⟨⟨v, hv, hP⟩, ?_⟩
    rw [inner_eq_re_star_dotProduct_mulVec_of_coe_eq_vecMulVec hP]
    exact (heig v hv).2 hAv

end Matrix
