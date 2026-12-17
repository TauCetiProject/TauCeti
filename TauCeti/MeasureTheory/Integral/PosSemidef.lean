/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Integrals of positive-semidefinite matrices

An entrywise integral of an almost everywhere positive-semidefinite family of real or complex
matrices is positive semidefinite: its quadratic form is the integral of the pointwise quadratic
forms.  This is how positive semidefiniteness passes from a pointwise identity to a matrix of
moments, such as the connection matrices of a homomorphism density.  If moreover the family is
positive definite on a set of positive measure, the entrywise integral is positive definite.

A basic example is the Gram matrix `[∫ φᵢ conj φⱼ dμ]` of square-integrable functions. For a
finite orthonormal family, the Gram matrices `[∫_B φᵢ conj φⱼ dμ]` over a set `B` and over its
complement add up to the identity, so the eigenvalues of the former lie in `[0, 1]`.

## Main results

* `TauCeti.sum_sum_mul_integral_nonneg` — nonnegativity of a finite matrix pairing passes to
  the entrywise integral.
* `TauCeti.dotProduct_mulVec_integral` — the bilinear form of an entrywise integral of matrices
  with integrable entries is the integral of the pointwise bilinear forms.
* `TauCeti.posSemidef_integral` — the entrywise integral of an a.e. positive-semidefinite family of
  matrices over an `RCLike` field with integrable entries is positive semidefinite.
* `TauCeti.posDef_integral` — if the family is moreover positive definite on a set of nonzero
  measure, the entrywise integral is positive definite.
* `TauCeti.isHermitian_integral_mul_star`, `TauCeti.posSemidef_integral_mul_star` — the matrix of
  pairwise integrals `∫ φᵢ conj φⱼ` is Hermitian, and positive semidefinite for square-integrable
  functions.
* `TauCeti.one_sub_setIntegral_mul_star` — for an orthonormal family, the Gram matrices over a
  set and over its complement add up to the identity.
* `TauCeti.eigenvalues_setIntegral_mul_star_mem_unitInterval` — for a finite orthonormal family,
  the eigenvalues of the Gram matrix over a set lie in `[0, 1]`.

## References

The statement of `TauCeti.sum_sum_mul_integral_nonneg` is that of
`New.Floors.sum_sum_mul_integral_nonneg` in the folder `grh` of
https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.

The strict-positivity argument is adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file
`NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean`, `posDef_integral_Ioi`.
-/

public section

namespace TauCeti

open Matrix MeasureTheory
open scoped ComplexOrder unitInterval

/-- **Nonnegativity of a matrix pairing passes to integrals.** For a finite matrix `R` over an
`RCLike` field and integrable functions `f a b`, if `∑ a b, R a b * f a b x` is nonnegative (a
nonnegative real) for almost every `x`, then so is `∑ a b, R a b * ∫ f a b`. -/
theorem sum_sum_mul_integral_nonneg {α ι κ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] [Fintype κ] [RCLike 𝕜] (R : Matrix ι κ 𝕜) {f : ι → κ → α → 𝕜}
    (hf : ∀ a b, Integrable (f a b) μ) (h : ∀ᵐ x ∂μ, 0 ≤ ∑ a, ∑ b, R a b * f a b x) :
    0 ≤ ∑ a, ∑ b, R a b * ∫ x, f a b x ∂μ := by
  -- the pairing commutes with the integral
  have hint : ∫ x, ∑ a, ∑ b, R a b * f a b x ∂μ = ∑ a, ∑ b, R a b * ∫ x, f a b x ∂μ := by
    rw [integral_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hf a b).const_mul (R a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hf a b).const_mul (R a b)]
    simp only [integral_const_mul]
  exact hint ▸ integral_nonneg_of_ae h

/-- The bilinear form `b ⬝ᵥ (M x *ᵥ c)` of a family of matrices with integrable entries is
integrable. -/
theorem integrable_dotProduct_mulVec {α ι κ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] [Fintype κ] [NormedRing 𝕜] {M : α → Matrix ι κ 𝕜}
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) (b : ι → 𝕜) (c : κ → 𝕜) :
    Integrable (fun x => b ⬝ᵥ (M x *ᵥ c)) μ := by
  simp only [dotProduct, Matrix.mulVec]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (hint i j).mul_const (c j)).const_mul _

/-- The bilinear form of an **entrywise integral of matrices** with integrable entries is the
integral of the pointwise bilinear forms. -/
theorem dotProduct_mulVec_integral {α ι κ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] [Fintype κ] [NormedRing 𝕜] [NormedSpace ℝ 𝕜] {M : α → Matrix ι κ 𝕜}
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) (b : ι → 𝕜) (c : κ → 𝕜) :
    b ⬝ᵥ ((Matrix.of fun i j => ∫ x, M x i j ∂μ) *ᵥ c) = ∫ x, b ⬝ᵥ (M x *ᵥ c) ∂μ := by
  let := NonUnitalNonAssocRing.isScalarTower_real 𝕜
  let := NonUnitalNonAssocRing.smulCommClass_real 𝕜
  have hrow (i) := integrable_finsetSum Finset.univ fun j _ => (hint i j).mul_const (c j)
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  rw [integral_finsetSum _ fun i _ => (hrow i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul_of_integrable (hrow i),
    integral_finsetSum _ fun j _ => (hint i j).mul_const (c j)]
  simp only [integral_mul_const_of_integrable (hint i _)]

-- Prove both positivity conclusions together so the finite-submatrix reduction below is shared.
private theorem integral_positivity_of_finite {α ι 𝕜 : Type*} [MeasurableSpace α]
    {μ : Measure α} [Finite ι] [RCLike 𝕜] {M : α → Matrix ι ι 𝕜}
    (hM : ∀ᵐ x ∂μ, (M x).PosSemidef) (hint : ∀ i j, Integrable (fun x => M x i j) μ) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosSemidef ∧
      (μ {x | (M x).PosDef} ≠ 0 → (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosDef) := by
  let := Fintype.ofFinite ι
  have hsemi : (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      rw [Matrix.of_apply, Matrix.of_apply, RCLike.star_def, ← integral_conj]
      exact integral_congr_ae (hM.mono fun x hx => hx.isHermitian.apply i j)
    · rw [dotProduct_mulVec_integral hint]
      exact integral_nonneg_of_ae (hM.mono fun x hx => hx.dotProduct_mulVec_nonneg c)
  refine ⟨hsemi, fun hpos => ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsemi.isHermitian fun c hc => ?_
  refine lt_of_le_of_ne (hsemi.dotProduct_mulVec_nonneg c) fun h => ?_
  have hg := integrable_dotProduct_mulVec hint (star c) c
  -- The real quadratic form is nonnegative, and positive where the matrix is definite.
  have hre : 0 < ∫ x, RCLike.re (star c ⬝ᵥ (M x *ᵥ c)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (hM.mono fun x hx => hx.re_dotProduct_nonneg c) hg.re]
    refine (pos_iff_ne_zero.mpr hpos).trans_le (measure_mono fun x hx => ?_)
    exact (hx.re_dotProduct_pos hc).ne'
  rw [integral_re hg, ← dotProduct_mulVec_integral hint, ← h, map_zero] at hre
  exact lt_irrefl 0 hre

-- This joint proof is internal; the two public conclusions below are the canonical API.
private theorem integral_positivity {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosSemidef ∧
      (μ {x | (M x).PosDef} ≠ 0 → (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosDef) := by
  -- Both properties can be tested on the same finite principal submatrices.
  suffices ∀ s : Finset ι,
      ((Matrix.of fun i j => ∫ x, M x i j ∂μ).submatrix (↑) (↑) : Matrix s s 𝕜).PosSemidef ∧
        (μ {x | (M x).PosDef} ≠ 0 →
          ((Matrix.of fun i j => ∫ x, M x i j ∂μ).submatrix (↑) (↑) : Matrix s s 𝕜).PosDef) by
    exact ⟨Matrix.posSemidef_iff_submatrix_finset.mpr fun s => (this s).1,
      fun hpos => Matrix.posDef_iff_submatrix_finset.mpr fun s => (this s).2 hpos⟩
  intro s
  -- Integration and submatrix restriction agree entrywise.
  have hsub :
      (Matrix.of fun i j => ∫ x, M x i j ∂μ).submatrix (fun i : s => (i : ι))
          (fun i : s => (i : ι)) =
        (Matrix.of fun i j => ∫ x, (M x).submatrix (↑) (↑) i j ∂μ : Matrix s s 𝕜) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply]
  rw [hsub]
  have hint' (i j : s) : Integrable (fun x => (M x).submatrix (↑) (↑) i j) μ := by
    simpa only [Matrix.submatrix_apply] using hint i j
  obtain ⟨hsemi, hdef⟩ := integral_positivity_of_finite
    (hM.mono fun x hx => hx.submatrix ((↑) : s → ι)) hint'
  refine ⟨hsemi, fun hpos => hdef ?_⟩
  exact ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos)
    (measure_mono fun x hx => hx.submatrix Subtype.coe_injective))

/-- The **entrywise integral of positive-semidefinite matrices** is positive semidefinite: if
`M x` is positive semidefinite for almost every `x` and every entry of `M` is integrable, then the
matrix of entrywise integrals is positive semidefinite. The index type may be infinite. -/
theorem posSemidef_integral {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosSemidef :=
  (integral_positivity hM hint).1

/-- The **entrywise integral of positive-definite matrices** is positive definite: if `M x` is
positive semidefinite for almost every `x`, positive definite for `x` in a set of nonzero measure,
and every entry of `M` is integrable, then the matrix of entrywise integrals is positive
definite. The index type may be infinite. -/
theorem posDef_integral {α ι 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {M : α → Matrix ι ι 𝕜} (hM : ∀ᵐ x ∂μ, (M x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => M x i j) μ) (hpos : μ {x | (M x).PosDef} ≠ 0) :
    (Matrix.of fun i j => ∫ x, M x i j ∂μ).PosDef :=
  (integral_positivity hM hint).2 hpos

section GramMatrix

variable {ι E 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace E] {μ : Measure E} {φ : ι → E → 𝕜}

/-- The matrix of pairwise integrals `∫ φᵢ conj φⱼ dμ` is Hermitian. No integrability is
needed, since the integral commutes with conjugation also when it vanishes by convention. -/
theorem isHermitian_integral_mul_star (μ : Measure E) (φ : ι → E → 𝕜) :
    (of fun i j ↦ ∫ x, φ i x * star (φ j x) ∂μ).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, of_apply]
  rw [RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- The matrix of pairwise integrals `∫ φᵢ conj φⱼ dμ` of square-integrable functions is positive
semidefinite, as the entrywise integral of the rank-one matrices `φ(x) φ(x)*`. -/
theorem posSemidef_integral_mul_star (hφ : ∀ i, MemLp (φ i) 2 μ) :
    (of fun i j ↦ ∫ x, φ i x * star (φ j x) ∂μ).PosSemidef :=
  posSemidef_integral (M := fun x ↦ vecMulVec (fun i ↦ φ i x) (star fun i ↦ φ i x))
    (Filter.Eventually.of_forall fun _ ↦ posSemidef_vecMulVec_self_star _)
    fun i j ↦ (hφ i).integrable_mul (hφ j).star

variable [DecidableEq ι]

/-- For an orthonormal family, the Gram matrices `[∫_B φᵢ conj φⱼ dμ]` over a set `B` and over its
complement add up to the identity. -/
theorem one_sub_setIntegral_mul_star (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {B : Set E} (hB : NullMeasurableSet B μ) :
    1 - (of fun i j ↦ ∫ x in B, φ i x * star (φ j x) ∂μ) =
      of fun i j ↦ ∫ x in Bᶜ, φ i x * star (φ j x) ∂μ := by
  ext i j
  have hint : Integrable (fun x ↦ φ i x * star (φ j x)) μ := (hφ i).integrable_mul (hφ j).star
  rw [Matrix.sub_apply, Matrix.one_apply, of_apply, of_apply, ← horth,
    ← integral_add_compl₀ hB hint, add_sub_cancel_left]

variable [Fintype ι]

/-- For a finite orthonormal family, the eigenvalues of the Gram matrix `[∫_B φᵢ conj φⱼ dμ]` over
a set `B` lie in `[0, 1]`. -/
theorem eigenvalues_setIntegral_mul_star_mem_unitInterval (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {B : Set E} (hB : NullMeasurableSet B μ) (k : ι) :
    (isHermitian_integral_mul_star (μ.restrict B) φ).eigenvalues k ∈ I := by
  set hG := isHermitian_integral_mul_star (μ.restrict B) φ
  refine ⟨(posSemidef_integral_mul_star fun i ↦ (hφ i).restrict B).eigenvalues_nonneg k, ?_⟩
  -- `1 - G_B` is positive semidefinite, and its quadratic form at a unit eigenvector of `G_B`
  -- with eigenvalue `λ` is `1 - λ`
  have hpsd := posSemidef_integral_mul_star (μ := μ.restrict Bᶜ) fun i ↦ (hφ i).restrict Bᶜ
  rw [← one_sub_setIntegral_mul_star hφ horth hB] at hpsd
  set v := hG.eigenvectorBasis k
  have hv : star ⇑v ⬝ᵥ ⇑v = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hG.eigenvectorBasis.orthonormal.1 k]
    simp
  have h := hpsd.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, one_mulVec, dotProduct_sub, hv] at h
  have h' := RCLike.nonneg_iff.1 h
  rw [map_sub, RCLike.one_re, ← hG.eigenvalues_eq k] at h'
  linarith [h'.1]

end GramMatrix

end TauCeti
