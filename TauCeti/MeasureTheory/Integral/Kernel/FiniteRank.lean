/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.L2Space.Orthonormal
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.CornerMinor
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Finite rank projection kernels

A finite family of functions with values in a ring with an involution defines its Gram
kernel by summing their outer products. The kernel is Hermitian, its evaluation matrices
factor through the evaluation matrix of the family (so its kernel determinants at more points
than there are functions vanish) and are positive semidefinite over a star ordered ring, and its
sections inherit any `Lᵖ` bound of the family in a normed star ring.
For real or complex functions the diagonal is nonnegative, Cauchy–Schwarz bounds the kernel by
the diagonal, `‖K x y‖² ≤ K x x K y y`, and the two-point kernel determinant is the difference
`K x x K y y - ‖K x y‖²`.

For an orthonormal family of real or complex functions, integration against this kernel is a
projection: it fixes the generating functions and reproduces the kernel itself. Its integrated
diagonal is the size of the family. Gaudin's lemma follows: integrating the last of `k + 1`
points out of a kernel determinant of a family of size `n` gives `n - k` times the kernel
determinant of the other `k` points.

The real part of a kernel determinant is nonnegative, so it can serve as a density. The iterated
forms are stated for the `ℝ≥0∞`-valued integral of `ENNReal.ofReal` of this real part against the
product `Measure.pi` of copies of a σ-finite measure. Integrating `m` points out of the kernel
determinant of `k + m` points multiplies by the falling factorial `(n - k).descFactorial m`, where
`n - k` is truncated subtraction on `ℕ`; in particular the kernel determinant of `m` points
integrates to `n.descFactorial m = n (n - 1) ⋯ (n - m + 1)`. Only square integrability of the
generating functions is assumed: the a.e. measurability it provides is enough for the iterated
integrals.

For a family `φ` with an arbitrary index type and a finite set `J` of indices,
`TauCeti.projectionKernel φ J` is the Gram kernel of the functions `φ k`, `k ∈ J`. For an
orthonormal family (`TauCeti.IsOrthonormalOn φ J μ`) it is the kernel of the orthogonal projection
onto their span, and its integrated diagonal is `J.card`.

These identities apply in particular to orthogonal polynomial ensembles, where the
functions are orthonormal polynomials multiplied by the square root of the weight.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.2.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  §5.1 (Gaudin's lemma).
-/

public section

noncomputable section

open MeasureTheory Matrix Finset
open scoped ENNReal

namespace TauCeti

variable {ι E 𝕜 : Type*} [Fintype ι]

section Algebra

variable [AddCommMonoid 𝕜] [Mul 𝕜] [Star 𝕜]

/-- The Gram kernel of a finite family of functions. It is a projection kernel when the
family is orthonormal for the reference measure. -/
def finiteRankKernel (φ : ι → E → 𝕜) (x y : E) : 𝕜 :=
  ∑ i, φ i x * star (φ i y)

/-- The defining finite sum of a Gram kernel. -/
theorem finiteRankKernel_def (φ : ι → E → 𝕜) (x y : E) :
    finiteRankKernel φ x y = ∑ i, φ i x * star (φ i y) := (rfl)

/-- An evaluation matrix of a finite rank kernel is the product of the transposed
function-evaluation matrix with its conjugate transpose. -/
theorem matrix_finiteRankKernel_eq_mul_conjTranspose {κ : Type*}
    (φ : ι → E → 𝕜) (x : κ → E) :
    (Matrix.of fun i j ↦ finiteRankKernel φ (x i) (x j)) =
      (Matrix.of fun i j ↦ φ i (x j))ᵀ * (Matrix.of fun i j ↦ φ i (x j))ᵀᴴ := by
  ext i j
  simp [finiteRankKernel_def, Matrix.mul_apply]

/-- Continuity of the functions implies continuity of their Gram kernel. -/
theorem continuous_finiteRankKernel [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousMul 𝕜]
    [ContinuousStar 𝕜] [TopologicalSpace E] {φ : ι → E → 𝕜} (hφ : ∀ i, Continuous (φ i)) :
    Continuous (fun p : E × E ↦ finiteRankKernel φ p.1 p.2) := by
  unfold finiteRankKernel
  fun_prop

/-- The finite-rank kernel `∑_{k ∈ J} φₖ(x) conj φₖ(y)` of the family `φ k`, `k ∈ J`. When the
`φ k`, `k ∈ J`, are orthonormal it is the kernel of the orthogonal projection onto their span. -/
def projectionKernel {κ : Type*} (φ : κ → E → 𝕜) (J : Finset κ) : E → E → 𝕜 :=
  finiteRankKernel fun k : J ↦ φ k

/-- The projection kernel is the finite-rank kernel of the family `φ k`, `k ∈ J`. -/
theorem projectionKernel_eq_finiteRankKernel {κ : Type*} (φ : κ → E → 𝕜) (J : Finset κ) :
    projectionKernel φ J = finiteRankKernel fun k : J ↦ φ k := (rfl)

/-- The projection kernel is `∑_{k ∈ J} φₖ(x) conj φₖ(y)`. -/
theorem projectionKernel_apply {κ : Type*} (φ : κ → E → 𝕜) (J : Finset κ) (x y : E) :
    projectionKernel φ J x y = ∑ k ∈ J, φ k x * star (φ k y) := by
  rw [projectionKernel_eq_finiteRankKernel, finiteRankKernel_def]
  exact J.sum_coe_sort fun k ↦ φ k x * star (φ k y)

end Algebra

/-- The Gram kernel is Hermitian. -/
@[simp]
theorem star_finiteRankKernel [NonUnitalNonAssocSemiring 𝕜] [StarRing 𝕜] (φ : ι → E → 𝕜)
    (x y : E) : star (finiteRankKernel φ x y) = finiteRankKernel φ y x := by
  simp [finiteRankKernel]

/-- Every finite evaluation matrix of a Gram kernel is positive semidefinite. -/
theorem posSemidef_finiteRankKernel [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
    {κ : Type*} (φ : ι → E → 𝕜) (x : κ → E) :
    (Matrix.of fun i j ↦ finiteRankKernel φ (x i) (x j)).PosSemidef := by
  rw [matrix_finiteRankKernel_eq_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- A kernel determinant of a Gram kernel at more points than there are functions vanishes: the
evaluation matrix factors through the functions. -/
theorem det_finiteRankKernel_eq_zero_of_card_lt [CommRing 𝕜] [Star 𝕜] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (φ : ι → E → 𝕜) (h : Fintype.card ι < Fintype.card κ)
    (x : κ → E) : ((Matrix.of (finiteRankKernel φ)).submatrix x x).det = 0 := by
  have hM : (Matrix.of (finiteRankKernel φ)).submatrix x x =
      Matrix.of fun i j ↦ finiteRankKernel φ (x i) (x j) := by
    ext i j
    simp only [submatrix_apply, of_apply]
  rw [hM, matrix_finiteRankKernel_eq_mul_conjTranspose]
  exact det_mul_eq_zero_of_card_lt _ _ h

section RCLike

variable [RCLike 𝕜]

/-- The real diagonal of a Gram kernel is the sum of squared norms of the functions. -/
theorem re_finiteRankKernel_self (φ : ι → E → 𝕜) (x : E) :
    RCLike.re (finiteRankKernel φ x x) = ∑ i, ‖φ i x‖ ^ 2 := by
  simp [finiteRankKernel, RCLike.mul_conj]

/-- The real diagonal of the projection kernel is `∑_{k ∈ J} ‖φₖ(x)‖²`. -/
theorem re_projectionKernel_self {κ : Type*} (φ : κ → E → 𝕜) (J : Finset κ) (x : E) :
    RCLike.re (projectionKernel φ J x x) = ∑ k ∈ J, ‖φ k x‖ ^ 2 := by
  rw [projectionKernel_eq_finiteRankKernel, re_finiteRankKernel_self]
  exact J.sum_coe_sort fun k ↦ ‖φ k x‖ ^ 2

/-- The diagonal of a Gram kernel is real. -/
@[simp]
theorem im_finiteRankKernel_self (φ : ι → E → 𝕜) (x : E) :
    RCLike.im (finiteRankKernel φ x x) = 0 := by
  simp [finiteRankKernel, RCLike.mul_conj]

/-- The real diagonal of a Gram kernel is nonnegative. -/
theorem re_finiteRankKernel_self_nonneg (φ : ι → E → 𝕜) (x : E) :
    0 ≤ RCLike.re (finiteRankKernel φ x x) := by
  rw [re_finiteRankKernel_self]
  positivity

open scoped ComplexOrder in
/-- **Cauchy–Schwarz for a Gram kernel**: `‖K x y‖² ≤ K x x K y y`. -/
theorem norm_finiteRankKernel_sq_le (φ : ι → E → 𝕜) (x y : E) :
    ‖finiteRankKernel φ x y‖ ^ 2 ≤
      RCLike.re (finiteRankKernel φ x x) * RCLike.re (finiteRankKernel φ y y) := by
  simpa only [Matrix.of_apply, RCLike.normSq_eq_def'] using
    (posSemidef_finiteRankKernel φ fun z : E ↦ z).normSq_le x y

open scoped ComplexOrder in
/-- **The two-point kernel determinant** of a Gram kernel:
`det [K (yᵢ, yⱼ)]_{i, j < 2} = K y₀ y₀ K y₁ y₁ - ‖K y₀ y₁‖²`. -/
theorem re_det_submatrix_finiteRankKernel_fin_two (φ : ι → E → 𝕜) (y : Fin 2 → E) :
    RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det =
      RCLike.re (finiteRankKernel φ (y 0) (y 0)) * RCLike.re (finiteRankKernel φ (y 1) (y 1)) -
        ‖finiteRankKernel φ (y 0) (y 1)‖ ^ 2 := by
  -- The submatrix of the kernel at `y` is its evaluation matrix at `y`, which is Hermitian.
  have hK : ((Matrix.of (finiteRankKernel φ)).submatrix y y).IsHermitian :=
    (posSemidef_finiteRankKernel φ y).isHermitian
  rw [hK.det_fin_two, RCLike.ofReal_re]
  simp only [Matrix.submatrix_apply, Matrix.of_apply]

/-- A full-size kernel determinant is the squared norm of the evaluation determinant.
This identifies the joint density expressed using the functions with the density expressed
using their kernel. -/
theorem det_finiteRankKernel [DecidableEq ι] (φ : ι → E → 𝕜) (x : ι → E) :
    det (Matrix.of fun i j ↦ finiteRankKernel φ (x i) (x j)) =
      (‖det (Matrix.of fun i j ↦ φ i (x j))‖ ^ 2 : ℝ) := by
  rw [matrix_finiteRankKernel_eq_mul_conjTranspose, Matrix.det_mul,
    Matrix.det_conjTranspose, Matrix.det_transpose]
  simpa only [starRingEnd_apply, RCLike.ofReal_pow] using
    RCLike.mul_conj (det (Matrix.of fun i j ↦ φ i (x j)))

/-- Measurable functions give a jointly measurable finite rank kernel. -/
theorem measurable_finiteRankKernel [MeasurableSpace E] {φ : ι → E → 𝕜}
    (hφ : ∀ i, Measurable (φ i)) : Measurable (fun p : E × E ↦ finiteRankKernel φ p.1 p.2) := by
  unfold finiteRankKernel
  fun_prop

/-- The kernel determinant at a random tuple of points is a.e. measurable when every generator,
evaluated at every point of the tuple, is a.e. measurable. -/
theorem aemeasurable_det_submatrix_finiteRankKernel {α κ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace α] {ν : Measure α} {φ : ι → E → 𝕜} {x : α → κ → E}
    (hx : ∀ p i, AEMeasurable (fun a ↦ φ i (x a p)) ν) :
    AEMeasurable (fun a ↦ ((Matrix.of (finiteRankKernel φ)).submatrix (x a) (x a)).det) ν := by
  -- The kernel of `φ` at two points is the kernel of the coordinate functions on `ι → 𝕜` at the
  -- vectors of generator values there.
  have hK (a : α) : (Matrix.of (finiteRankKernel φ)).submatrix (x a) (x a) =
      (Matrix.of (finiteRankKernel fun i (v : ι → 𝕜) ↦ v i)).submatrix
        (fun p i ↦ φ i (x a p)) (fun p i ↦ φ i (x a p)) := by
    ext p q
    simp only [submatrix_apply, of_apply, finiteRankKernel_def]
  simp_rw [hK]
  exact (measurable_det_submatrix (measurable_finiteRankKernel fun i ↦ measurable_pi_apply i)
    ).comp_aemeasurable (.of_eval fun p ↦ .of_eval fun i ↦ hx p i)

end RCLike

section Integrable

variable [NormedRing 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜]
  [MeasurableSpace E] {μ : Measure E} {φ : ι → E → 𝕜}

/-- Square-integrable generating functions give an integrable kernel diagonal. -/
theorem integrable_finiteRankKernel_self (hφ : ∀ i, MemLp (φ i) 2 μ) :
    Integrable (fun x ↦ finiteRankKernel φ x x) μ := by
  exact integrable_finsetSum _ fun i _ ↦ (hφ i).integrable_mul (hφ i).star

omit [StarRing 𝕜] [NormedStarGroup 𝕜] in
/-- The integrated diagonal of a kernel with unit-norm generators is the size of the family. No
integrability is assumed: the unit norms force `φ i * star (φ i)` to be integrable. -/
theorem integral_finiteRankKernel_self [Star 𝕜] [NormedSpace ℝ 𝕜]
    (hnorm : ∀ i, ∫ x, φ i x * star (φ i x) ∂μ = 1) :
    ∫ x, finiteRankKernel φ x x ∂μ = Fintype.card ι := by
  nontriviality 𝕜
  simp only [finiteRankKernel]
  have hi (i : ι) : Integrable (fun x ↦ φ i x * star (φ i x)) μ :=
    .of_integral_ne_zero (by rw [hnorm i]; exact one_ne_zero)
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  simp_rw [hnorm]
  simp

/-- Every section of a finite rank kernel belongs to `Lᵖ` when its generators do. -/
theorem memLp_finiteRankKernel {p : ℝ≥0∞} (hφ : ∀ i, MemLp (φ i) p μ) (x : E) :
    MemLp (finiteRankKernel φ x) p μ := by
  exact memLp_finsetSum _ fun i _ ↦ (hφ i).star.const_mul (φ i x)

/-- Products of two kernel sections are integrable for square-integrable generators. -/
theorem integrable_finiteRankKernel_mul_finiteRankKernel (hφ : ∀ i, MemLp (φ i) 2 μ)
    (x y : E) : Integrable (fun z ↦ finiteRankKernel φ x z * finiteRankKernel φ z y) μ := by
  have hi : Integrable (fun z ↦ finiteRankKernel φ x z * star (finiteRankKernel φ y z)) μ :=
    (memLp_finiteRankKernel hφ x).integrable_mul (memLp_finiteRankKernel hφ y).star
  simpa only [star_finiteRankKernel] using hi

end Integrable

section Projection

variable [RCLike 𝕜] [MeasurableSpace E] {μ : Measure E} {φ : ι → E → 𝕜}

/-- The integral projection fixes each member of the orthonormal family. -/
theorem integral_finiteRankKernel_mul_generator [DecidableEq ι]
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    (x : E) (j : ι) :
    ∫ y, finiteRankKernel φ x y * φ j y ∂μ = φ j x := by
  have hi (i : ι) : Integrable (fun y ↦ φ i x * (φ j y * star (φ i y))) μ :=
    ((hφ j).integrable_mul (hφ i).star).const_mul _
  have heq (y : E) : finiteRankKernel φ x y * φ j y =
      ∑ i, φ i x * (φ j y * star (φ i y)) := by
    simp only [finiteRankKernel, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [heq]
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  simp_rw [integral_const_mul, horth]
  simp

/-- The `ℝ≥0∞`-valued integrated real diagonal of a kernel with unit-norm generators is the size
of the family. -/
theorem lintegral_ofReal_re_finiteRankKernel_self
    (hnorm : ∀ i, ∫ x, φ i x * star (φ i x) ∂μ = 1) :
    ∫⁻ x, ENNReal.ofReal (RCLike.re (finiteRankKernel φ x x)) ∂μ = Fintype.card ι := by
  have hi : Integrable (fun x ↦ finiteRankKernel φ x x) μ :=
    integrable_finsetSum _ fun i _ ↦ .of_integral_ne_zero (by rw [hnorm i]; exact one_ne_zero)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.re
      (ae_of_all _ fun x ↦ re_finiteRankKernel_self_nonneg φ x),
    integral_re hi, integral_finiteRankKernel_self hnorm]
  simp

/-- For an orthonormal family, `∫ K(x, x) dμ = card J` for the projection kernel `K`. -/
theorem lintegral_ofReal_re_projectionKernel_self {κ : Type*} [DecidableEq κ] {φ : κ → E → 𝕜}
    {J : Finset κ} (hφ : IsOrthonormalOn φ J μ) :
    ∫⁻ x, ENNReal.ofReal (RCLike.re (projectionKernel φ J x x)) ∂μ = J.card := by
  rw [projectionKernel_eq_finiteRankKernel, lintegral_ofReal_re_finiteRankKernel_self
      fun k : J ↦ hφ.integral_mul_star_self k.property,
    Fintype.card_coe]

/-- **The reproducing identity** for a finite orthonormal kernel. -/
theorem integral_finiteRankKernel_mul_finiteRankKernel [DecidableEq ι]
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    (x y : E) :
    ∫ z, finiteRankKernel φ x z * finiteRankKernel φ z y ∂μ = finiteRankKernel φ x y := by
  have hint (i : ι) : Integrable (fun z ↦
      (finiteRankKernel φ x z * φ i z) * star (φ i y)) μ :=
    ((memLp_finiteRankKernel hφ x).integrable_mul (hφ i)).mul_const _
  have heq (z : E) : finiteRankKernel φ x z * finiteRankKernel φ z y =
      ∑ i, (finiteRankKernel φ x z * φ i z) * star (φ i y) := by
    simp [finiteRankKernel, Finset.mul_sum, mul_assoc]
  simp_rw [heq]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [integral_mul_const, integral_finiteRankKernel_mul_generator hφ horth]
  rw [finiteRankKernel_def]

end Projection

section KernelDeterminant

variable [NormedCommRing 𝕜] [StarRing 𝕜] [NormedStarGroup 𝕜]
  [MeasurableSpace E] {μ : Measure E} {φ : ι → E → 𝕜}

/-- The kernel determinant of `k + 1` points is integrable in the last point when the generating
functions are square integrable. -/
theorem integrable_det_submatrix_finiteRankKernel_snoc (hφ : ∀ i, MemLp (φ i) 2 μ) {k : ℕ}
    (x : Fin k → E) :
    Integrable (fun y ↦ ((Matrix.of (finiteRankKernel φ)).submatrix
      (Fin.snoc x y : Fin (k + 1) → E) (Fin.snoc x y)).det) μ := by
  simp_rw [det_submatrix_snoc_snoc, of_apply]
  exact ((integrable_finiteRankKernel_self hφ).mul_const _).sub
    (integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦
      (integrable_finiteRankKernel_mul_finiteRankKernel hφ (x a) (x b)).const_mul _)

end KernelDeterminant

section Gaudin

variable [RCLike 𝕜] [MeasurableSpace E] {μ : Measure E} {φ : ι → E → 𝕜}

/-- **Gaudin's integration lemma.** For an orthonormal family of `n` functions, integrating the
last of `k + 1` points out of the kernel determinant gives `n - k` times the kernel determinant of
the first `k` points. -/
theorem integral_det_submatrix_finiteRankKernel_snoc [DecidableEq ι]
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {k : ℕ} (x : Fin k → E) :
    ∫ y, ((Matrix.of (finiteRankKernel φ)).submatrix (Fin.snoc x y : Fin (k + 1) → E)
        (Fin.snoc x y)).det ∂μ =
      ((Fintype.card ι : 𝕜) - k) * ((Matrix.of (finiteRankKernel φ)).submatrix x x).det := by
  set A := (Matrix.of (finiteRankKernel φ)).submatrix x x
  have hint (a b : Fin k) : Integrable (fun y ↦
      A.adjugate b a * (finiteRankKernel φ (x a) y * finiteRankKernel φ y (x b))) μ :=
    (integrable_finiteRankKernel_mul_finiteRankKernel hφ (x a) (x b)).const_mul _
  simp_rw [det_submatrix_snoc_snoc, of_apply]
  rw [integral_sub ((integrable_finiteRankKernel_self hφ).mul_const _)
      (integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦ hint a b),
    integral_mul_const, integral_finiteRankKernel_self fun i ↦ by simpa using horth i i,
    integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦ hint a b]
  simp_rw [integral_finsetSum _ fun a _ ↦ hint a _, integral_const_mul,
    integral_finiteRankKernel_mul_finiteRankKernel hφ horth]
  -- The remaining double sum is the trace of `adj A * A = det A • 1`.
  have htr : ∑ b, ∑ a, A.adjugate b a * finiteRankKernel φ (x a) (x b) = k * A.det :=
    calc ∑ b, ∑ a, A.adjugate b a * finiteRankKernel φ (x a) (x b)
        = (A.adjugate * A).trace := by simp [Matrix.trace, Matrix.mul_apply, A]
      _ = k * A.det := by
        rw [adjugate_mul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [htr]
  ring

open scoped ComplexOrder in
/-- **Gaudin's integration lemma**, for the nonnegative kernel determinants as `ℝ≥0∞`-valued
densities: integrating out the last of `k + 1` points multiplies by the truncated difference
`n - k`, which vanishes when `k ≥ n`. -/
theorem lintegral_ofReal_re_det_submatrix_finiteRankKernel_snoc [DecidableEq ι]
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {k : ℕ} (x : Fin k → E) :
    ∫⁻ y, ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix
        (Fin.snoc x y : Fin (k + 1) → E) (Fin.snoc x y)).det) ∂μ =
      (Fintype.card ι - k : ℕ) *
        ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det) := by
  have hi := integrable_det_submatrix_finiteRankKernel_snoc hφ x
  -- Kernel submatrices are the evaluation matrices of `posSemidef_finiteRankKernel`.
  have hpsd {k' : ℕ} (z : Fin k' → E) :
      ((Matrix.of (finiteRankKernel φ)).submatrix z z).PosSemidef := by
    have hz : (Matrix.of (finiteRankKernel φ)).submatrix z z =
        Matrix.of fun i j ↦ finiteRankKernel φ (z i) (z j) := by
      ext i j
      simp only [submatrix_apply, of_apply]
    rw [hz]
    exact posSemidef_finiteRankKernel φ z
  rw [← ofReal_integral_eq_lintegral_ofReal hi.re
      (ae_of_all _ fun y ↦ (hpsd _).re_det_nonneg),
    integral_re hi, integral_det_submatrix_finiteRankKernel_snoc hφ horth]
  have hre : RCLike.re (((Fintype.card ι : 𝕜) - k) *
      ((Matrix.of (finiteRankKernel φ)).submatrix x x).det) =
      ((Fintype.card ι : ℝ) - k) *
        RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det := by
    simp [RCLike.mul_re]
  rw [hre, ENNReal.ofReal_mul' (hpsd x).re_det_nonneg, ENNReal.ofReal_sub _ (Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast, ENNReal.natCast_sub]

/-- For a.e. strongly measurable generators, the kernel determinant of `k + N` points, the first
`k` of them fixed, is an a.e. measurable function of the other `N` for the product measure. -/
theorem aemeasurable_ofReal_re_det_submatrix_finiteRankKernel_append [SigmaFinite μ]
    (hφ : ∀ i, AEStronglyMeasurable (φ i) μ) {k : ℕ} (x : Fin k → E) (N : ℕ) :
    AEMeasurable (fun y : Fin N → E ↦ ENNReal.ofReal (RCLike.re
      ((Matrix.of (finiteRankKernel φ)).submatrix (Fin.append x y) (Fin.append x y)).det))
      (Measure.pi fun _ ↦ μ) := by
  -- The generator values are constant at the fixed points and a.e. measurable at the integrated
  -- ones.
  refine (ENNReal.measurable_ofReal.comp RCLike.continuous_re.measurable).comp_aemeasurable
    (aemeasurable_det_submatrix_finiteRankKernel fun p i ↦ ?_)
  induction p using Fin.addCases with
  | left a => simp only [Fin.append_left, aemeasurable_const]
  | right j =>
    simp only [Fin.append_right]
    exact (hφ i).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ j)

/-- **Iterated Gaudin lemma.** For an orthonormal family of `n` functions and a σ-finite measure
`μ`, consider the `ℝ≥0∞`-valued integral, against the product `Measure.pi` of `m` copies of `μ`,
of the (nonnegative) real part of the kernel determinant of `k + m` points, as a function of the
last `m` of them. It equals the falling factorial
`(n - k).descFactorial m = (n - k) (n - k - 1) ⋯ (n - k - m + 1)` times the kernel determinant of
the first `k` points, where `n - k` is truncated subtraction on `ℕ`. -/
theorem lintegral_ofReal_re_det_submatrix_finiteRankKernel_append [DecidableEq ι] [SigmaFinite μ]
    (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {k : ℕ} (x : Fin k → E) (m : ℕ) :
    ∫⁻ y, ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix
        (Fin.append x y) (Fin.append x y)).det) ∂(Measure.pi fun _ : Fin m ↦ μ) =
      (Fintype.card ι - k).descFactorial m *
        ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix x x).det) := by
  induction m with
  | zero =>
    rw [lintegral_unique, Measure.pi_empty_univ, Subsingleton.elim (default : Fin 0 → E) Fin.elim0]
    simp [Fin.append_elim0]
  | succ m ih =>
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ)
        (Fin.last m)).symm).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
      lintegral_prod_symm _ ?_]
    · simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_last', Fin.append_snoc]
      -- Matching `Fin (k + (m + 1))` against `Fin (?k + 1)` instantiates `?k` as `Nat.add k m`,
      -- which `Nat.add_eq` turns back into `k + m`.
      simp_rw [lintegral_ofReal_re_det_submatrix_finiteRankKernel_snoc hφ horth]
      rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), ih, ← mul_assoc, ← Nat.cast_mul,
        Nat.descFactorial_succ, Nat.sub_sub, Nat.add_eq]
    · exact (aemeasurable_ofReal_re_det_submatrix_finiteRankKernel_append
        (fun i ↦ (hφ i).aestronglyMeasurable) x (m + 1)).comp_quasiMeasurePreserving
        (measurePreserving_piFinSuccAbove (fun _ ↦ μ) (Fin.last m)).symm.quasiMeasurePreserving

/-- For an orthonormal family of `n` functions and a σ-finite measure `μ`, the `ℝ≥0∞`-valued
integral, against the product `Measure.pi` of `κ`-indexed copies of `μ`, of the (nonnegative)
real part of the kernel determinant of a `κ`-indexed tuple of points is the falling factorial
`n.descFactorial m = n (n - 1) ⋯ (n - m + 1)`, where `m` is the cardinality of `κ`: it is `n!`
for `m = n` and vanishes for `m > n`. -/
theorem lintegral_ofReal_re_det_submatrix_finiteRankKernel [DecidableEq ι] [SigmaFinite μ]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0) :
    ∫⁻ y, ENNReal.ofReal (RCLike.re ((Matrix.of (finiteRankKernel φ)).submatrix y y).det)
        ∂(Measure.pi fun _ : κ ↦ μ) = (Fintype.card ι).descFactorial (Fintype.card κ) := by
  set e := Fintype.equivFin κ
  have h := lintegral_ofReal_re_det_submatrix_finiteRankKernel_append hφ horth Fin.elim0
    (Fintype.card κ)
  have hdet (y : Fin (Fintype.card κ) → E) :
      ((Matrix.of (finiteRankKernel φ)).submatrix (Fin.append Fin.elim0 y)
        (Fin.append Fin.elim0 y)).det =
        ((Matrix.of (finiteRankKernel φ)).submatrix (y ∘ e) (y ∘ e)).det := by
    have h0 := det_submatrix_equiv_self (finCongr (Nat.zero_add _))
      ((Matrix.of (finiteRankKernel φ)).submatrix y y)
    have he := det_submatrix_equiv_self e ((Matrix.of (finiteRankKernel φ)).submatrix y y)
    simp only [submatrix_submatrix] at h0 he
    have hy : Fin.append Fin.elim0 y = y ∘ finCongr (Nat.zero_add _) := by
      ext p
      simp only [Fin.elim0_append, Function.comp_apply, finCongr_apply]
    rw [he, hy, h0]
  have hpc (y : Fin (Fintype.card κ) → E) :
      MeasurableEquiv.piCongrLeft (fun _ ↦ E) e.symm y = y ∘ e := by
    ext b
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp_rw [hdet] at h
  rw [← (measurePreserving_piCongrLeft (fun _ : κ ↦ μ) e.symm).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simpa [hpc] using h

end Gaudin

end TauCeti
