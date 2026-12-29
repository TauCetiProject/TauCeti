/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# The pointwise inner product of covariant derivatives

For a covariant derivative `∇` on a Riemannian vector bundle `V` over a Riemannian manifold, this
file defines the pointwise inner product

`⟪∇σ, ∇τ⟫ = ∑ᵢ ⟪∇_{eᵢ} σ, ∇_{eᵢ} τ⟫`

of the covariant derivatives of two sections, for any orthonormal basis `eᵢ` of the tangent
space. It is the Hilbert–Schmidt inner product `ContinuousLinearMap.hilbertSchmidtInner` of
`∇σ` and `∇τ` at each point, so it does not depend on a basis, and `⟪∇σ, ∇σ⟫ = |∇σ|²`. For
smooth sections of a smooth bundle with a smooth connection it is a smooth function, read off in
a chart with the inverse Gram matrix of the chart frame.

## Main results

* `CovariantDerivative.innerCovariantDerivative`: the pointwise inner product `⟪∇σ, ∇τ⟫`.
* `CovariantDerivative.innerCovariantDerivative_eq_zero_of_notMem_closure_left` and
  `CovariantDerivative.innerCovariantDerivative_eq_zero_of_notMem_closure_right`: `⟪∇σ, ∇τ⟫`
  vanishes off the closure of the nonzero locus of `σ`, and of `τ`.
* `CovariantDerivative.innerCovariantDerivative_self_eq_zero_iff`: `⟪∇σ, ∇σ⟫` vanishes exactly
  where `∇σ` does.
* `CovariantDerivative.norm_le_sqrt_innerCovariantDerivative`: the operator norm of `∇σ` is at
  most its Hilbert–Schmidt norm.
* `CovariantDerivative.innerCovariantDerivative_self_le_finrank_mul_norm_sq`: conversely, the
  squared Hilbert–Schmidt norm of `∇σ` is at most `n` times its squared operator norm, in
  dimension `n`; `CovariantDerivative.innerCovariantDerivative_self_le_of_norm_le_add` turns
  an operator-norm bound `‖∇σ‖ ≤ a + b` into `⟪∇σ, ∇σ⟫ ≤ 2 n a² + 2 n b²`.
* `CovariantDerivative.norm_apply_le_sqrt_innerCovariantDerivative` and
  `CovariantDerivative.norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative`: the
  covariant derivative of `σ` in a direction is bounded by the Hilbert–Schmidt norm of `∇σ`.
* `CovariantDerivative.contMDiff_innerCovariantDerivative`: `⟪∇σ, ∇τ⟫` is smooth for smooth
  sections.
* `CovariantDerivative.exists_norm_sq_le_and_innerCovariantDerivative_self_le`: on a compact
  manifold, `|σ|²` and `|∇σ|²` are bounded for a smooth section `σ`.
* `CovariantDerivative.exists_norm_covariantDerivative_le`: on a compact manifold, the operator
  norm of `∇σ` is bounded for a smooth section `σ`.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V]
  (cov : CovariantDerivative I F V) {σ τ : Π x : M, V x}

/-- The pointwise inner product `⟪∇σ, ∇τ⟫ = ∑ᵢ ⟪∇_{eᵢ} σ, ∇_{eᵢ} τ⟫` of the covariant
derivatives of two sections at `x`, for any orthonormal basis `eᵢ` of the tangent space
(`CovariantDerivative.innerCovariantDerivative_eq_sum`): the Hilbert–Schmidt inner product of
`∇σ` and `∇τ` at `x`. It is the inner product of `∇σ` and `∇τ` as sections of `T*M ⊗ V`, and
`⟪∇σ, ∇σ⟫ = |∇σ|²` is the squared Hilbert–Schmidt norm of `∇σ` at `x`. -/
def innerCovariantDerivative (σ τ : Π x : M, V x) (x : M) : ℝ :=
  (cov σ x).hilbertSchmidtInner (cov τ x)

/-- The inner product of covariant derivatives is the Hilbert–Schmidt inner product of `∇σ` and
`∇τ`. -/
theorem innerCovariantDerivative_def (σ τ : Π x : M, V x) (x : M) :
    cov.innerCovariantDerivative σ τ x = (cov σ x).hilbertSchmidtInner (cov τ x) :=
  (rfl)

/-- The inner product of covariant derivatives in an orthonormal basis:
`⟪∇σ, ∇τ⟫ = ∑ᵢ ⟪∇_{eᵢ} σ, ∇_{eᵢ} τ⟫`. -/
theorem innerCovariantDerivative_eq_sum (σ τ : Π x : M, V x) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    cov.innerCovariantDerivative σ τ x = ∑ i, ⟪cov σ x (b i), cov τ x (b i)⟫ :=
  (cov σ x).hilbertSchmidtInner_eq_sum _ b

/-- The inner product of covariant derivatives is symmetric: `⟪∇σ, ∇τ⟫ = ⟪∇τ, ∇σ⟫`. -/
theorem innerCovariantDerivative_comm (σ τ : Π x : M, V x) (x : M) :
    cov.innerCovariantDerivative σ τ x = cov.innerCovariantDerivative τ σ x :=
  (cov σ x).hilbertSchmidtInner_comm _

/-- `⟪∇σ, ∇σ⟫ = |∇σ|²` is nonnegative. -/
theorem innerCovariantDerivative_self_nonneg (σ : Π x : M, V x) (x : M) :
    0 ≤ cov.innerCovariantDerivative σ σ x :=
  (cov σ x).hilbertSchmidtInner_self_nonneg

/-- The Hilbert–Schmidt norm `√⟪∇σ, ∇σ⟫`, as a real number, squares back to `⟪∇σ, ∇σ⟫`. -/
theorem norm_sqrt_innerCovariantDerivative_self_sq (σ : Π x : M, V x) (x : M) :
    ‖√(cov.innerCovariantDerivative σ σ x)‖ ^ 2 = cov.innerCovariantDerivative σ σ x := by
  rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (cov.innerCovariantDerivative_self_nonneg σ x)]

/-- `⟪∇σ, ∇σ⟫` vanishes at `x` exactly when the covariant derivative of `σ` vanishes at `x`. -/
@[simp]
theorem innerCovariantDerivative_self_eq_zero_iff (σ : Π x : M, V x) (x : M) :
    cov.innerCovariantDerivative σ σ x = 0 ↔ cov σ x = 0 :=
  (cov σ x).hilbertSchmidtInner_self_eq_zero_iff

/-- The operator norm of `∇σ` at `x` is at most its Hilbert–Schmidt norm `√⟪∇σ, ∇σ⟫`. -/
theorem norm_le_sqrt_innerCovariantDerivative (σ : Π x : M, V x) (x : M) :
    ‖cov σ x‖ ≤ √(cov.innerCovariantDerivative σ σ x) := by
  refine (Real.le_sqrt (norm_nonneg (cov σ x)) (cov.innerCovariantDerivative_self_nonneg σ x)).2 ?_
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [cov.innerCovariantDerivative_eq_sum σ σ x b]
  simpa only [real_inner_self_eq_norm_sq] using
    (cov σ x).opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b

/-- The squared operator norm of `∇σ` at `x` is at most its squared Hilbert–Schmidt norm
`⟪∇σ, ∇σ⟫`. -/
theorem norm_sq_le_innerCovariantDerivative (σ : Π x : M, V x) (x : M) :
    ‖cov σ x‖ ^ 2 ≤ cov.innerCovariantDerivative σ σ x := by
  calc ‖cov σ x‖ ^ 2 ≤ √(cov.innerCovariantDerivative σ σ x) ^ 2 := by
        gcongr
        exact cov.norm_le_sqrt_innerCovariantDerivative σ x
    _ = cov.innerCovariantDerivative σ σ x :=
        Real.sq_sqrt (cov.innerCovariantDerivative_self_nonneg σ x)

/-- Conversely, the squared Hilbert–Schmidt norm `⟪∇σ, ∇σ⟫` of `∇σ` at `x` is at most `n ‖∇σ‖²`,
for `n` the dimension of the model space `E` and `‖∇σ‖` the operator norm. -/
theorem innerCovariantDerivative_self_le_finrank_mul_norm_sq (σ : Π x : M, V x) (x : M) :
    cov.innerCovariantDerivative σ σ x ≤ Module.finrank ℝ E * ‖cov σ x‖ ^ 2 := by
  -- `⟪∇σ, ∇σ⟫` is the Hilbert–Schmidt inner product (`innerCovariantDerivative_def`), and
  -- `TangentSpace I x` is `E` by definition, so it has dimension `finrank ℝ E`.
  have h : |cov.innerCovariantDerivative σ σ x| ≤ Module.finrank ℝ E * ‖cov σ x‖ * ‖cov σ x‖ :=
    (cov σ x).abs_hilbertSchmidtInner_le_finrank_mul_norm_mul_norm (cov σ x)
  linarith [le_abs_self (cov.innerCovariantDerivative σ σ x)]

/-- An operator-norm bound `‖∇σ‖ ≤ a + b` at `x` gives the Hilbert–Schmidt bound
`⟪∇σ, ∇σ⟫ ≤ 2 n a² + 2 n b²`, for `n` the dimension of the model space `E`. -/
theorem innerCovariantDerivative_self_le_of_norm_le_add (σ : Π x : M, V x) (x : M) {a b : ℝ}
    (h : ‖cov σ x‖ ≤ a + b) :
    cov.innerCovariantDerivative σ σ x ≤
      2 * Module.finrank ℝ E * a ^ 2 + 2 * Module.finrank ℝ E * b ^ 2 := by
  have hsq : ‖cov σ x‖ ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg (a - b)]
  calc cov.innerCovariantDerivative σ σ x ≤ Module.finrank ℝ E * ‖cov σ x‖ ^ 2 :=
        cov.innerCovariantDerivative_self_le_finrank_mul_norm_sq σ x
    _ ≤ Module.finrank ℝ E * (2 * a ^ 2 + 2 * b ^ 2) := by gcongr
    _ = _ := by ring

/-- The covariant derivative of `σ` in the direction `v` is bounded by the Hilbert–Schmidt norm:
`‖∇_v σ‖ ≤ √⟪∇σ, ∇σ⟫ ‖v‖`. -/
theorem norm_apply_le_sqrt_innerCovariantDerivative (σ : Π x : M, V x) (x : M)
    (v : TangentSpace I x) :
    ‖cov σ x v‖ ≤ √(cov.innerCovariantDerivative σ σ x) * ‖v‖ :=
  (cov σ x).le_of_opNorm_le (cov.norm_le_sqrt_innerCovariantDerivative σ x) v

/-- The covariant derivative of `σ` along a vector of an orthonormal basis is bounded by the
Hilbert–Schmidt norm: `‖∇_{eᵢ} σ‖ ≤ √⟪∇σ, ∇σ⟫`. -/
theorem norm_apply_orthonormalBasis_le_sqrt_innerCovariantDerivative (σ : Π x : M, V x) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (i : ι) :
    ‖cov σ x (b i)‖ ≤ √(cov.innerCovariantDerivative σ σ x) := by
  simpa only [b.orthonormal.1 i, mul_one] using
    cov.norm_apply_le_sqrt_innerCovariantDerivative σ x (b i)

/-- `⟪∇σ, ∇τ⟫` vanishes where `∇σ` does. -/
theorem innerCovariantDerivative_eq_zero_of_apply_eq_zero_left {x : M} (h : cov σ x = 0) :
    cov.innerCovariantDerivative σ τ x = 0 := by
  simp [innerCovariantDerivative_def, h]

/-- `⟪∇σ, ∇τ⟫` vanishes where `∇τ` does. -/
theorem innerCovariantDerivative_eq_zero_of_apply_eq_zero_right {x : M} (h : cov τ x = 0) :
    cov.innerCovariantDerivative σ τ x = 0 := by
  simp [innerCovariantDerivative_def, h]

/-- `⟪∇σ, ∇τ⟫` is additive in `σ` at points where both summands are differentiable:
`⟪∇(σ + σ'), ∇τ⟫ = ⟪∇σ, ∇τ⟫ + ⟪∇σ', ∇τ⟫`. -/
theorem innerCovariantDerivative_add_left {σ' : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x)
    (hσ' : MDiffAt (T% σ') x) :
    cov.innerCovariantDerivative (σ + σ') τ x =
      cov.innerCovariantDerivative σ τ x + cov.innerCovariantDerivative σ' τ x := by
  simp only [innerCovariantDerivative_def, cov.isCovariantDerivativeOnUniv.add hσ hσ',
    ContinuousLinearMap.hilbertSchmidtInner_add_left]

/-- `⟪∇σ, ∇τ⟫` is homogeneous in `σ` at points where `σ` is differentiable:
`⟪∇(c σ), ∇τ⟫ = c ⟪∇σ, ∇τ⟫`. -/
theorem innerCovariantDerivative_const_smul_left (c : ℝ) {x : M} (hσ : MDiffAt (T% σ) x) :
    cov.innerCovariantDerivative (c • σ) τ x = c * cov.innerCovariantDerivative σ τ x := by
  simp only [innerCovariantDerivative_def, cov.isCovariantDerivativeOnUniv.smul_const c hσ,
    ContinuousLinearMap.hilbertSchmidtInner_smul_left]

variable [VectorBundle ℝ F V]

/-- `⟪∇σ, ∇τ⟫` vanishes off the closure of the nonzero locus of `σ`. -/
theorem innerCovariantDerivative_eq_zero_of_notMem_closure_left {x : M}
    (hx : x ∉ closure {y | σ y ≠ 0}) : cov.innerCovariantDerivative σ τ x = 0 :=
  cov.innerCovariantDerivative_eq_zero_of_apply_eq_zero_left
    (cov.apply_eq_zero_of_notMem_closure hx)

/-- `⟪∇σ, ∇τ⟫` vanishes off the closure of the nonzero locus of `τ`. -/
theorem innerCovariantDerivative_eq_zero_of_notMem_closure_right {x : M}
    (hx : x ∉ closure {y | τ y ≠ 0}) : cov.innerCovariantDerivative σ τ x = 0 :=
  cov.innerCovariantDerivative_eq_zero_of_apply_eq_zero_right
    (cov.apply_eq_zero_of_notMem_closure hx)

variable [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [ContMDiffCovariantDerivative cov ∞]

/-- The inner product `⟪∇σ, ∇τ⟫` of the covariant derivatives of two smooth sections is a smooth
function. -/
theorem contMDiff_innerCovariantDerivative (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) :
    ContMDiff I 𝓘(ℝ) ∞ (cov.innerCovariantDerivative σ τ) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact (cov.contMDiff_covariantDerivative (n := ∞) (by simpa using hσ)).hilbertSchmidtInner_bundle
    (cov.contMDiff_covariantDerivative (n := ∞) (by simpa using hτ))

/-- On a compact manifold, the squared norm `|σ|²` and the squared norm `|∇σ|²` of the covariant
derivative of a smooth section `σ` are bounded by a common constant. -/
theorem exists_norm_sq_le_and_innerCovariantDerivative_self_le [CompactSpace M]
    [IsContinuousRiemannianBundle F V] (hσ : CMDiff ∞ (T% σ)) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖σ x‖ ^ 2 ≤ C ∧ cov.innerCovariantDerivative σ σ x ≤ C := by
  obtain ⟨A, hA⟩ := (isCompact_range (hσ.continuous.inner_bundle hσ.continuous)).bddAbove
  obtain ⟨B, hB⟩ :=
    (isCompact_range (cov.contMDiff_innerCovariantDerivative hσ hσ).continuous).bddAbove
  refine ⟨max (max A B) 0, le_max_right _ _, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [← real_inner_self_eq_norm_sq]
    exact (hA (Set.mem_range_self x)).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hB (Set.mem_range_self x)).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- On a compact manifold, the operator norm of the covariant derivative of a smooth section is
bounded. -/
theorem exists_norm_covariantDerivative_le [CompactSpace M] (hσ : CMDiff ∞ (T% σ)) :
    ∃ C, ∀ x, ‖cov σ x‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_range (cov.contMDiff_innerCovariantDerivative hσ hσ).continuous).bddAbove
  exact ⟨√C, fun x ↦ (cov.norm_le_sqrt_innerCovariantDerivative σ x).trans
    (Real.sqrt_le_sqrt (hC (Set.mem_range_self x)))⟩

end CovariantDerivative
