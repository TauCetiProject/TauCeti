/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import TauCeti.Analysis.Matrix.EuclideanLin.QuadraticForm
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Uniform ellipticity for divergence-form PDE coefficients

This file records the explicit-constant uniform ellipticity predicate for divergence-form
operators. For a coefficient field `a : X → Matrix n n ℝ` on a domain `Ω : Set X`, the predicate
`UniformlyEllipticOn Ω a λ Λ` means

`λ ‖ξ‖² ≤ ξᵀ a(x) ξ` and `|ηᵀ a(x) ξ| ≤ Λ ‖η‖ ‖ξ‖`

for every `x ∈ Ω` and all vectors `η`, `ξ`, together with the quantitative side conditions
`0 < λ` and `λ ≤ Λ`. The lower bound is the coercivity hypothesis; the bilinear upper bound
controls nonsymmetric coefficient fields for weak-form boundedness.

This is the coefficient hypothesis of the energy bilinear form and Lax--Milgram arguments:
constants are parameters, not hidden existential data. The pointwise bilinear-form API
`TauCeti.PDE.matrixBilinearForm` lives in `TauCeti.Analysis.PDE.Ellipticity.BilinearForm`, and
smoothness, Hölder, and Lipschitz regularity of coefficient fields live in
`TauCeti.Analysis.PDE.Ellipticity.Regularity`.

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn`: uniform lower and upper ellipticity bounds on a set.
* `TauCeti.PDE.ellipticCLMSet`: the operators on Euclidean space elliptic with given constants,
  a closed convex set (`TauCeti.PDE.convex_ellipticCLMSet`, `TauCeti.PDE.isClosed_ellipticCLMSet`)
  with membership `TauCeti.PDE.mem_ellipticCLMSet_iff`, monotone in the constants
  (`TauCeti.PDE.ellipticCLMSet_mono`) and scaling with a nonnegative factor
  (`TauCeti.PDE.smul_mem_ellipticCLMSet`); `TauCeti.PDE.le_of_mem_ellipticCLMSet`:
  in nonzero dimension, if the set has a member then `λ ≤ Λ`;
  `TauCeti.PDE.toEuclideanCLM_mem_ellipticCLMSet_iff` and
  `TauCeti.PDE.uniformlyEllipticOn_of_forall_toEuclideanCLM_mem` relate it to uniform ellipticity,
  and `TauCeti.PDE.uniformlyEllipticOn_singleton_iff` to uniform ellipticity at a single point.
* `TauCeti.PDE.isClosed_setOf_forall_mul_norm_sq_le_inner` and
  `TauCeti.PDE.convex_setOf_forall_mul_norm_sq_le_inner`: on any real inner product space, the
  operators `M` with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for all `ξ` form a closed convex set.
* `TauCeti.PDE.uniformlyEllipticOn_of_isSymm`: a field of symmetric matrices whose quadratic
  forms lie between `λ ‖ξ‖²` and `Λ ‖ξ‖²`, where `0 < λ ≤ Λ`, is uniformly elliptic with constants
  `λ` and `Λ`.
* `TauCeti.PDE.one_mul_norm_sq_le_toQuadraticForm'_inv_smul`: dividing a matrix elliptic with
  constant `λ > 0` by `λ` gives a matrix elliptic with constant `1`.
* `TauCeti.PDE.inv_smul_principal_of_le_mul`: dividing a field of operators bounded by `K λ`
  and elliptic with constant `λ > 0` by `λ` gives one bounded by `K` and elliptic with constant `1`;
  `TauCeti.PDE.inv_smul_principal_const_of_le_mul` is the same for a single operator, and
  `TauCeti.PDE.eventually_inv_smul_principal_of_le_mul` for bounds that hold almost everywhere.
* `TauCeti.PDE.UniformlyEllipticOn.mono_constants`: weakening constants preserves the predicate.
* `TauCeti.PDE.UniformlyEllipticOn.inv_smul_of_le_mul`: dividing the coefficient field by `λ`
  normalizes the ellipticity constants to `1` and any `ratio` with `Λ ≤ ratio · λ`.
* `TauCeti.PDE.UniformlyEllipticOn.mono_set`: restriction to a smaller domain preserves the
  predicate.
* `TauCeti.PDE.UniformlyEllipticOn.congr`: replace a coefficient field by one that agrees
  on the domain.
* `TauCeti.PDE.UniformlyEllipticOn.comp`: precomposition with a map into the domain preserves
  the predicate.
* `TauCeti.PDE.UniformlyEllipticOn.isCoercive_matrixBilinearForm`: pointwise coercivity of
  the bilinear form attached to a uniformly elliptic coefficient field.
* `TauCeti.PDE.UniformlyEllipticOn.opNorm_matrixBilinearForm_le`: pointwise operator-norm
  boundedness of the bilinear form attached to a uniformly elliptic coefficient field.
* `TauCeti.PDE.UniformlyEllipticOn.isBounded_image_matrixBilinearForm`: these bilinear forms
  are bounded uniformly over the domain.
* `TauCeti.PDE.UniformlyEllipticOn.le_sum_sum_inner_mul_inner_smul`: the quadratic form
  `⟪e, a e⟫` is at least `λ ‖e‖²`; for a unit vector `e` it is the coefficient of the purely
  directional second derivative `∂_e ∂_e u`.
* `TauCeti.PDE.UniformlyEllipticOn.pow_card_le_det`: a symmetric uniformly elliptic coefficient
  matrix has determinant at least `λⁿ`.
* `TauCeti.PDE.norm_inv_matrixBilinearForm_self_le`: for a uniformly elliptic field, the reciprocal
  of `a(x)(w, w)` is bounded by `(λ ‖w‖²)⁻¹`.
* `TauCeti.PDE.UniformlyEllipticOn.transpose` and
  `TauCeti.PDE.UniformlyEllipticOn.coefficientSymmetricPart`: transposing or replacing a
  coefficient field by its symmetric part preserves uniform ellipticity with the same
  constants.
* `TauCeti.PDE.UniformlyEllipticOn.submatrix`: relabelling the rows and columns of a coefficient
  field preserves uniform ellipticity with the same constants.
* `TauCeti.PDE.UniformlyEllipticOn.add_nonneg`: adding a nonnegative bounded
  coefficient field preserves the lower ellipticity constant and adds upper constants.
* `TauCeti.PDE.UniformlyEllipticOn.add_bounded`: adding a bounded coefficient
  perturbation preserves uniform ellipticity with lower constant `λ - μ` when the
  perturbation size `μ` is smaller than `λ`.
* `TauCeti.PDE.uniformlyEllipticOn_const_one`: the identity matrix is uniformly elliptic with any
  constants `0 < λ ≤ 1 ≤ Λ`.
* `TauCeti.PDE.uniformlyEllipticOn_const`: a constant matrix whose quadratic form is at least
  `λ ‖ξ‖²`, with `λ > 0`, is uniformly elliptic.
* `TauCeti.PDE.UniformlyEllipticOn.const_of_mem`: a constant field uniformly elliptic on a
  nonempty set is uniformly elliptic on every set.
* `TauCeti.PDE.uniformlyEllipticOn_smul_one`: scalar, isotropic coefficient fields are
  uniformly elliptic when their scalar coefficient lies between constants `0 < λ ≤ Λ`.
* `TauCeti.PDE.exists_uniformlyEllipticOn_univ_and_forall_eq`: a coefficient field agrees, at all
  points where it is elliptic with constants `0 < λ ≤ Λ`, with a field elliptic with these constants
  everywhere.
* `TauCeti.PDE.UniformlyEllipticOn.smul_add_one_sub_smul`: interpolating a uniformly elliptic
  field on `Ω` with one on the whole space through a cutoff supported in `Ω` gives a uniformly
  elliptic field on the whole space.

The vectors `η`, `ξ` lie in `EuclideanSpace ℝ n`, the space of gradients of functions on
`ℝⁿ`; this type is reducibly a finite `L²` product, so Mathlib's matrix-vector API applies
directly.
-/

public section

namespace TauCeti

namespace PDE

open Matrix

variable {X n : Type*} [Fintype n] [DecidableEq n]

/-- Uniform ellipticity and boundedness with explicit constants on a domain.

The predicate says that for every `x ∈ Ω`, the matrix `a x` has quadratic form bounded below
by `λ‖ξ‖²` and bilinear form bounded above by `Λ‖η‖‖ξ‖`, uniformly in `x`, `η`, and `ξ`.
The side conditions `0 < λ` and `λ ≤ Λ` are part of the predicate so later energy estimates can
recover them directly. -/
def UniformlyEllipticOn (Ω : Set X) (a : X → Matrix n n ℝ) (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧
    ∀ ⦃x⦄, x ∈ Ω →
      (∀ ξ : EuclideanSpace ℝ n,
        lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) ∧
        ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖

/-- Characteristic restatement of uniform ellipticity and boundedness on a domain. -/
lemma uniformlyEllipticOn_iff :
    UniformlyEllipticOn Ω a lam Lam ↔
      0 < lam ∧ lam ≤ Lam ∧
        ∀ ⦃x⦄, x ∈ Ω →
          (∀ ξ : EuclideanSpace ℝ n,
            lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) ∧
            ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ :=
  Iff.rfl

/-- Dividing a matrix `A` with `l ‖ξ‖² ≤ ξᵀ A ξ`, for `l > 0`, by `l` gives a matrix that is
elliptic with constant `1`. -/
theorem one_mul_norm_sq_le_toQuadraticForm'_inv_smul {A : Matrix n n ℝ} {l : ℝ}
    (hl : 0 < l) (hA : ∀ ξ : EuclideanSpace ℝ n, l * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (ξ : EuclideanSpace ℝ n) : 1 * ‖ξ‖ ^ 2 ≤ (l⁻¹ • A).toQuadraticForm' ξ := by
  rw [toQuadraticForm'_apply, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← toQuadraticForm'_apply, one_mul, le_inv_mul_iff₀ hl]
  exact hA ξ

section EllipticOperators

open scoped InnerProductSpace

/-- The operators on `EuclideanSpace ℝ n` which are elliptic with constant `λ` and bounded by
`Λ`: `λ ‖ξ‖² ≤ ⟪ξ, M ξ⟫` and `|⟪η, M ξ⟫| ≤ Λ ‖η‖ ‖ξ‖` for all `η`, `ξ`. -/
def ellipticCLMSet (lam Lam : ℝ) :
    Set (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
  {M | (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, M ξ⟫_ℝ) ∧ ∀ η ξ, |⟪η, M ξ⟫_ℝ| ≤ Lam * ‖η‖ * ‖ξ‖}

omit [DecidableEq n] in
/-- An operator is elliptic with constant `λ` and bounded by `Λ` exactly when
`λ ‖ξ‖² ≤ ⟪ξ, M ξ⟫` and `|⟪η, M ξ⟫| ≤ Λ ‖η‖ ‖ξ‖` for all `η`, `ξ`. -/
theorem mem_ellipticCLMSet_iff {lam Lam : ℝ} {M : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n} :
    M ∈ ellipticCLMSet lam Lam ↔
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, M ξ⟫_ℝ) ∧ ∀ η ξ, |⟪η, M ξ⟫_ℝ| ≤ Lam * ‖η‖ * ‖ξ‖ :=
  Iff.rfl

omit [DecidableEq n] in
/-- Weakening the ellipticity constant `λ` or the bound `Λ` enlarges `ellipticCLMSet λ Λ`. -/
@[gcongr]
theorem ellipticCLMSet_mono {lam lam' Lam Lam' : ℝ} (hlam : lam' ≤ lam) (hLam : Lam ≤ Lam') :
    ellipticCLMSet (n := n) lam Lam ⊆ ellipticCLMSet lam' Lam' :=
  fun M hM => by
    obtain ⟨h₁, h₂⟩ := mem_ellipticCLMSet_iff.1 hM
    exact mem_ellipticCLMSet_iff.2
      ⟨fun ξ => (mul_le_mul_of_nonneg_right hlam (sq_nonneg ‖ξ‖)).trans (h₁ ξ),
        fun η ξ => (h₂ η ξ).trans (by gcongr)⟩

omit [DecidableEq n] in
/-- Scaling an operator in `ellipticCLMSet λ Λ` by `t ≥ 0` scales both constants by `t`. -/
theorem smul_mem_ellipticCLMSet {lam Lam t : ℝ} (ht : 0 ≤ t)
    {M : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n} (hM : M ∈ ellipticCLMSet lam Lam) :
    t • M ∈ ellipticCLMSet (t * lam) (t * Lam) := by
  obtain ⟨h₁, h₂⟩ := mem_ellipticCLMSet_iff.1 hM
  refine mem_ellipticCLMSet_iff.2 ⟨fun ξ => ?_, fun η ξ => ?_⟩
  · rw [smul_apply, inner_smul_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁ ξ) ht
  · rw [smul_apply, inner_smul_right, abs_mul, abs_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_left (h₂ η ξ) ht]

omit [DecidableEq n] in
/-- An operator on a nonzero Euclidean space in `ellipticCLMSet λ Λ` has `λ ≤ Λ`. -/
theorem le_of_mem_ellipticCLMSet [Nonempty n] {lam Lam : ℝ}
    {M : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n} (hM : M ∈ ellipticCLMSet lam Lam) :
    lam ≤ Lam := by
  obtain ⟨ξ, hξ⟩ := exists_norm_eq (EuclideanSpace ℝ n) zero_le_one
  simpa [hξ] using (hM.1 ξ).trans ((le_abs_self _).trans (hM.2 ξ ξ))

omit [DecidableEq n] in
/-- The elliptic operators with constants `λ, Λ` form a convex set. -/
theorem convex_ellipticCLMSet (lam Lam : ℝ) :
    Convex ℝ (ellipticCLMSet (n := n) lam Lam) := by
  -- It is an intersection of half-spaces cut out by the linear maps `M ↦ ⟪η, M ξ⟫`.
  have hL (η ξ : EuclideanSpace ℝ n) :
      IsLinearMap ℝ fun M : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n => ⟪η, M ξ⟫_ℝ :=
    ((innerₛₗ ℝ η).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ n) ξ).toLinearMap).isLinear
  simp only [ellipticCLMSet, abs_le, Set.ofPred_and, Set.ofPred_forall]
  exact (convex_iInter fun ξ => convex_halfSpace_ge (hL ξ ξ) _).inter
    (convex_iInter₂ fun η ξ => (convex_halfSpace_ge (hL η ξ) _).inter
      (convex_halfSpace_le (hL η ξ) _))

omit [DecidableEq n] in
/-- The elliptic operators with constants `λ, Λ` form a closed set. -/
theorem isClosed_ellipticCLMSet (lam Lam : ℝ) :
    IsClosed (ellipticCLMSet (n := n) lam Lam) := by
  have hc : ∀ η ξ : EuclideanSpace ℝ n, Continuous fun M :
      EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n => ⟪η, M ξ⟫_ℝ := fun η ξ =>
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  simp only [ellipticCLMSet, Set.ofPred_and, Set.ofPred_forall]
  exact IsClosed.inter (isClosed_iInter fun ξ => isClosed_le continuous_const (hc ξ ξ))
    (isClosed_iInter fun η => isClosed_iInter fun ξ =>
      isClosed_le (continuous_abs.comp (hc η ξ)) continuous_const)

/-- The operators `M` on a real inner product space with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for all `ξ` form a
closed set. -/
theorem isClosed_setOf_forall_mul_norm_sq_le_inner (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (lam : ℝ) :
    IsClosed {M : F →L[ℝ] F | ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun ξ => isClosed_le continuous_const
    ((continuous_id.clm_apply continuous_const).inner continuous_const)

/-- The operators `M` on a real inner product space with `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for all `ξ` form a
convex set. -/
theorem convex_setOf_forall_mul_norm_sq_le_inner (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (lam : ℝ) :
    Convex ℝ {M : F →L[ℝ] F | ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ} := by
  simp only [Set.ofPred_forall]
  exact convex_iInter fun ξ => convex_halfSpace_ge (f := fun M : F →L[ℝ] F => ⟪M ξ, ξ⟫_ℝ)
    ⟨fun M N => by simp [inner_add_left], fun c M => by simp [real_inner_smul_left]⟩ _

/-- The operator of a matrix is elliptic with constant `λ` and bounded by `Λ` exactly when the
matrix satisfies the pointwise conditions of `TauCeti.PDE.UniformlyEllipticOn`. -/
@[simp]
theorem toEuclideanCLM_mem_ellipticCLMSet_iff {lam Lam : ℝ} (A : Matrix n n ℝ) :
    toEuclideanCLM (𝕜 := ℝ) A ∈ ellipticCLMSet lam Lam ↔
      (∀ ξ : EuclideanSpace ℝ n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) ∧
        ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  simp only [mem_ellipticCLMSet_iff, inner_toEuclideanCLM, toQuadraticForm'_apply]

/-- A coefficient field whose operators are elliptic with constants `0 < λ ≤ Λ` at every point of
`s` is uniformly elliptic on `s`. -/
theorem uniformlyEllipticOn_of_forall_toEuclideanCLM_mem {s : Set X} {a : X → Matrix n n ℝ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (h : ∀ x ∈ s, toEuclideanCLM (𝕜 := ℝ) (a x) ∈ ellipticCLMSet lam Lam) :
    UniformlyEllipticOn s a lam Lam :=
  uniformlyEllipticOn_iff.2
    ⟨hlam, hle, fun x hx => (toEuclideanCLM_mem_ellipticCLMSet_iff _).1 (h x hx)⟩

/-- Uniform ellipticity at the single point `x`, in terms of the operator of `a x`. -/
theorem uniformlyEllipticOn_singleton_iff {a : X → Matrix n n ℝ} {lam Lam : ℝ} {x : X} :
    UniformlyEllipticOn {x} a lam Lam ↔
      0 < lam ∧ lam ≤ Lam ∧ toEuclideanCLM (𝕜 := ℝ) (a x) ∈ ellipticCLMSet lam Lam := by
  simp [uniformlyEllipticOn_iff, toEuclideanCLM_mem_ellipticCLMSet_iff]

/-- A field of symmetric matrices with `λ ‖ξ‖² ≤ ξᵀ a(x) ξ ≤ Λ ‖ξ‖²` on `s`, where `0 < λ ≤ Λ`,
is uniformly elliptic on `s` with constants `λ` and `Λ`: for a symmetric matrix, the upper bound
on the quadratic form bounds the bilinear form. -/
theorem uniformlyEllipticOn_of_isSymm {s : Set X} {a : X → Matrix n n ℝ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ Lam) (hsymm : ∀ x ∈ s, (a x).IsSymm)
    (hlow : ∀ x ∈ s, ∀ ξ : EuclideanSpace ℝ n, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hup : ∀ x ∈ s, ∀ ξ : EuclideanSpace ℝ n, (a x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) :
    UniformlyEllipticOn s a lam Lam :=
  uniformlyEllipticOn_iff.2 ⟨hlam, hle, fun x hx => ⟨hlow x hx,
    (hsymm x hx).abs_dotProduct_mulVec_le
      (fun ξ => (abs_of_nonneg
        ((by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hlow x hx ξ))).trans_le (hup x hx ξ))⟩⟩

/-- **Normalizing the principal part.** Dividing a field `A` of operators on a real inner product
space by `λ > 0` turns the bound `‖A‖ ≤ K λ` on `S` and the ellipticity constant `λ` on `W` into
the bound `K` and the ellipticity constant `1`. -/
theorem inv_smul_principal_of_le_mul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {lam : ℝ} (hlam : 0 < lam) {K : ℝ} {A : X → F →L[ℝ] F} {S W : Set X}
    (hAΛ : ∀ y ∈ S, ‖A y‖ ≤ K * lam) (hell : ∀ y ∈ W, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A y ξ, ξ⟫_ℝ) :
    (∀ y ∈ S, ‖(lam⁻¹ • A) y‖ ≤ K) ∧
      ∀ y ∈ W, ∀ ξ, 1 * ‖ξ‖ ^ 2 ≤ ⟪(lam⁻¹ • A) y ξ, ξ⟫_ℝ := by
  refine ⟨fun y hy => ?_, fun y hy ξ => ?_⟩
  · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.2 hlam).le, inv_mul_le_iff₀ hlam]
    exact (hAΛ y hy).trans_eq (mul_comm _ _)
  · rw [Pi.smul_apply, smul_apply, real_inner_smul_left, one_mul,
      le_inv_mul_iff₀ hlam]
    exact hell y hy ξ

/-- **Normalizing a constant principal part.** Dividing an operator `A` on a real inner product
space by `λ > 0` turns the bound `‖A‖ ≤ K λ` and the ellipticity constant `λ` into the bound `K`
and the ellipticity constant `1`. -/
theorem inv_smul_principal_const_of_le_mul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {lam : ℝ} (hlam : 0 < lam) {K : ℝ} {A : F →L[ℝ] F}
    (hAΛ : ‖A‖ ≤ K * lam) (hell : ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) :
    ‖lam⁻¹ • A‖ ≤ K ∧ ∀ ξ, 1 * ‖ξ‖ ^ 2 ≤ ⟪(lam⁻¹ • A) ξ, ξ⟫_ℝ :=
  have h := inv_smul_principal_of_le_mul (X := Unit) (S := Set.univ) (W := Set.univ)
    (A := fun _ => A) hlam (fun _ _ => hAΛ) (fun _ _ => hell)
  ⟨h.1 () trivial, h.2 () trivial⟩

/-- **Normalizing the principal part along a filter.** Let `A` be a field of operators on a real
inner product space with `‖A x‖ ≤ K λ` and ellipticity constant `λ > 0` for eventually all `x` along
a filter, for instance for almost every `x`. Then `λ⁻¹ • A` has the bound `K` and the ellipticity
constant `1` for eventually all `x`. -/
theorem eventually_inv_smul_principal_of_le_mul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {lam : ℝ} (hlam : 0 < lam) {K : ℝ} {A : X → F →L[ℝ] F} {l : Filter X}
    (hAΛ : ∀ᶠ x in l, ‖A x‖ ≤ K * lam) (hell : ∀ᶠ x in l, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ) :
    (∀ᶠ x in l, ‖(lam⁻¹ • A) x‖ ≤ K) ∧
      ∀ᶠ x in l, ∀ ξ, 1 * ‖ξ‖ ^ 2 ≤ ⟪(lam⁻¹ • A) x ξ, ξ⟫_ℝ :=
  Filter.eventually_and.1 <| (hAΛ.and hell).mono fun _ h =>
    inv_smul_principal_const_of_le_mul hlam h.1 h.2

end EllipticOperators

namespace UniformlyEllipticOn

variable {Ω Ω' : Set X} {a b : X → Matrix n n ℝ}
  {lam Lam lam' Lam' : ℝ}

/-- The lower ellipticity constant is positive. -/
@[grind →]
lemma pos (h : UniformlyEllipticOn Ω a lam Lam) : 0 < lam :=
  h.1

/-- The lower ellipticity constant is no larger than the upper constant. -/
@[grind →]
lemma le (h : UniformlyEllipticOn Ω a lam Lam) : lam ≤ Lam :=
  h.2.1

/-- The upper ellipticity constant is nonnegative. -/
lemma upper_nonneg (h : UniformlyEllipticOn Ω a lam Lam) : 0 ≤ Lam :=
  h.pos.le.trans h.le

/-- The lower quadratic-form bound supplied by uniform ellipticity. -/
@[grind =>]
lemma lower_bound (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    (ξ : EuclideanSpace ℝ n) :
    lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ :=
  (h.2.2 hx).1 ξ

/-- The bilinear upper bound supplied by uniform ellipticity. -/
@[grind =>]
lemma upper_bound (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    (η ξ : EuclideanSpace ℝ n) :
    |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ :=
  (h.2.2 hx).2 η ξ

/-- Uniform ellipticity implies pointwise nonnegativity of the coefficient quadratic form. -/
lemma quadraticForm_nonneg (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    (ξ : EuclideanSpace ℝ n) :
    0 ≤ (a x).toQuadraticForm' ξ := by
  exact (mul_nonneg h.pos.le (sq_nonneg ‖ξ‖)).trans (h.lower_bound hx ξ)

/-- The diagonal entries of a uniformly elliptic coefficient matrix are at most the upper
constant, so its trace is at most `card n * Λ`. -/
lemma trace_le (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) :
    (a x).trace ≤ Fintype.card n * Lam := by
  have hdiag (i : n) : a x i i ≤ Lam := by
    have h1 : |a x i i| ≤ Lam := by
      simpa using h.upper_bound hx (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
    exact (le_abs_self _).trans h1
  calc (a x).trace = ∑ i, a x i i := rfl
    _ ≤ ∑ _i : n, Lam := Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = Fintype.card n * Lam := by simp

/-- Uniform ellipticity gives a positive quadratic form on every nonzero vector. -/
lemma quadraticForm_pos (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    {ξ : EuclideanSpace ℝ n} (hξ : ξ ≠ 0) :
    0 < (a x).toQuadraticForm' ξ := by
  exact (mul_pos h.pos (sq_pos_of_ne_zero (by simpa using hξ))).trans_le
    (h.lower_bound hx ξ)

/-- Restricting the domain preserves uniform ellipticity with the same constants. -/
lemma mono_set (h : UniformlyEllipticOn Ω a lam Lam) (hΩ : Ω' ⊆ Ω) :
    UniformlyEllipticOn Ω' a lam Lam :=
  ⟨h.pos, h.le, fun {_} hx => h.2.2 (hΩ hx)⟩

/-- Weakening the lower constant and increasing the upper constant preserves uniform
ellipticity. -/
lemma mono_constants (h : UniformlyEllipticOn Ω a lam Lam) (hlam' : 0 < lam')
    (hlam'_le : lam' ≤ lam) (hLam_le : Lam ≤ Lam') :
    UniformlyEllipticOn Ω a lam' Lam' := by
  refine ⟨hlam', hlam'_le.trans (h.le.trans hLam_le), fun {x} hx => ?_⟩
  refine ⟨fun ξ => ?_, fun η ξ => ?_⟩
  · have hnorm : 0 ≤ (‖ξ‖ : ℝ) ^ 2 := sq_nonneg ‖ξ‖
    exact (mul_le_mul_of_nonneg_right hlam'_le hnorm).trans (h.lower_bound hx ξ)
  · exact (h.upper_bound hx η ξ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLam_le (norm_nonneg _))
        (norm_nonneg _))

/-- Multiplying the coefficient field by `c > 0` multiplies both ellipticity constants by `c`, so
the ratio `Λ / λ` is unchanged. -/
lemma const_smul (h : UniformlyEllipticOn Ω a lam Lam) {c : ℝ} (hc : 0 < c) :
    UniformlyEllipticOn Ω (c • a) (c * lam) (c * Lam) := by
  refine ⟨mul_pos hc h.pos, mul_le_mul_of_nonneg_left h.le hc.le, fun {x} hx => ⟨fun ξ => ?_,
    fun η ξ => ?_⟩⟩
  · rw [Pi.smul_apply, toQuadraticForm'_smul, _root_.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lower_bound hx ξ) hc.le
  · rw [Pi.smul_apply, smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hc,
      mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using h.upper_bound hx η ξ) hc.le

/-- Dividing the coefficient field by its lower ellipticity constant `λ` normalizes the
ellipticity constants to `1` and `ratio`, for any bound `Λ ≤ ratio · λ`. -/
lemma inv_smul_of_le_mul (h : UniformlyEllipticOn Ω a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) : UniformlyEllipticOn Ω (lam⁻¹ • a) 1 ratio := by
  have hell := h.const_smul (inv_pos.2 h.pos)
  rw [inv_mul_cancel₀ h.pos.ne'] at hell
  exact hell.mono_constants one_pos le_rfl ((inv_mul_le_iff₀ h.pos).2 (by linarith))

/-- A constructor when the side conditions and pointwise quadratic-form bounds are already
available separately. -/
lemma of_bounds (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hbounds : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ n,
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hupper : ∀ ⦃x⦄, x ∈ Ω → ∀ η ξ : EuclideanSpace ℝ n,
      |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    UniformlyEllipticOn Ω a lam Lam :=
  ⟨hlam, hlamLam, fun {_} hx => ⟨hbounds hx, hupper hx⟩⟩

/-- Uniform ellipticity depends only on the coefficient values on the domain. -/
lemma congr (h : UniformlyEllipticOn Ω a lam Lam) (hab : Set.EqOn b a Ω) :
    UniformlyEllipticOn Ω b lam Lam := by
  refine UniformlyEllipticOn.of_bounds h.pos h.le (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · rw [hab hx]
    exact h.lower_bound hx ξ
  · rw [hab hx]
    exact h.upper_bound hx η ξ

/-- Freezing the parameter of a family of uniformly elliptic coefficients keeps uniform
ellipticity: if every `a(·, s)` is uniformly elliptic on `Ω` with the constants `λ, Λ`, then so
is `x ↦ a(x, v x)` for every `v : X → S`. This is the frozen coefficient of a quasilinear
equation `-div (a(x, u) ∇u) = ℓ`. -/
lemma apply_of_forall {S : Type*} [Nonempty S] {a : X → S → Matrix n n ℝ}
    (h : ∀ s, UniformlyEllipticOn Ω (fun x => a x s) lam Lam) (v : X → S) :
    UniformlyEllipticOn Ω (fun x => a x (v x)) lam Lam :=
  of_bounds (h (Classical.arbitrary S)).pos (h (Classical.arbitrary S)).le
    (fun _ hx ξ => (h _).lower_bound hx ξ) (fun _ hx η ξ => (h _).upper_bound hx η ξ)

/-- Uniform ellipticity is preserved by precomposition with a map into the domain. Precomposing
with a retraction onto a subset of the domain extends a field to the whole space with the same
constants. -/
lemma comp {Y : Type*} {g : Y → X} {s : Set Y} (h : UniformlyEllipticOn Ω a lam Lam)
    (hg : Set.MapsTo g s Ω) : UniformlyEllipticOn s (a ∘ g) lam Lam :=
  of_bounds h.pos h.le (fun _ hy ξ => h.lower_bound (hg hy) ξ)
    (fun _ hy η ξ => h.upper_bound (hg hy) η ξ)

/-- At every point of the domain, uniform ellipticity gives a norm bound for the attached
matrix bilinear form. -/
@[grind =>]
lemma norm_point_matrixBilinearForm_le (h : UniformlyEllipticOn Ω a lam Lam) {x : X}
    (hx : x ∈ Ω) (η ξ : EuclideanSpace ℝ n) :
    ‖matrixBilinearForm (a x) η ξ‖ ≤ Lam * ‖η‖ * ‖ξ‖ :=
  norm_matrixBilinearForm_le_of_upper_bound (a x) (h.upper_bound hx) η ξ

/-- At every point of the domain, uniform ellipticity bounds the operator norm of the
attached matrix bilinear form by the upper ellipticity constant. -/
@[grind =>]
lemma opNorm_matrixBilinearForm_le (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) :
    ‖matrixBilinearForm (a x)‖ ≤ Lam :=
  matrixBilinearForm_opNorm_le_of_upper_bound (a x) h.upper_nonneg (h.upper_bound hx)

/-- A matrix whose form is within `δ` of a uniformly elliptic one has form norm at most `Λ + δ`. -/
lemma opNorm_matrixBilinearForm_le_add (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    {M : Matrix n n ℝ} {δ : ℝ} (hM : ‖matrixBilinearForm M - matrixBilinearForm (a x)‖ ≤ δ) :
    ‖matrixBilinearForm M‖ ≤ Lam + δ :=
  (norm_le_insert' _ (matrixBilinearForm (a x))).trans
    (add_le_add (h.opNorm_matrixBilinearForm_le hx) hM)

/-- At every point of the domain, the quadratic form is bounded above by `Λ‖ξ‖²`. -/
@[grind =>]
lemma toQuadraticForm'_le (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    (ξ : EuclideanSpace ℝ n) : (a x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 :=
  (toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq (a x) ξ).trans
    (mul_le_mul_of_nonneg_right (h.opNorm_matrixBilinearForm_le hx) (sq_nonneg _))

/-- At every point of the domain, every entry of the coefficient matrix is bounded in absolute
value by the upper ellipticity constant. -/
lemma abs_apply_le (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) (i j : n) :
    |a x i j| ≤ Lam := by
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
    h.upper_bound hx (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

open scoped InnerProductSpace in
/-- **The coefficient of a purely directional second derivative.** For every vector `e`, the
quadratic form `∑ᵢⱼ eᵢ eⱼ aⁱʲ = ⟪e, a e⟫` is at least `λ ‖e‖²` on `Ω`. When `e` is a unit vector,
this is the coefficient of `∂_e ∂_e u` in `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu`, written in an orthonormal basis that
contains `e`. -/
lemma le_sum_sum_inner_mul_inner_smul (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    (e : EuclideanSpace ℝ n) :
    lam * ‖e‖ ^ 2 ≤ ∑ i, ∑ j, (⟪e, EuclideanSpace.basisFun n ℝ i⟫_ℝ *
      ⟪e, EuclideanSpace.basisFun n ℝ j⟫_ℝ) • a x i j := by
  have hrho : ∑ i, ∑ j, (⟪e, EuclideanSpace.basisFun n ℝ i⟫_ℝ *
      ⟪e, EuclideanSpace.basisFun n ℝ j⟫_ℝ) • a x i j = matrixBilinearForm (a x) e e := by
    rw [matrixBilinearForm_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.inner_basisFun_real, EuclideanSpace.inner_basisFun_real, smul_eq_mul]
  rw [hrho, matrixBilinearForm_self]
  exact h.lower_bound hx e

/-- A symmetric uniformly elliptic coefficient matrix is positive definite. -/
lemma posDef (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) (hsymm : (a x).IsSymm) :
    (a x).PosDef :=
  Matrix.PosDef.of_toQuadraticForm' hsymm fun ξ hξ => by
    simpa using h.quadraticForm_pos hx (ξ := WithLp.toLp 2 ξ) (by simpa using hξ)

open scoped MatrixOrder in
/-- A symmetric uniformly elliptic coefficient matrix has determinant at least `λⁿ`. -/
lemma pow_card_le_det (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω)
    (hsymm : (a x).IsSymm) : lam ^ Fintype.card n ≤ (a x).det := by
  have h1 : (lam • (1 : Matrix n n ℝ)).PosSemidef := PosSemidef.one.smul h.pos.le
  have h2 : lam • (1 : Matrix n n ℝ) ≤ a x := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun ξ => ?_
    · exact isHermitian_iff_isSymm.2 (hsymm.sub (isSymm_one.smul lam))
    · have := h.lower_bound hx (WithLp.toLp 2 ξ)
      simp only [toQuadraticForm'_apply, EuclideanSpace.norm_sq_eq] at this
      simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul, sub_nonneg]
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using this
  simpa [det_smul] using h1.det_le_det h2

/-- On the domain, the bilinear forms attached to a uniformly elliptic coefficient field form a
bounded set, of operator norm at most the upper ellipticity constant. -/
lemma isBounded_image_matrixBilinearForm (h : UniformlyEllipticOn Ω a lam Lam) :
    Bornology.IsBounded ((fun x => matrixBilinearForm (a x)) '' Ω) :=
  isBounded_iff_forall_norm_le.2 ⟨Lam, by
    rintro _ ⟨x, hx, rfl⟩
    exact h.opNorm_matrixBilinearForm_le hx⟩

/-- Uniform ellipticity gives a radius-restricted pointwise bound for the coefficient
integrand. -/
@[grind =>]
lemma norm_point_matrixBilinearForm_le_mul_of_norm_le
    (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) {R S : ℝ}
    {η ξ : EuclideanSpace ℝ n} (hη : ‖η‖ ≤ R) (hξ : ‖ξ‖ ≤ S) :
    ‖matrixBilinearForm (a x) η ξ‖ ≤ Lam * R * S :=
  (matrixBilinearForm (a x)).le_of_opNorm₂_le_of_le
    (h.opNorm_matrixBilinearForm_le hx) hη hξ

/-- At every point of the domain, uniform ellipticity gives coercivity of the attached matrix
bilinear form. -/
@[grind =>]
lemma isCoercive_matrixBilinearForm (h : UniformlyEllipticOn Ω a lam Lam) {x : X} (hx : x ∈ Ω) :
    IsCoercive (matrixBilinearForm (a x)) :=
  isCoercive_matrixBilinearForm_of_lower_bound (a x) h.pos (h.lower_bound hx)

/-- Transposing the coefficient field preserves uniform ellipticity with the same constants.

The quadratic lower bound is unchanged, and the bilinear upper bound follows by swapping the
two Euclidean arguments. -/
lemma transpose (h : UniformlyEllipticOn Ω a lam Lam) :
    UniformlyEllipticOn Ω (fun x => (a x)ᵀ) lam Lam := by
  refine UniformlyEllipticOn.of_bounds h.pos h.le (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · simpa using h.lower_bound hx ξ
  · rw [Matrix.dotProduct_transpose_mulVec]
    rw [mul_right_comm]
    exact h.upper_bound hx ξ η

/-- Relabelling the rows and columns of the coefficient field by `σ : m ≃ n` preserves uniform
ellipticity with the same constants. -/
lemma submatrix {m : Type*} [Fintype m] [DecidableEq m] (h : UniformlyEllipticOn Ω a lam Lam)
    (σ : m ≃ n) : UniformlyEllipticOn Ω (fun x => (a x).submatrix σ σ) lam Lam := by
  refine UniformlyEllipticOn.of_bounds h.pos h.le (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · simpa only [← matrixBilinearForm_self, matrixBilinearForm_submatrix_apply,
      LinearIsometryEquiv.norm_map] using
      h.lower_bound hx (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ ξ)
  · simpa only [← matrixBilinearForm_apply, matrixBilinearForm_submatrix_apply,
      LinearIsometryEquiv.norm_map] using
      h.upper_bound hx (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ η)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ ξ)

/-- Replacing a coefficient field by its symmetric part preserves uniform ellipticity with
the same constants.

This lets the energy-method API pass from a nonsymmetric uniformly elliptic principal
coefficient to the symmetric coefficient with the same diagonal energy, which is the
finite-dimensional prerequisite for self-adjoint model problems. -/
lemma coefficientSymmetricPart (h : UniformlyEllipticOn Ω a lam Lam) :
    UniformlyEllipticOn Ω (fun x => coefficientSymmetricPart (a x)) lam Lam := by
  refine UniformlyEllipticOn.of_bounds h.pos h.le (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · simpa using h.lower_bound hx ξ
  · exact abs_dotProduct_coefficientSymmetricPart_mulVec_le (h.upper_bound hx) η ξ

/-- Adding a pointwise nonnegative bounded coefficient field preserves uniform ellipticity.

The lower ellipticity constant is unchanged, while the upper bilinear-form constant is
increased by the upper bound for the perturbation. This is the pointwise matrix estimate
used when an energy form is split into a uniformly elliptic principal part plus a
nonnegative bounded perturbation. -/
lemma add_nonneg (h : UniformlyEllipticOn Ω a lam Lam) {b : X → Matrix n n ℝ}
    {Mu : ℝ} (hMu : 0 ≤ Mu) (hb_nonneg : ∀ ⦃x⦄, x ∈ Ω → ∀ ξ : EuclideanSpace ℝ n,
      0 ≤ (b x).toQuadraticForm' ξ)
    (hb_upper : ∀ ⦃x⦄, x ∈ Ω → ∀ η ξ : EuclideanSpace ℝ n,
      |η ⬝ᵥ (b x *ᵥ ξ)| ≤ Mu * ‖η‖ * ‖ξ‖) :
    UniformlyEllipticOn Ω (fun x => a x + b x) lam (Lam + Mu) := by
  refine UniformlyEllipticOn.of_bounds h.pos ?_ (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · exact h.le.trans (le_add_of_nonneg_right hMu)
  · exact lower_bound_toQuadraticForm'_add (h.lower_bound hx) (hb_nonneg hx) ξ
  · exact abs_dotProduct_add_mulVec_le (h.upper_bound hx) (hb_upper hx) η ξ

/-- Adding a bounded coefficient perturbation preserves uniform ellipticity after reducing
the lower ellipticity constant by the perturbation size.

If `a` is uniformly elliptic with constants `λ, Λ` and `b` has pointwise bilinear bound
`μ`, then `a + b` is uniformly elliptic with constants `λ - μ, Λ + μ`, provided `μ < λ`.
This is the finite-dimensional coefficient stability estimate used when perturbing a
uniformly elliptic divergence-form operator. -/
lemma add_bounded (h : UniformlyEllipticOn Ω a lam Lam) {b : X → Matrix n n ℝ}
    {Mu : ℝ} (hMu_nonneg : 0 ≤ Mu) (hMu_lt : Mu < lam)
    (hb_upper : ∀ ⦃x⦄, x ∈ Ω → ∀ η ξ : EuclideanSpace ℝ n,
      |η ⬝ᵥ (b x *ᵥ ξ)| ≤ Mu * ‖η‖ * ‖ξ‖) :
    UniformlyEllipticOn Ω (fun x => a x + b x) (lam - Mu) (Lam + Mu) := by
  refine UniformlyEllipticOn.of_bounds (sub_pos.mpr hMu_lt) ?_ (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · linarith [h.le, hMu_nonneg]
  · refine lower_bound_toQuadraticForm'_add_of_lower_bound (h.lower_bound hx) ?_ ξ
    intro ζ
    exact (neg_le_neg
      (abs_toQuadraticForm'_le_of_abs_dotProduct_mulVec_le (hb_upper hx) ζ)).trans
      (neg_abs_le ((b x).toQuadraticForm' ζ))
  · exact abs_dotProduct_add_mulVec_le (h.upper_bound hx) (hb_upper hx) η ξ

/-- Adding a bounded scalar multiple of the identity preserves uniform ellipticity after
reducing the lower ellipticity constant by the scalar bound.

This is the scalar-coefficient specialization of `UniformlyEllipticOn.add_bounded`: no sign
condition is imposed on `c`, only the pointwise bound `|c x| ≤ μ`. -/
lemma add_smul_one_bounded (h : UniformlyEllipticOn Ω a lam Lam) {c : X → ℝ} {Mu : ℝ}
    (hMu_nonneg : 0 ≤ Mu) (hMu_lt : Mu < lam) (hc_abs : ∀ ⦃x⦄, x ∈ Ω → |c x| ≤ Mu) :
    UniformlyEllipticOn Ω (fun x => a x + c x • (1 : Matrix n n ℝ)) (lam - Mu)
      (Lam + Mu) :=
  h.add_bounded hMu_nonneg hMu_lt
    (fun {_} hx η ξ => abs_dotProduct_smul_one_mulVec_le_of_abs_le (hc_abs hx) η ξ)

/-- Adding a constant bounded scalar multiple of the identity preserves uniform ellipticity
after reducing the lower ellipticity constant by the absolute value bound. -/
lemma add_const_smul_one_bounded (h : UniformlyEllipticOn Ω a lam Lam) {c Mu : ℝ}
    (hMu_lt : Mu < lam) (hc_abs : |c| ≤ Mu) :
    UniformlyEllipticOn Ω (fun y => a y + c • (1 : Matrix n n ℝ)) (lam - Mu)
      (Lam + Mu) :=
  h.add_smul_one_bounded ((abs_nonneg c).trans hc_abs) hMu_lt (fun {_} _ => hc_abs)

/-- Adding a bounded nonnegative scalar multiple of the identity preserves uniform
ellipticity, with the upper constant increased by the scalar bound. -/
lemma add_smul_one (h : UniformlyEllipticOn Ω a lam Lam) {c : X → ℝ} {Mu : ℝ}
    (hMu : 0 ≤ Mu) (hc_nonneg : ∀ ⦃x⦄, x ∈ Ω → 0 ≤ c x) (hc_upper : ∀ ⦃x⦄, x ∈ Ω → c x ≤ Mu) :
    UniformlyEllipticOn Ω (fun x => a x + c x • (1 : Matrix n n ℝ)) lam (Lam + Mu) := by
  refine h.add_nonneg hMu (fun {x} hx ξ => ?_) (fun {x} hx η ξ => ?_)
  · simp only [toQuadraticForm'_smul_one]
    exact mul_nonneg (hc_nonneg hx) (sq_nonneg ‖ξ‖)
  · have hcx_abs : |c x| ≤ Mu := by
      simpa [abs_of_nonneg (hc_nonneg hx)] using hc_upper hx
    exact abs_dotProduct_smul_one_mulVec_le_of_abs_le hcx_abs η ξ

/-- Adding a constant nonnegative scalar multiple of the identity preserves uniform
ellipticity, with the upper constant increased by that scalar. -/
lemma add_const_smul_one (h : UniformlyEllipticOn Ω a lam Lam) {c : ℝ} (hc : 0 ≤ c) :
    UniformlyEllipticOn Ω (fun x => a x + c • (1 : Matrix n n ℝ)) lam (Lam + c) :=
  h.add_smul_one hc (fun {_} _ => hc) (fun {_} _ => le_rfl)

/-- **Uniform ellipticity extends to limit points** for coefficients whose bilinear forms are
continuous: if `a` is uniformly elliptic on `Ω`, and `Ω ⊆ S ⊆ closure Ω` with the bilinear forms of
`a` continuous on `S`, then `a` is uniformly elliptic on `S` with the same constants. Both defining
inequalities are closed conditions. -/
theorem of_subset_closure_of_continuousOn [TopologicalSpace X] {S : Set X}
    (h : UniformlyEllipticOn Ω a lam Lam) (hΩS : Ω ⊆ S) (hS : S ⊆ closure Ω)
    (ha : ContinuousOn (fun x => matrixBilinearForm (a x)) S) :
    UniformlyEllipticOn S a lam Lam := by
  obtain ⟨h1, h2, h3⟩ := uniformlyEllipticOn_iff.1 h
  have hcont {x : X} (hx : x ∈ S) (η ξ : EuclideanSpace ℝ n) :
      ContinuousWithinAt (fun y => matrixBilinearForm (a y) η ξ) Ω x :=
    (((ha.clm_apply continuousOn_const).clm_apply continuousOn_const) x hx).mono hΩS
  refine uniformlyEllipticOn_iff.2 ⟨h1, h2, fun x hx => ⟨fun ξ => ?_, fun η ξ => ?_⟩⟩
  · rw [← matrixBilinearForm_self]
    exact continuousWithinAt_const.closure_le (hS hx) (hcont hx ξ ξ)
      fun y hy => (matrixBilinearForm_self (a y) ξ).symm ▸ (h3 hy).1 ξ
  · rw [← matrixBilinearForm_apply]
    exact (hcont hx η ξ).abs.closure_le (hS hx) continuousWithinAt_const
      fun y hy => (matrixBilinearForm_apply (a y) η ξ).symm ▸ (h3 hy).2 η ξ

/-- **Uniform ellipticity extends to the closure** for coefficients whose bilinear forms are
continuous on the closure: both defining inequalities are closed conditions. This is
`TauCeti.PDE.UniformlyEllipticOn.of_subset_closure_of_continuousOn` with `S = closure Ω`. -/
theorem closure_of_continuousOn [TopologicalSpace X] (h : UniformlyEllipticOn Ω a lam Lam)
    (ha : ContinuousOn (fun x => matrixBilinearForm (a x)) (closure Ω)) :
    UniformlyEllipticOn (closure Ω) a lam Lam :=
  h.of_subset_closure_of_continuousOn subset_closure subset_rfl ha

end UniformlyEllipticOn

variable {Ω : Set X} {a b : X → Matrix n n ℝ}
  {lam Lam : ℝ}

/-- Equal coefficient fields on the domain give equivalent uniform-ellipticity hypotheses. -/
lemma uniformlyEllipticOn_congr (hab : Set.EqOn a b Ω) :
    UniformlyEllipticOn Ω a lam Lam ↔ UniformlyEllipticOn Ω b lam Lam := by
  constructor
  · intro h
    exact h.congr (fun x hx => (hab hx).symm)
  · intro h
    exact h.congr hab

/-- The constant identity coefficient field is uniformly elliptic with any constants
`λ ≤ 1 ≤ Λ` and `0 < λ`. This is the coefficient field of the Laplacian model problem. -/
lemma uniformlyEllipticOn_const_one (Ω : Set X) {lam Lam : ℝ} (hlam : 0 < lam)
    (hlam_one : lam ≤ 1) (hone_Lam : 1 ≤ Lam) :
    UniformlyEllipticOn Ω (fun _ => (1 : Matrix n n ℝ)) lam Lam := by
  refine UniformlyEllipticOn.of_bounds hlam (hlam_one.trans hone_Lam) (fun {x} _ ξ => ?_)
    (fun {x} _ η ξ => ?_)
  · have hnorm : 0 ≤ (‖ξ‖ : ℝ) ^ 2 := sq_nonneg ‖ξ‖
    simp only [toQuadraticForm'_one]
    simpa using mul_le_mul_of_nonneg_right hlam_one hnorm
  · rw [one_mulVec]
    calc
      |η ⬝ᵥ ξ| ≤ ‖η‖ * ‖ξ‖ := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
          abs_real_inner_le_norm η ξ
      _ ≤ Lam * ‖η‖ * ‖ξ‖ := by
        have hnorm : 0 ≤ ‖η‖ * ‖ξ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hone_Lam hnorm

/-- In particular, the identity coefficient field is uniformly elliptic with constants
`λ = Λ = 1`. -/
lemma uniformlyEllipticOn_const_one_one (Ω : Set X) :
    UniformlyEllipticOn Ω (fun _ => (1 : Matrix n n ℝ)) 1 1 :=
  uniformlyEllipticOn_const_one Ω zero_lt_one le_rfl le_rfl

/-- A constant matrix with quadratic form bounded below by `λ ‖ξ‖²`, where `λ > 0`, is uniformly
elliptic, with upper constant the larger of `λ` and the operator norm of its bilinear form. -/
lemma uniformlyEllipticOn_const (Ω : Set X) {A : Matrix n n ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ n, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A *ᵥ ξ)) :
    UniformlyEllipticOn Ω (fun _ => A) lam (max lam ‖matrixBilinearForm A‖) :=
  UniformlyEllipticOn.of_bounds hlam (le_max_left _ _)
    (fun _ _ ξ => by simpa [Matrix.toQuadraticForm'_apply] using hA ξ)
    (fun _ _ η ξ => by
      simpa [Real.norm_eq_abs] using (matrixBilinearForm A).le_of_opNorm₂_le_of_le
        (le_max_right lam _) le_rfl le_rfl)

/-- A constant coefficient field uniformly elliptic on a nonempty set is uniformly elliptic on
every set. -/
lemma UniformlyEllipticOn.const_of_mem {A : Matrix n n ℝ}
    (h : UniformlyEllipticOn Ω (fun _ => A) lam Lam) {x : X} (hx : x ∈ Ω) (S : Set X) :
    UniformlyEllipticOn S (fun _ => A) lam Lam :=
  uniformlyEllipticOn_iff.2 ⟨h.pos, h.le, fun _ _ => (uniformlyEllipticOn_iff.1 h).2.2 hx⟩

/-- An isotropic scalar coefficient field is uniformly elliptic when its scalar coefficient
lies between constants `0 < λ ≤ Λ`.

This packages the common model `a(x) = c(x) I`: if `0 < λ ≤ Λ` and `λ ≤ c x ≤ Λ` on `Ω`, then
`c x • 1` satisfies the lower quadratic bound and the bilinear upper bound with constants `λ` and
`Λ`. -/
lemma uniformlyEllipticOn_smul_one (Ω : Set X) (c : X → ℝ) {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hbound : ∀ ⦃x⦄, x ∈ Ω → lam ≤ c x ∧ c x ≤ Lam) :
    UniformlyEllipticOn Ω (fun x => c x • (1 : Matrix n n ℝ)) lam Lam := by
  refine UniformlyEllipticOn.of_bounds hlam hlamLam (fun {x} hx ξ => ?_)
    (fun {x} hx η ξ => ?_)
  · simp only [toQuadraticForm'_smul_one]
    exact mul_le_mul_of_nonneg_right (hbound hx).1 (sq_nonneg ‖ξ‖)
  · have hcx_nonneg : 0 ≤ c x := hlam.le.trans (hbound hx).1
    have hcx_abs : |c x| ≤ Lam := by simpa [abs_of_nonneg hcx_nonneg] using (hbound hx).2
    exact abs_dotProduct_smul_one_mulVec_le_of_abs_le hcx_abs η ξ

/-- A constant positive isotropic coefficient field is uniformly elliptic with matching
lower and upper constants. -/
lemma uniformlyEllipticOn_const_smul_one_self (Ω : Set X) {c : ℝ} (hc : 0 < c) :
    UniformlyEllipticOn Ω (fun _ => c • (1 : Matrix n n ℝ)) c c :=
  uniformlyEllipticOn_smul_one Ω (fun _ => c) hc le_rfl (fun {_} _ => ⟨le_rfl, le_rfl⟩)

/-- A constant isotropic coefficient field is uniformly elliptic for any explicit constants
`λ ≤ c ≤ Λ` with `0 < λ`. -/
lemma uniformlyEllipticOn_const_smul_one (Ω : Set X) {c lam Lam : ℝ} (hlam : 0 < lam)
    (hlamc : lam ≤ c) (hcLam : c ≤ Lam) :
    UniformlyEllipticOn Ω (fun _ => c • (1 : Matrix n n ℝ)) lam Lam :=
  uniformlyEllipticOn_smul_one Ω (fun _ => c) hlam (hlamc.trans hcLam)
    (fun {_} _ => ⟨hlamc, hcLam⟩)

/-- **Filling in a coefficient field.** For `0 < λ ≤ Λ`, every coefficient field `a` agrees, at all
points where it is elliptic with constants `λ, Λ`, with a field elliptic with these constants at
every point. -/
theorem exists_uniformlyEllipticOn_univ_and_forall_eq {lam Lam : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ Lam) (a : X → Matrix n n ℝ) :
    ∃ a' : X → Matrix n n ℝ, UniformlyEllipticOn Set.univ a' lam Lam ∧
      ∀ x, UniformlyEllipticOn {x} a lam Lam → a' x = a x := by
  classical
  refine ⟨fun x => if UniformlyEllipticOn {x} a lam Lam then a x else lam • 1,
    uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hlam hle fun x _ => ?_,
    fun x hx => ite_eq_left hx⟩
  by_cases hx : UniformlyEllipticOn {x} a lam Lam
  · simpa only [ite_eq_left hx] using (uniformlyEllipticOn_singleton_iff.1 hx).2.2
  · simpa only [ite_eq_right hx] using (uniformlyEllipticOn_singleton_iff.1
      (uniformlyEllipticOn_const_smul_one (n := n) {x} hlam le_rfl hle)).2.2

/-- **Interpolating two uniformly elliptic fields.** Let `a` be uniformly elliptic on `Ω` and `b`
on the whole space, with the same constants `λ, Λ`, and let `χ` take values in `[0, 1]` and vanish
off `Ω`. Then `χ a + (1 - χ) b` is uniformly elliptic on the whole space with the same constants.

It agrees with `a` where `χ = 1`, so this extends a coefficient field given on `Ω` to the whole
space without changing it near a compact subset of `Ω`. -/
lemma UniformlyEllipticOn.smul_add_one_sub_smul (ha : UniformlyEllipticOn Ω a lam Lam)
    (hb : UniformlyEllipticOn Set.univ b lam Lam) {χ : X → ℝ} (hχ : ∀ x, χ x ∈ Set.Icc 0 1)
    (hχΩ : ∀ x ∉ Ω, χ x = 0) :
    UniformlyEllipticOn Set.univ (fun x => χ x • a x + (1 - χ x) • b x) lam Lam := by
  refine UniformlyEllipticOn.of_bounds ha.pos ha.le (fun {x} _ ξ => ?_) (fun {x} _ η ξ => ?_)
  · -- Off `Ω` the weight `χ x` vanishes, so the bound for `a` is only needed on `Ω`.
    have hA : χ x * (lam * ‖ξ‖ ^ 2) ≤ χ x * (a x).toQuadraticForm' ξ := by
      by_cases hx : x ∈ Ω
      · exact mul_le_mul_of_nonneg_left (ha.lower_bound hx ξ) (hχ x).1
      · simp [hχΩ x hx]
    have hB := mul_le_mul_of_nonneg_left (hb.lower_bound (Set.mem_univ x) ξ)
      (sub_nonneg.2 (hχ x).2)
    rw [toQuadraticForm'_add, _root_.add_apply, toQuadraticForm'_smul,
      toQuadraticForm'_smul]
    simp only [_root_.smul_apply, smul_eq_mul]
    linarith
  · have hA : χ x * |η ⬝ᵥ (a x *ᵥ ξ)| ≤ χ x * (Lam * ‖η‖ * ‖ξ‖) := by
      by_cases hx : x ∈ Ω
      · exact mul_le_mul_of_nonneg_left (ha.upper_bound hx η ξ) (hχ x).1
      · simp [hχΩ x hx]
    have hB := mul_le_mul_of_nonneg_left (hb.upper_bound (Set.mem_univ x) η ξ)
      (sub_nonneg.2 (hχ x).2)
    rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    calc |χ x * (η ⬝ᵥ (a x *ᵥ ξ)) + (1 - χ x) * (η ⬝ᵥ (b x *ᵥ ξ))|
        ≤ χ x * |η ⬝ᵥ (a x *ᵥ ξ)| + (1 - χ x) * |η ⬝ᵥ (b x *ᵥ ξ)| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hχ x).1, abs_of_nonneg (sub_nonneg.2 (hχ x).2)]
      _ ≤ Lam * ‖η‖ * ‖ξ‖ := by linarith

/-- If `a` is uniformly elliptic on `s` with lower constant `λ`, then on `s` the reciprocal of the
quadratic form `a(x)(w, w)` is bounded by `(λ ‖w‖²)⁻¹`. -/
theorem norm_inv_matrixBilinearForm_self_le {s : Set X} (ha : UniformlyEllipticOn s a lam Lam)
    {x : X} (hx : x ∈ s) (w : EuclideanSpace ℝ n) :
    ‖(matrixBilinearForm (a x) w w)⁻¹‖ ≤ (lam * ‖w‖ ^ 2)⁻¹ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hm : 0 < lam * ‖w‖ ^ 2 := mul_pos ha.pos (pow_pos (norm_pos_iff.2 hw) 2)
  have hcm : lam * ‖w‖ ^ 2 ≤ matrixBilinearForm (a x) w w := by
    simpa only [matrixBilinearForm_self] using ha.lower_bound hx w
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hm.trans_le hcm)]
  exact inv_anti₀ hm hcm

end PDE

end TauCeti
