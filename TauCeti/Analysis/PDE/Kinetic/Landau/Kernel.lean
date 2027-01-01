/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The Landau collision kernel

For a function `α : ℝ → ℝ`, the *Landau collision kernel* on Euclidean space is the matrix field
`a(z) = α(|z|) (|z|² I - z ⊗ z)`. It is the diffusion matrix of the Landau equation of plasma
physics, where `z` is the relative velocity of two colliding particles; the power laws
`α(r) = r ^ γ` are the usual choices, and `γ = -3` in dimension three is the Coulomb interaction.

Up to the scalar `α(|z|) |z|²`, the matrix `a(z)` is the orthogonal projection onto the hyperplane
orthogonal to `z`. In particular `a(z)` annihilates `z`, it is positive semidefinite where
`α(|z|) ≥ 0`, and for `z ≠ 0` it has rank `d - 1` in dimension `d` where `α(|z|) ≠ 0`.

The main result is the formula for the row divergence of `a`: in dimension `d`, at a point `z ≠ 0`
where `α` is differentiable at `|z|`,
`∑ⱼ ∂ⱼ aᵢⱼ(z) = -(d - 1) α(|z|) zᵢ`.
No derivative of `α` appears, since differentiating `α(|z|)` produces a multiple of `z`, which
`a(z)` annihilates. This vector field is the drift coefficient of the Landau equation in
divergence form.

## Main definitions

* `TauCeti.landauKernel`: the Landau collision kernel `α(|z|) (|z|² I - z ⊗ z)`.

## Main results

* `TauCeti.toEuclideanLin_landauKernel`: `a(z)` is `α(|z|) |z|²` times the orthogonal projection
  onto the orthogonal complement of `z`.
* `TauCeti.posSemidef_landauKernel`, `TauCeti.rank_landauKernel`, `TauCeti.trace_landauKernel`:
  positivity, rank `d - 1`, and trace `(d - 1) α(|z|) |z|²`.
* `TauCeti.landauKernel_rpow_smul`: homogeneity of degree `γ + 2` for `α(r) = r ^ γ`.
* `TauCeti.landauKernel_toLp_mulVec`: equivariance `a(R z) = R a(z) Rᵀ` under orthogonal `R`.
* `TauCeti.hasFDerivAt_landauKernel_apply`: the derivative of the entries of `a`.
* `TauCeti.sum_fderiv_landauKernel`: the row divergence `-(d - 1) α(|z|) z` of `a`.

## References

* N. Guillen, L. Silvestre, *The Landau equation does not blow up*, Acta Math. 234 (2025),
  equations (1.1) and (1.2), [arXiv:2311.09420](https://arxiv.org/abs/2311.09420).
-/

public section

namespace TauCeti

open Matrix Module
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Landau collision kernel** `α(|z|) (|z|² I - z ⊗ z)` of a function `α : ℝ → ℝ`, a matrix
field on Euclidean space. -/
noncomputable def landauKernel (α : ℝ → ℝ) (z : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  α ‖z‖ • (‖z‖ ^ 2 • (1 : Matrix ι ι ℝ) - vecMulVec z z)

theorem landauKernel_def (α : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    landauKernel α z = α ‖z‖ • (‖z‖ ^ 2 • (1 : Matrix ι ι ℝ) - vecMulVec z z) :=
  (rfl)

/-- The entries of the Landau kernel are `α(|z|) (|z|² δᵢⱼ - zᵢ zⱼ)`. -/
theorem landauKernel_apply (α : ℝ → ℝ) (z : EuclideanSpace ℝ ι) (i j : ι) :
    landauKernel α z i j = α ‖z‖ * (‖z‖ ^ 2 * (1 : Matrix ι ι ℝ) i j - z i * z j) := by
  simp [landauKernel_def, vecMulVec_apply]

@[simp]
theorem landauKernel_zero (α : ℝ → ℝ) : landauKernel α (0 : EuclideanSpace ℝ ι) = 0 := by
  ext i j
  simp [landauKernel_apply]

@[simp]
theorem landauKernel_neg (α : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    landauKernel α (-z) = landauKernel α z := by
  ext i j
  simp [landauKernel_apply]

theorem isSymm_landauKernel (α : ℝ → ℝ) (z : EuclideanSpace ℝ ι) : (landauKernel α z).IsSymm := by
  simp [IsSymm, landauKernel_def, transpose_vecMulVec]

/-! ### The kernel as a multiple of a projection -/

/-- The Landau kernel acts by `a(z) w = α(|z|) (|z|² w - (z ⬝ w) z)`. -/
theorem landauKernel_mulVec (α : ℝ → ℝ) (z : EuclideanSpace ℝ ι) (w : ι → ℝ) :
    landauKernel α z *ᵥ w = α ‖z‖ • (‖z‖ ^ 2 • w - (z ⬝ᵥ w) • ⇑z) := by
  simp [landauKernel_def, smul_mulVec, sub_mulVec, vecMulVec_mulVec]

/-- The Landau kernel at `z` annihilates `z`. -/
@[simp]
theorem landauKernel_mulVec_self (α : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    landauKernel α z *ᵥ z = 0 := by
  simp [landauKernel_mulVec, EuclideanSpace.dotProduct_ofLp_self]

/-- The Landau kernel at `z` multiplies the vectors orthogonal to `z` by `α(|z|) |z|²`. -/
theorem landauKernel_mulVec_of_dotProduct_eq_zero (α : ℝ → ℝ) {z : EuclideanSpace ℝ ι}
    {w : ι → ℝ} (h : z ⬝ᵥ w = 0) : landauKernel α z *ᵥ w = (α ‖z‖ * ‖z‖ ^ 2) • w := by
  simp [landauKernel_mulVec, h, smul_smul]

/-- The Landau kernel at `z` is `α(|z|) |z|²` times the orthogonal projection onto the orthogonal
complement of `z`. -/
theorem toEuclideanLin_landauKernel (α : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    toEuclideanLin (landauKernel α z) =
      (α ‖z‖ * ‖z‖ ^ 2) • ((ℝ ∙ z)ᗮ.starProjection : EuclideanSpace ℝ ι →ₗ[ℝ] _) := by
  refine LinearMap.ext fun w ↦ WithLp.ofLp_injective 2 ?_
  have h : ‖z‖ ^ 2 • (ℝ ∙ z).starProjection w = ⟪z, w⟫ • z := by
    simpa using Submodule.smul_starProjection_singleton ℝ (v := z) w
  simp [h, landauKernel_mulVec, mul_smul, smul_sub, EuclideanSpace.ofLp_dotProduct_ofLp]

/-- The Landau kernel is positive semidefinite where `α` is nonnegative. -/
theorem posSemidef_landauKernel {α : ℝ → ℝ} {z : EuclideanSpace ℝ ι} (hα : 0 ≤ α ‖z‖) :
    (landauKernel α z).PosSemidef := by
  rw [← isPositive_toEuclideanLin_iff, toEuclideanLin_landauKernel]
  exact (ContinuousLinearMap.IsPositive.of_isStarProjection
    isStarProjection_starProjection).toLinearMap.smul_of_nonneg (by positivity)

/-- The Landau kernel has rank `d - 1` away from the origin, where `α` does not vanish. -/
theorem rank_landauKernel {α : ℝ → ℝ} {z : EuclideanSpace ℝ ι} (hz : z ≠ 0) (hα : α ‖z‖ ≠ 0) :
    (landauKernel α z).rank = Fintype.card ι - 1 := by
  have hc : α ‖z‖ * ‖z‖ ^ 2 ≠ 0 := mul_ne_zero hα (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))
  have h := (ℝ ∙ z).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hz, finrank_euclideanSpace] at h
  rw [rank_eq_finrank_range_toEuclideanLin, toEuclideanLin_landauKernel,
    LinearMap.range_smul _ _ hc, Submodule.range_starProjection]
  omega

/-- The trace of the Landau kernel is `(d - 1) α(|z|) |z|²`. -/
theorem trace_landauKernel (α : ℝ → ℝ) (z : EuclideanSpace ℝ ι) :
    (landauKernel α z).trace = ((Fintype.card ι : ℝ) - 1) * (α ‖z‖ * ‖z‖ ^ 2) := by
  simp only [landauKernel_def, trace_smul, trace_sub, trace_one, trace_vecMulVec,
    EuclideanSpace.dotProduct_ofLp_self, smul_eq_mul]
  ring

/-! ### Scaling and rotations -/

/-- Dilating the argument by `c` multiplies the Landau kernel by `c²` and rescales `α` by `|c|`. -/
theorem landauKernel_smul (α : ℝ → ℝ) (c : ℝ) (z : EuclideanSpace ℝ ι) :
    landauKernel α (c • z) = c ^ 2 • landauKernel (fun r ↦ α (|c| * r)) z := by
  ext i j
  simp only [landauKernel_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.smul_apply,
    smul_eq_mul, Matrix.smul_apply]
  ring

/-- For the power law `α(r) = r ^ γ` the Landau kernel is homogeneous of degree `γ + 2`. -/
theorem landauKernel_rpow_smul (γ : ℝ) {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ ι) :
    landauKernel (· ^ γ) (c • z) = c ^ (γ + 2) • landauKernel (· ^ γ) z := by
  rw [landauKernel_smul, Real.rpow_add hc, Real.rpow_two]
  ext i j
  simp only [landauKernel_apply, Matrix.smul_apply, smul_eq_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (norm_nonneg z)]
  ring

/-- The Landau kernel is equivariant under orthogonal matrices: `a(R z) = R a(z) Rᵀ`. -/
theorem landauKernel_toLp_mulVec (α : ℝ → ℝ) {R : Matrix ι ι ℝ} (hR : R ∈ orthogonalGroup ι ℝ)
    (z : EuclideanSpace ℝ ι) :
    landauKernel α (WithLp.toLp 2 (R *ᵥ z)) = R * landauKernel α z * Rᵀ := by
  have hmul : R * Rᵀ = 1 := (mem_orthogonalGroup_iff ι ℝ).1 hR
  have hmul' : Rᴴ * R = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, (mem_orthogonalGroup_iff' ι ℝ).1 hR]
  have hnorm : ‖WithLp.toLp 2 (R *ᵥ z)‖ = ‖z‖ :=
    norm_toLp_mulVec_of_conjTranspose_mul_self hmul' z
  simp [landauKernel_def, hnorm, mul_sub, sub_mul, hmul, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose]

/-! ### The row divergence -/

/-- The derivative of the entries of the Landau kernel at a point `z ≠ 0`, for `α` differentiable
at `|z|`. The first term differentiates `|z|² δᵢⱼ - zᵢ zⱼ` and the second `α(|z|)`. -/
theorem hasFDerivAt_landauKernel_apply {α : ℝ → ℝ} {α' : ℝ} {z : EuclideanSpace ℝ ι} (hz : z ≠ 0)
    (hα : HasDerivAt α α' ‖z‖) (i j : ι) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ landauKernel α y i j)
      (α ‖z‖ • ((2 * (1 : Matrix ι ι ℝ) i j) • innerSL ℝ z -
          (z i • EuclideanSpace.proj j + z j • EuclideanSpace.proj i)) +
        ((‖z‖ ^ 2 * (1 : Matrix ι ι ℝ) i j - z i * z j) * (α' * ‖z‖⁻¹)) • innerSL ℝ z) z := by
  have hcoord (k : ι) : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hnorm := hα.comp_hasFDerivAt z ((hasFDerivAt_id z).norm hz)
  have hsq := ((hasFDerivAt_id z).norm_sq).mul_const ((1 : Matrix ι ι ℝ) i j)
  simp only [landauKernel_apply]
  refine (hnorm.mul (hsq.sub ((hcoord i).mul (hcoord j)))).congr_fderiv ?_
  ext v
  simp
  ring

/-- **Divergence of the Landau kernel.** At a point `z ≠ 0` such that `α` is differentiable at
`|z|`, the rows of the Landau kernel `a` in dimension `d` have divergence
`∑ⱼ ∂ⱼ aᵢⱼ(z) = -(d - 1) α(|z|) zᵢ`. The derivative of `α` does not contribute. -/
theorem sum_fderiv_landauKernel {α : ℝ → ℝ} {z : EuclideanSpace ℝ ι} (hz : z ≠ 0)
    (hα : DifferentiableAt ℝ α ‖z‖) (i : ι) :
    ∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ landauKernel α y i j) z
        (EuclideanSpace.single j 1) =
      -((Fintype.card ι : ℝ) - 1) * α ‖z‖ * z i := by
  have hsq : ∑ j, z j * z j = ‖z‖ ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq, ← sq]
  have hterm (j : ι) : fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ landauKernel α y i j) z
      (EuclideanSpace.single j 1) =
      α ‖z‖ * ((1 : Matrix ι ι ℝ) i j * z j - z i) +
        deriv α ‖z‖ * ‖z‖⁻¹ * (‖z‖ ^ 2 * ((1 : Matrix ι ι ℝ) i j * z j) - z i * (z j * z j)) := by
    rw [(hasFDerivAt_landauKernel_apply hz hα.hasDerivAt i j).fderiv]
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · simp [hij]
      ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsq]
  simp [Matrix.one_apply]
  ring

/-- The divergence of the Landau kernel for the power law `α(r) = r ^ γ`. -/
theorem sum_fderiv_landauKernel_rpow (γ : ℝ) {z : EuclideanSpace ℝ ι} (hz : z ≠ 0) (i : ι) :
    ∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ landauKernel (· ^ γ) y i j) z
        (EuclideanSpace.single j 1) =
      -((Fintype.card ι : ℝ) - 1) * ‖z‖ ^ γ * z i :=
  sum_fderiv_landauKernel hz
    (Real.differentiableAt_rpow_const_of_ne γ (norm_ne_zero_iff.2 hz)) i

/-- For the Coulomb interaction, `α(r) = r⁻³` in dimension three, the divergence of the Landau
kernel is `-2 z / |z|³`. -/
theorem sum_fderiv_landauKernel_coulomb {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) (i : Fin 3) :
    ∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ landauKernel (· ^ (-3 : ℝ)) y i j) z
        (EuclideanSpace.single j 1) =
      -2 * z i / ‖z‖ ^ 3 := by
  rw [sum_fderiv_landauKernel_rpow _ hz, Real.rpow_neg (norm_nonneg z), Fintype.card_fin]
  norm_num
  ring

end TauCeti
