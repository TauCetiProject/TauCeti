/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The hat operator and leverages of a linear model

For a design `X : E →ₗ[𝕜] F` into an inner product space, the *hat operator* is the orthogonal
projection `H = (LinearMap.range X).starProjection` onto the range of `X`, mapping an observation
`y` to its fitted value `H y`.

The hat operator fixes the column space (`H X = X`), is symmetric and idempotent, and equals the
identity exactly when `X` is surjective. On a finite-dimensional observation space `F`, its trace
is the rank `dim (range X)` of the design, and the trace of the residual-maker `id - H` is
`dim F - dim (range X)`.

When `E` and `F` are finite-dimensional inner product spaces, the Gram operator `X† X` has the same
kernel as `X` (`LinearMap.ker_adjoint_comp_self`) and is therefore invertible (equivalently
bijective, or surjective) precisely when `X` is injective. For an injective design, the hat
operator admits the explicit formula `H = X (X† X)⁻¹ X†`, and `b` is a least-squares solution for
`y` if and only if `b = (X† X)⁻¹ X† y`. Both statements are first proved for any left inverse `T`
of `X† X` and then specialized to `LinearEquiv.ofBijective` and `Ring.inverse`.

For any subspace `L` admitting an orthogonal projection and any vector `e`, the leverage
`⟪e, P_L e⟫` equals `‖P_L e‖ ^ 2`. Over `ℝ`, it satisfies `0 ≤ ⟪e, P_L e⟫ ≤ ‖e‖ ^ 2`, lies in
`[0, 1]` whenever `‖e‖ ≤ 1` (in particular for every unit vector), vanishes exactly when `e ∈ Lᗮ`,
and attains `‖e‖ ^ 2` (or `1` for unit `e`) exactly when `e ∈ L`. Over any finite orthonormal basis
`(eᵢ)` of `F`, the leverages `⟪eᵢ, P_L eᵢ⟫` sum to `dim L`.

## Main statements

* `LinearMap.starProjection_range_apply`, `LinearMap.starProjection_range_comp`: `H (X b) = X b`
  and `H ∘ₗ X = X`.
* `LinearMap.isSymmetric_starProjection_range`, `LinearMap.isIdempotentElem_starProjection_range`,
  `LinearMap.starProjection_range_comp_self`: symmetry and idempotence of the hat operator.
* `LinearMap.starProjection_range_eq_id_iff`: `H = id` if and only if `X` is surjective.
* `LinearMap.trace_starProjection_range`, `LinearMap.trace_id_sub_starProjection_range`,
  `Submodule.trace_id_sub_starProjection`: `tr H = dim (range X)` and
  `tr (id - H) = dim F - dim (range X)`.
* `LinearMap.bijective_adjoint_comp_self_iff`, `LinearMap.isUnit_adjoint_comp_self_iff`,
  `LinearMap.surjective_adjoint_comp_self_iff`: `X† X` is invertible if and only if `X` is
  injective.
* `LinearMap.starProjection_range_eq_of_comp_adjoint_comp_self`,
  `LinearMap.isLeastSquares_iff_eq_of_comp_adjoint_comp_self`: `H = X T X†` and
  `IsLeastSquares X y b ↔ b = T (X† y)` for any left inverse `T` of `X† X`.
* `LinearMap.starProjection_range_eq_of_injective`,
  `LinearMap.starProjection_range_toLinearMap_eq_of_injective`,
  `LinearMap.isLeastSquares_iff_eq_of_injective`: explicit `LinearEquiv.ofBijective` forms of
  `H = X (X† X)⁻¹ X†` and `β̂(y) = (X† X)⁻¹ X† y` for an injective design.
* `LinearMap.starProjection_range_eq_comp_ringInverse_comp_adjoint`,
  `LinearMap.isLeastSquares_iff_eq_ringInverse_adjoint`: `Ring.inverse` forms of the same formulas.
* `Submodule.inner_starProjection_self_eq_norm_sq_to_K`,
  `Submodule.inner_starProjection_self_eq_norm_sq`,
  `Submodule.inner_starProjection_self_nonneg`,
  `Submodule.inner_starProjection_self_le_norm_sq`,
  `Submodule.inner_starProjection_self_mem_Icc`,
  `Submodule.inner_starProjection_self_eq_zero_iff`,
  `Submodule.inner_starProjection_self_eq_norm_sq_iff`,
  `Submodule.inner_starProjection_self_eq_one_iff`,
  `Submodule.sum_inner_starProjection_orthonormalBasis`: leverage identities, bounds, extreme
  cases, and sum over an orthonormal basis.

## References

* D. Chua, *Part IB Statistics*, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  Section 3.1, p. 39.
* C. R. Shalizi, *The Truth About Linear Regression*, draft of 20 October 2025, Section 12.3,
  p. 208.
-/

public section

open scoped InnerProductSpace

namespace Submodule

section Trace

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F]

/-- The trace of the orthogonal projection onto `L` is `dim L` (internal helper). -/
private theorem trace_starProjection_eq_finrank (L : Submodule 𝕜 F) :
    LinearMap.trace 𝕜 F L.starProjection.toLinearMap = (Module.finrank 𝕜 L : 𝕜) := by
  have hL : IsIdempotentElem L.starProjection.toLinearMap :=
    L.isSymmetricProjection_starProjection.isIdempotentElem
  have h := (LinearMap.IsIdempotentElem.isProj_range _ hL).trace
  rwa [L.range_starProjection] at h

/-- The trace of the complementary projection `id - P_L` onto `Lᗮ` is `dim F - dim L`. -/
theorem trace_id_sub_starProjection (L : Submodule 𝕜 F) :
    LinearMap.trace 𝕜 F (LinearMap.id - L.starProjection.toLinearMap) =
      (Module.finrank 𝕜 F : 𝕜) - (Module.finrank 𝕜 L : 𝕜) := by
  rw [map_sub, LinearMap.trace_id, trace_starProjection_eq_finrank]

end Trace

section Leverages

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The leverage `⟪e, P_L e⟫` equals `‖P_L e‖ ^ 2` in the scalar field `𝕜`. In particular, it is
real and nonnegative even over `ℂ`. -/
theorem inner_starProjection_self_eq_norm_sq_to_K (L : Submodule 𝕜 F) [L.HasOrthogonalProjection]
    (e : F) : ⟪e, L.starProjection e⟫_𝕜 = (‖L.starProjection e‖ : 𝕜) ^ 2 := by
  have h : ⟪e, L.starProjection e⟫_𝕜 = ⟪L.starProjection e, L.starProjection e⟫_𝕜 := by
    rw [L.inner_starProjection_left_eq_right,
      L.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem e)]
  rw [h, inner_self_eq_norm_sq_to_K]

/-- The real part of the leverage `⟪e, P_L e⟫` equals `‖P_L e‖ ^ 2`. -/
theorem re_inner_starProjection_self_eq_norm_sq (L : Submodule 𝕜 F) [L.HasOrthogonalProjection]
    (e : F) : RCLike.re ⟪e, L.starProjection e⟫_𝕜 = ‖L.starProjection e‖ ^ 2 := by
  rw [L.inner_starProjection_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- For any finite orthonormal basis `(eᵢ)` of `F`, the leverages `⟪eᵢ, P_L eᵢ⟫` sum to the
dimension of `L`. -/
theorem sum_inner_starProjection_orthonormalBasis {ι : Type*} [Fintype ι] (L : Submodule 𝕜 F)
    [L.HasOrthogonalProjection] (b : OrthonormalBasis ι 𝕜 F) :
    ∑ i, ⟪b i, L.starProjection (b i)⟫_𝕜 = (Module.finrank 𝕜 L : 𝕜) := by
  have : FiniteDimensional 𝕜 F := b.toBasis.finiteDimensional_of_finite
  simpa only [ContinuousLinearMap.coe_coe] using
    (LinearMap.trace_eq_sum_inner L.starProjection.toLinearMap b).symm.trans
      (trace_starProjection_eq_finrank L)

end Leverages

section RealLeverages

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Over `ℝ`, the leverage `⟪e, P_L e⟫` equals the squared norm `‖P_L e‖ ^ 2`. -/
theorem inner_starProjection_self_eq_norm_sq (L : Submodule ℝ F) [L.HasOrthogonalProjection]
    (e : F) : ⟪e, L.starProjection e⟫_ℝ = ‖L.starProjection e‖ ^ 2 := by
  simpa using L.inner_starProjection_self_eq_norm_sq_to_K e

/-- Over `ℝ`, the leverage `⟪e, P_L e⟫` is nonnegative. -/
theorem inner_starProjection_self_nonneg (L : Submodule ℝ F) [L.HasOrthogonalProjection]
    (e : F) : 0 ≤ ⟪e, L.starProjection e⟫_ℝ := by
  rw [L.inner_starProjection_self_eq_norm_sq]
  positivity

/-- Over `ℝ`, the leverage `⟪e, P_L e⟫` is at most `‖e‖ ^ 2`. -/
theorem inner_starProjection_self_le_norm_sq (L : Submodule ℝ F) [L.HasOrthogonalProjection]
    (e : F) : ⟪e, L.starProjection e⟫_ℝ ≤ ‖e‖ ^ 2 := by
  rw [L.inner_starProjection_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.norm_starProjection_apply_le e) 2

/-- For any vector `e` of norm at most `1` (in particular, any unit vector), the leverage
`⟪e, P_L e⟫` lies in `[0, 1]`. -/
theorem inner_starProjection_self_mem_Icc (L : Submodule ℝ F) [L.HasOrthogonalProjection]
    {e : F} (he : ‖e‖ ≤ 1) : ⟪e, L.starProjection e⟫_ℝ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨L.inner_starProjection_self_nonneg e,
    (L.inner_starProjection_self_le_norm_sq e).trans (pow_le_one₀ (norm_nonneg e) he)⟩

/-- The leverage `⟪e, P_L e⟫` vanishes if and only if `e` is orthogonal to `L`. -/
theorem inner_starProjection_self_eq_zero_iff (L : Submodule ℝ F) [L.HasOrthogonalProjection]
    {e : F} : ⟪e, L.starProjection e⟫_ℝ = 0 ↔ e ∈ Lᗮ := by
  rw [L.inner_starProjection_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero,
    L.starProjection_apply_eq_zero_iff]

/-- The leverage `⟪e, P_L e⟫` attains `‖e‖ ^ 2` if and only if `e ∈ L`. -/
theorem inner_starProjection_self_eq_norm_sq_iff (L : Submodule ℝ F) [L.HasOrthogonalProjection]
    {e : F} : ⟪e, L.starProjection e⟫_ℝ = ‖e‖ ^ 2 ↔ e ∈ L := by
  rw [L.inner_starProjection_self_eq_norm_sq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    L.mem_iff_norm_starProjection]

/-- For a unit vector `e` (`‖e‖ = 1`), the leverage `⟪e, P_L e⟫` equals `1` if and only if
`e ∈ L`. -/
theorem inner_starProjection_self_eq_one_iff (L : Submodule ℝ F) [L.HasOrthogonalProjection]
    {e : F} (he : ‖e‖ = 1) : ⟪e, L.starProjection e⟫_ℝ = 1 ↔ e ∈ L := by
  simpa [he] using L.inner_starProjection_self_eq_norm_sq_iff (e := e)

end RealLeverages

end Submodule

namespace LinearMap

section HatProperties

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The hat operator fixes every vector in the column space of the design: `H (X b) = X b`. -/
@[simp]
theorem starProjection_range_apply (X : E →ₗ[𝕜] F) [(range X).HasOrthogonalProjection] (b : E) :
    (range X).starProjection (X b) = X b :=
  Submodule.starProjection_eq_self_iff.mpr (mem_range_self X b)

/-- Composing the hat operator with the design reproduces the design: `H ∘ₗ X = X`. -/
@[simp]
theorem starProjection_range_comp (X : E →ₗ[𝕜] F) [(range X).HasOrthogonalProjection] :
    (range X).starProjection.toLinearMap ∘ₗ X = X :=
  LinearMap.ext fun b ↦ starProjection_range_apply X b

/-- The orthogonal-complement projection kills every value of `X`. -/
theorem starProjection_orthogonal_range_apply (X : E →ₗ[𝕜] F) [(range X).HasOrthogonalProjection]
    (b : E) : (range X)ᗮ.starProjection (X b) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (mem_range_self X b)

/-- Composing the orthogonal-complement projection with the design yields zero. -/
@[simp]
theorem starProjection_orthogonal_range_comp (X : E →ₗ[𝕜] F) [(range X).HasOrthogonalProjection] :
    (range X)ᗮ.starProjection.toLinearMap ∘ₗ X = 0 :=
  LinearMap.ext fun b ↦ starProjection_orthogonal_range_apply X b

/-- The hat operator is symmetric. -/
theorem isSymmetric_starProjection_range (X : E →ₗ[𝕜] F) [(range X).HasOrthogonalProjection] :
    ((range X).starProjection : F →ₗ[𝕜] F).IsSymmetric :=
  (range X).starProjection_isSymmetric

/-- The hat operator is idempotent. -/
theorem isIdempotentElem_starProjection_range (X : E →ₗ[𝕜] F)
    [(range X).HasOrthogonalProjection] :
    IsIdempotentElem ((range X).starProjection : F →ₗ[𝕜] F) :=
  (range X).isSymmetricProjection_starProjection.isIdempotentElem

/-- Composing the hat operator with itself yields itself: `H ∘ₗ H = H`. -/
@[simp]
theorem starProjection_range_comp_self (X : E →ₗ[𝕜] F) [(range X).HasOrthogonalProjection] :
    (range X).starProjection.toLinearMap ∘ₗ (range X).starProjection.toLinearMap =
      (range X).starProjection.toLinearMap :=
  (Module.End.mul_eq_comp _ _).symm.trans (isIdempotentElem_starProjection_range X).eq

/-- The hat operator equals the identity if and only if the design is surjective. -/
theorem starProjection_range_eq_id_iff (X : E →ₗ[𝕜] F) [(range X).HasOrthogonalProjection] :
    (range X).starProjection.toLinearMap = LinearMap.id ↔ Function.Surjective X := by
  rw [← range_eq_top, Submodule.eq_top_iff']
  refine ⟨fun h y ↦ ?_, fun h ↦ LinearMap.ext fun y ↦ ?_⟩
  · have hy : (range X).starProjection y = y := congrFun (congrArg DFunLike.coe h) y
    exact (range X).starProjection_eq_self_iff.mp hy
  · exact (range X).starProjection_eq_self_iff.mpr (h y)

/-- The trace of the hat operator is the rank of the design `dim (range X)`. -/
theorem trace_starProjection_range [FiniteDimensional 𝕜 F] (X : E →ₗ[𝕜] F) :
    LinearMap.trace 𝕜 F (range X).starProjection.toLinearMap =
      (Module.finrank 𝕜 (range X) : 𝕜) := by
  have hX : IsIdempotentElem (range X).starProjection.toLinearMap :=
    isIdempotentElem_starProjection_range X
  have h := (LinearMap.IsIdempotentElem.isProj_range _ hX).trace
  rwa [(range X).range_starProjection] at h

/-- The trace of the residual-maker `id - H` is `dim F - dim (range X)`. -/
theorem trace_id_sub_starProjection_range [FiniteDimensional 𝕜 F] (X : E →ₗ[𝕜] F) :
    LinearMap.trace 𝕜 F (LinearMap.id - (range X).starProjection.toLinearMap) =
      (Module.finrank 𝕜 F : 𝕜) - (Module.finrank 𝕜 (range X) : 𝕜) :=
  Submodule.trace_id_sub_starProjection (range X)

end HatProperties

section FullRank

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The Gram operator `X† X` is bijective if and only if `X` is injective. -/
theorem bijective_adjoint_comp_self_iff (X : E →ₗ[𝕜] F) :
    Function.Bijective (X.adjoint ∘ₗ X) ↔ Function.Injective X := by
  rw [Function.Bijective, ← LinearMap.injective_iff_surjective, and_self, ← ker_eq_bot,
    X.ker_adjoint_comp_self, ker_eq_bot]

/-- The Gram operator `X† X` is surjective if and only if `X` is injective. -/
theorem surjective_adjoint_comp_self_iff (X : E →ₗ[𝕜] F) :
    Function.Surjective (X.adjoint ∘ₗ X) ↔ Function.Injective X := by
  rw [← LinearMap.injective_iff_surjective, ← ker_eq_bot, X.ker_adjoint_comp_self, ker_eq_bot]

/-- The Gram operator `X† X` is invertible in `Module.End 𝕜 E` if and only if `X` is injective. -/
theorem isUnit_adjoint_comp_self_iff (X : E →ₗ[𝕜] F) :
    IsUnit (X.adjoint ∘ₗ X) ↔ Function.Injective X := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, X.ker_adjoint_comp_self, ker_eq_bot]

/-- If `T` is a left inverse of `X† X`, then `b` is a least-squares solution for `y` if and only
if `b = T (X† y)`. -/
theorem isLeastSquares_iff_eq_of_comp_adjoint_comp_self {X : E →ₗ[𝕜] F} {T : E →ₗ[𝕜] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) (y : F) (b : E) :
    X.IsLeastSquares y b ↔ b = T (X.adjoint y) := by
  have hleft : Function.LeftInverse T (X.adjoint ∘ₗ X) :=
    fun x ↦ by simpa [comp_apply] using congrFun (congrArg DFunLike.coe hT) x
  have hsurj : Function.Surjective (X.adjoint ∘ₗ X) :=
    LinearMap.injective_iff_surjective.mp hleft.injective
  rw [isLeastSquares_iff_adjoint_apply]
  constructor
  · intro h
    calc
      b = T ((X.adjoint ∘ₗ X) b) := (hleft b).symm
      _ = T (X.adjoint y) := by simp [h]
  · rintro rfl
    obtain ⟨v, hv⟩ := hsurj (X.adjoint y)
    rw [← hv, hleft v]
    rfl

/-- If `T` is a left inverse of `X† X`, then the hat operator is `X ∘ₗ T ∘ₗ X†`. -/
theorem starProjection_range_eq_of_comp_adjoint_comp_self {X : E →ₗ[𝕜] F} {T : E →ₗ[𝕜] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) :
    (range X).starProjection.toLinearMap = X ∘ₗ T ∘ₗ X.adjoint := by
  ext y
  have hls : X.IsLeastSquares y (T (X.adjoint y)) :=
    (isLeastSquares_iff_eq_of_comp_adjoint_comp_self hT y _).mpr rfl
  exact (isLeastSquares_iff_apply_eq_starProjection.mp hls).symm

/-- For an injective design `X`, `b` is a least-squares solution for `y` if and only if
`b = (X† X)⁻¹ (X† y)`, where `(X† X)⁻¹` is formed via `LinearEquiv.ofBijective`. -/
theorem isLeastSquares_iff_eq_of_injective {X : E →ₗ[𝕜] F} (hX : Function.Injective X)
    (y : F) (b : E) :
    X.IsLeastSquares y b ↔
      b = (LinearEquiv.ofBijective (X.adjoint ∘ₗ X)
        ((bijective_adjoint_comp_self_iff X).mpr hX)).symm (X.adjoint y) := by
  let G := LinearEquiv.ofBijective (X.adjoint ∘ₗ X) ((bijective_adjoint_comp_self_iff X).mpr hX)
  have hG : G.symm.toLinearMap ∘ₗ X.adjoint ∘ₗ X = LinearMap.id := by
    ext x
    exact G.symm_apply_apply x
  exact isLeastSquares_iff_eq_of_comp_adjoint_comp_self hG y b

/-- For an injective design `X`, the hat operator acts by `H y = X ((X† X)⁻¹ (X† y))`, where
`(X† X)⁻¹` is formed via `LinearEquiv.ofBijective`. -/
theorem starProjection_range_eq_of_injective {X : E →ₗ[𝕜] F} (hX : Function.Injective X) (y : F) :
    (range X).starProjection y =
      X ((LinearEquiv.ofBijective (X.adjoint ∘ₗ X)
        ((bijective_adjoint_comp_self_iff X).mpr hX)).symm (X.adjoint y)) := by
  have hls := (isLeastSquares_iff_eq_of_injective hX y _).mpr rfl
  exact (isLeastSquares_iff_apply_eq_starProjection.mp hls).symm

/-- Operator-level hat formula `H = X ∘ₗ (X† X)⁻¹ ∘ₗ X†` for an injective design `X`, using
`LinearEquiv.ofBijective`. -/
theorem starProjection_range_toLinearMap_eq_of_injective {X : E →ₗ[𝕜] F}
    (hX : Function.Injective X) :
    (range X).starProjection.toLinearMap =
      X ∘ₗ (LinearEquiv.ofBijective (X.adjoint ∘ₗ X)
        ((bijective_adjoint_comp_self_iff X).mpr hX)).symm.toLinearMap ∘ₗ X.adjoint :=
  LinearMap.ext fun y ↦ starProjection_range_eq_of_injective hX y

/-- For an injective design `X`, `b` is a least-squares solution for `y` if and only if
`b = (X† X)⁻¹ (X† y)`, using `Ring.inverse`. -/
theorem isLeastSquares_iff_eq_ringInverse_adjoint {X : E →ₗ[𝕜] F} (hX : Function.Injective X)
    (y : F) (b : E) :
    X.IsLeastSquares y b ↔ b = Ring.inverse (X.adjoint ∘ₗ X) (X.adjoint y) := by
  have hT : Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ X.adjoint ∘ₗ X = LinearMap.id :=
    Ring.inverse_mul_cancel (X.adjoint ∘ₗ X) ((isUnit_adjoint_comp_self_iff X).mpr hX)
  exact isLeastSquares_iff_eq_of_comp_adjoint_comp_self hT y b

/-- Operator-level hat formula `H = X ∘ₗ (X† X)⁻¹ ∘ₗ X†` for an injective design `X`, using
`Ring.inverse`. -/
theorem starProjection_range_eq_comp_ringInverse_comp_adjoint {X : E →ₗ[𝕜] F}
    (hX : Function.Injective X) :
    (range X).starProjection.toLinearMap =
      X ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ X.adjoint := by
  have hT : Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ X.adjoint ∘ₗ X = LinearMap.id :=
    Ring.inverse_mul_cancel (X.adjoint ∘ₗ X) ((isUnit_adjoint_comp_self_iff X).mpr hX)
  exact starProjection_range_eq_of_comp_adjoint_comp_self hT

end FullRank

end LinearMap

/-! ### Sharpness and worked checks -/

section Sharpness

private noncomputable def onesDesign : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun b ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ b)
    map_add' := fun x y ↦ by ext _; simp
    map_smul' := fun r x ↦ by ext _; simp }

private theorem onesDesign_adjoint (y : EuclideanSpace ℝ (Fin 2)) :
    onesDesign.adjoint y = y 0 + y 1 := by
  have h := LinearMap.adjoint_inner_right onesDesign (1 : ℝ) y
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at h
  rw [h]
  simp [onesDesign, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]

private noncomputable def collinearDesign :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun b ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ b 0 + b 1)
    map_add' := fun x y ↦ by ext _; simp; ring
    map_smul' := fun r x ↦ by ext _; simp; ring }

/-- Full-rank worked check: for `X b = b • (1, 1)` from `ℝ` to `ℝ²`, `X` is injective, the trace of
the hat operator is `1`, both standard-basis leverages equal `1 / 2`, and `b = 2` is the unique
least-squares solution for `y = (1, 3)`. -/
example :
    Function.Injective onesDesign ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (LinearMap.range onesDesign).starProjection.toLinearMap = 1 ∧
      (∀ i : Fin 2,
        ⟪EuclideanSpace.single i (1 : ℝ),
          (LinearMap.range onesDesign).starProjection
            (EuclideanSpace.single i (1 : ℝ))⟫_ℝ = 1 / 2) ∧
      ∀ b : ℝ, onesDesign.IsLeastSquares (WithLp.toLp 2 ![1, 3]) b ↔ b = 2 := by
  have hinj : Function.Injective onesDesign := fun a b h ↦ by
    simpa [onesDesign] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hT : ((1 / 2 : ℝ) • LinearMap.id) ∘ₗ onesDesign.adjoint ∘ₗ onesDesign = LinearMap.id := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      onesDesign_adjoint]
    simp [onesDesign]; ring
  have hH := LinearMap.starProjection_range_eq_of_comp_adjoint_comp_self hT
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (LinearMap.range onesDesign).starProjection.toLinearMap = 1 := by
    rw [LinearMap.trace_starProjection_range, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_self, Nat.cast_one]
  refine ⟨hinj, htr, fun i ↦ ?_, fun b ↦ ?_⟩
  · have hPi : (LinearMap.range onesDesign).starProjection (EuclideanSpace.single i (1 : ℝ)) =
        onesDesign ((1 / 2 : ℝ) * onesDesign.adjoint (EuclideanSpace.single i (1 : ℝ))) := by
      simpa using congrFun (congrArg DFunLike.coe hH) (EuclideanSpace.single i (1 : ℝ))
    rw [hPi, onesDesign_adjoint]
    fin_cases i <;>
      simp [onesDesign, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  · rw [LinearMap.isLeastSquares_iff_eq_of_comp_adjoint_comp_self hT, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, onesDesign_adjoint]
    norm_num

/-- Sharpness of injectivity: for the collinear rank-1 design `X (b₀, b₁) = (b₀ + b₁) • (1, 1)` on
`ℝ²`, `X` is not injective, `X† X` is not bijective, `tr H = 1 ≠ 2 = dim E`, and the `Ring.inverse`
hat formula fails (`H ≠ X ∘ₗ Ring.inverse (X† X) ∘ₗ X†`). -/
example :
    ¬ Function.Injective collinearDesign ∧
      ¬ Function.Bijective (collinearDesign.adjoint ∘ₗ collinearDesign) ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (LinearMap.range collinearDesign).starProjection.toLinearMap = 1 ∧
      (LinearMap.range collinearDesign).starProjection.toLinearMap ≠
        collinearDesign ∘ₗ Ring.inverse (collinearDesign.adjoint ∘ₗ collinearDesign) ∘ₗ
          collinearDesign.adjoint := by
  have hnotinj : ¬ Function.Injective collinearDesign := by
    intro hinj
    have h0 : collinearDesign (WithLp.toLp 2 ![1, -1]) = collinearDesign 0 := by
      ext _; simp [collinearDesign]
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hinj h0)
    norm_num at h1
  have hnotbij : ¬ Function.Bijective (collinearDesign.adjoint ∘ₗ collinearDesign) := by
    rwa [LinearMap.bijective_adjoint_comp_self_iff]
  have hnotunit : ¬ IsUnit (collinearDesign.adjoint ∘ₗ collinearDesign) := by
    rwa [LinearMap.isUnit_adjoint_comp_self_iff]
  have hrange : LinearMap.range collinearDesign =
      Submodule.span ℝ {WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))} := by
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨b 0 + b 1, ?_⟩
      ext _; simp [collinearDesign]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨WithLp.toLp 2 ![1, 0], by ext _; simp [collinearDesign]⟩
  have hv0 : WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (LinearMap.range collinearDesign).starProjection.toLinearMap = 1 := by
    rw [LinearMap.trace_starProjection_range, hrange, finrank_span_singleton hv0, Nat.cast_one]
  refine ⟨hnotinj, hnotbij, htr, fun heq ↦ ?_⟩
  rw [Ring.inverse_non_unit _ hnotunit, LinearMap.zero_comp, LinearMap.comp_zero] at heq
  rw [heq, map_zero] at htr
  norm_num at htr

/-- Sharpness of the norm bound in `Submodule.inner_starProjection_self_mem_Icc` and of `‖e‖ = 1`
in `Submodule.inner_starProjection_self_eq_one_iff`: for `e = 2` in `ℝ` with `L = ⊤`,
`⟪e, P_L e⟫ = 4 ∉ [0, 1]`, and for `e = 0`, `e ∈ ⊤` yet `⟪e, P_L e⟫ = 0 ≠ 1`. -/
example :
    ⟪(2 : ℝ), (⊤ : Submodule ℝ ℝ).starProjection 2⟫_ℝ ∉ Set.Icc (0 : ℝ) 1 ∧
      ((0 : ℝ) ∈ (⊤ : Submodule ℝ ℝ) ∧
        ⟪(0 : ℝ), (⊤ : Submodule ℝ ℝ).starProjection 0⟫_ℝ ≠ 1) := by
  norm_num [Submodule.starProjection_top]

/-- Surjective design check: for `X = id` on `ℝ²`, the hat operator is the identity, every unit
vector has leverage `1`, and the residual norm vanishes identically. -/
example :
    let X : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
    (LinearMap.range X).starProjection.toLinearMap = LinearMap.id ∧
      (∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 →
        ⟪e, (LinearMap.range X).starProjection e⟫_ℝ = 1) ∧
      ∀ y : EuclideanSpace ℝ (Fin 2),
        ‖y - (LinearMap.range X).starProjection y‖ ^ 2 = 0 := by
  refine ⟨(LinearMap.starProjection_range_eq_id_iff _).mpr Function.surjective_id,
    fun e he ↦ (Submodule.inner_starProjection_self_eq_one_iff _ he).mpr ⟨e, rfl⟩,
    fun y ↦ ?_⟩
  simp [Submodule.starProjection_top]

end Sharpness
