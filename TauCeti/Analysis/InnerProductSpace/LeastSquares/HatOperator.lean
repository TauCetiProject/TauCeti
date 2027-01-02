/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Trace
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection

/-!
# The hat operator and leverages of a linear model

For a design `X : E →ₗ[𝕜] F` into an inner product space, the *hat operator* is the orthogonal
projection `H = (LinearMap.range X).starProjection` onto the range of `X`, mapping an observation
`y` to its fitted value `H y`.

Several standard properties of `H` are direct instantiations of general projection theorems at
`range X`:

* `LinearMap.starProjection_range_apply`, `LinearMap.starProjection_range_comp`,
  `LinearMap.starProjection_orthogonal_range_apply`, and
  `LinearMap.starProjection_orthogonal_range_comp` (in
  `TauCeti.Analysis.InnerProductSpace.RangeProjection`) show that `H` fixes the column space
  (`H ∘ₗ X = X`) and `P_{(range X)ᗮ}` kills it.
* `(range X).starProjection_isSymmetric`,
  `(range X).isSymmetricProjection_starProjection.isIdempotentElem`, and
  `(range X).starProjection_toLinearMap_comp_self` give symmetry and idempotence (`H ∘ₗ H = H`).
* `(range X).trace_starProjection` and `(range X).trace_id_sub_starProjection` (in
  `TauCeti.Analysis.InnerProductSpace.Projection.Trace`) give `tr H = dim (range X)` and
  `tr (id - H) = dim F - dim (range X)`, and `(range X).sum_inner_starProjection` /
  `(range X).sum_norm_sq_starProjection` show that the leverages over any finite orthonormal basis
  sum to `dim (range X)`.
* `Submodule.re_inner_starProjection_eq_normSq`, `Submodule.re_inner_starProjection_nonneg`, and
  `Submodule.norm_sq_starProjection_eq_inner` identify the real part and nonnegativity of the
  quadratic form `⟪P_L e, e⟫`.

This file collects the remaining linear-model statements:

* `H = id` if and only if `X` is surjective (`LinearMap.starProjection_range_eq_id_iff`).
* When `E` and `F` are finite-dimensional inner product spaces, the Gram operator `X† X` is
  invertible (equivalently bijective) precisely when `X` is injective
  (`LinearMap.isUnit_adjoint_comp_self_iff`, `LinearMap.bijective_adjoint_comp_self_iff`).
* For any `T : E →ₗ[𝕜] E`, `H = X ∘ₗ T ∘ₗ X†` holds if and only if `X† ∘ₗ X ∘ₗ T ∘ₗ X† = X†`
  (`LinearMap.starProjection_range_eq_comp_comp_adjoint_iff`), and whenever `T` is a left inverse
  of `X† X`, `b` is a least-squares solution for `y` if and only if `b = T (X† y)`
  (`LinearMap.isLeastSquares_iff_eq_of_comp_adjoint_comp_self`). Specializing to `Ring.inverse`
  for an injective design gives the explicit OLS and hat formulas
  `LinearMap.isLeastSquares_iff_eq_ringInverse_adjoint` and
  `LinearMap.starProjection_range_eq_comp_ringInverse_comp_adjoint`.
* For any subspace `L` admitting an orthogonal projection and any vector `e`, the leverage
  `⟪e, P_L e⟫` equals `(‖P_L e‖ : 𝕜) ^ 2`, vanishes exactly when `e ∈ Lᗮ`, and attains
  `(‖e‖ : 𝕜) ^ 2` (or `1` for unit `e`) exactly when `e ∈ L`. Over `ℝ`, it satisfies
  `⟪e, P_L e⟫ ≤ ‖e‖ ^ 2` and lies in `[0, 1]` whenever `‖e‖ ≤ 1`.

## Main statements

* `Submodule.inner_starProjection_self_eq_norm_sq_to_K`,
  `Submodule.inner_starProjection_self_eq_zero_iff`,
  `Submodule.inner_starProjection_self_eq_norm_sq_iff`,
  `Submodule.inner_starProjection_self_eq_one_iff`,
  `Submodule.inner_starProjection_self_le_norm_sq`,
  `Submodule.inner_starProjection_self_mem_Icc`: leverage identities, bounds, and extreme-value
  characterizations.
* `LinearMap.starProjection_range_eq_id_iff`: `H = id` if and only if `X` is surjective.
* `LinearMap.isUnit_adjoint_comp_self_iff`, `LinearMap.bijective_adjoint_comp_self_iff`:
  `X† X` is invertible (bijective) if and only if `X` is injective.
* `LinearMap.isLeastSquares_iff_eq_of_comp_adjoint_comp_self`:
  `IsLeastSquares X y b ↔ b = T (X† y)` for any left inverse `T` of `X† X`.
* `LinearMap.starProjection_range_eq_comp_comp_adjoint_iff`:
  `H = X ∘ₗ T ∘ₗ X†` if and only if `X† ∘ₗ X ∘ₗ T ∘ₗ X† = X†`.
* `LinearMap.isLeastSquares_iff_eq_ringInverse_adjoint`,
  `LinearMap.starProjection_range_eq_comp_ringInverse_comp_adjoint`: explicit `Ring.inverse`
  OLS and hat formulas for an injective design.

## References

* D. Chua, *Part IB Statistics*, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  Section 3.1, p. 39.
* C. R. Shalizi, *The Truth About Linear Regression*, draft of 20 October 2025, Section 12.3,
  p. 208.
-/

public section

open scoped InnerProductSpace

namespace Submodule

section Leverages

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The leverage `⟪e, P_L e⟫` equals `‖P_L e‖ ^ 2` in the scalar field `𝕜`. In particular, it is
real and nonnegative even over `ℂ`. -/
theorem inner_starProjection_self_eq_norm_sq_to_K (L : Submodule 𝕜 F) [L.HasOrthogonalProjection]
    (e : F) : ⟪e, L.starProjection e⟫_𝕜 = (‖L.starProjection e‖ : 𝕜) ^ 2 :=
  L.isSymmetricProjection_starProjection.inner_self_apply_eq_norm_sq e

/-- The leverage `⟪e, P_L e⟫` vanishes if and only if `e` is orthogonal to `L`. -/
theorem inner_starProjection_self_eq_zero_iff (L : Submodule 𝕜 F) [L.HasOrthogonalProjection]
    {e : F} : ⟪e, L.starProjection e⟫_𝕜 = 0 ↔ e ∈ Lᗮ := by
  rw [L.inner_starProjection_self_eq_norm_sq_to_K, sq_eq_zero_iff, RCLike.ofReal_eq_zero,
    norm_eq_zero, L.starProjection_apply_eq_zero_iff]

/-- The leverage `⟪e, P_L e⟫` attains `(‖e‖ : 𝕜) ^ 2` if and only if `e ∈ L`. -/
theorem inner_starProjection_self_eq_norm_sq_iff (L : Submodule 𝕜 F) [L.HasOrthogonalProjection]
    {e : F} : ⟪e, L.starProjection e⟫_𝕜 = (‖e‖ : 𝕜) ^ 2 ↔ e ∈ L := by
  rw [L.inner_starProjection_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
    RCLike.ofReal_inj, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), L.mem_iff_norm_starProjection]

/-- For a unit vector `e` (`‖e‖ = 1`), the leverage `⟪e, P_L e⟫` equals `1` if and only if
`e ∈ L`. -/
theorem inner_starProjection_self_eq_one_iff (L : Submodule 𝕜 F) [L.HasOrthogonalProjection]
    {e : F} (he : ‖e‖ = 1) : ⟪e, L.starProjection e⟫_𝕜 = 1 ↔ e ∈ L := by
  simpa [he] using L.inner_starProjection_self_eq_norm_sq_iff (e := e)

end Leverages

section RealLeverages

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Over `ℝ`, the leverage `⟪e, P_L e⟫` is at most `‖e‖ ^ 2`. -/
theorem inner_starProjection_self_le_norm_sq (L : Submodule ℝ F) [L.HasOrthogonalProjection]
    (e : F) : ⟪e, L.starProjection e⟫_ℝ ≤ ‖e‖ ^ 2 := by
  rw [real_inner_comm, ← L.norm_sq_starProjection_eq_inner]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.norm_starProjection_apply_le e) 2

/-- For any vector `e` of norm at most `1` (in particular, any unit vector), the leverage
`⟪e, P_L e⟫` lies in `[0, 1]`. -/
theorem inner_starProjection_self_mem_Icc (L : Submodule ℝ F) [L.HasOrthogonalProjection]
    {e : F} (he : ‖e‖ ≤ 1) : ⟪e, L.starProjection e⟫_ℝ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by simpa only [inner_re_symm, RCLike.re_to_real] using L.re_inner_starProjection_nonneg e,
    (L.inner_starProjection_self_le_norm_sq e).trans (pow_le_one₀ (norm_nonneg e) he)⟩

end RealLeverages

end Submodule

namespace LinearMap

section HatProperties

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The hat operator equals the identity if and only if the design is surjective. -/
theorem starProjection_range_eq_id_iff (X : E →ₗ[𝕜] F) [(range X).HasOrthogonalProjection] :
    (range X).starProjection.toLinearMap = LinearMap.id ↔ Function.Surjective X := by
  simp [← range_eq_top, Submodule.eq_top_iff', LinearMap.ext_iff,
    Submodule.starProjection_eq_self_iff]

end HatProperties

section FullRank

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The Gram operator `X† X` is invertible in `Module.End 𝕜 E` if and only if `X` is injective. -/
theorem isUnit_adjoint_comp_self_iff (X : E →ₗ[𝕜] F) :
    IsUnit (X.adjoint ∘ₗ X) ↔ Function.Injective X := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, X.ker_adjoint_comp_self, ker_eq_bot]

/-- The Gram operator `X† X` is bijective if and only if `X` is injective. -/
theorem bijective_adjoint_comp_self_iff (X : E →ₗ[𝕜] F) :
    Function.Bijective (X.adjoint ∘ₗ X) ↔ Function.Injective X := by
  rw [← Module.End.isUnit_iff, isUnit_adjoint_comp_self_iff]

/-- If `T` is a left inverse of `X† X`, then `b` is a least-squares solution for `y` if and only
if `b = T (X† y)`. -/
theorem isLeastSquares_iff_eq_of_comp_adjoint_comp_self {X : E →ₗ[𝕜] F} {T : E →ₗ[𝕜] E}
    (hT : T ∘ₗ X.adjoint ∘ₗ X = LinearMap.id) (y : F) (b : E) :
    X.IsLeastSquares y b ↔ b = T (X.adjoint y) := by
  have hright : (X.adjoint ∘ₗ X) ∘ₗ T = LinearMap.id :=
    mul_eq_one_comm.mp (show T * (X.adjoint ∘ₗ X) = 1 from hT)
  rw [isLeastSquares_iff_adjoint_apply]
  exact ⟨fun h ↦ by simpa [h] using (LinearMap.congr_fun hT b).symm,
    fun h ↦ by simpa [h] using LinearMap.congr_fun hright (X.adjoint y)⟩

/-- `X ∘ₗ T ∘ₗ X†` equals the hat operator `(range X).starProjection` if and only if
`X† ∘ₗ X ∘ₗ T ∘ₗ X† = X†`. -/
theorem starProjection_range_eq_comp_comp_adjoint_iff (X : E →ₗ[𝕜] F) (T : E →ₗ[𝕜] E) :
    (range X).starProjection.toLinearMap = X ∘ₗ T ∘ₗ X.adjoint ↔
      X.adjoint ∘ₗ X ∘ₗ T ∘ₗ X.adjoint = X.adjoint := by
  simp only [LinearMap.ext_iff, comp_apply, ContinuousLinearMap.coe_coe,
    eq_comm (a := (range X).starProjection _), ← isLeastSquares_iff_apply_eq_starProjection,
    isLeastSquares_iff_adjoint_apply]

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
  refine (starProjection_range_eq_comp_comp_adjoint_iff X _).mpr ?_
  rw [← comp_assoc, ← comp_assoc, ← Module.End.mul_eq_comp,
    Ring.mul_inverse_cancel _ ((isUnit_adjoint_comp_self_iff X).mpr hX),
    Module.End.one_eq_id, id_comp]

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
the hat operator and of `id - H` are both `1`, both standard-basis leverages equal `1 / 2`, and
`b = 2` is the unique least-squares solution for `y = (1, 3)`. -/
example :
    Function.Injective onesDesign ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (LinearMap.range onesDesign).starProjection.toLinearMap = 1 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (LinearMap.id - (LinearMap.range onesDesign).starProjection.toLinearMap) = 1 ∧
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
  have hH : (LinearMap.range onesDesign).starProjection.toLinearMap =
      onesDesign ∘ₗ ((1 / 2 : ℝ) • LinearMap.id) ∘ₗ onesDesign.adjoint :=
    (LinearMap.starProjection_range_eq_comp_comp_adjoint_iff _ _).mpr <| by
      have hright : (onesDesign.adjoint ∘ₗ onesDesign) ∘ₗ ((1 / 2 : ℝ) • LinearMap.id) =
          LinearMap.id :=
        mul_eq_one_comm.mp (show ((1 / 2 : ℝ) • LinearMap.id) *
          (onesDesign.adjoint ∘ₗ onesDesign) = 1 from hT)
      rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hright, LinearMap.id_comp]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (LinearMap.range onesDesign).starProjection.toLinearMap = 1 := by
    rw [(LinearMap.range onesDesign).trace_starProjection, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_self, Nat.cast_one]
  have htr' : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (LinearMap.id - (LinearMap.range onesDesign).starProjection.toLinearMap) = 1 := by
    rw [(LinearMap.range onesDesign).trace_id_sub_starProjection,
      LinearMap.finrank_range_of_inj hinj, Module.finrank_self, finrank_euclideanSpace_fin]
    norm_num
  refine ⟨hinj, htr, htr', fun i ↦ ?_, fun b ↦ ?_⟩
  · have hPi : (LinearMap.range onesDesign).starProjection (EuclideanSpace.single i (1 : ℝ)) =
        onesDesign ((1 / 2 : ℝ) * onesDesign.adjoint (EuclideanSpace.single i (1 : ℝ))) := by
      simpa using LinearMap.congr_fun hH (EuclideanSpace.single i (1 : ℝ))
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
    rw [(LinearMap.range collinearDesign).trace_starProjection, hrange,
      finrank_span_singleton hv0, Nat.cast_one]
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
