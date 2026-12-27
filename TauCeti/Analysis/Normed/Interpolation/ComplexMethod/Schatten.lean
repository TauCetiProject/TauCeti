/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Schatten
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Map
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.PiLp
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Complex interpolation of the matrix Schatten classes

For a finite index type `n` and `1 ≤ p₀, p₁ ≤ ∞`, the Schatten classes `S_{p₀}^n` and `S_{p₁}^n`
of `n × n` complex matrices (`TauCeti.SchattenMatrix`) form a compatible couple inside
`Matrix n n ℂ` (`TauCeti.CompatibleCouple.schattenMatrix`). This file proves that its Calderón
complex interpolation spaces are again Schatten classes, with equal norms:
`[S_{p₀}^n, S_{p₁}^n]_θ = S_p^n` for `0 < θ < 1` and `1 / p = (1 - θ) / p₀ + θ / p₁`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.schattenMatrixEquiv`). This is the
noncommutative `Lᵖ` interpolation theorem for the matrix algebra `M_n(ℂ)` with its trace.

As a consequence, a linear map of matrices that is bounded from `S_{p₀}` to `S_{q₀}` and from
`S_{p₁}` to `S_{q₁}` is bounded from `S_p` to `S_q`, with the constants interpolated
geometrically: the Riesz–Thorin theorem for Schatten classes of matrices
(`TauCeti.SchattenMatrix.norm_ofMatrix_apply_le`).

## Proof

No analytic family of operators is needed: the theorem reduces to the commutative case
`[ℓ^{p₀}, ℓ^{p₁}]_θ = ℓ^p` on the index type `n`
(`TauCeti.CompatibleCouple.ComplexMethodSpace.piLpReflEquiv`). Fix a matrix `x` and a singular value
decomposition `x = U diag(d) V` with `U`, `V` unitary. The maps `a ↦ U diag(a) V` from `ℓ^{pⱼ}` to
`S_{pⱼ}` are isometries for every exponent (unitary invariance and the norm of a diagonal
matrix), and the maps `y ↦ ((U⋆ y V⋆)ᵢᵢ)ᵢ` from `S_{pⱼ}` to `ℓ^{pⱼ}` are contractions for every
exponent (the pinching inequality `TauCeti.SchattenMatrix.norm_toLp_diag_le`). Each pair is given
by one formula on the ambient spaces, so both interpolate (`ComplexMethodSpace.map`) to
contractions of the interpolation spaces. The first sends an element of `[ℓ^{p₀}, ℓ^{p₁}]_θ`
over `d` of norm `‖d‖_{ℓ^p} = ‖x‖_p` to an element over `x`, so the interpolation norm of `x` is
at most `‖x‖_p`; the second sends every element over `x` to an element over `d`, so it is at
least `‖x‖_p`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.1 and §5.1.
* G. Pisier and Q. Xu, *Non-commutative `Lᵖ`-spaces*, in Handbook of the Geometry of Banach
  Spaces, Vol. 2, North-Holland, 2003, 1459–1517, §2.
* B. Simon, *Trace Ideals and Their Applications*, second edition, Mathematical Surveys and
  Monographs 120, American Mathematical Society, 2005, Chapter 2.
-/

public section

noncomputable section

open Matrix Set
open scoped ENNReal

namespace TauCeti

namespace CompatibleCouple

variable (n : Type*) [Fintype n] [DecidableEq n] (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The couple of matrix Schatten classes `(S_{p₀}^n, S_{p₁}^n)`, both embedded in `Matrix n n ℂ`
by `TauCeti.SchattenMatrix.ofMatrix`. -/
def schattenMatrix :
    CompatibleCouple ℂ (SchattenMatrix ℂ n p₀) (SchattenMatrix ℂ n p₁) (Matrix n n ℂ) where
  embed₀ := LinearMap.toContinuousLinearMap (SchattenMatrix.ofMatrix ℂ n p₀).symm.toLinearMap
  embed₁ := LinearMap.toContinuousLinearMap (SchattenMatrix.ofMatrix ℂ n p₁).symm.toLinearMap
  embed₀_injective := (SchattenMatrix.ofMatrix ℂ n p₀).symm.injective
  embed₁_injective := (SchattenMatrix.ofMatrix ℂ n p₁).symm.injective

variable {n p₀ p₁}

@[simp]
theorem schattenMatrix_embed₀_apply (x : SchattenMatrix ℂ n p₀) :
    (schattenMatrix n p₀ p₁).embed₀ x = (SchattenMatrix.ofMatrix ℂ n p₀).symm x :=
  (rfl)

@[simp]
theorem schattenMatrix_embed₁_apply (x : SchattenMatrix ℂ n p₁) :
    (schattenMatrix n p₀ p₁).embed₁ x = (SchattenMatrix.ofMatrix ℂ n p₁).symm x :=
  (rfl)

namespace ComplexMethodSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)]
  [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] {θ : ℝ}

/-! ### Diagonal embeddings and pinchings -/

/-- The linear map `a ↦ U diag(a) V` of the ambient spaces. -/
private def diagonalEmbed (U V : unitaryGroup n ℂ) : (n → ℂ) →ₗ[ℂ] Matrix n n ℂ :=
  (LinearMap.mulRight ℂ (V : Matrix n n ℂ)) ∘ₗ (LinearMap.mulLeft ℂ (U : Matrix n n ℂ)) ∘ₗ
    diagonalLinearMap n ℂ ℂ

private theorem diagonalEmbed_apply (U V : unitaryGroup n ℂ) (a : n → ℂ) :
    diagonalEmbed U V a = (U : Matrix n n ℂ) * diagonal a * (V : Matrix n n ℂ) :=
  (rfl)

/-- The linear map `y ↦ ((U⋆ y V⋆)ᵢᵢ)ᵢ` of the ambient spaces. -/
private def pinch (U V : unitaryGroup n ℂ) : Matrix n n ℂ →ₗ[ℂ] n → ℂ :=
  diagLinearMap n ℂ ℂ ∘ₗ (LinearMap.mulRight ℂ (star (V : Matrix n n ℂ))) ∘ₗ
    (LinearMap.mulLeft ℂ (star (U : Matrix n n ℂ)))

private theorem pinch_apply (U V : unitaryGroup n ℂ) (y : Matrix n n ℂ) :
    pinch U V y = fun i => (star (U : Matrix n n ℂ) * y * star (V : Matrix n n ℂ)) i i :=
  (rfl)

private theorem pinch_diagonalEmbed (U V : unitaryGroup n ℂ) (a : n → ℂ) :
    pinch U V (diagonalEmbed U V a) = a := by
  rw [pinch_apply, diagonalEmbed_apply]
  have hU : star (U : Matrix n n ℂ) * U = 1 := Unitary.star_mul_self_of_mem U.property
  have hV : (V : Matrix n n ℂ) * star (V : Matrix n n ℂ) = 1 :=
    Unitary.mul_star_self_of_mem V.property
  funext i
  rw [show star (U : Matrix n n ℂ) * (U * diagonal a * V) * star (V : Matrix n n ℂ) =
      (star (U : Matrix n n ℂ) * U) * diagonal a * (V * star (V : Matrix n n ℂ)) by
    simp only [Matrix.mul_assoc], hU, hV, Matrix.one_mul, Matrix.mul_one, diagonal_apply_eq]

variable (p₀) in
/-- The isometry `a ↦ U diag(a) V` from `ℓ^{p₀}` to `S_{p₀}`. -/
private def diagonalCLM (U V : unitaryGroup n ℂ) :
    (PiLp p₀ fun _ : n => ℂ) →L[ℂ] SchattenMatrix ℂ n p₀ :=
  LinearMap.toContinuousLinearMap ((SchattenMatrix.ofMatrix ℂ n p₀).toLinearMap ∘ₗ
    diagonalEmbed U V ∘ₗ (WithLp.linearEquiv p₀ ℂ (n → ℂ)).toLinearMap)

private theorem diagonalCLM_apply (U V : unitaryGroup n ℂ) (a : PiLp p₀ fun _ : n => ℂ) :
    diagonalCLM p₀ U V a = SchattenMatrix.ofMatrix ℂ n p₀ (diagonalEmbed U V (WithLp.ofLp a)) :=
  (rfl)

private theorem norm_diagonalCLM (U V : unitaryGroup n ℂ) (a : PiLp p₀ fun _ : n => ℂ) :
    ‖diagonalCLM p₀ U V a‖ = ‖a‖ := by
  simp [diagonalCLM_apply, diagonalEmbed_apply]

variable (p₀) in
/-- The contraction `y ↦ ((U⋆ y V⋆)ᵢᵢ)ᵢ` from `S_{p₀}` to `ℓ^{p₀}`. -/
private def pinchCLM (U V : unitaryGroup n ℂ) :
    SchattenMatrix ℂ n p₀ →L[ℂ] PiLp p₀ fun _ : n => ℂ :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv p₀ ℂ (n → ℂ)).symm.toLinearMap ∘ₗ
    pinch U V ∘ₗ (SchattenMatrix.ofMatrix ℂ n p₀).symm.toLinearMap)

private theorem pinchCLM_apply (U V : unitaryGroup n ℂ) (y : SchattenMatrix ℂ n p₀) :
    pinchCLM p₀ U V y = WithLp.toLp p₀ (pinch U V ((SchattenMatrix.ofMatrix ℂ n p₀).symm y)) :=
  (rfl)

private theorem norm_pinchCLM_le (U V : unitaryGroup n ℂ) (y : SchattenMatrix ℂ n p₀) :
    ‖pinchCLM p₀ U V y‖ ≤ ‖y‖ := by
  rw [pinchCLM_apply, pinch_apply]
  refine (SchattenMatrix.norm_toLp_diag_le _).trans_eq ?_
  rw [← Unitary.coe_star, ← Unitary.coe_star, SchattenMatrix.norm_ofMatrix_mul_unitary,
    SchattenMatrix.norm_ofMatrix_unitary_mul, LinearEquiv.apply_symm_apply]

omit [Fintype n] [DecidableEq n] [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] in
private theorem refl_piLp_embed₀ (a : PiLp p₀ fun _ : n => ℂ) :
    ((refl ℂ ℂ).piLp n p₀ p₁).embed₀ a = WithLp.ofLp a := by
  ext k
  simp

omit [Fintype n] [DecidableEq n] [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] in
private theorem refl_piLp_embed₁ (a : PiLp p₁ fun _ : n => ℂ) :
    ((refl ℂ ℂ).piLp n p₀ p₁).embed₁ a = WithLp.ofLp a := by
  ext k
  simp

/-! The endpoint maps `diagonalCLM` and `pinchCLM` are restrictions of the ambient linear maps
`diagonalEmbed` and `pinch`. -/

private theorem schattenMatrix_embed₀_diagonalCLM (U V : unitaryGroup n ℂ)
    (a : PiLp p₀ fun _ : n => ℂ) :
    (schattenMatrix n p₀ p₁).embed₀ (diagonalCLM p₀ U V a) =
      diagonalEmbed U V (((refl ℂ ℂ).piLp n p₀ p₁).embed₀ a) := by
  rw [schattenMatrix_embed₀_apply, diagonalCLM_apply, LinearEquiv.symm_apply_apply,
    refl_piLp_embed₀]

private theorem schattenMatrix_embed₁_diagonalCLM (U V : unitaryGroup n ℂ)
    (a : PiLp p₁ fun _ : n => ℂ) :
    (schattenMatrix n p₀ p₁).embed₁ (diagonalCLM p₁ U V a) =
      diagonalEmbed U V (((refl ℂ ℂ).piLp n p₀ p₁).embed₁ a) := by
  rw [schattenMatrix_embed₁_apply, diagonalCLM_apply, LinearEquiv.symm_apply_apply,
    refl_piLp_embed₁]

private theorem refl_piLp_embed₀_pinchCLM (U V : unitaryGroup n ℂ) (y : SchattenMatrix ℂ n p₀) :
    ((refl ℂ ℂ).piLp n p₀ p₁).embed₀ (pinchCLM p₀ U V y) =
      pinch U V ((schattenMatrix n p₀ p₁).embed₀ y) := by
  rw [refl_piLp_embed₀, pinchCLM_apply, WithLp.ofLp_toLp, schattenMatrix_embed₀_apply]

private theorem refl_piLp_embed₁_pinchCLM (U V : unitaryGroup n ℂ) (y : SchattenMatrix ℂ n p₁) :
    ((refl ℂ ℂ).piLp n p₀ p₁).embed₁ (pinchCLM p₁ U V y) =
      pinch U V ((schattenMatrix n p₀ p₁).embed₁ y) := by
  rw [refl_piLp_embed₁, pinchCLM_apply, WithLp.ofLp_toLp, schattenMatrix_embed₁_apply]

/-! ### The interpolation theorem -/

/-- The two halves of the interpolation theorem for one matrix `x`: some element of
`[S_{p₀}, S_{p₁}]_θ` over `x` has norm at most `‖x‖_p`, and every element over `x` has norm at
least `‖x‖_p`. -/
private theorem exists_norm_le_and_le_norm (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (x : Matrix n n ℂ) :
    (∃ u : (schattenMatrix n p₀ p₁).ComplexMethodSpace θ,
        (schattenMatrix n p₀ p₁).sumSpaceEmbed (toSum u) = x ∧
          ‖u‖ ≤ ‖SchattenMatrix.ofMatrix ℂ n p x‖) ∧
      ∀ u : (schattenMatrix n p₀ p₁).ComplexMethodSpace θ,
        (schattenMatrix n p₀ p₁).sumSpaceEmbed (toSum u) = x →
          ‖SchattenMatrix.ofMatrix ℂ n p x‖ ≤ ‖u‖ := by
  obtain ⟨d, U, V, hx⟩ := exists_unitary_mul_diagonal_mul_unitary_of_fintype x
  have hxd : x = diagonalEmbed U V d := hx.trans (diagonalEmbed_apply U V d).symm
  have hnorm : ‖SchattenMatrix.ofMatrix ℂ n p x‖ = ‖WithLp.toLp p d‖ := by
    simp [hxd, diagonalEmbed_apply]
  set E := piLpReflEquiv (ι := n) (X := ℂ) hθ hp
  refine ⟨?_, fun u hu => ?_⟩
  · refine ⟨map θ (diagonalCLM p₀ U V) (diagonalCLM p₁ U V)
      (fstToSum_interFst_eq_sndToSum_interSnd_of_embed_eq _ _ (diagonalEmbed U V)
        (schattenMatrix_embed₀_diagonalCLM U V) (schattenMatrix_embed₁_diagonalCLM U V))
      (E.symm (WithLp.toLp p d)), ?_, ?_⟩
    · rw [sumSpaceEmbed_toSum_map _ _ _ (diagonalEmbed U V)
          (schattenMatrix_embed₀_diagonalCLM U V) (schattenMatrix_embed₁_diagonalCLM U V),
        sumSpaceEmbed_toSum_piLpReflEquiv_symm, hxd]
    · refine (norm_map_le_of_norm_le _ _ _ (fun a => (norm_diagonalCLM U V a).le)
        (fun a => (norm_diagonalCLM U V a).le) _).trans_eq ?_
      rw [LinearIsometryEquiv.norm_map, hnorm]
  · have hv := sumSpaceEmbed_toSum_map (pinchCLM p₀ U V) (pinchCLM p₁ U V)
      (fstToSum_interFst_eq_sndToSum_interSnd_of_embed_eq _ _ (pinch U V)
        (refl_piLp_embed₀_pinchCLM U V) (refl_piLp_embed₁_pinchCLM U V))
      (pinch U V) (refl_piLp_embed₀_pinchCLM U V) (refl_piLp_embed₁_pinchCLM U V) u
    rw [hu, hxd, pinch_diagonalEmbed, ← ofLp_piLpReflEquiv hθ hp] at hv
    rw [hnorm, ← hv, WithLp.toLp_ofLp, LinearIsometryEquiv.norm_map]
    exact norm_map_le_of_norm_le _ _ _ (norm_pinchCLM_le U V) (norm_pinchCLM_le U V) u

/-- **Complex interpolation of the matrix Schatten classes.** For `1 ≤ p₀, p₁ ≤ ∞`, `0 < θ < 1`
and `1 / p = (1 - θ) / p₀ + θ / p₁`, the complex interpolation space of the couple of Schatten
classes `(S_{p₀}^n, S_{p₁}^n)` is the Schatten class `S_p^n`, with equal norms:
`[S_{p₀}^n, S_{p₁}^n]_θ = S_p^n`. The equivalence sends an element to the matrix it represents
(`ComplexMethodSpace.schattenMatrixEquiv_apply`). -/
def schattenMatrixEquiv (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    (schattenMatrix n p₀ p₁).ComplexMethodSpace θ ≃ₗᵢ[ℂ] SchattenMatrix ℂ n p :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (SchattenMatrix.ofMatrix ℂ n p).toLinearMap ∘ₗ
        ((schattenMatrix n p₀ p₁).sumSpaceEmbed.comp toSum).toLinearMap
      norm_map' := fun u => by
        obtain ⟨⟨u', hu', hle⟩, hge⟩ :=
          exists_norm_le_and_le_norm hθ hp ((schattenMatrix n p₀ p₁).sumSpaceEmbed (toSum u))
        obtain rfl : u' = u := ext <| sumSpace_ext _ hu'
        exact ((hge u' rfl).antisymm' hle).symm }
    fun y => by
      obtain ⟨⟨u, hu, -⟩, -⟩ :=
        exists_norm_le_and_le_norm hθ hp ((SchattenMatrix.ofMatrix ℂ n p).symm y)
      exact ⟨u, by simp [hu]⟩

/-- The identification `[S_{p₀}^n, S_{p₁}^n]_θ = S_p^n` sends an element to the matrix it
represents. -/
@[simp]
theorem schattenMatrixEquiv_apply (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (u : (schattenMatrix n p₀ p₁).ComplexMethodSpace θ) :
    schattenMatrixEquiv hθ hp u =
      SchattenMatrix.ofMatrix ℂ n p ((schattenMatrix n p₀ p₁).sumSpaceEmbed (toSum u)) :=
  (rfl)

/-- The inverse of `[S_{p₀}^n, S_{p₁}^n]_θ = S_p^n` sends a matrix to the element representing
it. -/
@[simp]
theorem sumSpaceEmbed_toSum_schattenMatrixEquiv_symm (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (y : SchattenMatrix ℂ n p) :
    (schattenMatrix n p₀ p₁).sumSpaceEmbed (toSum ((schattenMatrixEquiv hθ hp).symm y)) =
      (SchattenMatrix.ofMatrix ℂ n p).symm y :=
  (SchattenMatrix.ofMatrix ℂ n p).injective <| by
    rw [← schattenMatrixEquiv_apply hθ hp, LinearIsometryEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

end ComplexMethodSpace

end CompatibleCouple

namespace SchattenMatrix

open CompatibleCouple ComplexMethodSpace

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] [Fact (1 ≤ q₀)]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] {θ : ℝ}

/-- **The Riesz–Thorin theorem for Schatten classes of matrices.** Let `T` be a linear map from
`n × n` to `m × m` complex matrices with `‖T x‖_{q₀} ≤ M₀ ‖x‖_{p₀}` and
`‖T x‖_{q₁} ≤ M₁ ‖x‖_{p₁}`. For `0 ≤ θ ≤ 1`, `1 / p = (1 - θ) / p₀ + θ / p₁` and
`1 / q = (1 - θ) / q₀ + θ / q₁`, it satisfies `‖T x‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖x‖_p`. -/
theorem norm_ofMatrix_apply_le (hθ : θ ∈ Icc 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) {M₀ M₁ : ℝ}
    (h₀ : ∀ x, ‖ofMatrix ℂ m q₀ (T x)‖ ≤ M₀ * ‖ofMatrix ℂ n p₀ x‖)
    (h₁ : ∀ x, ‖ofMatrix ℂ m q₁ (T x)‖ ≤ M₁ * ‖ofMatrix ℂ n p₁ x‖) (x : Matrix n n ℂ) :
    ‖ofMatrix ℂ m q (T x)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖ofMatrix ℂ n p x‖ := by
  rcases hθ.1.eq_or_lt with rfl | hθ₀
  · obtain rfl : p = p₀ := by simpa using hp
    obtain rfl : q = q₀ := by simpa using hq
    simpa using h₀ x
  rcases hθ.2.eq_or_lt with rfl | hθ₁
  · obtain rfl : p = p₁ := by simpa using hp
    obtain rfl : q = q₁ := by simpa using hq
    simpa using h₁ x
  replace hθ : θ ∈ Ioo 0 1 := ⟨hθ₀, hθ₁⟩
  -- A negative constant forces every matrix to vanish.
  rcases lt_or_ge M₀ 0 with hM₀ | hM₀
  · obtain rfl : x = 0 := by
      simpa using nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (h₀ x)) hM₀
    simp
  rcases lt_or_ge M₁ 0 with hM₁ | hM₁
  · obtain rfl : x = 0 := by
      simpa using nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (h₁ x)) hM₁
    simp
  let T₀ : SchattenMatrix ℂ n p₀ →L[ℂ] SchattenMatrix ℂ m q₀ := LinearMap.toContinuousLinearMap
    ((ofMatrix ℂ m q₀).toLinearMap ∘ₗ T ∘ₗ (ofMatrix ℂ n p₀).symm.toLinearMap)
  let T₁ : SchattenMatrix ℂ n p₁ →L[ℂ] SchattenMatrix ℂ m q₁ := LinearMap.toContinuousLinearMap
    ((ofMatrix ℂ m q₁).toLinearMap ∘ₗ T ∘ₗ (ofMatrix ℂ n p₁).symm.toLinearMap)
  have hT₀ : ∀ y, (schattenMatrix m q₀ q₁).embed₀ (T₀ y) = T ((schattenMatrix n p₀ p₁).embed₀ y) :=
    fun _ => by simp [T₀]
  have hT₁ : ∀ y, (schattenMatrix m q₀ q₁).embed₁ (T₁ y) = T ((schattenMatrix n p₀ p₁).embed₁ y) :=
    fun _ => by simp [T₁]
  have hT := fstToSum_interFst_eq_sndToSum_interSnd_of_embed_eq T₀ T₁ T hT₀ hT₁
  set u := (schattenMatrixEquiv (n := n) hθ hp).symm (ofMatrix ℂ n p x)
  have hu : schattenMatrixEquiv hθ hq (map θ T₀ T₁ hT u) = ofMatrix ℂ m q (T x) := by
    rw [schattenMatrixEquiv_apply, sumSpaceEmbed_toSum_map T₀ T₁ hT T hT₀ hT₁,
      sumSpaceEmbed_toSum_schattenMatrixEquiv_symm, LinearEquiv.symm_apply_apply]
  rw [← hu, LinearIsometryEquiv.norm_map]
  refine (norm_map_le T₀ T₁ hT (Ioo_subset_Icc_self hθ) hM₀ hM₁ (fun y => ?_) (fun y => ?_)
    u).trans_eq ?_
  · simpa [T₀] using h₀ ((ofMatrix ℂ n p₀).symm y)
  · simpa [T₁] using h₁ ((ofMatrix ℂ n p₁).symm y)
  · rw [LinearIsometryEquiv.norm_map]

end SchattenMatrix

end TauCeti
