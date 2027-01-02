/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Bilinear
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner

/-!
# The Hilbert–Schmidt inner product of two bilinear maps

For two continuous bilinear maps `T T' : E →L[ℝ] E₂ →L[ℝ] F` with finite-dimensional inputs, the
**two-slot Hilbert–Schmidt inner product** is `∑ i, ∑ j, ⟪T eᵢ e'ⱼ, T' eᵢ e'ⱼ⟫` for any
orthonormal bases `eᵢ` of `E` and `e'ⱼ` of `E₂`. It is the symmetric bilinear form whose quadratic
form is the energy `ContinuousLinearMap.bilinearHilbertSchmidtEnergy`. For two-forms with values in
`F` it is twice the pairing `∑_{i<j} ⟪T eᵢ eⱼ, T' eᵢ eⱼ⟫`.

## Main definitions

* `ContinuousLinearMap.bilinearHilbertSchmidtInner`: the two-slot inner product.

## Main statements

* `ContinuousLinearMap.bilinearHilbertSchmidtInner_eq_sum`: the formula in orthonormal bases.
* `ContinuousLinearMap.bilinearHilbertSchmidtInner_bilinearComp_linearIsometryEquiv`: invariance
  under linear isometric equivalences of the two input spaces.
* `ContinuousLinearMap.bilinearHilbertSchmidtInner_self`: the diagonal is the energy.
* `ContinuousLinearMap.continuous_bilinearHilbertSchmidtInner` and
  `ContinuousLinearMap.abs_bilinearHilbertSchmidtInner_le`: joint continuity and the bound by the
  operator norms.
* `ContinuousLinearMap.bilinearHilbertSchmidtEnergy_add`: the energy of a sum.
* `ContinuousLinearMap.bilinearHilbertSchmidtInner_sub_flip_right_of_skew`: an antisymmetric map
  pairs with `T' - T'.flip` as twice with `T'`.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {E E₂ F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The **two-slot Hilbert–Schmidt inner product** `∑ i, ∑ j, ⟪T eᵢ e'ⱼ, T' eᵢ e'ⱼ⟫` of two
continuous bilinear maps, for any orthonormal bases of the two input spaces
(`ContinuousLinearMap.bilinearHilbertSchmidtInner_eq_sum`): the metric trace of the bilinear form
`(u, v) ↦ ⟪T u, T' v⟫_HS`, so it does not depend on the bases. -/
noncomputable def bilinearHilbertSchmidtInner (T T' : E →L[ℝ] E₂ →L[ℝ] F) : ℝ :=
  LinearMap.BilinMap.metricTrace (hilbertSchmidtInnerSL.bilinearComp T T').toLinearMap₁₂

/-- The two-slot inner product is the metric trace of `(u, v) ↦ ⟪T u, T' v⟫_HS`. -/
theorem bilinearHilbertSchmidtInner_def (T T' : E →L[ℝ] E₂ →L[ℝ] F) :
    T.bilinearHilbertSchmidtInner T' =
      LinearMap.BilinMap.metricTrace (hilbertSchmidtInnerSL.bilinearComp T T').toLinearMap₁₂ :=
  (rfl)

/-- The two-slot inner product is `∑ i, ∑ j, ⟪T (b₁ i) (b₂ j), T' (b₁ i) (b₂ j)⟫` for any
orthonormal bases `b₁` of `E` and `b₂` of `E₂`. -/
theorem bilinearHilbertSchmidtInner_eq_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E) (b₂ : OrthonormalBasis ι₂ ℝ E₂) (T T' : E →L[ℝ] E₂ →L[ℝ] F) :
    T.bilinearHilbertSchmidtInner T' =
      ∑ i, ∑ j, ⟪T (b₁ i) (b₂ j), T' (b₁ i) (b₂ j)⟫_ℝ := by
  simp only [bilinearHilbertSchmidtInner_def, LinearMap.BilinMap.metricTrace_eq_sum _ b₁,
    toLinearMap₁₂_apply_apply_apply, bilinearComp_apply, hilbertSchmidtInnerSL_apply,
    hilbertSchmidtInnerL_apply, hilbertSchmidtInner_eq_sum _ _ b₂]

/-- Precomposing the arguments of two bilinear maps with linear isometric equivalences preserves
their two-slot inner product. -/
@[simp]
theorem bilinearHilbertSchmidtInner_bilinearComp_linearIsometryEquiv {E' E₂' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup E₂'] [InnerProductSpace ℝ E₂'] [FiniteDimensional ℝ E₂']
    (T T' : E →L[ℝ] E₂ →L[ℝ] F) (e₁ : E' ≃ₗᵢ[ℝ] E) (e₂ : E₂' ≃ₗᵢ[ℝ] E₂) :
    (T.bilinearComp (e₁ : E' →L[ℝ] E) (e₂ : E₂' →L[ℝ] E₂)).bilinearHilbertSchmidtInner
      (T'.bilinearComp (e₁ : E' →L[ℝ] E) (e₂ : E₂' →L[ℝ] E₂)) =
        T.bilinearHilbertSchmidtInner T' := by
  let b₁ := stdOrthonormalBasis ℝ E'
  let b₂ := stdOrthonormalBasis ℝ E₂'
  rw [bilinearHilbertSchmidtInner_eq_sum b₁ b₂,
    bilinearHilbertSchmidtInner_eq_sum (b₁.map e₁) (b₂.map e₂)]
  simp

/-- The two-slot inner product is symmetric. -/
theorem bilinearHilbertSchmidtInner_comm (T T' : E →L[ℝ] E₂ →L[ℝ] F) :
    T.bilinearHilbertSchmidtInner T' = T'.bilinearHilbertSchmidtInner T := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), real_inner_comm (T _ _)]

@[simp]
theorem bilinearHilbertSchmidtInner_zero_left (T : E →L[ℝ] E₂ →L[ℝ] F) :
    (0 : E →L[ℝ] E₂ →L[ℝ] F).bilinearHilbertSchmidtInner T = 0 := by
  simp [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E) (stdOrthonormalBasis ℝ E₂)]

@[simp]
theorem bilinearHilbertSchmidtInner_zero_right (T : E →L[ℝ] E₂ →L[ℝ] F) :
    T.bilinearHilbertSchmidtInner 0 = 0 := by
  simp [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E) (stdOrthonormalBasis ℝ E₂)]

theorem bilinearHilbertSchmidtInner_add_left (T₁ T₂ T' : E →L[ℝ] E₂ →L[ℝ] F) :
    (T₁ + T₂).bilinearHilbertSchmidtInner T' =
      T₁.bilinearHilbertSchmidtInner T' + T₂.bilinearHilbertSchmidtInner T' := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), add_apply, inner_add_left, Finset.sum_add_distrib]

theorem bilinearHilbertSchmidtInner_add_right (T T₁ T₂ : E →L[ℝ] E₂ →L[ℝ] F) :
    T.bilinearHilbertSchmidtInner (T₁ + T₂) =
      T.bilinearHilbertSchmidtInner T₁ + T.bilinearHilbertSchmidtInner T₂ := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), add_apply, inner_add_right, Finset.sum_add_distrib]

theorem bilinearHilbertSchmidtInner_smul_left (c : ℝ) (T T' : E →L[ℝ] E₂ →L[ℝ] F) :
    (c • T).bilinearHilbertSchmidtInner T' = c * T.bilinearHilbertSchmidtInner T' := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), smul_apply, real_inner_smul_left, Finset.mul_sum]

theorem bilinearHilbertSchmidtInner_smul_right (c : ℝ) (T T' : E →L[ℝ] E₂ →L[ℝ] F) :
    T.bilinearHilbertSchmidtInner (c • T') = c * T.bilinearHilbertSchmidtInner T' := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), smul_apply, real_inner_smul_right, Finset.mul_sum]

theorem bilinearHilbertSchmidtInner_neg_left (T T' : E →L[ℝ] E₂ →L[ℝ] F) :
    (-T).bilinearHilbertSchmidtInner T' = -T.bilinearHilbertSchmidtInner T' := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), neg_apply, inner_neg_left, Finset.sum_neg_distrib]

theorem bilinearHilbertSchmidtInner_neg_right (T T' : E →L[ℝ] E₂ →L[ℝ] F) :
    T.bilinearHilbertSchmidtInner (-T') = -T.bilinearHilbertSchmidtInner T' := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), neg_apply, inner_neg_right, Finset.sum_neg_distrib]

theorem bilinearHilbertSchmidtInner_sub_left (T₁ T₂ T' : E →L[ℝ] E₂ →L[ℝ] F) :
    (T₁ - T₂).bilinearHilbertSchmidtInner T' =
      T₁.bilinearHilbertSchmidtInner T' - T₂.bilinearHilbertSchmidtInner T' := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), sub_apply, inner_sub_left, Finset.sum_sub_distrib]

theorem bilinearHilbertSchmidtInner_sub_right (T T₁ T₂ : E →L[ℝ] E₂ →L[ℝ] F) :
    T.bilinearHilbertSchmidtInner (T₁ - T₂) =
      T.bilinearHilbertSchmidtInner T₁ - T.bilinearHilbertSchmidtInner T₂ := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), sub_apply, inner_sub_right, Finset.sum_sub_distrib]

/-- The two-slot inner product is jointly continuous for the operator norm. -/
@[continuity, fun_prop]
theorem continuous_bilinearHilbertSchmidtInner :
    Continuous fun T : (E →L[ℝ] E₂ →L[ℝ] F) × (E →L[ℝ] E₂ →L[ℝ] F) ↦
      T.1.bilinearHilbertSchmidtInner T.2 := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂)]
  fun_prop

/-- The two-slot inner product is controlled by the operator norms:
`|⟪T, T'⟫| ≤ dim E · dim E₂ · ‖T‖ ‖T'‖`. -/
theorem abs_bilinearHilbertSchmidtInner_le (T T' : E →L[ℝ] E₂ →L[ℝ] F) :
    |T.bilinearHilbertSchmidtInner T'| ≤
      Module.finrank ℝ E * Module.finrank ℝ E₂ * (‖T‖ * ‖T'‖) := by
  set b₁ := stdOrthonormalBasis ℝ E
  set b₂ := stdOrthonormalBasis ℝ E₂
  have hle (R : E →L[ℝ] E₂ →L[ℝ] F) (i j) : ‖R (b₁ i) (b₂ j)‖ ≤ ‖R‖ := by
    simpa using R.le_opNorm₂ (b₁ i) (b₂ j)
  rw [bilinearHilbertSchmidtInner_eq_sum b₁ b₂]
  calc |∑ i, ∑ j, ⟪T (b₁ i) (b₂ j), T' (b₁ i) (b₂ j)⟫_ℝ|
      ≤ ∑ i, ∑ j, |⟪T (b₁ i) (b₂ j), T' (b₁ i) (b₂ j)⟫_ℝ| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ∑ _j : Fin (Module.finrank ℝ E₂), ‖T‖ * ‖T'‖ := by
        gcongr with i _ j _
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hle T i j) (hle T' i j) (norm_nonneg _) ((norm_nonneg _).trans (hle T i j)))
    _ = Module.finrank ℝ E * Module.finrank ℝ E₂ * (‖T‖ * ‖T'‖) := by simp [mul_assoc]

/-- On the diagonal, the two-slot inner product is the Hilbert–Schmidt energy. -/
@[simp]
theorem bilinearHilbertSchmidtInner_self (T : E →L[ℝ] E₂ →L[ℝ] F) :
    T.bilinearHilbertSchmidtInner T = T.bilinearHilbertSchmidtEnergy := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), bilinearHilbertSchmidtEnergy_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), real_inner_self_eq_norm_sq]

/-- The energy of a sum: `|T + T'|² = |T|² + 2 ⟪T, T'⟫ + |T'|²`. -/
theorem bilinearHilbertSchmidtEnergy_add (T T' : E →L[ℝ] E₂ →L[ℝ] F) :
    (T + T').bilinearHilbertSchmidtEnergy = T.bilinearHilbertSchmidtEnergy +
      2 * T.bilinearHilbertSchmidtInner T' + T'.bilinearHilbertSchmidtEnergy := by
  simp only [← bilinearHilbertSchmidtInner_self, bilinearHilbertSchmidtInner_add_left,
    bilinearHilbertSchmidtInner_add_right, bilinearHilbertSchmidtInner_comm T' T]
  ring

/-- Swapping the two input slots of both maps preserves the two-slot inner product. -/
@[simp]
theorem bilinearHilbertSchmidtInner_flip_flip (T T' : E →L[ℝ] E₂ →L[ℝ] F) :
    T.flip.bilinearHilbertSchmidtInner T'.flip = T.bilinearHilbertSchmidtInner T' := by
  rw [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E₂) (stdOrthonormalBasis ℝ E),
    bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E) (stdOrthonormalBasis ℝ E₂),
    Finset.sum_comm]
  simp only [flip_apply]

/-- The two-slot inner product only depends on the inner products of the values. -/
theorem bilinearHilbertSchmidtInner_eq_of_inner_eq {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {T T' : E →L[ℝ] E₂ →L[ℝ] F} {R R' : E →L[ℝ] E₂ →L[ℝ] G}
    (h : ∀ v w, ⟪T v w, T' v w⟫_ℝ = ⟪R v w, R' v w⟫_ℝ) :
    T.bilinearHilbertSchmidtInner T' = R.bilinearHilbertSchmidtInner R' := by
  simp only [bilinearHilbertSchmidtInner_eq_sum (stdOrthonormalBasis ℝ E)
    (stdOrthonormalBasis ℝ E₂), h]

/-- An antisymmetric bilinear map pairs with the antisymmetrization `T' - T'.flip` as twice with
`T'`. -/
theorem bilinearHilbertSchmidtInner_sub_flip_right_of_skew {T : E →L[ℝ] E →L[ℝ] F}
    (hT : ∀ v w, T w v = -T v w) (T' : E →L[ℝ] E →L[ℝ] F) :
    T.bilinearHilbertSchmidtInner (T' - T'.flip) = 2 * T.bilinearHilbertSchmidtInner T' := by
  have hflip : T.flip = -T := by ext v w; simp [hT v w]
  have h : T.bilinearHilbertSchmidtInner T'.flip = -T.bilinearHilbertSchmidtInner T' := by
    rw [← bilinearHilbertSchmidtInner_flip_flip, hflip, flip_flip,
      bilinearHilbertSchmidtInner_neg_left]
  rw [bilinearHilbertSchmidtInner_sub_right, h]
  ring

end ContinuousLinearMap
