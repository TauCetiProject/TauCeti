/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.Continuous
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import TauCeti.Analysis.Complex.Taylor.Homogeneous
import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman.Nonzero
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# The `SO(2)`-types of the holomorphic discrete series

Let `k_θ = rotation θ = !![cos θ, sin θ; -sin θ, cos θ]`. For a continuous complex representation
`π` of `SL(2, ℝ)` and an integer `m`, `TauCeti.rotationWeightSpace π m` is the space of the vectors
`v` with `π(k_θ) v = e^{imθ} v` for all `θ`.

This file computes these spaces for the weight-`n` action `π_n` of `SL(2, ℝ)` on the weighted
Bergman space `A²_n` of the upper half-plane (`TauCeti.holomorphicDiscreteSeries`), `n ≥ 2`. The
weights are `-(n + 2 j)` for the natural numbers `j`, each of multiplicity one, and the weight space
of `-(n + 2 j)` is spanned by the function

`e_j(z) = (z - i) ^ j / (z + i) ^ (n + j)`

(`TauCeti.discreteSeriesWeightVector`).

The proof is the comparison of Taylor coefficients on the unit disc. In the Cayley coordinate
`ζ = (z - i) / (z + i)` the inverse rotation `k_θ⁻¹` is multiplication by `e^{-2iθ}`
(`TauCeti.sub_I_div_add_I_rotation_inv_smul`), so for a vector `u` of weight `m` the function
`u(z) (z + i) ^ n`, read in the coordinate `ζ`, is homogeneous of degree `-(m + n) / 2` under
rotations of the disc. By `TauCeti.eq_const_mul_pow_of_forall_exp_mul` it is a multiple of `ζ ^ j`
with `m = -(n + 2 j)`, or zero.

## Main statements

* `TauCeti.holomorphicDiscreteSeries_rotation_discreteSeriesWeightVector`:
  `π_n(k_θ) e_j = e^{-i(n + 2j)θ} e_j`.
* `TauCeti.rotationWeightSpace_holomorphicDiscreteSeries_eq_span`: the weight space of
  `-(n + 2 j)` is the line spanned by `e_j`.
* `TauCeti.rotationWeightSpace_holomorphicDiscreteSeries_eq_bot`: the other weight spaces vanish.
* `TauCeti.finrank_rotationWeightSpace_holomorphicDiscreteSeries`: the multiplicities.
-/

public noncomputable section

open Complex Metric MeasureTheory Matrix.SpecialLinearGroup
open UpperHalfPlane (denom upperHalfPlaneSet)
open TauCeti.UpperHalfPlane (sin_mul_add_cos_ne_zero denom_rotation_inv coe_rotation_inv_smul
  coe_rotation_inv_smul_add_I)
open scoped MatrixGroups

namespace TauCeti

section WeightSpace

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]

/-- The weight space of weight `m` of a continuous representation `π` of `SL(2, ℝ)` under the
rotations: the vectors `v` with `π(k_θ) v = e^{imθ} v` for all real `θ`. -/
def rotationWeightSpace (π : ContRepresentation ℂ SL(2, ℝ) V) (m : ℤ) : Submodule ℂ V :=
  ⨅ θ : ℝ, Module.End.eigenspace (π (rotation θ) : V →ₗ[ℂ] V) (exp (m * θ * I))

theorem mem_rotationWeightSpace {π : ContRepresentation ℂ SL(2, ℝ) V} {m : ℤ} {v : V} :
    v ∈ rotationWeightSpace π m ↔ ∀ θ : ℝ, π (rotation θ) v = exp (m * θ * I) • v := by
  simp [rotationWeightSpace, Submodule.mem_iInf]

end WeightSpace

/-! ### The rotations in the Cayley coordinate -/

/-- `k_θ⁻¹ • z - i = e^{-iθ} (z - i) / j(k_θ⁻¹, z)`. -/
theorem coe_rotation_inv_smul_sub_I (θ : ℝ) (τ : UpperHalfPlane) :
    (((rotation θ)⁻¹ • τ : UpperHalfPlane) : ℂ) - I =
      exp (-(θ * I)) * (τ - I) / (Real.sin θ * τ + Real.cos θ) := by
  rw [coe_rotation_inv_smul, div_sub' (sin_mul_add_cos_ne_zero θ τ), ← neg_mul, exp_mul_I, cos_neg,
    sin_neg, ← ofReal_cos, ← ofReal_sin]
  congr 1
  linear_combination (-(Real.sin θ : ℂ)) * I_sq

/-- In the Cayley coordinate `ζ = (z - i) / (z + i)` the inverse rotation `k_θ⁻¹` is
multiplication by `e^{-2iθ}`. -/
theorem sub_I_div_add_I_rotation_inv_smul (θ : ℝ) (τ : UpperHalfPlane) :
    ((((rotation θ)⁻¹ • τ : UpperHalfPlane) : ℂ) - I) /
        ((((rotation θ)⁻¹ • τ : UpperHalfPlane) : ℂ) + I) =
      exp (-2 * θ * I) * ((τ - I) / (τ + I)) := by
  have hexp : exp (-(θ * I)) = exp (-2 * θ * I) * exp (θ * I) := by
    rw [← exp_add]
    ring_nf
  have hD := sin_mul_add_cos_ne_zero θ τ
  have hτ : (τ : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg τ.im_pos.le
  rw [coe_rotation_inv_smul_sub_I, coe_rotation_inv_smul_add_I, div_div_div_cancel_right₀ hD, hexp]
  field_simp

variable {n : ℕ}

/-! ### Vectors of a given weight -/

/-- For a vector `u` of weight `m` in `A²_n`, the function `H(z) = u(z) (z + i) ^ n` satisfies
`H(k_θ⁻¹ • z) = e^{i(m + n)θ} H(z)`. -/
private theorem representative_rotation_inv_smul_mul {m : ℤ} {u : discreteSeriesSpace n}
    (hu : u ∈ rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) m)
    (θ : ℝ) (τ : UpperHalfPlane) :
    WeightedBergmanSpace.representative u ((rotation θ)⁻¹ • τ : UpperHalfPlane) *
        ((((rotation θ)⁻¹ • τ : UpperHalfPlane) : ℂ) + I) ^ n =
      exp ((m + n) * θ * I) * (WeightedBergmanSpace.representative u τ * ((τ : ℂ) + I) ^ n) := by
  have hD := sin_mul_add_cos_ne_zero θ τ
  have h := congrArg (fun v ↦ WeightedBergmanSpace.representative v τ)
    (mem_rotationWeightSpace.1 hu θ)
  rw [holomorphicDiscreteSeriesContRepresentation_apply, representative_holomorphicDiscreteSeries,
    WeightedBergmanSpace.representative_smul _ _ (mem_upperHalfPlaneOpens.2 τ.im_pos),
    denom_rotation_inv, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero n hD)] at h
  have hexp : exp ((m + n) * θ * I) = exp (m * θ * I) * exp (θ * I) ^ n := by
    rw [← exp_natCast_mul, ← exp_add]
    ring_nf
  rw [h, coe_rotation_inv_smul_add_I, div_pow, mul_pow, hexp, smul_eq_mul]
  field_simp

/-- For a vector `u` of weight `m`, the function `u(z) (z + i) ^ n` in the coordinate
`ζ = (z - i) / (z + i)` is homogeneous of degree `-(m + n) / 2` under rotations of the disc. -/
private theorem comp_cayley_exp_mul {m : ℤ} {u : discreteSeriesSpace n}
    (hu : u ∈ rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) m)
    (φ : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (fun z ↦ WeightedBergmanSpace.representative u z * (z + I) ^ n)
        (I * (1 + exp (φ * I) * w) / (1 - exp (φ * I) * w)) =
      exp ((-(m + n) / 2 : ℝ) * φ * I) •
        (fun z ↦ WeightedBergmanSpace.representative u z * (z + I) ^ n)
          (I * (1 + w) / (1 - w)) := by
  -- the point `τ` of the upper half-plane with coordinate `w`
  lift I * (1 + w) / (1 - w) to UpperHalfPlane using
    bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw with τ hτ
  have hw1 : w ≠ 1 := by
    rintro rfl
    simp at hw
  have hτw : ((τ : ℂ) - I) / (τ + I) = w := by
    rw [hτ, sub_I_div_add_I_I_mul_one_add_div_one_sub hw1]
  have hrot := sub_I_div_add_I_rotation_inv_smul (-φ / 2) τ
  rw [hτw, show -2 * ((-φ / 2 : ℝ) : ℂ) * I = φ * I by push_cast; ring] at hrot
  have hpt : I * (1 + exp (φ * I) * w) / (1 - exp (φ * I) * w) =
      ((rotation (-φ / 2))⁻¹ • τ : UpperHalfPlane) := by
    rw [← hrot, I_mul_one_add_sub_I_div_add_I_div_one_sub
      (add_I_ne_zero_of_im_nonneg ((rotation (-φ / 2))⁻¹ • τ).im_pos.le)]
  rw [hpt, representative_rotation_inv_smul_mul hu, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- `u(z) (z + i) ^ n` is holomorphic in the coordinate `ζ = (z - i) / (z + i)`. -/
private theorem differentiableOn_comp_cayley (u : discreteSeriesSpace n) :
    DifferentiableOn ℂ (fun w ↦ (fun z ↦ WeightedBergmanSpace.representative u z * (z + I) ^ n)
      (I * (1 + w) / (1 - w))) (ball 0 1) :=
  DifferentiableOn.comp_I_mul_one_add_div_one_sub <|
    (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane u).mul
      (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (z + I) ^ n).differentiableOn

/-- The value of `u(z) (z + i) ^ n` at `z` through the coordinate `ζ = (z - i) / (z + i)`. -/
private theorem comp_cayley_apply (u : discreteSeriesSpace n) {z : ℂ} (hz : 0 < z.im) :
    (fun z ↦ WeightedBergmanSpace.representative u z * (z + I) ^ n)
        (I * (1 + (z - I) / (z + I)) / (1 - (z - I) / (z + I))) =
      WeightedBergmanSpace.representative u z * (z + I) ^ n := by
  rw [I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hz.le)]

/-- **Vectors of weight `-(n + 2 j)`.** If `π_n(k_θ) u = e^{-i(n + 2j)θ} u` for all `θ`, then
`u(z) (z + i) ^ n` is a multiple of `((z - i) / (z + i)) ^ j` on the upper half-plane. -/
theorem exists_representative_mul_add_I_pow_eq {j : ℕ} {u : discreteSeriesSpace n}
    (hu : u ∈ rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n)
      (-(n + 2 * j))) :
    ∃ c : ℂ, ∀ z : ℂ, 0 < z.im →
      WeightedBergmanSpace.representative u z * (z + I) ^ n = ((z - I) / (z + I)) ^ j * c :=
  ⟨_, fun z hz ↦ by
    rw [← comp_cayley_apply u hz]
    refine eq_const_mul_pow_of_forall_exp_mul (differentiableOn_comp_cayley u) (fun φ w hw ↦ ?_)
      (bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz)
    rw [comp_cayley_exp_mul hu φ hw]
    congr 3
    push_cast
    ring⟩

/-- **The weights of `A²_n`** are among the integers `-(n + 2 j)`, `j` a natural number. -/
theorem rotationWeightSpace_holomorphicDiscreteSeries_eq_bot {m : ℤ}
    (hm : ∀ j : ℕ, m ≠ -(n + 2 * j)) :
    rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) m = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun u hu ↦ WeightedBergmanSpace.ext_upperHalfPlane fun τ ↦ ?_
  have hj (j : ℕ) : (j : ℝ) ≠ -(m + n) / 2 := fun h ↦ hm j <| by
    have : (m : ℝ) = -(n + 2 * j) := by linarith
    exact_mod_cast this
  have h := eq_zero_of_forall_exp_mul hj (differentiableOn_comp_cayley u)
    (fun φ w hw ↦ comp_cayley_exp_mul hu φ hw)
    (bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo τ.im_pos)
  rw [WeightedBergmanSpace.representative_zero (mem_upperHalfPlaneOpens.2 τ.im_pos)]
  exact (mul_eq_zero.1 ((comp_cayley_apply u τ.im_pos).symm.trans h)).resolve_right
    (pow_ne_zero n (add_I_ne_zero_of_im_nonneg τ.im_pos.le))

/-! ### The weight vectors -/

/-- The function `(z - i) ^ j / (z + i) ^ (n + j)` is holomorphic on the upper half-plane. -/
private theorem differentiableOn_weightVector (n j : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z - I) ^ j * ((z + I) ^ (n + j))⁻¹) upperHalfPlaneOpens :=
  fun z hz ↦ by
    have hz' : z + I ≠ 0 := add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneOpens.1 hz).le
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (z - I) ^ j) z := by fun_prop
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (z + I) ^ (n + j)) z := by fun_prop
    exact (h1.mul (h2.fun_inv (pow_ne_zero _ hz'))).differentiableWithinAt

/-- The function `(z - i) ^ j / (z + i) ^ (n + j)` is square integrable for `y ^ (n - 2) dx dy`:
it is bounded by `|z + i| ^ (-n)`. -/
private theorem memLp_weightVector (hn : 2 ≤ n) (j : ℕ) :
    MemLp (fun z : ℂ ↦ (z - I) ^ j * ((z + I) ^ (n + j))⁻¹) 2
      (upperHalfPlaneWeightedMeasure (n - 2)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine (memLp_add_I_pow_inv_upperHalfPlaneWeightedMeasure (α := n - 2) (m := n) (by linarith)
    (by linarith)).mono (aestronglyMeasurable_upperHalfPlaneWeightedMeasure
      (coe_upperHalfPlaneOpens ▸ differentiableOn_weightVector n j).continuousOn) ?_
  filter_upwards [IsBergmanMeasure.ae_mem (U := upperHalfPlaneOpens)
    (μ := upperHalfPlaneWeightedMeasure ((n : ℝ) - 2))] with z hz
  have hz0 : 0 < z.im := mem_upperHalfPlaneOpens.1 hz
  have hz' : z + I ≠ 0 := add_I_ne_zero_of_im_nonneg hz0.le
  have h : (z - I) ^ j * ((z + I) ^ (n + j))⁻¹ =
      ((z - I) / (z + I)) ^ j * ((z + I) ^ n)⁻¹ := by
    rw [pow_add, div_pow]
    field_simp
  rw [h, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) ((norm_sub_I_div_add_I_lt_one_iff hz').2 hz0).le)

/-- **The weight vectors** `e_j(z) = (z - i) ^ j / (z + i) ^ (n + j)` of `A²_n`, for `n ≥ 2`. The
rotation `k_θ` acts on `e_j` by `e^{-i(n + 2j)θ}`. -/
def discreteSeriesWeightVector (hn : 2 ≤ n) (j : ℕ) : discreteSeriesSpace n :=
  WeightedBergmanSpace.of _ (differentiableOn_weightVector n j) (memLp_weightVector hn j)

/-- The values of `e_j` on the upper half-plane. -/
@[simp]
theorem representative_discreteSeriesWeightVector (hn : 2 ≤ n) (j : ℕ) (τ : UpperHalfPlane) :
    WeightedBergmanSpace.representative (discreteSeriesWeightVector hn j) τ =
      ((τ : ℂ) - I) ^ j * (((τ : ℂ) + I) ^ (n + j))⁻¹ :=
  WeightedBergmanSpace.representative_of _ _ _ (mem_upperHalfPlaneOpens.2 τ.im_pos)

/-- The weight vectors are nonzero. -/
theorem discreteSeriesWeightVector_ne_zero (hn : 2 ≤ n) (j : ℕ) :
    discreteSeriesWeightVector hn j ≠ 0 := by
  intro h
  -- evaluate at `2 i`
  let τ : UpperHalfPlane := ⟨2 * I, by simp⟩
  have h1 := representative_discreteSeriesWeightVector hn j τ
  rw [h, WeightedBergmanSpace.representative_zero (mem_upperHalfPlaneOpens.2 τ.im_pos)] at h1
  have h2 : (τ : ℂ) - I ≠ 0 := by
    -- the coercion of `τ` is `2 * I` by definition
    change 2 * I - I ≠ 0
    simp [two_mul]
  exact mul_ne_zero (pow_ne_zero j h2)
    (inv_ne_zero (pow_ne_zero _ (add_I_ne_zero_of_im_nonneg τ.im_pos.le))) h1.symm

/-- **The weight of `e_j`**: `π_n(k_θ) e_j = e^{-i(n + 2j)θ} e_j`. -/
theorem holomorphicDiscreteSeries_rotation_discreteSeriesWeightVector (hn : 2 ≤ n) (j : ℕ)
    (θ : ℝ) :
    holomorphicDiscreteSeries n (rotation θ) (discreteSeriesWeightVector hn j) =
      exp (-((n + 2 * j) * θ * I)) • discreteSeriesWeightVector hn j := by
  refine WeightedBergmanSpace.ext_upperHalfPlane fun τ ↦ ?_
  have hD := sin_mul_add_cos_ne_zero θ τ
  have hτ : (τ : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg τ.im_pos.le
  have hexp : exp (-((n + 2 * j) * θ * I)) = exp (-(θ * I)) ^ j * (exp (θ * I) ^ (n + j))⁻¹ := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_neg, ← exp_add]
    congr 1
    push_cast
    ring
  rw [representative_holomorphicDiscreteSeries, representative_discreteSeriesWeightVector,
    WeightedBergmanSpace.representative_smul _ _ (mem_upperHalfPlaneOpens.2 τ.im_pos),
    representative_discreteSeriesWeightVector, denom_rotation_inv, coe_rotation_inv_smul_sub_I,
    coe_rotation_inv_smul_add_I, hexp, smul_eq_mul, div_pow, div_pow, mul_pow, mul_pow]
  generalize (Real.sin θ : ℂ) * τ + Real.cos θ = D at hD
  field_simp
  ring

/-- The weight space of `-(n + 2 j)` in `A²_n` is the line spanned by `e_j`. -/
theorem rotationWeightSpace_holomorphicDiscreteSeries_eq_span (hn : 2 ≤ n) (j : ℕ) :
    rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) (-(n + 2 * j)) =
      ℂ ∙ discreteSeriesWeightVector hn j := by
  refine le_antisymm (fun u hu ↦ ?_) ?_
  · obtain ⟨c, hc⟩ := exists_representative_mul_add_I_pow_eq hu
    refine Submodule.mem_span_singleton.2 ⟨c, WeightedBergmanSpace.ext_upperHalfPlane fun τ ↦ ?_⟩
    have hτ : (τ : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg τ.im_pos.le
    rw [WeightedBergmanSpace.representative_smul _ _ (mem_upperHalfPlaneOpens.2 τ.im_pos),
      representative_discreteSeriesWeightVector, smul_eq_mul]
    refine mul_right_cancel₀ (pow_ne_zero n hτ) ?_
    rw [hc τ τ.im_pos, pow_add, div_pow]
    field_simp
  · rw [Submodule.span_singleton_le_iff_mem, mem_rotationWeightSpace]
    intro θ
    rw [holomorphicDiscreteSeriesContRepresentation_apply,
      holomorphicDiscreteSeries_rotation_discreteSeriesWeightVector]
    congr 2
    push_cast
    ring

/-- The weight spaces of `A²_n`, `n ≥ 2`, are finite-dimensional. -/
theorem finite_rotationWeightSpace_holomorphicDiscreteSeries (hn : 2 ≤ n) (m : ℤ) :
    Module.Finite ℂ
      (rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) m) := by
  by_cases h : ∃ j : ℕ, m = -(n + 2 * j)
  · obtain ⟨j, rfl⟩ := h
    rw [rotationWeightSpace_holomorphicDiscreteSeries_eq_span hn]
    infer_instance
  · rw [rotationWeightSpace_holomorphicDiscreteSeries_eq_bot fun j hj ↦ h ⟨j, hj⟩]
    infer_instance

open scoped Classical in
/-- **The `SO(2)`-types of the holomorphic discrete series** of weight `n ≥ 2`: the weights are
`-(n + 2 j)` for `j` a natural number, each with multiplicity one. -/
theorem finrank_rotationWeightSpace_holomorphicDiscreteSeries (hn : 2 ≤ n) (m : ℤ) :
    Module.finrank ℂ (rotationWeightSpace (holomorphicDiscreteSeriesContRepresentation n) m) =
      if ∃ j : ℕ, m = -(n + 2 * j) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [rotationWeightSpace_holomorphicDiscreteSeries_eq_span hn,
      finrank_span_singleton (discreteSeriesWeightVector_ne_zero hn j)]
  · rw [rotationWeightSpace_holomorphicDiscreteSeries_eq_bot fun j hj ↦ h ⟨j, hj⟩, finrank_bot]

end TauCeti
