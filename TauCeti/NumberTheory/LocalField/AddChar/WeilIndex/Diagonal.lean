/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.OrthogonalSum
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.NumberTheory.LocalField.Topology

/-!
# The Weil index of diagonal forms and of shifted characters

Let `K` be a nonarchimedean local field and `ψ` a nontrivial continuous additive character of `K`.
The Weil index of a diagonal form is the product of its one-dimensional indices,
`γ_ψ(∑ aᵢ xᵢ²) = ∏ γ_ψ(aᵢ x²)`, and replacing `ψ` by the character `ψ_b(x) = ψ(b x)` has the same
effect as scaling the form by `b`: `γ_{ψ_b}(Q) = γ_ψ(b Q)`. So every Weil index of a quadratic form
over a field with `2 ≠ 0` is a product of the numbers `γ_ψ(a x²)`, for one fixed `ψ`.

## Main results

* `AddChar.weilIndex_weightedSumSquares`: `γ_ψ(∑ aᵢ xᵢ²) = ∏ γ_ψ(aᵢ x²)`.
* `AddChar.weilIndex_mulShift`: `γ_{ψ_b}(Q) = γ_ψ(b Q)`.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.4, pp. 17–18.
-/

public section

open MeasureTheory Measure Filter Topology ValuativeRel TauCeti
open scoped NNReal

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle}

/-- **The Weil index of a diagonal form** is the product of its one-dimensional indices:
`γ_ψ(∑ aᵢ xᵢ²) = ∏ γ_ψ(aᵢ x²)`. -/
theorem weilIndex_weightedSumSquares (hψ : Continuous ψ) (h1 : ψ ≠ 1) (a : ι → K) :
    ψ.weilIndex (QuadraticMap.weightedSumSquares K a) =
      ∏ i, ψ.weilIndex (a i • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) := by
  classical
  -- Split off one coordinate at a time.
  suffices h : ∀ [DecidableEq ι] (w : ι → K),
      ψ.weilIndex (QuadraticMap.weightedSumSquares K w) =
        ∏ i, ψ.weilIndex (w i • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) from h a
  refine Fintype.induction_empty_option (P := fun α _ ↦ ∀ [DecidableEq α] (w : α → K),
    ψ.weilIndex (QuadraticMap.weightedSumSquares K w) =
      ∏ i, ψ.weilIndex (w i • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0)) ?_ ?_ ?_ ι
  · intro α β _ e ih _ w
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [weilIndex_eq_of_isometryEquiv hψ h1
      (QuadraticForm.isometryEquivWeightedSumSquaresReindex w e), ih, ← e.prod_comp]
    rfl
  · intro _ w
    simp
  · intro α _ ih _ w
    let e : α ⊕ Fin 1 ≃ Option α := ((Equiv.optionEquivSumPUnit.{0} α).trans
      (Equiv.sumCongr (Equiv.refl α) (Equiv.ofUnique PUnit (Fin 1)))).symm
    have hsum : QuadraticMap.weightedSumSquares K
        (w ∘ e) =
        (QuadraticMap.weightedSumSquares K fun i ↦ w (some i)).orthogonalSum
          (w none • QuadraticMap.proj (R := K) (A := K) (0 : Fin 1) 0) := by
      ext x
      simp [e, QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type]
    rw [weilIndex_eq_of_isometryEquiv hψ h1
      (QuadraticForm.isometryEquivWeightedSumSquaresReindex w e), hsum,
      weilIndex_orthogonalSum hψ h1, ih, Fintype.prod_option, mul_comm]

/-- **Shifting the character scales the form.** For `b ≠ 0`, the Weil index of `Q` for the
character `x ↦ ψ (b x)` is the Weil index of `b Q` for `ψ`. -/
theorem weilIndex_mulShift (hψ : Continuous ψ) (h1 : ψ ≠ 1) (b : Kˣ)
    (Q : QuadraticForm K (ι → K)) :
    (ψ.mulShift (b : K)).weilIndex Q = ψ.weilIndex ((b : K) • Q) := by
  have hdet := QuadraticMap.det_toMatrix'_polarBilin_smul (b : K) Q
  have hG (m : ℤ) : (ψ.mulShift (b : K)).quadraticGaussIntegral Q m =
      (√(normalizedAbsoluteValue K (b : K) : ℝ) : ℂ) ^ Fintype.card ι *
        ψ.quadraticGaussIntegral ((b : K) • Q) m := by
    have hμ : (Measure.pi fun _ : ι ↦ (ψ.mulShift (b : K)).selfDualMeasure) =
        (NNReal.sqrt (normalizedAbsoluteValue K (b : K)) ^ Fintype.card ι) •
          Measure.pi fun _ : ι ↦ ψ.selfDualMeasure := by
      simp_rw [selfDualMeasure_mulShift_eq_sqrt_smul (setOf_eq_one_mem_nhds_zero hψ) h1 b]
      rw [Measure.pi_smul, Finset.prod_const, Finset.card_univ]
    rw [quadraticGaussIntegral_def, quadraticGaussIntegral_def, hμ, Measure.restrict_smul,
      integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    simp
  by_cases hQ : (QuadraticMap.polarBilin Q).Nondegenerate
  swap
  · rw [weilIndex_eq_zero_of_not_nondegenerate hQ, weilIndex_eq_zero_of_not_nondegenerate]
    refine mt (fun h ↦ LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr ?_) hQ
    have h' := LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp h
    exact right_ne_zero_of_mul (hdet ▸ h')
  have hbQ : (QuadraticMap.polarBilin ((b : K) • Q)).Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr ?_
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ b.ne_zero)
      (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hQ)
  have hψb : Continuous (ψ.mulShift (b : K)) := hψ.comp (continuous_const_mul (b : K))
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψb
    ((mulShift_unit_eq_one_iff ψ b.isUnit).not.mpr h1) hQ
  obtain ⟨m₁, hm₁⟩ := exists_weilIndex_eq hψ h1 hbQ
  have hsqrt (r : ℝ) (hr : 0 ≤ r) (n : ℕ) : √(r ^ n) = √r ^ n :=
    (Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hr n) (by positivity)).mpr
      (by rw [← mul_pow, Real.mul_self_sqrt hr])
  rw [hm₀ (min m₀ m₁) (min_le_left _ _), hm₁ (min m₀ m₁) (min_le_right _ _), hG, hdet, map_mul,
    map_pow, NNRat.cast_mul, NNRat.cast_pow, Real.sqrt_mul (by positivity),
    hsqrt _ (by positivity)]
  push_cast
  ring

end AddChar
