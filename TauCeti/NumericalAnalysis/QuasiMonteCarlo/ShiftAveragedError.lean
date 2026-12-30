/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.QuasiMonteCarlo.WorstCaseError
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.InnerProductSpace.Reproducing
import TauCeti.MeasureTheory.Constructions.UnitInterval.Rotate
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The shift-averaged worst-case error of a quasi-Monte Carlo rule

A shift `Δ` of the unit cube `[0, 1]^s` moves a point set `t₀, …, t_{n-1}` to the points
`{tᵢ + Δ}`, with fractional parts taken in each coordinate. The equal-weight rule on the shifted
points, for a uniformly distributed random shift `Δ`, is a *randomly shifted* quasi-Monte Carlo
rule. Its mean-square error over the unit ball of a reproducing kernel Hilbert space `H` is
controlled by the shift-averaged worst-case error
`e^sh(P) = (∫ e(P + Δ)² dΔ)^{1/2}`.

A rotation of the cube preserves the volume. Averaging the formula for the squared worst-case error
over the shift therefore replaces the kernel `K` by the shift-averaged kernel
`K^sh(x, y) = ∫ K({x + Δ}, {y + Δ}) dΔ`, and
`e^sh(P)² = n⁻² ∑ᵢ ∑ₗ K^sh(tᵢ, tₗ) - ∫∫ K`.
For the unanchored kernel with weights `γ_u`, the shift-averaged kernel is
`∑_u γ_u ∏_{j ∈ u} B₂({xⱼ - yⱼ})`, where `B₂` is the second Bernoulli polynomial.

## Main definitions

* `TauCeti.cubeRotate x Δ`: the point `{x + Δ}` of the unit cube.
* `TauCeti.shiftPoints P Δ`: the shifted points `{P i + Δ}`.
* `TauCeti.shiftAveragedError H P`: the shift-averaged worst-case error of the rule on `P` in `H`.
* `TauCeti.shiftAveragedKernel k`: the shift-averaged kernel `K^sh`.

## Main results

* `TauCeti.lintegral_enorm_integral_sub_qmcRule_shiftPoints_sq_le`: the mean-square error of a
  randomly shifted rule at `f` is at most `e^sh(P)² ‖f‖²`.
* `TauCeti.shiftAveragedError_sq_eq`: the formula for `e^sh(P)²` for a continuous kernel.
* `TauCeti.shiftAveragedKernel_unanchoredKernel`: the shift-averaged unanchored kernel.
* `TauCeti.shiftAveragedError_sq_eq_of_unanchoredKernel`: the formula for `e^sh(P)²` in the
  unanchored space.

## References

* J. Dick, F. Y. Kuo and I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288, §5.2, (5.8), p. 195, Theorem 5.3, p. 196, and Lemma 5.4,
  p. 197.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {s n : ℕ}

/-! ### Rotations of the unit cube -/

/-- The rotation of the unit cube by `x`: the point `{x + Δ}`, with fractional parts taken in each
coordinate. -/
noncomputable def cubeRotate (x Δ : Cube s) : Cube s := fun j ↦ unitInterval.rotate (x j) (Δ j)

/-- The coordinates of `cubeRotate x Δ`. -/
@[simp]
theorem cubeRotate_apply (x Δ : Cube s) (j : Fin s) :
    cubeRotate x Δ j = unitInterval.rotate (x j) (Δ j) := (rfl)

/-- `cubeRotate x Δ` is symmetric in `x` and `Δ`. -/
theorem cubeRotate_comm (x Δ : Cube s) : cubeRotate x Δ = cubeRotate Δ x :=
  funext fun _ ↦ by simp only [cubeRotate_apply, unitInterval.rotate_comm]

/-- The rotation of the unit cube by `x` preserves the volume. -/
theorem measurePreserving_cubeRotate (x : Cube s) : MeasurePreserving (cubeRotate x) := by
  have h : cubeRotate x = fun Δ j ↦ unitInterval.rotate (x j) (Δ j) :=
    funext₂ fun Δ j ↦ cubeRotate_apply x Δ j
  rw [h]
  exact volume_preserving_pi fun j ↦ unitInterval.measurePreserving_rotate (x j)

/-- The shifted point set `{P i + Δ}`. -/
noncomputable def shiftPoints (P : Fin n → Cube s) (Δ : Cube s) : Fin n → Cube s :=
  fun i ↦ cubeRotate (P i) Δ

/-- The points of `shiftPoints P Δ`. -/
@[simp]
theorem shiftPoints_apply (P : Fin n → Cube s) (Δ : Cube s) (i : Fin n) :
    shiftPoints P Δ i = cubeRotate (P i) Δ := (rfl)

/-! ### The shift-averaged error -/

/-- The shift-averaged worst-case error `(∫ e(P + Δ)² dΔ)^{1/2}` of the equal-weight rule on the
points `P i`, in the reproducing kernel Hilbert space `H`. -/
noncomputable def shiftAveragedError (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (Cube s) ℝ] (P : Fin n → Cube s) : ℝ≥0∞ :=
  (∫⁻ Δ, worstCaseError H (shiftPoints P Δ) ^ 2) ^ (1 / 2 : ℝ)

/-- The defining formula of `shiftAveragedError`. -/
theorem shiftAveragedError_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (Cube s) ℝ] (P : Fin n → Cube s) :
    shiftAveragedError H P = (∫⁻ Δ, worstCaseError H (shiftPoints P Δ) ^ 2) ^ (1 / 2 : ℝ) :=
  (rfl)

/-- The squared shift-averaged error is the average of the squared worst-case error over the
shift. -/
theorem shiftAveragedError_sq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (Cube s) ℝ] (P : Fin n → Cube s) :
    shiftAveragedError H P ^ 2 = ∫⁻ Δ, worstCaseError H (shiftPoints P Δ) ^ 2 := by
  rw [shiftAveragedError_def, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The shift-averaged error of the empty rule is the initial error. -/
@[simp]
theorem shiftAveragedError_fin_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (Cube s) ℝ] (P : Fin 0 → Cube s) :
    shiftAveragedError H P = initialIntegrationError H := by
  simp only [shiftAveragedError_def, worstCaseError_fin_zero, lintegral_const, measure_univ,
    mul_one, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **The mean-square error of a randomly shifted rule** at a function `f` is at most
`e^sh(P)² ‖f‖²`. -/
theorem lintegral_enorm_integral_sub_qmcRule_shiftPoints_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (Cube s) ℝ] (P : Fin n → Cube s) (f : H) :
    ∫⁻ Δ, ‖(∫ x, f x) - qmcRule (shiftPoints P Δ) f‖ₑ ^ 2 ≤
      shiftAveragedError H P ^ 2 * ‖f‖ₑ ^ 2 := by
  rw [shiftAveragedError_sq, ← lintegral_mul_const' _ _ (by finiteness)]
  refine lintegral_mono fun Δ ↦ ?_
  rw [← mul_pow]
  gcongr
  exact enorm_integral_sub_qmcRule_le_mul (shiftPoints P Δ) f

/-! ### The shift-averaged kernel -/

/-- The shift-averaged kernel `K^sh(x, y) = ∫ k({x + Δ}, {y + Δ}) dΔ` of a kernel `k` on the unit
cube. -/
noncomputable def shiftAveragedKernel (k : Cube s → Cube s → ℝ) (x y : Cube s) : ℝ :=
  ∫ Δ, k (cubeRotate x Δ) (cubeRotate y Δ)

/-- The defining formula of `shiftAveragedKernel`. -/
theorem shiftAveragedKernel_def (k : Cube s → Cube s → ℝ) (x y : Cube s) :
    shiftAveragedKernel k x y = ∫ Δ, k (cubeRotate x Δ) (cubeRotate y Δ) := (rfl)

/-- For a continuous kernel `k`, the integrand of the shift-averaged kernel is integrable. -/
theorem integrable_comp_cubeRotate {k : Cube s → Cube s → ℝ}
    (hk : Continuous fun p : Cube s × Cube s ↦ k p.1 p.2) (x y : Cube s) :
    Integrable fun Δ ↦ k (cubeRotate x Δ) (cubeRotate y Δ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  exact .of_bound (hk.measurable.comp ((measurePreserving_cubeRotate x).measurable.prodMk
    (measurePreserving_cubeRotate y).measurable)).aestronglyMeasurable C
    (ae_of_all _ fun Δ ↦ hC (cubeRotate x Δ, cubeRotate y Δ) (Set.mem_univ _))

/-- **The squared shift-averaged error** of a rule on `n ≥ 1` points, in a reproducing kernel
Hilbert space of real functions on the unit cube with a jointly continuous scalar kernel `k`:
`e^sh(P)² = n⁻² ∑ᵢ ∑ₗ K^sh(P i, P l) - ∫∫ k`. -/
theorem shiftAveragedError_sq_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (Cube s) ℝ] (k : Cube s → Cube s → ℝ)
    (hk : Continuous fun p : Cube s × Cube s ↦ k p.1 p.2)
    (hK : RKHS.kernel H = positiveDefiniteKernelOperator k) (hn : 0 < n) (P : Fin n → Cube s) :
    shiftAveragedError H P ^ 2 = ENNReal.ofReal
      (1 / (n : ℝ) ^ 2 * ∑ i, ∑ l, shiftAveragedKernel k (P i) (P l) - ∫ x, ∫ y, k x y) := by
  have hG : Integrable fun x ↦ ∫ y, k x y :=
    hk.integrable_of_compactSpace.integral_prod_left
  -- The middle term of the squared error does not depend on the point after averaging.
  have hGi (i : Fin n) : Integrable fun Δ ↦ ∫ y, k (cubeRotate (P i) Δ) y :=
    (measurePreserving_cubeRotate (P i)).integrable_comp_of_integrable hG
  have hGe (i : Fin n) : ∫ Δ, ∫ y, k (cubeRotate (P i) Δ) y = ∫ x, ∫ y, k x y :=
    (measurePreserving_cubeRotate (P i)).hasLaw.integral_comp hG.aestronglyMeasurable
  set F : Cube s → ℝ := fun Δ ↦ (∫ x, ∫ y, k x y) -
    2 / n * ∑ i, (∫ y, k (cubeRotate (P i) Δ) y) +
    1 / (n : ℝ) ^ 2 * ∑ i, ∑ l, k (cubeRotate (P i) Δ) (cubeRotate (P l) Δ) with hF
  have hwce (Δ : Cube s) : worstCaseError H (shiftPoints P Δ) ^ 2 = ENNReal.ofReal (F Δ) := by
    simpa only [shiftPoints_apply] using (worstCaseError_sq_eq H k hk hK (shiftPoints P Δ)).1
  have hF0 (Δ : Cube s) : 0 ≤ F Δ := by
    have hint : Integrable fun x : Cube s ↦ RKHS.kerFun H x (1 : ℝ) :=
      RKHS.integrable_kerFun_of_compactSpace (by simpa [hK] using hk)
    have h := RKHS.norm_integral_kerFun_sub_sq hint (shiftPoints P Δ)
    simp only [hK, positiveDefiniteKernelOperator_apply, shiftPoints_apply, mul_one] at h
    exact (sq_nonneg _).trans_eq h
  have hdiag : Integrable fun Δ ↦ ∑ i, ∑ l, k (cubeRotate (P i) Δ) (cubeRotate (P l) Δ) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_comp_cubeRotate hk (P i) (P l)
  have hmid : Integrable fun Δ ↦ (∫ x, ∫ y, k x y) -
      2 / n * ∑ i, (∫ y, k (cubeRotate (P i) Δ) y) :=
    (integrable_const _).sub ((integrable_finsetSum _ fun i _ ↦ hGi i).const_mul _)
  have hFi : Integrable F := hmid.add (hdiag.const_mul _)
  rw [shiftAveragedError_sq, lintegral_congr hwce,
    ← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0), hF,
    integral_add hmid (hdiag.const_mul _),
    integral_sub (integrable_const _) ((integrable_finsetSum _ fun i _ ↦ hGi i).const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ ↦ hGi i,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_comp_cubeRotate hk (P i) (P l)]
  simp_rw [integral_finsetSum _ fun l _ ↦ integrable_comp_cubeRotate hk _ (P l), hGe,
    ← shiftAveragedKernel_def]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [integral_const, probReal_univ, one_smul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-! ### The unanchored kernel -/

/-- The shift-averaged unanchored kernel is `∑_u γ_u ∏_{j ∈ u} B₂({xⱼ - yⱼ})`. -/
theorem shiftAveragedKernel_unanchoredKernel (γ : Finset (Fin s) → ℝ) (x y : Cube s) :
    shiftAveragedKernel (unanchoredKernel s γ) x y =
      ∑ u : Finset (Fin s), γ u * ∏ j ∈ u, bernoulliTwo (Int.fract ((x j : ℝ) - y j)) := by
  have hprod (u : Finset (Fin s)) :
      ∫ Δ : Cube s, ∏ j ∈ u, unanchoredEta (cubeRotate x Δ j) (cubeRotate y Δ j) =
        ∏ j ∈ u, bernoulliTwo (Int.fract ((x j : ℝ) - y j)) := by
    simp only [cubeRotate_apply]
    rw [integral_finset_prod_volume_eq_prod u fun j (t : unitInterval) ↦
      unanchoredEta (unitInterval.rotate (x j) t) (unitInterval.rotate (y j) t)]
    exact prod_congr rfl fun j _ ↦ integral_unanchoredEta_rotate (x j) (y j)
  have hint (u : Finset (Fin s)) : Integrable fun Δ : Cube s ↦
      γ u * ∏ j ∈ u, unanchoredEta (cubeRotate x Δ j) (cubeRotate y Δ j) :=
    (integrable_comp_cubeRotate (k := fun x y : Cube s ↦ ∏ j ∈ u, unanchoredEta (x j) (y j))
      (by simp only [unanchoredEta_def, bernoulliTwo_def]; fun_prop) x y).const_mul _
  simp only [shiftAveragedKernel_def, unanchoredKernel_def]
  rw [integral_finsetSum _ fun u _ ↦ hint u]
  simp only [integral_const_mul, hprod]

/-- **The squared shift-averaged error in the unanchored space**: for a rule on `n ≥ 1` points and
any weights,
`e^sh(P)² = ∑_{u ≠ ∅} γ_u n⁻² ∑ᵢ ∑ₗ ∏_{j ∈ u} B₂({P i j - P l j})`. -/
theorem shiftAveragedError_sq_eq_of_unanchoredKernel (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (Cube s) ℝ] (γ : Finset (Fin s) → ℝ)
    (hK : RKHS.kernel H = positiveDefiniteKernelOperator (unanchoredKernel s γ)) (hn : 0 < n)
    (P : Fin n → Cube s) :
    shiftAveragedError H P ^ 2 = ENNReal.ofReal (∑ u ∈ univ.erase ∅,
      γ u * ((∑ i, ∑ l, ∏ j ∈ u, bernoulliTwo (Int.fract ((P i j : ℝ) - P l j))) / n ^ 2)) := by
  rw [shiftAveragedError_sq_eq H _ (continuous_unanchoredKernel s γ) hK hn P]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hswap : 1 / (n : ℝ) ^ 2 * ∑ i, ∑ l, shiftAveragedKernel (unanchoredKernel s γ) (P i) (P l) =
      ∑ u : Finset (Fin s), γ u *
        ((∑ i, ∑ l, ∏ j ∈ u, bernoulliTwo (Int.fract ((P i j : ℝ) - P l j))) / n ^ 2) := by
    simp_rw [shiftAveragedKernel_unanchoredKernel, sum_comm (s := (univ : Finset (Fin n)))
      (t := (univ : Finset (Finset (Fin s)))), mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    simp_rw [← mul_sum]
    ring
  rw [hswap, ← sum_erase_add _ _ (mem_univ ∅)]
  simp [hn', pow_two]

end TauCeti
