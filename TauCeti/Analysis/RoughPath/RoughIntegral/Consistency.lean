/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.RoughIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.RoughPath.RoughIntegral.ContinuousIntegrand
import TauCeti.Analysis.RoughPath.YoungIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Consistency of the rough integral with the Riemann integral

For a path `X : ℝ → ℝ^d` of class `C¹`, the rough integral against its canonical lift
`canonicalLift X s t = ∫_s^t (X r - X s) ⊗ X' r dr` is the Riemann integral: for every integrand
`Y` controlled by `X` on `[0, T]` with exponent `0 < α`, whatever its Gubinelli derivative `Y'`,
`∫_s^t Y dX = ∫_s^t Y r (X' r) dr` for `0 ≤ s ≤ t ≤ T`. More generally, for the lift
`canonicalLift X s t + (t - s) A` with a fixed second-level tensor `A` the rough integral acquires
the area correction `∫_s^t contract2 (Y' r) A dr`. The identity holds for every `A`; antisymmetry
of `A` matters only for the perturbed lift to be weakly geometric, which is not used here.

We first lower the control exponent to `β = min α 1`. Since `X` is Lipschitz on `[0, T]`,
both `Y` and `Y'` are `β`-Hölder there. For the canonical lift we apply
`TauCeti.roughIntegral_canonicalLift_of_continuousOn`. For the area correction we use the
uniqueness half of the sewing lemma,
`TauCeti.eq_sewing`. The right-hand side is additive and differs from the compensated increment
`Y u (X v - X u) + contract2 (Y' u) (canonicalLift X u v + (v - u) A)` by
`O((v - u) ^ (1 + β))`. Indeed,
`Y u (X v - X u)` and `(v - u) contract2 (Y' u) A` are within `O((v - u) ^ (1 + β))` of the
corresponding integrals over `[u, v]`, and the canonical lift is `O((v - u) ^ 2)` because `X` is
Lipschitz on `[0, T]`.

## Main results

* `TauCeti.roughIntegral_canonicalLift_add_smul`: the rough integral against
  `canonicalLift X + (t - s) A` is `∫ Y r (X' r) dr + ∫ contract2 (Y' r) A dr`.
* `TauCeti.roughIntegral_canonicalLift`: the rough integral against the canonical lift of a `C¹`
  path is the Riemann integral `∫_s^t Y r (X' r) dr`.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Section 4.2
  (the rough integral is the Riemann–Stieltjes integral for smooth paths, and the effect of
  perturbing the area of a rough path).
-/

public section

noncomputable section

open Set intervalIntegral

namespace TauCeti

open RoughPath

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- On `[u, v] ⊆ [0, T]`, the second-level term of the compensated increment against the canonical
lift of a `C¹` path is `O((v - u) ^ (1 + α))`, given the Hölder bound of `Y'` and the bound
`‖canonicalLift X s t‖ ≤ Kxx |t - s| ^ 2`. -/
private theorem norm_contract2_canonicalLift_le {α T Cd Kxx : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {X : ℝ → Vec d} {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W}
    (hCd : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Cd * |t - s| ^ α)
    (hKxx : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖canonicalLift X s t‖ ≤ Kxx * |t - s| ^ (2 * 1 : ℝ))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
    ‖contract2 (Y' u) (canonicalLift X u v)‖ ≤
      d ^ 2 * (‖Y' 0‖ + |Cd| * T ^ α) * (|Kxx| * (T ^ (1 - α) * (v - u) ^ (1 + α))) := by
  have huI : u ∈ Icc 0 T := ⟨hu, huv.trans hv⟩
  have hvI : v ∈ Icc 0 T := ⟨hu.trans huv, hv⟩
  have hvu : 0 ≤ v - u := sub_nonneg.2 huv
  have hY'u := norm_le_norm_zero_add_mul_rpow_of_holder (f := Y') hα.le hCd huI
  have hB : 0 ≤ d ^ 2 * (‖Y' 0‖ + |Cd| * T ^ α) :=
    mul_nonneg (by positivity) ((norm_nonneg (Y' u)).trans hY'u)
  refine (norm_contract2_le _ _).trans (mul_le_mul (by gcongr) ?_ (norm_nonneg _) hB)
  refine (hKxx u huI v hvI).trans ?_
  rw [abs_of_nonneg hvu]
  gcongr
  · exact le_abs_self Kxx
  · have := Real.rpow_le_rpow_sub_mul_rpow_of_le hvu (show v - u ≤ T by linarith)
      (show 1 + α ≤ 2 * 1 by linarith) (by norm_num)
    rwa [show (2 : ℝ) * 1 - (1 + α) = 1 - α by ring] at this

variable [CompleteSpace W]

/-- On `[u, v] ⊆ [0, T]`, the integrals `∫ Y r (X' r) dr + ∫ contract2 (Y' r) A dr` differ from the
compensated increment against `canonicalLift X + (v - u) A` by `O((v - u) ^ (1 + α))`. -/
private theorem norm_integral_sub_roughIncrement_le {α T CY Cd M Kxx : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) {X : ℝ → Vec d} (hX : ContDiff ℝ 1 X) {Y : ℝ → Vec d →L[ℝ] W}
    {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W} (A : Ten2 d)
    (hCY : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y t - Y s‖ ≤ CY * |t - s| ^ α)
    (hCd : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Y' t - Y' s‖ ≤ Cd * |t - s| ^ α)
    (hM : ∀ r ∈ Icc 0 T, ‖deriv X r‖ ≤ M)
    (hKxx : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖canonicalLift X s t‖ ≤ Kxx * |t - s| ^ (2 * 1 : ℝ))
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T)
    (hYX : IntervalIntegrable (fun r ↦ Y r (deriv X r)) MeasureTheory.volume u v)
    (hYA : IntervalIntegrable (fun r ↦ contract2 (Y' r) A) MeasureTheory.volume u v) :
    ‖(∫ r in u..v, Y r (deriv X r)) + (∫ r in u..v, contract2 (Y' r) A) -
        roughIncrement X (fun u v ↦ canonicalLift X u v + (v - u) • A) Y Y' u v‖ ≤
      (|CY| * |M| + d ^ 2 * |Cd| * ‖A‖ + d ^ 2 * (‖Y' 0‖ + |Cd| * T ^ α) * |Kxx| * T ^ (1 - α)) *
        (v - u) ^ (1 + α) := by
  have huI : u ∈ Icc 0 T := ⟨hu, huv.trans hv⟩
  have hvu : 0 ≤ v - u := sub_nonneg.2 huv
  have hIcc {r : ℝ} (hr : r ∈ Icc u v) : r ∈ Icc 0 T := ⟨hu.trans hr.1, hr.2.trans hv⟩
  -- A Hölder bound based at `u` is a bound by `(v - u) ^ α` on `[u, v]`.
  have hpow {C : ℝ} {r : ℝ} (hr : r ∈ Icc u v) : C * |r - u| ^ α ≤ |C| * (v - u) ^ α := by
    rw [abs_of_nonneg (sub_nonneg.2 hr.1)]
    exact mul_le_mul (le_abs_self C) (Real.rpow_le_rpow (sub_nonneg.2 hr.1)
      (by linarith [hr.2]) hα.le) (Real.rpow_nonneg (sub_nonneg.2 hr.1) _) (abs_nonneg C)
  have hX' : ContinuousOn (deriv X) (uIcc u v) := (hX.continuous_deriv le_rfl).continuousOn
  have h₁ := norm_apply_sub_sub_intervalIntegral_le (X' := deriv X) huv
    hX.continuous.continuousOn (fun r _ ↦ ((hX.differentiable one_ne_zero) r).hasDerivAt)
    hX'.intervalIntegrable hYX
    (fun r hr ↦ (hCY u huI r (hIcc hr)).trans (hpow hr))
    (fun r hr ↦ (hM r (hIcc hr)).trans (le_abs_self M))
  have h₂ : ‖(∫ r in u..v, contract2 (Y' r) A) - (v - u) • contract2 (Y' u) A‖ ≤
      d ^ 2 * (|Cd| * (v - u) ^ α) * ‖A‖ * (v - u) := by
    rw [← integral_const, ← integral_sub hYA intervalIntegrable_const]
    refine (norm_integral_le_of_norm_le_const fun r hr ↦ ?_).trans_eq
      (by rw [abs_of_nonneg hvu])
    have hr' : r ∈ Icc u v := Ioc_subset_Icc_self (by rwa [uIoc_of_le huv] at hr)
    rw [← contract2_sub_left]
    refine (norm_contract2_le _ _).trans ?_
    gcongr
    exact (hCd u huI r (hIcc hr')).trans (hpow hr')
  have h₃ := norm_contract2_canonicalLift_le hα hα1 hCd hKxx hu huv hv
  rw [roughIncrement_def, contract2_add_right, contract2_smul_right]
  have hsplit : (∫ r in u..v, Y r (deriv X r)) + (∫ r in u..v, contract2 (Y' r) A) -
      (Y u (X v - X u) + (contract2 (Y' u) (canonicalLift X u v) +
        (v - u) • contract2 (Y' u) A)) =
      -(Y u (X v - X u) - ∫ r in u..v, Y r (deriv X r)) +
        ((∫ r in u..v, contract2 (Y' r) A) - (v - u) • contract2 (Y' u) A) -
        contract2 (Y' u) (canonicalLift X u v) := by
    abel
  rw [hsplit]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_neg _).trans_le h₁) h₂)) h₃).trans_eq ?_)
  rw [Real.rpow_add' hvu (by linarith), Real.rpow_one]
  ring

/-- **Area correction of the rough integral.** For a `C¹` path `X`, a fixed tensor `A`, and `Y`
controlled by `X` on `[0, T]` with Gubinelli derivative `Y'`, `0 < α`, the rough integral
against the lift `canonicalLift X u v + (v - u) A` is
`∫_s^t Y r (X' r) dr + ∫_s^t contract2 (Y' r) A dr` for `0 ≤ s ≤ t ≤ T`. -/
theorem roughIntegral_canonicalLift_add_smul {α T : ℝ} (hα : 0 < α)
    {X : ℝ → Vec d} (hX : ContDiff ℝ 1 X) {Y : ℝ → Vec d →L[ℝ] W}
    {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W} (hY : IsControlled α T X Y Y') (A : Ten2 d)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    roughIntegral X (fun u v ↦ canonicalLift X u v + (v - u) • A) Y Y' s t =
      (∫ r in s..t, Y r (deriv X r)) + ∫ r in s..t, contract2 (Y' r) A := by
  -- replace `α` by an exponent at most `1`
  wlog hα1 : α ≤ 1 generalizing α
  · exact this one_pos (hY.of_exponent_le (le_of_not_ge hα1)) le_rfl
  obtain ⟨Kx, hKx⟩ := (isHolderRoughPath_canonicalLift hα1 hX).1.holder
  obtain ⟨Kxx, hKxx⟩ := (isHolderRoughPath_canonicalLift (α := 1) (T := T) le_rfl hX).1.holder₂
  obtain ⟨CY, hCY⟩ := hY.exists_norm_sub_le hα.le ⟨Kx, hKx⟩
  obtain ⟨Cd, hCd⟩ := hY.deriv_holder
  have hX' : ContinuousOn (deriv X) (Icc 0 T) := (hX.continuous_deriv le_rfl).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hX'
  have hcA : Continuous fun B : Vec d →L[ℝ] Vec d →L[ℝ] W ↦ contract2 B A :=
    continuous_contract2.comp (continuous_id.prodMk continuous_const)
  have hYX := (continuousOn_of_norm_sub_le_mul_rpow hα hCY).clm_apply hX'
  have hYA : ContinuousOn (fun r ↦ contract2 (Y' r) A) (Icc 0 T) :=
    hcA.comp_continuousOn (continuousOn_of_norm_sub_le_mul_rpow (f := Y') hα hCd)
  have hint {f : ℝ → W} (hf : ContinuousOn f (Icc 0 T)) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ T)
      (huv : u ≤ v) : IntervalIntegrable f MeasureTheory.volume u v :=
    (hf.mono (uIcc_subset_Icc ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩)).intervalIntegrable
  rw [roughIntegral_def]
  refine (eq_sewing (a := 0) (b := T) (γ := 1 + α) (by linarith)
    (fun u w v hu huw hwv hv ↦ ?_)
    (fun u v hu huv hv ↦ norm_integral_sub_roughIncrement_le hα hα1 hX A hCY hCd hM hKxx hu huv hv
      (hint hYX hu hv huv) (hint hYA hu hv huv))
    hs hst ht).symm
  rw [← integral_add_adjacent_intervals (hint hYX hu (hwv.trans hv) huw)
      (hint hYX (hu.trans huw) hv hwv),
    ← integral_add_adjacent_intervals (hint hYA hu (hwv.trans hv) huw)
      (hint hYA (hu.trans huw) hv hwv)]
  abel

/-- **Consistency of the rough integral.** For a `C¹` path `X` with its canonical lift and `Y`
controlled by `X` on `[0, T]`, `0 < α`, the rough integral is the Riemann integral
`∫_s^t Y r (X' r) dr` for `0 ≤ s ≤ t ≤ T`, whatever the Gubinelli derivative `Y'`. -/
theorem roughIntegral_canonicalLift {α T : ℝ} (hα : 0 < α) {X : ℝ → Vec d} (hX : ContDiff ℝ 1 X)
    {Y : ℝ → Vec d →L[ℝ] W} {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W}
    (hY : IsControlled α T X Y Y') {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    roughIntegral X (canonicalLift X) Y Y' s t = ∫ r in s..t, Y r (deriv X r) := by
  have hβ : 0 < min α 1 := lt_min hα one_pos
  have hYβ := hY.of_exponent_le (min_le_left α 1)
  have hXβ := (isHolderRoughPath_canonicalLift (T := T) (min_le_right α 1) hX).1.holder
  obtain ⟨C, hC⟩ := hYβ.exists_norm_sub_le hβ.le hXβ
  obtain ⟨D, hD⟩ := hY.deriv_holder
  have hsub := Icc_subset_Icc hs ht
  exact roughIntegral_canonicalLift_of_continuousOn hX hst
    ((continuousOn_of_norm_sub_le_mul_rpow hβ hC).mono hsub)
    (isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_of_norm_sub_le_mul_rpow hα hD).mono hsub))

end TauCeti
