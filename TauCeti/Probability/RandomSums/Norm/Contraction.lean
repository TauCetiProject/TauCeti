/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
import TauCeti.Probability.Independence.PhaseContraction

/-!
# Contraction in the finite product-law norm

For a field-symmetric coefficient law, multiplying each vector
by a scalar of modulus at most one contracts the random norm for `1 ≤ p ≤ ∞`.
For a sign-symmetric law, the same holds for real scalars. Together with a nonzero scalar
moment, possible only at a nonzero exponent, sign symmetry makes the kernel on finite
tuples zero.
These facts permit finite operator-family tests with extended optimal constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 5–10.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞}

/-- Coordinatewise multiplication by scalars bounded by `M` multiplies the random norm
by at most `M`, for a field-symmetric law and `1 ≤ p ≤ ∞`, without a moment assumption. -/
theorem lawNorm_fun_smul_le (hs : TauCeti.SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    {a : ι → 𝕜} {M : ℝ≥0} (ha : ∀ i, ‖a i‖ ≤ M) (x : ι → E) :
    lawNorm ν p (fun i ↦ a i • x i) ≤ M * lawNorm ν p x := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let j : ι := Classical.choice h
    have hind := (iIndepFun_pi (μ := fun _ : ι ↦ ν) (fun _ ↦ aemeasurable_id)).comp
      (fun i c ↦ c • x i) (fun _ ↦ by fun_prop)
    have hZ (i : ι) : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ z i • x i)
        (Measure.pi fun _ : ι ↦ ν) :=
      (measurable_pi_apply i).aestronglyMeasurable.smul_const (x i)
    have hsym (i : ι) (a : 𝕜) (ha : ‖a‖ = 1) :
        IdentDistrib (fun z : ι → 𝕜 ↦ a • (z i • x i))
          (fun z : ι → 𝕜 ↦ z i • x i) (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) := by
      have heval : IdentDistrib (fun z : ι → 𝕜 ↦ z i) id (Measure.pi fun _ ↦ ν) ν :=
        ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by
          rw [(measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq, Measure.map_id]⟩
      have hi := TauCeti.SymmetricLaw.of_identDistrib heval hs
      simpa only [Function.comp_def, smul_eq_mul, mul_smul] using
        (TauCeti.symmetricLaw_iff.1 hi a ha).comp
          (by fun_prop : Measurable (fun c : 𝕜 ↦ c • x i))
    have hbound := hind.eLpNorm_sum_smul_le_of_phase_invariant_except_one hZ j
      (fun i _ ↦ hsym i) ha hp
    simpa only [lawNorm_def, Function.comp_def, id_eq, smul_comm (a _) (_ : 𝕜)] using hbound

/-- Coordinatewise multiplication by real scalars bounded by `M` multiplies the random norm
by at most `M`, for a sign-symmetric law and `1 ≤ p ≤ ∞`, without a moment assumption. -/
theorem lawNorm_fun_ofReal_smul_le [ν.IsNegInvariant] (hp : 1 ≤ p)
    {a : ι → ℝ} {M : ℝ≥0} (ha : ∀ i, ‖a i‖ ≤ M) (x : ι → E) :
    lawNorm ν p (fun i ↦ (a i : 𝕜) • x i) ≤ M * lawNorm ν p x := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let j : ι := Classical.choice h
    have hind := (iIndepFun_pi (μ := fun _ : ι ↦ ν) (fun _ ↦ aemeasurable_id)).comp
      (fun i c ↦ c • x i) (fun _ ↦ by fun_prop)
    have hZ (i : ι) : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ z i • x i)
        (Measure.pi fun _ : ι ↦ ν) :=
      (measurable_pi_apply i).aestronglyMeasurable.smul_const (x i)
    have hν : TauCeti.SymmetricLaw ℝ (id : 𝕜 → 𝕜) ν :=
      TauCeti.symmetricLaw_real_iff.2 ⟨aemeasurable_id, by rwa [Measure.map_id]⟩
    have hsym (i : ι) (b : ℝ) (hb : ‖b‖ = 1) :
        IdentDistrib (fun z : ι → 𝕜 ↦ b • (z i • x i))
          (fun z : ι → 𝕜 ↦ z i • x i) (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) := by
      have heval : IdentDistrib (fun z : ι → 𝕜 ↦ z i) id (Measure.pi fun _ ↦ ν) ν :=
        ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by
          rw [(measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq, Measure.map_id]⟩
      have hi := TauCeti.SymmetricLaw.of_identDistrib heval hν
      simpa only [Function.comp_def, smul_assoc] using
        (TauCeti.symmetricLaw_iff.1 hi b hb).comp
          (by fun_prop : Measurable (fun c : 𝕜 ↦ c • x i))
    have hbound := hind.eLpNorm_sum_smul_le_of_phase_invariant_except_one hZ j
      (fun i _ ↦ hsym i) ha hp
    simpa only [lawNorm_def, Function.comp_def, id_eq, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      smul_comm ((a _ : 𝕜)) (_ : 𝕜)] using hbound

/-- With sign-symmetric coefficients and a nonzero scalar moment (which forces a nonzero
exponent), the random norm of a finite tuple vanishes exactly when the tuple is zero. -/
@[simp]
theorem lawNorm_eq_zero_iff [ν.IsNegInvariant]
    (h0 : eLpNorm id p ν ≠ 0) (x : ι → E) :
    lawNorm ν p x = 0 ↔ x = 0 := by
  classical
  have hp : p ≠ 0 := by
    rintro rfl
    exact h0 (eLpNorm_exponent_zero aestronglyMeasurable_id)
  refine ⟨fun hx ↦ funext fun i ↦ ?_, fun hx ↦ hx ▸ lawNorm_zero⟩
  have hx1 : lawNorm ν 1 x = 0 := by
    rw [lawNorm_def] at hx ⊢
    exact eLpNorm_eq_zero_of_ae_zero ((eLpNorm_eq_zero_iff hp).1 hx)
  have h01 : eLpNorm id 1 ν ≠ 0 := by
    intro hz
    exact h0 (eLpNorm_eq_zero_of_ae_zero ((eLpNorm_eq_zero_iff one_ne_zero).1 hz))
  have h := lawNorm_fun_ofReal_smul_le (ν := ν) le_rfl (M := 1)
    (a := fun j ↦ if j = i then 1 else 0) (by intro j; split_ifs <;> simp) x
  have heq : (fun j ↦ ((if j = i then 1 else 0 : ℝ) : 𝕜) • x j) = Pi.single i (x i) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [heq, lawNorm_single, hx1, mul_zero] at h
  exact eNorm_eq_zero.1 ((mul_eq_zero.1 (nonpos_iff_eq_zero.1 h)).resolve_left h01)

end MeasureTheory.Measure
