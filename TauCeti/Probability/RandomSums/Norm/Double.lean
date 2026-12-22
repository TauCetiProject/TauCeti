/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.Probability.RandomSums.Norm.Endpoints
public import TauCeti.Probability.RandomSums.Norm.Sign
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Random norms of arrays with product coefficients

For a finite array `x : ι × κ → E`, `MeasureTheory.Measure.doubleNorm ν s x` is the extended
Lˢ norm of the double random sum `∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)`, where `(εᵢ)` and `(ε'ⱼ)` are two
independent families of independent coefficients of law `ν`. The products `εᵢ ε'ⱼ` are not
independent in general, so this norm differs in general from the random norm
`MeasureTheory.Measure.lawNorm ν s x` with one independent coefficient per entry. Comparing the
two norms defines the constants `αₚ⁺` and `αₚ⁻` of a normed space.

For coefficients of modulus at most one the double norm is finite and bounded by the sum of the
entry norms (`MeasureTheory.Measure.doubleNorm_le_sum_norm_of_ae_norm_le_one`). For a
sign-symmetric unimodular law, such as real signs or complex phases, the double norm at a
nonzero moment vanishes only at the zero array
(`MeasureTheory.Measure.doubleNorm_eq_zero_iff_of_ae_norm_eq_one`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, pp. 130–135.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

section NormedField

variable {𝕜 E ι κ : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [Fintype κ]
  {ν : Measure 𝕜} {s : ℝ≥0∞}

/-- The extended Lˢ norm of the double random sum `∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)` of an array,
where the row coefficients `εᵢ` and the column coefficients `ε'ⱼ` are two independent families of
independent coefficients of law `ν`. -/
def doubleNorm (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι × κ → E) : ℝ≥0∞ :=
  eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)) s
    ((Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν))

/-- The product-measure formula for the double random norm. -/
theorem doubleNorm_def (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι × κ → E) :
    doubleNorm ν s x =
      eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)) s
        ((Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν)) := (rfl)

/-- The zero array has double random norm zero at every exponent. -/
@[simp]
theorem doubleNorm_zero : doubleNorm ν s (0 : ι × κ → E) = 0 := by
  simp [doubleNorm_def]

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Scaling an array scales its double random norm by the norm of the scalar. -/
@[simp]
theorem doubleNorm_smul (c : 𝕜) (x : ι × κ → F) :
    doubleNorm ν s (c • x) = ‖c‖ₑ * doubleNorm ν s x := by
  have h : (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • (c • x) (i, j)) =
      c • fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j) := by
    ext z
    simp [Finset.smul_sum, smul_comm c]
  rw [doubleNorm_def, doubleNorm_def, h, eLpNorm_const_smul]

end Normed

/-- The double random norm satisfies the triangle inequality at moments at least one. -/
theorem doubleNorm_add_le (hs : 1 ≤ s) (x y : ι × κ → E) :
    doubleNorm ν s (x + y) ≤ doubleNorm ν s x + doubleNorm ν s y := by
  simp_rw [doubleNorm_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact eLpNorm_add_le hs

/-- The double random norm of a finite sum of arrays is at most the sum of their double random
norms, at moments at least one. -/
theorem doubleNorm_sum_le {α : Type*} (hs : 1 ≤ s) (t : Finset α) (x : α → ι × κ → E) :
    doubleNorm ν s (∑ a ∈ t, x a) ≤ ∑ a ∈ t, doubleNorm ν s (x a) :=
  Finset.le_sum_of_subadditive _ doubleNorm_zero.le (doubleNorm_add_le hs) t x

section Bounded

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

/-- The double random sum `∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)` of an array is strongly measurable as a
function of the row and column coefficients. -/
theorem _root_.MeasureTheory.stronglyMeasurable_sum_sum_mul_smul (x : ι × κ → E) :
    StronglyMeasurable (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)) :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
    (((measurable_pi_apply i).comp measurable_fst).stronglyMeasurable.mul
      ((measurable_pi_apply j).comp measurable_snd).stronglyMeasurable).smul_const _

/-- The double random norm at the exponent zero vanishes. -/
@[simp]
theorem doubleNorm_exponent_zero (x : ι × κ → E) : doubleNorm ν 0 x = 0 := by
  rw [doubleNorm_def,
    eLpNorm_exponent_zero (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable]

variable [IsProbabilityMeasure ν]

/-- Coefficients of modulus at most one bound the double random norm by the sum of the entry
norms, at every moment, including infinity. -/
theorem doubleNorm_le_sum_norm_of_ae_norm_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    (x : ι × κ → E) : doubleNorm ν s x ≤ ENNReal.ofReal (∑ ij, ‖x ij‖) := by
  have h₁ : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ ν), ∀ i, ‖z i‖ ≤ 1 :=
    Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ ≤ 1) fun _ ↦ hν
  have h₂ : ∀ᵐ z ∂Measure.pi (fun _ : κ ↦ ν), ∀ j, ‖z j‖ ≤ 1 :=
    Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ ≤ 1) fun _ ↦ hν
  have hbound : ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν),
      ‖∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)‖ ≤ ∑ ij, ‖x ij‖ := by
    filter_upwards [quasiMeasurePreserving_fst.ae h₁, quasiMeasurePreserving_snd.ae h₂]
      with z h₁ h₂
    rw [Fintype.sum_prod_type]
    exact norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦
      TauCeti.norm_smul_le_of_norm_le_one ((norm_mul_le_of_le (h₁ i) (h₂ j)).trans_eq (one_mul 1)) _
  rw [doubleNorm_def]
  simpa using eLpNorm_le_of_ae_eNorm_bound (p := s)
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable
    (hbound.mono fun _ hz ↦ (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal hz))

/-- Coefficients of modulus at most one give every array a finite double random norm. -/
theorem doubleNorm_ne_top_of_ae_norm_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (x : ι × κ → E) :
    doubleNorm ν s x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (doubleNorm_le_sum_norm_of_ae_norm_le_one hν x)

omit [IsProbabilityMeasure ν] in
/-- **Conditioning on the column coefficients.** The double random norm of an array is the
`Lˢ` norm, in the column coefficients `ε'`, of the random norm of the tuple of row sums
`i ↦ ∑ j, ε'ⱼ • x (i, j)`. This holds at every exponent, including infinity. -/
theorem doubleNorm_eq_eLpNorm_lawNorm [SigmaFinite ν] (x : ι × κ → E) :
    doubleNorm ν s x = eLpNorm (fun w : κ → 𝕜 ↦ lawNorm ν s (fun i ↦ ∑ j, w j • x (i, j))) s
      (Measure.pi fun _ : κ ↦ ν) := by
  rw [doubleNorm_def, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable]
  simp_rw [lawNorm_def, Finset.smul_sum, smul_smul]

omit [IsProbabilityMeasure ν] in
/-- The random norm of the tuple of row sums `i ↦ ∑ j, ε'ⱼ • x (i, j)` depends measurably on
the column coefficients `ε'`. -/
theorem measurable_lawNorm_sum_smul [SigmaFinite ν] (x : ι × κ → E) :
    Measurable fun w : κ → 𝕜 ↦ lawNorm ν s (fun i ↦ ∑ j, w j • x (i, j)) := by
  have hf : Measurable fun zw : (κ → 𝕜) × (ι → 𝕜) ↦ ‖∑ i, zw.2 i • ∑ j, zw.1 j • x (i, j)‖ₑ :=
    (by fun_prop : Continuous fun zw : (κ → 𝕜) × (ι → 𝕜) ↦
      ‖∑ i, zw.2 i • ∑ j, zw.1 j • x (i, j)‖ₑ).measurable
  convert hf.eLpNorm_prod_right (p := s) (ν := Measure.pi fun _ : ι ↦ ν) using 1
  funext w
  rw [lawNorm_def, eLpNorm_eNorm _ (by fun_prop)]

omit [IsProbabilityMeasure ν] in
/-- Changing the signs of some rows and columns of an array does not change its double random
norm, for a σ-finite coefficient law invariant under negation, at every exponent. -/
@[simp]
theorem doubleNorm_units_smul [BorelSpace 𝕜] [SigmaFinite ν] [ν.IsNegInvariant] (ε : ι → ℤˣ)
    (δ : κ → ℤˣ) (x : ι × κ → E) :
    doubleNorm ν s (fun ij ↦ (ε ij.1 * δ ij.2) • x ij) = doubleNorm ν s x := by
  have hcomp := eLpNorm_comp_measurePreserving (p := s)
    (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) x).aestronglyMeasurable
    ((measurePreserving_pi_units_smul (ν := ν) ε).prod
      (measurePreserving_pi_units_smul (ν := ν) δ))
  rw [doubleNorm_def, doubleNorm_def, ← hcomp]
  congr 1
  ext z
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Prod.map_fst, Prod.map_snd, Units.smul_def,
    ← Int.cast_smul_eq_zsmul 𝕜, smul_smul, smul_eq_mul]
  congr 1
  push_cast
  ring

end Bounded

end NormedField

section Lower

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
  {s : ℝ≥0∞}

/-- For a sign-symmetric unimodular law, the double random norm at a nonzero moment, possibly
infinite, vanishes only at the zero array. -/
theorem doubleNorm_eq_zero_iff_of_ae_norm_eq_one (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0)
    {x : ι × κ → E} : doubleNorm ν s x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ doubleNorm_zero⟩
  rw [doubleNorm_def, eLpNorm_eq_zero_iff hs] at h
  -- For almost every choice of row coefficients, the column random sum of the row random sums
  -- vanishes almost surely, so each row random sum vanishes.
  have hrow : ∀ᵐ z₁ ∂Measure.pi (fun _ : ι ↦ ν), (fun j ↦ ∑ i, z₁ i • x (i, j)) = 0 := by
    filter_upwards [ae_ae_of_ae_prod h] with z₁ hz₁
    refine eq_zero_of_ae_sum_smul_eq_zero hν ?_
    filter_upwards [hz₁] with z₂ hz₂
    rw [Pi.zero_apply] at hz₂
    rw [← hz₂, Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  funext ij
  have hcol : (fun i ↦ x (i, ij.2)) = 0 :=
    eq_zero_of_ae_sum_smul_eq_zero hν (hrow.mono fun z₁ hz₁ ↦ congrFun hz₁ ij.2)
  exact congrFun hcol ij.1

end Lower

end MeasureTheory.Measure
