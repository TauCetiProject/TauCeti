/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Random sums along an isometric copy of `ℓʳₙ`

If `n ≠ 0` vectors `y i` of a seminormed space span `ℓʳₙ` isometrically, that is,
`‖∑ i, c i • y i‖` is the `ℓʳ` norm of `c` for every scalar tuple `c`, then the random sum with
independent coefficients of law `ν` has `r`-th moment `n ^ (1 / r)` times the scalar `r`-th
moment of `ν` (`MeasureTheory.Measure.lawNorm_eq_of_norm_sum_smul_eq`): the `ℓʳ` sum and the
`Lʳ` seminorm can be interchanged, and every coordinate has the law `ν`.

The same interchange computes the `ℓʳ` norm of the row moments of a finite family indexed by a
sigma type as the `Lʳ` seminorm of the `ℓʳ` tuple of row sums, all rows sharing one family of
independent coefficients (`MeasureTheory.Measure.eLpNorm_count_lawNorm_eq_eLpNorm_toLp_sum`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {r : ℝ≥0∞} [Fact (1 ≤ r)] {n : ℕ}

/-- A tuple of `n ≠ 0` vectors spanning `ℓʳₙ` isometrically has random norm `n ^ (1 / r)` times
the scalar `r`-th moment at moment `r`. -/
theorem lawNorm_eq_of_norm_sum_smul_eq {y : Fin n → F}
    (hy : ∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ = ‖WithLp.toLp r c‖) (hn : n ≠ 0) :
    lawNorm ν r y = eLpNorm id r ν * (n : ℝ≥0∞) ^ r.toReal⁻¹ := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hcoord (i : Fin n) : eLpNorm (fun z : Fin n → 𝕜 ↦ z i) r (Measure.pi fun _ ↦ ν) =
      eLpNorm id r ν :=
    eLpNorm_comp_measurePreserving measurable_id.aestronglyMeasurable
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  calc
    lawNorm ν r y = eLpNorm (fun z : Fin n → 𝕜 ↦ WithLp.toLp r z) r (Measure.pi fun _ ↦ ν) :=
      (lawNorm_def ν r y).trans <| eLpNorm_congr_eNorm_ae
        (by fun_prop : Continuous fun z : Fin n → 𝕜 ↦ ∑ i, z i • y i).aestronglyMeasurable
        (PiLp.continuous_toLp r _).aestronglyMeasurable
        (.of_forall fun z ↦ eNorm_eq_iff_norm_eq.mpr (hy z))
    _ = eLpNorm (fun _ : Fin n ↦ eLpNorm id r ν) r Measure.count := by
      rw [← eLpNorm_count_eLpNorm_eval_piLp]
      simp only [hcoord]
    _ = _ := by
      rw [eLpNorm_const _ hr₀ (NeZero.ne _), Measure.count_univ, one_div]
      simp

/-- The `ℓʳ` norm of the row moments of a finite family indexed by a sigma type is the `Lʳ`
seminorm of the `ℓʳ` tuple of its random row sums. The identity includes infinite values,
`r = ∞` and empty rows. -/
theorem eLpNorm_count_lawNorm_eq_eLpNorm_toLp_sum {ι E : Type*} {κ : ι → Type*} [Fintype ι]
    [∀ i, Fintype (κ i)] [MeasurableSpace ι] [MeasurableSingletonClass ι] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (x : Sigma κ → E) :
    eLpNorm (fun i ↦ lawNorm ν r (fun j ↦ x ⟨i, j⟩)) r Measure.count =
      eLpNorm (fun z : Sigma κ → 𝕜 ↦ WithLp.toLp r
        (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)) r (Measure.pi fun _ ↦ ν) := by
  have hrow (i : ι) : lawNorm ν r (fun j ↦ x ⟨i, j⟩) =
      eLpNorm (fun z : Sigma κ → 𝕜 ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩) r
        (Measure.pi fun _ ↦ ν) := by
    rw [lawNorm_def]
    exact (eLpNorm_comp_measurePreserving
      (by fun_prop : Continuous fun z : κ i → 𝕜 ↦ ∑ j, z j • x ⟨i, j⟩).aestronglyMeasurable
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Sigma κ ↦ ν)
        ⟨Sigma.mk i, sigma_mk_injective⟩)).symm
  simp_rw [hrow]
  exact eLpNorm_count_eLpNorm_eval_piLp
    (fun z : Sigma κ → 𝕜 ↦ WithLp.toLp r (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩))

end MeasureTheory.Measure
