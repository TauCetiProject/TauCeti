/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Random sums along an isometric copy of `ℓʳₙ`

If `n ≠ 0` vectors `y i` of a seminormed space span `ℓʳₙ` isometrically, that is,
`‖∑ i, c i • y i‖` is the `ℓʳ` norm of `c` for every scalar tuple `c`, then the random sum with
independent coefficients of law `ν` has `r`-th moment `n ^ (1 / r)` times the scalar `r`-th
moment of `ν` (`MeasureTheory.Measure.lawNorm_eq_of_norm_sum_smul_eq`): the `ℓʳ` sum and the
`Lʳ` seminorm can be interchanged, and every coordinate has the law `ν`.

For a finite family indexed by a sigma type, all rows sharing one family of independent
coefficients, Minkowski's inequality for mixed norms compares the `ℓᵖ` norm of the `r`-th row
moments with the `Lʳ` seminorm of the `ℓᵖ` tuple of row sums: the former is the larger one when
`p ≤ r` (`MeasureTheory.Measure.eLpNorm_toLp_sum_le_eLpNorm_count_lawNorm`) and the smaller one
when `r ≤ p` (`MeasureTheory.Measure.eLpNorm_count_lawNorm_le_eLpNorm_toLp_sum`).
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

section Rows

variable {ι E : Type*} {κ : ι → Type*} [Fintype ι] [∀ i, Fintype (κ i)] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

omit [Fact (1 ≤ r)] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The `r`-th moment of one row of a family indexed by a sigma type is the `Lʳ` seminorm of its
random row sum with the coefficients of the whole family. -/
private theorem lawNorm_row_eq (x : Sigma κ → E) (i : ι) :
    lawNorm ν r (fun j ↦ x ⟨i, j⟩) = eLpNorm (fun z : Sigma κ → 𝕜 ↦
      ‖∑ j, z ⟨i, j⟩ • x ⟨i, j⟩‖ₑ) r (Measure.pi fun _ ↦ ν) := by
  rw [lawNorm_def, eLpNorm_eNorm _ (by fun_prop : Continuous fun z : Sigma κ → 𝕜 ↦
    ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩).aestronglyMeasurable]
  exact (eLpNorm_comp_measurePreserving
    (by fun_prop : Continuous fun z : κ i → 𝕜 ↦ ∑ j, z j • x ⟨i, j⟩).aestronglyMeasurable
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Sigma κ ↦ ν)
      ⟨Sigma.mk i, sigma_mk_injective⟩)).symm

omit [Fact (1 ≤ r)] in
/-- For `1 ≤ p ≤ r`, the `Lʳ` seminorm of the `ℓᵖ` tuple of the random row sums of a finite
family indexed by a sigma type, all rows sharing one family of independent coefficients, is at
most the `ℓᵖ` norm of its `r`-th row moments. The bound includes infinite values, `r = ∞` and
empty rows. -/
theorem eLpNorm_toLp_sum_le_eLpNorm_count_lawNorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpr : p ≤ r)
    (x : Sigma κ → E) :
    eLpNorm (fun z : Sigma κ → 𝕜 ↦ WithLp.toLp p (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)) r
        (Measure.pi fun _ ↦ ν) ≤
      eLpNorm (fun i ↦ lawNorm ν r (fun j ↦ x ⟨i, j⟩)) p Measure.count := by
  have h := TauCeti.eLpNorm_eLpNorm_swap_le (μ := Measure.count)
    (ν := Measure.pi fun _ : Sigma κ ↦ ν) (measurable_from_prod_countable_right
      (f := fun w : ι × (Sigma κ → 𝕜) ↦ ‖∑ j, w.2 ⟨w.1, j⟩ • x ⟨w.1, j⟩‖ₑ) fun i ↦
        (by fun_prop : Continuous fun z : Sigma κ → 𝕜 ↦
          ‖∑ j, z ⟨i, j⟩ • x ⟨i, j⟩‖ₑ).measurable).aestronglyMeasurable hpr
  have hcount (f : ι → E) : eLpNorm (fun i ↦ ‖f i‖ₑ) p Measure.count = ‖WithLp.toLp p f‖ₑ := by
    rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_count_eq_enorm_toLp]
  simp only [hcount, ← lawNorm_row_eq] at h
  rwa [← eLpNorm_eNorm _ (by fun_prop : Continuous fun z : Sigma κ → 𝕜 ↦
    WithLp.toLp p (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)).aestronglyMeasurable]

omit [Fact (1 ≤ r)] in
/-- For `r ≤ q` with `1 ≤ q`, the `ℓ^q` norm of the `r`-th row moments of a finite family indexed
by a sigma type is at most the `Lʳ` seminorm of the `ℓ^q` tuple of its random row sums, all rows
sharing one family of independent coefficients. The bound includes infinite values, `q = ∞` and
empty rows. -/
theorem eLpNorm_count_lawNorm_le_eLpNorm_toLp_sum {q : ℝ≥0∞} [Fact (1 ≤ q)] (hrq : r ≤ q)
    (x : Sigma κ → E) :
    eLpNorm (fun i ↦ lawNorm ν r (fun j ↦ x ⟨i, j⟩)) q Measure.count ≤
      eLpNorm (fun z : Sigma κ → 𝕜 ↦ WithLp.toLp q (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)) r
        (Measure.pi fun _ ↦ ν) := by
  have h := TauCeti.eLpNorm_eLpNorm_swap_le (μ := Measure.pi fun _ : Sigma κ ↦ ν)
    (ν := Measure.count) (measurable_from_prod_countable_left
      (f := fun w : (Sigma κ → 𝕜) × ι ↦ ‖∑ j, w.1 ⟨w.2, j⟩ • x ⟨w.2, j⟩‖ₑ) fun i ↦
        (by fun_prop : Continuous fun z : Sigma κ → 𝕜 ↦
          ‖∑ j, z ⟨i, j⟩ • x ⟨i, j⟩‖ₑ).measurable).aestronglyMeasurable hrq
  have hcount (f : ι → E) : eLpNorm (fun i ↦ ‖f i‖ₑ) q Measure.count = ‖WithLp.toLp q f‖ₑ := by
    rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_count_eq_enorm_toLp]
  simp only [hcount, ← lawNorm_row_eq] at h
  rwa [← eLpNorm_eNorm _ (by fun_prop : Continuous fun z : Sigma κ → 𝕜 ↦
    WithLp.toLp q (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)).aestronglyMeasurable]

end Rows

end MeasureTheory.Measure
