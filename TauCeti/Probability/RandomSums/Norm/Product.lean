/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Randomizing the rows of an array

For a field-symmetric coefficient law, multiplying every entry in a row by a fresh
independent unit preserves the random norm of the array. Conditioning on the entries
expresses this norm as the iterated norm of the row sums. This identity supplies the
block argument for finite type and cotype estimates, over both real and complex scalars.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 100–102.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {ν u : Measure 𝕜}
  {p : ℝ≥0∞}

/-- Multiplying the coefficients of a random sum by fixed unit scalars preserves its
random norm whenever the coefficient law is field-symmetric. -/
@[simp]
theorem lawNorm_smul_of_norm_eq_one [SigmaFinite ν] (hν : TauCeti.SymmetricLaw 𝕜 id ν)
    (a : ι → 𝕜) (ha : ∀ i, ‖a i‖ = 1) (x : ι → E) :
    lawNorm ν p (fun i ↦ a i • x i) = lawNorm ν p x := by
  have hmp := measurePreserving_pi (fun _ : ι ↦ ν) (fun _ : ι ↦ ν)
    (f := fun i z ↦ a i * z) fun i ↦
      ⟨by fun_prop, by
        simpa [smul_eq_mul] using
          ((TauCeti.symmetricLaw_iff.mp hν) (a i) (ha i)).map_eq⟩
  have hsum : (fun z : ι → 𝕜 ↦ ∑ i, z i • a i • x i) =
      (fun z : ι → 𝕜 ↦ ∑ i, (a i * z i) • x i) := by
    funext z
    congr 1
    funext i
    rw [← mul_smul, mul_comm]
  rw [lawNorm_def, hsum, lawNorm_def]
  exact eLpNorm_comp_measurePreserving
    (by fun_prop : Continuous (fun z : ι → 𝕜 ↦ ∑ i, z i • x i)).aestronglyMeasurable hmp

/-- Fresh row units preserve the random norm of an array with independent
field-symmetric entries. The unit multipliers are shared within each row, and the
identity holds at every moment, including the essential supremum. -/
theorem lawNorm_prod_eq_eLpNorm_lawNorm_sum [SigmaFinite ν] [IsProbabilityMeasure u]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) (hu : ∀ᵐ a ∂u, ‖a‖ = 1) (x : ι × κ → E) :
    lawNorm ν p x =
      eLpNorm (fun z : ι × κ → 𝕜 ↦ lawNorm u p (fun i ↦ ∑ j, z (i, j) • x (i, j))) p
        (Measure.pi fun _ : ι × κ ↦ ν) := by
  have hm : Continuous (fun w : (ι → 𝕜) × (ι × κ → 𝕜) ↦
      ∑ i, w.1 i • ∑ j, w.2 (i, j) • x (i, j)) := by fun_prop
  have heq : ∀ᵐ a ∂Measure.pi (fun _ : ι ↦ u),
      eLpNorm (fun z : ι × κ → 𝕜 ↦ ∑ i, a i • ∑ j, z (i, j) • x (i, j)) p
        (Measure.pi fun _ : ι × κ ↦ ν) = lawNorm ν p x := by
    have hall : ∀ᵐ a ∂Measure.pi (fun _ : ι ↦ u), ∀ i, ‖a i‖ = 1 :=
      ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ u) i).quasiMeasurePreserving.ae hu
    filter_upwards [hall] with a ha
    have h := lawNorm_smul_of_norm_eq_one (p := p) hν (fun ij : ι × κ ↦ a ij.1)
      (fun ij ↦ ha ij.1) x
    rw [lawNorm_def] at h
    convert h using 2
    funext z
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.smul_sum]
    congr 1
    funext i
    congr 1
    funext j
    exact smul_comm _ _ _
  by_cases hp : p = 0
  · subst p
    rw [lawNorm_def, eLpNorm_exponent_zero
      (by fun_prop : Continuous (fun z : ι × κ → 𝕜 ↦ ∑ i, z i • x i)).aestronglyMeasurable]
    have hmeas : AEStronglyMeasurable (fun z : ι × κ → 𝕜 ↦
        lawNorm u 0 (fun i ↦ ∑ j, z (i, j) • x (i, j)))
        (Measure.pi fun _ : ι × κ ↦ ν) := by
      simpa only [lawNorm_def] using
        (hm.aestronglyMeasurable (μ := (Measure.pi fun _ : ι ↦ u).prod
          (Measure.pi fun _ : ι × κ ↦ ν))).eLpNorm_prod_left (p := 0)
    exact (eLpNorm_exponent_zero hmeas).symm
  calc
    lawNorm ν p x = eLpNorm (fun _ : ι → 𝕜 ↦ lawNorm ν p x) p
        (Measure.pi fun _ : ι ↦ u) := by
      simp only [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero _), measure_univ,
        ENNReal.one_rpow, mul_one, eNorm_eq_self]
    _ = eLpNorm (fun a : ι → 𝕜 ↦
        eLpNorm (fun z : ι × κ → 𝕜 ↦ ∑ i, a i • ∑ j, z (i, j) • x (i, j)) p
          (Measure.pi fun _ : ι × κ ↦ ν)) p (Measure.pi fun _ : ι ↦ u) :=
      eLpNorm_congr_ae (heq.mono fun _ h ↦ h.symm)
    _ = _ := by
      rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hm.aestronglyMeasurable,
        TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hm.aestronglyMeasurable]
      simp only [lawNorm_def]

/-- The matching moment of the finite sequence of row sums is the sequence norm of
the individual row moments. Entries outside the selected row integrate out. -/
theorem eLpNorm_toLp_sum_smul_eq_eLpNorm_count_lawNorm [IsProbabilityMeasure ν]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fact (1 ≤ p)] (x : ι × κ → E) :
    eLpNorm (fun z : ι × κ → 𝕜 ↦ WithLp.toLp p (fun i ↦ ∑ j, z (i, j) • x (i, j))) p
        (Measure.pi fun _ : ι × κ ↦ ν) =
      eLpNorm (fun i ↦ lawNorm ν p (fun j ↦ x (i, j))) p Measure.count := by
  rw [← eLpNorm_count_eLpNorm_eval_piLp]
  congr 1
  funext i
  rw [lawNorm_def]
  exact eLpNorm_comp_measurePreserving
    (by fun_prop : Continuous (fun z : κ → 𝕜 ↦ ∑ j, z j • x (i, j))).aestronglyMeasurable
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : ι × κ ↦ ν)
      ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩)

end MeasureTheory.Measure
