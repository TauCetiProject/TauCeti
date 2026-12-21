/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Length
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Probability.RandomSums.UnitRandomization
public import TauCeti.Probability.RandomSums.CoefficientLaw

/-!
# Products of optimal finite type and cotype constants

At matching sequence and random exponents `p ≥ 1`, the optimal constants for a unit
probability law are submultiplicative in the length. In particular this gives the block
estimates at exponent two for real signs and complex phases. Iteration propagates a
finite-length gain to every power of that length.

The estimates include empty tuples and the zero space. No completeness is required.
The row randomization identity is `MeasureTheory.Measure.lawNorm_prod_eq_eLpNorm_lawNorm_sum`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 100–103, with the correction to p. 102.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- At matching exponents at least one, finite-length type constants for a unit probability
law are submultiplicative. This includes real signs and complex uniform phases. -/
theorem typeAt_mul_le_mul (hν : IsUnitLaw ν) (m n : ℕ) :
    typeAt E ν p p (m * n) ≤ typeAt E ν p p m * typeAt E ν p p n := by
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
  rw [← hcard, typeAt_card_le_iff]
  intro x
  have hflat : eLpNorm (fun i : Fin m ↦ ENNReal.ofReal
      ‖WithLp.toLp p (fun j : Fin n ↦ x (i, j))‖) p Measure.count =
      ENNReal.ofReal ‖WithLp.toLp p x‖ := by
    simp only [ofReal_norm]
    rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_count_eq_enorm_toLp]
    simp only [← ofReal_norm]
    rw [PiLp.norm_toLp_prod (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne']
  have hm : AEStronglyMeasurable (fun z : Fin m × Fin n → 𝕜 ↦
      lawNorm ν p (fun i ↦ ∑ j, z (i, j) • x (i, j)))
      (Measure.pi fun _ : Fin m × Fin n ↦ ν) := by
    simpa only [lawNorm_def] using
      (by fun_prop : Continuous (fun w : (Fin m × Fin n → 𝕜) × (Fin m → 𝕜) ↦
        ∑ i, w.2 i • ∑ j, w.1 (i, j) • x (i, j))).aestronglyMeasurable.eLpNorm_prod_right
  calc
    lawNorm ν p x = _ :=
      lawNorm_prod_eq_eLpNorm_lawNorm_sum hν.symmetricLaw hν.ae_norm_eq_one x
    _ ≤ typeAt E ν p p m * eLpNorm (fun z : Fin m × Fin n → 𝕜 ↦
        WithLp.toLp p (fun i ↦ ∑ j, z (i, j) • x (i, j))) p
          (Measure.pi fun _ : Fin m × Fin n ↦ ν) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hm
        (.of_forall fun z ↦ by simpa only [eNorm_eq_self, ofReal_norm] using
          (lawNorm_le_typeAt_mul (ν := ν) (p := p) (s := p)
            (fun i ↦ ∑ j, z (i, j) • x (i, j))))
    _ = typeAt E ν p p m * eLpNorm
        (fun i : Fin m ↦ lawNorm ν p (fun j : Fin n ↦ x (i, j))) p Measure.count := by
      rw [eLpNorm_toLp_sum_smul_eq_eLpNorm_count_lawNorm]
    _ ≤ typeAt E ν p p m * (typeAt E ν p p n * eLpNorm
        (fun i : Fin m ↦ ENNReal.ofReal ‖WithLp.toLp p (fun j : Fin n ↦ x (i, j))‖)
          p Measure.count) := by
      gcongr
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p .of_discrete
        (.of_forall fun i ↦ by simpa only [eNorm_eq_self] using
          (lawNorm_le_typeAt_mul (ν := ν) (p := p) (s := p) (fun j ↦ x (i, j))))
    _ = _ := by rw [hflat, mul_assoc]

private theorem ofReal_norm_toLp_prod_le_cotypeAt_mul (hν : IsUnitLaw ν) (m n : ℕ)
    (hm : cotypeAt E ν p p m ≠ ∞) (hn : cotypeAt E ν p p n ≠ ∞)
    (x : Fin m × Fin n → E) :
    ENNReal.ofReal ‖WithLp.toLp p x‖ ≤
      (cotypeAt E ν p p m * cotypeAt E ν p p n) * lawNorm ν p x := by
  calc
    ENNReal.ofReal ‖WithLp.toLp p x‖ = eLpNorm
        (fun i : Fin m ↦ WithLp.toLp p (fun j : Fin n ↦ x (i, j))) p Measure.count := by
      rw [eLpNorm_count_eq_enorm_toLp, ← ofReal_norm,
        PiLp.norm_toLp_prod (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne']
    _ ≤ cotypeAt E ν p p n * eLpNorm
        (fun i : Fin m ↦ lawNorm ν p (fun j : Fin n ↦ x (i, j))) p Measure.count :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p .of_discrete
        (.of_forall fun i ↦ by simpa only [eNorm_eq_self, ofReal_norm] using
          ((hν.memLp_id p).ofReal_norm_toLp_le_cotypeAt_mul hn (fun j ↦ x (i, j))))
    _ = cotypeAt E ν p p n * eLpNorm (fun z : Fin m × Fin n → 𝕜 ↦
        WithLp.toLp p (fun i ↦ ∑ j, z (i, j) • x (i, j))) p
          (Measure.pi fun _ : Fin m × Fin n ↦ ν) := by
      rw [eLpNorm_toLp_sum_smul_eq_eLpNorm_count_lawNorm]
    _ ≤ cotypeAt E ν p p n * (cotypeAt E ν p p m * eLpNorm
        (fun z : Fin m × Fin n → 𝕜 ↦ lawNorm ν p (fun i ↦ ∑ j, z (i, j) • x (i, j))) p
          (Measure.pi fun _ : Fin m × Fin n ↦ ν)) := by
      gcongr
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
        (by fun_prop : Continuous (fun z : Fin m × Fin n → 𝕜 ↦
          WithLp.toLp p (fun i ↦ ∑ j, z (i, j) • x (i, j)))).aestronglyMeasurable
        (.of_forall fun z ↦ by simpa only [eNorm_eq_self, ofReal_norm] using
          ((hν.memLp_id p).ofReal_norm_toLp_le_cotypeAt_mul hm
            (fun i ↦ ∑ j, z (i, j) • x (i, j))))
    _ = _ := by
      rw [← lawNorm_prod_eq_eLpNorm_lawNorm_sum hν.symmetricLaw hν.ae_norm_eq_one x]
      ac_rfl

/-- At matching exponents at least one, finite-length cotype constants for a unit probability
law are submultiplicative. This includes real signs and complex uniform phases. -/
theorem cotypeAt_mul_le_mul (hν : IsUnitLaw ν) (m n : ℕ) :
    cotypeAt E ν p p (m * n) ≤ cotypeAt E ν p p m * cotypeAt E ν p p n := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpos (k : ℕ) (hk : 0 < k) : cotypeAt E ν p p k ≠ 0 := by
    have h := inv_eLpNorm_le_cotypeAt (E := E) (ν := ν) (s := p) hp hk
    rw [hν.eLpNorm_id hp, inv_one] at h
    exact (zero_lt_one.trans_le h).ne'
  by_cases hm' : cotypeAt E ν p p m = ∞
  · simp [hm', ENNReal.top_mul (hpos n hn)]
  by_cases hn' : cotypeAt E ν p p n = ∞
  · simp [hn', ENNReal.mul_top (hpos m hm)]
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
  rw [← hcard, (hν.memLp_id p).cotypeAt_card_le_iff (ENNReal.mul_ne_top hm' hn')]
  exact ofReal_norm_toLp_prod_le_cotypeAt_mul hν m n hm' hn'

end TauCeti.TypeCotype
