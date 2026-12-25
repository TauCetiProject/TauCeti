/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Exponent.Comparison
public import TauCeti.Analysis.Normed.Module.TypeCotype.Length
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.UnitRandomization
import TauCeti.Probability.RandomSums.Norm.PiLp
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Submultiplicativity of finite type and cotype constants

For a unit probability law, the optimal type constants with sequence exponent `1 ≤ p` at most
the random moment `s`, and the optimal cotype constants with random moment `1 ≤ s` at most the
sequence exponent `q`, are submultiplicative in the length. In particular the second-moment
constants satisfy `t(mn) ≤ t(m)t(n)` and `d(mn) ≤ d(m)d(n)`. Together with length monotonicity,
these inequalities propagate a strict improvement at one length to larger lengths.

The block argument inserts a fresh unit for each row of a rectangular array. Conditioning on
the entry coefficients gives the length-`m` test on the row sums; their individual moments
are controlled by the length-`n` tests. Minkowski's inequality for mixed norms interchanges the
two finite sums in the direction each estimate needs. The conditioning identity is
`MeasureTheory.Measure.lawNorm_eq_eLpNorm_lawNorm_sum_fiber`, the row-moment inequalities are
`MeasureTheory.Measure.eLpNorm_toLp_sum_le_eLpNorm_count_lawNorm` and
`MeasureTheory.Measure.eLpNorm_count_lawNorm_le_eLpNorm_toLp_sum`, and the sequence-norm
identity is `MeasureTheory.eLpNorm_count_enorm_toLp_sigma`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 100–102, with the authors' correction to p. 102.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p q s : ℝ≥0∞}

private theorem block_randomization (hν : IsUnitLaw ν) {m n : ℕ}
    (x : (Sigma fun _ : Fin m ↦ Fin n) → E) :
    lawNorm ν s x = eLpNorm (fun z : (Sigma fun _ : Fin m ↦ Fin n) → 𝕜 ↦
      lawNorm ν s (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)) s (Measure.pi fun _ ↦ ν) := by
  classical
  have hsum (z : (Sigma fun _ : Fin m ↦ Fin n) → 𝕜) (i : Fin m) :
      (∑ a with a.fst = i, z a • x a) = ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩ := by
    rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_comm]
    simp
  simpa only [hsum] using
    lawNorm_eq_eLpNorm_lawNorm_sum_fiber (p := s) hν.symmetricLaw hν.ae_norm_eq_one Sigma.fst x

/-- For a sequence exponent `1 ≤ p` at most the random moment `s`, the optimal type constants
for a unit probability law are submultiplicative in the tuple length. -/
theorem typeAt_mul_le [Fact (1 ≤ p)] (hν : IsUnitLaw ν) (hps : p ≤ s) (m n : ℕ) :
    typeAt E ν p s (m * n) ≤ typeAt E ν p s m * typeAt E ν p s n := by
  classical
  have hcard : Fintype.card (Sigma fun _ : Fin m ↦ Fin n) = m * n := by simp
  rw [← hcard, typeAt_card_le_iff]
  intro x
  let R (z : (Sigma fun _ : Fin m ↦ Fin n) → 𝕜) :=
    WithLp.toLp p (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)
  calc
    lawNorm ν s x ≤ typeAt E ν p s m * eLpNorm R s (Measure.pi fun _ ↦ ν) := by
      rw [block_randomization hν x]
      have hmeas : AEStronglyMeasurable (fun z ↦ lawNorm ν s (fun i ↦ R z i))
          (Measure.pi fun _ ↦ ν) := by
        simpa only [R, PiLp.toLp_apply] using (measurable_lawNorm_apply (ν := ν) (s := s)
          (fun i ↦ (by fun_prop : Continuous fun z : (Sigma fun _ : Fin m ↦ Fin n) → 𝕜 ↦
            ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩).stronglyMeasurable)).aestronglyMeasurable
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s hmeas (.of_forall fun z ↦ ?_)
      simpa only [eNorm_eq_self, ← ofReal_norm] using lawNorm_le_typeAt_mul (fun i ↦ R z i)
    _ ≤ typeAt E ν p s m *
        eLpNorm (fun i : Fin m ↦ lawNorm ν s (fun j : Fin n ↦ x ⟨i, j⟩)) p Measure.count := by
      gcongr
      exact eLpNorm_toLp_sum_le_eLpNorm_count_lawNorm hps x
    _ ≤ typeAt E ν p s m * (typeAt E ν p s n * ‖WithLp.toLp p x‖ₑ) := by
      gcongr
      rw [← eLpNorm_count_enorm_toLp_sigma,
        ← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)]
      exact eLpNorm_mono_eNorm .of_discrete fun i ↦ by
        simpa only [eNorm_eq_self, ← ofReal_norm] using
          lawNorm_le_typeAt_mul (ν := ν) (p := p) (s := s) (fun j ↦ x ⟨i, j⟩)
    _ = _ := by rw [← mul_assoc, ofReal_norm]

/-- For a random moment `1 ≤ s` at most the sequence exponent `q`, the optimal cotype constants
for a unit probability law are submultiplicative in the tuple length. -/
theorem cotypeAt_mul_le [Fact (1 ≤ s)] (hν : IsUnitLaw ν) (hsq : s ≤ q) (m n : ℕ) :
    cotypeAt E ν q s (m * n) ≤ cotypeAt E ν q s m * cotypeAt E ν q s n := by
  classical
  have : Fact (1 ≤ q) := ⟨(Fact.out : 1 ≤ s).trans hsq⟩
  have : ν.IsNegInvariant := hν.symmetricLaw.isNegInvariant
  have hfinite (k : ℕ) : cotypeAt E ν q s k ≠ ∞ :=
    cotypeAt_ne_top hν.ae_norm_eq_one Fact.out (zero_lt_one.trans_le Fact.out).ne'
  have hcard : Fintype.card (Sigma fun _ : Fin m ↦ Fin n) = m * n := by simp
  rw [← hcard, (hν.memLp_id s).cotypeAt_card_le_iff (ENNReal.mul_ne_top (hfinite m) (hfinite n))]
  intro x
  let R (z : (Sigma fun _ : Fin m ↦ Fin n) → 𝕜) :=
    WithLp.toLp q (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)
  calc
    ENNReal.ofReal ‖WithLp.toLp q x‖ =
        eLpNorm (fun i : Fin m ↦ ‖WithLp.toLp q (fun j : Fin n ↦ x ⟨i, j⟩)‖ₑ)
          q Measure.count := by rw [eLpNorm_count_enorm_toLp_sigma, ofReal_norm]
    _ ≤ cotypeAt E ν q s n *
        eLpNorm (fun i : Fin m ↦ lawNorm ν s (fun j : Fin n ↦ x ⟨i, j⟩)) q Measure.count := by
      rw [← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)]
      exact eLpNorm_mono_eNorm .of_discrete fun i ↦ by
        simpa only [eNorm_eq_self, ← ofReal_norm] using
          (hν.memLp_id s).ofReal_norm_toLp_le_cotypeAt_mul (hfinite n) (fun j ↦ x ⟨i, j⟩)
    _ ≤ cotypeAt E ν q s n * eLpNorm R s (Measure.pi fun _ ↦ ν) := by
      gcongr
      exact eLpNorm_count_lawNorm_le_eLpNorm_toLp_sum hsq x
    _ ≤ cotypeAt E ν q s n * (cotypeAt E ν q s m * lawNorm ν s x) := by
      gcongr
      rw [block_randomization hν x]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s (by fun_prop) (.of_forall fun z ↦ ?_)
      simpa only [eNorm_eq_self, ← ofReal_norm] using
        (hν.memLp_id s).ofReal_norm_toLp_le_cotypeAt_mul (hfinite m) (fun i ↦ R z i)
    _ = _ := by ac_rfl

end TauCeti.TypeCotype
