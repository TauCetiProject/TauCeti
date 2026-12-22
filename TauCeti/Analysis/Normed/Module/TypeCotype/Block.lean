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
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Submultiplicativity of finite type and cotype constants

For a unit probability law, the optimal type and cotype constants at matching moment
`1 ≤ p ≤ ∞` are submultiplicative in the length. In particular the second-moment constants
satisfy `t(mn) ≤ t(m)t(n)` and `d(mn) ≤ d(m)d(n)`. Together with length monotonicity,
these inequalities propagate a strict improvement at one length to larger lengths.

The block argument inserts a fresh unit for each row of a rectangular array. Conditioning on
the entry coefficients gives the length-`m` test on the row sums; their individual moments
are controlled by the length-`n` tests. The matching sequence exponent and random moment let
the two finite sums interchange isometrically. The conditioning identity is
`MeasureTheory.Measure.lawNorm_eq_eLpNorm_lawNorm_sum_fiber`; the sequence-norm identity
is Mathlib’s `LinearIsometryEquiv.piLpCurry`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 100–102, with the authors' correction to p. 102.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem block_moments {ι : Type*} {κ : ι → Type*} [Fintype ι]
    [∀ i, Fintype (κ i)] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (x : Sigma κ → E) :
    eLpNorm (fun i ↦ lawNorm ν p (fun j ↦ x ⟨i, j⟩)) p Measure.count =
      eLpNorm (fun z : Sigma κ → 𝕜 ↦ WithLp.toLp p
        (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)) p (Measure.pi fun _ ↦ ν) := by
  have hrow (i : ι) : lawNorm ν p (fun j ↦ x ⟨i, j⟩) =
      eLpNorm (fun z : Sigma κ → 𝕜 ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩) p
        (Measure.pi fun _ ↦ ν) := by
    rw [lawNorm_def]
    exact (eLpNorm_comp_measurePreserving
      (by fun_prop : Continuous fun z : κ i → 𝕜 ↦ ∑ j, z j • x ⟨i, j⟩).aestronglyMeasurable
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Sigma κ ↦ ν)
        ⟨Sigma.mk i, sigma_mk_injective⟩)).symm
  simp_rw [hrow]
  exact eLpNorm_count_eLpNorm_eval_piLp
    (fun z : Sigma κ → 𝕜 ↦ WithLp.toLp p (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩))

omit [Fact (1 ≤ p)] in
private theorem block_randomization (hν : IsUnitLaw ν) {m n : ℕ}
    (x : (Sigma fun _ : Fin m ↦ Fin n) → E) :
    lawNorm ν p x = eLpNorm (fun z : (Sigma fun _ : Fin m ↦ Fin n) → 𝕜 ↦
      lawNorm ν p (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)) p (Measure.pi fun _ ↦ ν) := by
  classical
  have hsum (z : (Sigma fun _ : Fin m ↦ Fin n) → 𝕜) (i : Fin m) :
      (∑ a with a.fst = i, z a • x a) = ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩ := by
    rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_comm]
    simp
  simpa only [hsum] using
    lawNorm_eq_eLpNorm_lawNorm_sum_fiber (p := p) hν.symmetricLaw hν.ae_norm_eq_one Sigma.fst x

/-- At matching sequence exponent and random moment `1 ≤ p ≤ ∞`, the optimal type
constants for a unit probability law are submultiplicative in the tuple length. -/
theorem typeAt_mul_le (hν : IsUnitLaw ν) (m n : ℕ) :
    typeAt E ν p p (m * n) ≤ typeAt E ν p p m * typeAt E ν p p n := by
  classical
  have hcard : Fintype.card (Sigma fun _ : Fin m ↦ Fin n) = m * n := by simp
  rw [← hcard, typeAt_card_le_iff]
  intro x
  let R (z : (Sigma fun _ : Fin m ↦ Fin n) → 𝕜) :=
    WithLp.toLp p (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)
  have hnorm : eLpNorm (fun i : Fin m ↦ ‖WithLp.toLp p (fun j : Fin n ↦ x ⟨i, j⟩)‖ₑ)
      p Measure.count = ‖WithLp.toLp p x‖ₑ := by
    rw [eLpNorm_eNorm (fun i : Fin m ↦ WithLp.toLp p (fun j : Fin n ↦ x ⟨i, j⟩))
      .of_discrete, eLpNorm_count_eq_enorm_toLp]
    have hcur (i : Fin m) : Sigma.curry (γ := fun _ _ ↦ E) x i = fun j ↦ x ⟨i, j⟩ := by
      funext j
      rfl
    simpa only [← ofReal_norm, LinearIsometryEquiv.piLpCurry_apply, WithLp.ofLp_toLp, hcur] using
      congrArg ENNReal.ofReal ((LinearIsometryEquiv.piLpCurry 𝕜 p
        (fun _ : Fin m ↦ fun _ : Fin n ↦ E)).norm_map (WithLp.toLp p x))
  calc
    lawNorm ν p x ≤ typeAt E ν p p m * eLpNorm R p (Measure.pi fun _ ↦ ν) := by
      rw [block_randomization hν x]
      have hmeas : AEStronglyMeasurable (fun z ↦ lawNorm ν p (fun i ↦ R z i))
          (Measure.pi fun _ ↦ ν) := by
        simpa only [R, PiLp.toLp_apply] using (measurable_lawNorm_apply (ν := ν) (s := p)
          (fun i ↦ (by fun_prop : Continuous fun z : (Sigma fun _ : Fin m ↦ Fin n) → 𝕜 ↦
            ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩).stronglyMeasurable)).aestronglyMeasurable
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hmeas (.of_forall fun z ↦ ?_)
      simpa only [eNorm_eq_self, ← ofReal_norm] using lawNorm_le_typeAt_mul (fun i ↦ R z i)
    _ = typeAt E ν p p m *
        eLpNorm (fun i : Fin m ↦ lawNorm ν p (fun j : Fin n ↦ x ⟨i, j⟩)) p Measure.count := by
      rw [block_moments]
    _ ≤ typeAt E ν p p m * (typeAt E ν p p n * ‖WithLp.toLp p x‖ₑ) := by
      gcongr
      rw [← hnorm, ← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)]
      exact eLpNorm_mono_eNorm .of_discrete fun i ↦ by
        simpa only [eNorm_eq_self, ← ofReal_norm] using
          lawNorm_le_typeAt_mul (ν := ν) (p := p) (s := p) (fun j ↦ x ⟨i, j⟩)
    _ = _ := by rw [← mul_assoc, ofReal_norm]

/-- At matching sequence exponent and random moment `1 ≤ p ≤ ∞`, the optimal cotype
constants for a unit probability law are submultiplicative in the tuple length. -/
theorem cotypeAt_mul_le (hν : IsUnitLaw ν) (m n : ℕ) :
    cotypeAt E ν p p (m * n) ≤ cotypeAt E ν p p m * cotypeAt E ν p p n := by
  classical
  have : ν.IsNegInvariant := hν.symmetricLaw.isNegInvariant
  have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hfinite (k : ℕ) : cotypeAt E ν p p k ≠ ∞ := by
    have hb := (cotypeAt_le_card_rpow_mul (E := E) (ν := ν) (s := p) (n := k) hp le_top).trans
      (mul_le_mul' le_rfl (cotypeAt_top_le_one_of_ae_norm_eq_one hν.ae_norm_eq_one Fact.out))
    simp only [ENNReal.toReal_top, div_zero, sub_zero, mul_one] at hb
    exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness)) hb
  have hcard : Fintype.card (Sigma fun _ : Fin m ↦ Fin n) = m * n := by simp
  rw [← hcard, (hν.memLp_id p).cotypeAt_card_le_iff (ENNReal.mul_ne_top (hfinite m) (hfinite n))]
  intro x
  let R (z : (Sigma fun _ : Fin m ↦ Fin n) → 𝕜) :=
    WithLp.toLp p (fun i ↦ ∑ j, z ⟨i, j⟩ • x ⟨i, j⟩)
  have hnorm : eLpNorm (fun i : Fin m ↦ ‖WithLp.toLp p (fun j : Fin n ↦ x ⟨i, j⟩)‖ₑ)
      p Measure.count = ‖WithLp.toLp p x‖ₑ := by
    rw [eLpNorm_eNorm (fun i : Fin m ↦ WithLp.toLp p (fun j : Fin n ↦ x ⟨i, j⟩))
      .of_discrete, eLpNorm_count_eq_enorm_toLp]
    have hcur (i : Fin m) : Sigma.curry (γ := fun _ _ ↦ E) x i = fun j ↦ x ⟨i, j⟩ := by
      funext j
      rfl
    simpa only [← ofReal_norm, LinearIsometryEquiv.piLpCurry_apply, WithLp.ofLp_toLp, hcur] using
      congrArg ENNReal.ofReal ((LinearIsometryEquiv.piLpCurry 𝕜 p
        (fun _ : Fin m ↦ fun _ : Fin n ↦ E)).norm_map (WithLp.toLp p x))
  calc
    ENNReal.ofReal ‖WithLp.toLp p x‖ =
        eLpNorm (fun i : Fin m ↦ ‖WithLp.toLp p (fun j : Fin n ↦ x ⟨i, j⟩)‖ₑ)
          p Measure.count := by rw [hnorm, ofReal_norm]
    _ ≤ cotypeAt E ν p p n *
        eLpNorm (fun i : Fin m ↦ lawNorm ν p (fun j : Fin n ↦ x ⟨i, j⟩)) p Measure.count := by
      rw [← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)]
      exact eLpNorm_mono_eNorm .of_discrete fun i ↦ by
        simpa only [eNorm_eq_self, ← ofReal_norm] using
          (hν.memLp_id p).ofReal_norm_toLp_le_cotypeAt_mul (hfinite n) (fun j ↦ x ⟨i, j⟩)
    _ = cotypeAt E ν p p n * eLpNorm R p (Measure.pi fun _ ↦ ν) := by rw [block_moments]
    _ ≤ cotypeAt E ν p p n * (cotypeAt E ν p p m * lawNorm ν p x) := by
      gcongr
      rw [block_randomization hν x]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (by fun_prop) (.of_forall fun z ↦ ?_)
      simpa only [eNorm_eq_self, ← ofReal_norm] using
        (hν.memLp_id p).ofReal_norm_toLp_le_cotypeAt_mul (hfinite m) (fun i ↦ R z i)
    _ = _ := by ac_rfl

end TauCeti.TypeCotype
