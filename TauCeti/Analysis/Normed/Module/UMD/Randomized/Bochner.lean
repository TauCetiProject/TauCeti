/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Constants
public import TauCeti.Probability.Martingale.Difference.Bochner
import TauCeti.MeasureTheory.Function.Lp.CountableFamily
import TauCeti.MeasureTheory.Function.Lp.DisjointIndicator

/-!
# Randomized martingale bounds in Bochner spaces

Each of the upper and lower randomized bounds on finite probability filtrations transfers
to the Bochner space at the matching finite exponent. If the Bochner measure has a
measurable set of positive finite mass, `betaRandom_bochner` identifies each optimal
constant with its fibre counterpart. Otherwise both constants vanish. The estimates use
arbitrary finite probability models and treat the two directions separately.

The Bochner measure need not be σ-finite. Finite weighted Fubini applies to the signed sums,
and the local mean-zero equations of the differences hold almost everywhere in the fibre.
The optimal constant statements follow the deterministic API in
`TauCeti.Analysis.Normed.Module.UMD.Bochner`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 291–294.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace TauCeti.UMD

variable {T E : Type*} [MeasurableSpace T] {ν : Measure T}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p C : ℝ≥0∞} [Fact (1 ≤ p)] {upper : Bool}

/-- Either randomized bound passes to the Bochner space at the matching finite exponent,
with no assumption on the measure of the Bochner variable. -/
theorem RandomBound.lp (h : RandomBound E upper p C) (hp : p ≠ ∞) :
    RandomBound (Lp E p ν) upper p C := by
  rw [randomBound_iff] at h ⊢
  intro N μ _ F n d hd
  let plain : Fin N → Lp E p ν := fun ω ↦ ∑ i, d i ω
  let rand : (Fin n → ℤˣ) × Fin N → Lp E p ν := fun z ↦ ∑ i, z.1 i • d i z.2
  have hplain : ∀ᵐ t ∂ν, ∀ ω, plain ω t = ∑ i, d i ω t :=
    ae_all_iff.2 fun ω ↦ Lp.coeFn_fun_finsetSum _ _
  have hrand : ∀ᵐ t ∂ν, ∀ z, rand z t = ∑ i, z.1 i • d i z.2 t := by
    refine ae_all_iff.2 fun z ↦ ?_
    simpa [rand, Filter.EventuallyEq, Lp.toLp_coeFn, Units.smul_def,
      Int.cast_smul_eq_zsmul] using
      (Lp.coeFn_finsetSum_smul_toLp (s := Finset.univ)
        (fun i ↦ Lp.memLp (d i z.2)) (fun i ↦ ((z.1 i : ℤ) : ℝ)))
  have hsection : ∀ᵐ t ∂ν,
      if upper then
        eLpNorm (fun z ↦ rand z t) p ((uniformOn Set.univ).prod μ) ≤
          C * eLpNorm (fun ω ↦ plain ω t) p μ
      else eLpNorm (fun ω ↦ plain ω t) p μ ≤
        C * eLpNorm (fun z ↦ rand z t) p ((uniformOn Set.univ).prod μ) := by
    filter_upwards [hd.ae_coeFn, hplain, hrand] with t ht htplain htrand
    have htest := h N μ F n (fun i ω ↦ d i ω t) ht
    rw [rademacherELpNorm_eq_eLpNorm_prod _ p μ (fun _ ↦ .of_discrete)] at htest
    simpa only [htplain, htrand] using htest
  rw [rademacherELpNorm_eq_eLpNorm_prod d p μ (fun _ ↦ .of_discrete)]
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsection ⊢
  · exact eLpNorm_le_mul_of_ae_section_le plain rand hp hsection
  · exact eLpNorm_le_mul_of_ae_section_le rand plain hp hsection

/-- If the Bochner measure has a measurable set of positive finite mass, each one-sided
randomized bound is admissible in the Bochner space exactly when it is admissible in the fibre. -/
theorem randomBound_bochner_iff (hp : p ≠ ∞) {s : Set T}
    (hs : MeasurableSet s) (hs0 : ν s ≠ 0) (hs_top : ν s ≠ ∞) :
    RandomBound (Lp E p ν) upper p C ↔ RandomBound E upper p C := by
  refine ⟨?_, fun h ↦ h.lp hp⟩
  intro h
  let I : E →ₗᵢ[ℝ] lp (fun _ : Unit ↦ E) p :=
    { toLinearMap := lp.lsingle (𝕜 := ℝ) (E := fun _ : Unit ↦ E) p ()
      norm_map' := fun x ↦ by
        simpa only [lp.lsingle_apply] using
          lp.norm_single (E := fun _ : Unit ↦ E) (zero_lt_one.trans_le Fact.out) () x }
  let J : lp (fun _ : Unit ↦ E) p →ₗᵢ[ℝ] Lp E p ν :=
    disjointIndicatorₗᵢ ℝ hp (s := fun _ : Unit ↦ s)
      (fun _ ↦ hs) (fun _ ↦ hs_top) (fun _ ↦ hs0)
      (fun _ _ hij ↦ (hij (Subsingleton.elim _ _)).elim)
  exact h.finitelyRepresentable (J.comp I).finitelyRepresentable

/-- Passing to a Bochner space at the matching finite exponent cannot increase either
optimal randomized constant, for any measure. -/
theorem betaRandom_bochner_le (hp : p ≠ ∞) :
    betaRandom (Lp E p ν) upper p ≤ betaRandom E upper p :=
  le_betaRandom_iff.mpr fun _ h ↦ (h.lp hp).betaRandom_le

/-- If some measurable set has positive finite mass, the matching-exponent Bochner space
has the same optimal upper and lower randomized constants as its fibre, even when infinite. -/
@[simp]
theorem betaRandom_bochner (hp : p ≠ ∞)
    (hν : ∃ s : Set T, MeasurableSet s ∧ ν s ≠ 0 ∧ ν s ≠ ∞) :
    betaRandom (Lp E p ν) upper p = betaRandom E upper p := by
  obtain ⟨s, hs, hs0, hs_top⟩ := hν
  refine le_antisymm (betaRandom_bochner_le hp) (le_betaRandom_iff.mpr fun _ h ↦ ?_)
  exact ((randomBound_bochner_iff hp hs hs0 hs_top).mp h).betaRandom_le

/-- If every measurable set of finite mass is null, both randomized constants of the
finite-exponent Bochner space vanish at every testing exponent. -/
@[simp]
theorem betaRandom_bochner_eq_zero {q : ℝ≥0∞} (hp : p ≠ ∞)
    (hν : ∀ s : Set T, MeasurableSet s → ν s ≠ ∞ → ν s = 0) :
    betaRandom (Lp E p ν) upper q = 0 := by
  have : Subsingleton (Lp E p ν) := (subsingleton_Lp_iff hp).mpr (Or.inr hν)
  exact betaRandom_of_subsingleton

end TauCeti.UMD
