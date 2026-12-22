/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
public import TauCeti.Analysis.Normed.Module.UMD.Martingale
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# One-sided Steinhaus martingale bounds

The upper and lower Steinhaus bounds compare a finite martingale difference sum with its
independent uniform unit-circle randomization. Tests use finite probability spaces with
arbitrary atom masses. These bounds retain the complex randomization constants used in
Haar convolution and Littlewood–Paley estimates, rather than replacing them by real-sign
constants with a contraction loss.

Every deterministic complex UMD cube bound supplies both one-sided bounds with the same
constant. Conversely, an upper and a lower bound control deterministic complex phase
transforms on finite probability spaces by their product. The finite-cube reindexing follows
`TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 5.1.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- An upper (`true`) or lower (`false`) Steinhaus bound, tested on all finite probability
filtrations with arbitrary atom masses. Randomization uses independent uniform phases. -/
def SteinhausRandomBound (upper : Bool) (p : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ (N : ℕ) (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (n : ℕ)
    (d : Fin n → Fin N → E), LpDifferences μ F (ENNReal.ofReal p) d →
    let D := eLpNorm (fun x ↦ ∑ i, d i x) (ENNReal.ofReal p) μ
    let R := eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ d i x)) (ENNReal.ofReal p) μ
    if upper then R ≤ C * D else D ≤ C * R

variable {E} {upper : Bool} {p : ℝ} {C D : ℝ≥0∞}

/-- Characterization of the finite-probability Steinhaus test. -/
theorem steinhausRandomBound_iff : SteinhausRandomBound E upper p C ↔
    ∀ (N : ℕ) (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
      (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) (n : ℕ)
      (d : Fin n → Fin N → E), LpDifferences μ F (ENNReal.ofReal p) d →
      let D := eLpNorm (fun x ↦ ∑ i, d i x) (ENNReal.ofReal p) μ
      let R := eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ d i x)) (ENNReal.ofReal p) μ
      if upper then R ≤ C * D else D ≤ C * R := Iff.rfl

/-- Increasing the constant preserves either Steinhaus bound. -/
theorem SteinhausRandomBound.mono (h : SteinhausRandomBound E upper p C) (hCD : C ≤ D) :
    SteinhausRandomBound E upper p D := by
  intro N μ _ F n d hd
  have ht := h N μ F n d hd
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;>
    exact ht.trans (mul_le_mul_left hCD _)

/-- A deterministic complex UMD cube bound gives both finite-probability Steinhaus bounds
with the same constant. No comparison with real-sign randomization is used. -/
theorem CubeBound.steinhausRandomBound {C : ℝ≥0}
    (hC : CubeBound ℂ E (ENNReal.ofReal p) C) (hp : 1 ≤ p) (upper : Bool) :
    SteinhausRandomBound E upper p C := by
  intro N μ _ F n d hd
  let ν : Measure (Fin n → AddCircle (1 : ℝ)) := volume
  have : IsProbabilityMeasure ν := independentPhases_addCircle.independent.isProbabilityMeasure
  let T (z : Fin N × (Fin n → AddCircle (1 : ℝ))) :=
    ∑ i, ((z.2 i).toCircle : ℂ) • d i z.1
  have hm : AEStronglyMeasurable T (μ.prod ν) :=
    (by fun_prop (disch := exact continuous_of_discreteTopology) :
      Continuous T).aestronglyMeasurable
  have heq : eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ d i x)) (ENNReal.ofReal p) μ =
      eLpNorm (fun ω ↦ eLpNorm (fun x ↦ T (x, ω)) (ENNReal.ofReal p) μ)
        (ENNReal.ofReal p) ν := by
    rw [independentPhases_addCircle.eLpNorm_steinhausMoment_eq_prod d
      (fun _ ↦ .of_discrete), eLpNorm_prod_eq_eLpNorm_eLpNorm_left hm]
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hu (ω : Fin n → AddCircle (1 : ℝ)) :=
    hC.eLpNorm_sum_smul_le_of_lpDifferences hd hp1 ENNReal.ofReal_ne_top
      (fun i ↦ ((ω i).toCircle : ℂ)) (fun _ ↦ Circle.norm_coe _)
  have hl (ω : Fin n → AddCircle (1 : ℝ)) :
      eLpNorm (fun x ↦ ∑ i, d i x) (ENNReal.ofReal p) μ ≤
        C * eLpNorm (fun x ↦ T (x, ω)) (ENNReal.ofReal p) μ := by
    let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
    have hd' : LpDifferences μ F (ENNReal.ofReal p)
        (fun i x ↦ ((ω i).toCircle : ℂ) • d i x) := by
      rw [lpDifferences_iff]
      intro i
      simpa using
        (lpDifferences_iff.mp (hd.map
          ((((ω i).toCircle : ℂ) • ContinuousLinearMap.id ℂ E).restrictScalars ℝ))) i
    simpa only [smul_smul, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _),
      one_smul] using hC.eLpNorm_sum_smul_le_of_lpDifferences hd' hp1 ENNReal.ofReal_ne_top
        (fun i ↦ (((ω i).toCircle)⁻¹ : Circle)) (fun _ ↦ Circle.norm_coe _)
  cases upper
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [heq, ← eLpNorm_const_mul_ennreal hm.eLpNorm_prod_left]
    calc
      _ = eLpNorm (fun _ : Fin n → AddCircle (1 : ℝ) ↦
          eLpNorm (fun x ↦ ∑ i, d i x) (ENNReal.ofReal p) μ) (ENNReal.ofReal p) ν := by
        simp [eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top, ν]
      _ ≤ _ := eLpNorm_mono_eNorm aestronglyMeasurable_const
        (fun ω ↦ by simpa only [eNorm_eq_self] using hl ω)
  · simp only [↓reduceIte]
    rw [heq]
    calc
      _ ≤ eLpNorm (fun _ : Fin n → AddCircle (1 : ℝ) ↦
          (C : ℝ≥0∞) * eLpNorm (fun x ↦ ∑ i, d i x) (ENNReal.ofReal p) μ)
            (ENNReal.ofReal p) ν :=
        eLpNorm_mono_eNorm hm.eLpNorm_prod_left
          (fun ω ↦ by simpa only [eNorm_eq_self] using hu ω)
      _ = _ := by simp [eLpNorm_const' _ hp0 ENNReal.ofReal_ne_top, ν]

/-- The product of lower and upper Steinhaus bounds controls every deterministic complex
phase transform on a finite probability filtration. -/
theorem SteinhausRandomBound.eLpNorm_sum_circle_smul_le
    {A B : ℝ≥0∞} (hA : SteinhausRandomBound E false p A)
    (hB : SteinhausRandomBound E true p B)
    (N : ℕ) (μ : Measure (Fin N)) [IsProbabilityMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))) {n : ℕ}
    (d : Fin n → Fin N → E) (hd : LpDifferences μ F (ENNReal.ofReal p) d)
    (c : Fin n → Circle) :
    eLpNorm (fun x ↦ ∑ i, (c i : ℂ) • d i x) (ENNReal.ofReal p) μ ≤
      (A * B) * eLpNorm (fun x ↦ ∑ i, d i x) (ENNReal.ofReal p) μ := by
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have hd' : LpDifferences μ F (ENNReal.ofReal p) (fun i x ↦ (c i : ℂ) • d i x) := by
    rw [lpDifferences_iff]
    intro i
    simpa using
      (lpDifferences_iff.mp (hd.map
        (((c i : ℂ) • ContinuousLinearMap.id ℂ E).restrictScalars ℝ))) i
  have hl := hA N μ F n _ hd'
  have hu := hB N μ F n d hd
  simp only [Bool.false_eq_true, ↓reduceIte, steinhausMoment_circle_smul] at hl hu
  exact hl.trans (by simpa only [mul_assoc] using mul_le_mul_right hu A)

/-- Lower and upper Steinhaus bounds together control the complex UMD cube bound by
their product on finite Paley–Walsh paths. -/
theorem SteinhausRandomBound.cubeBound {A B : ℝ≥0}
    (hA : SteinhausRandomBound E false p A) (hB : SteinhausRandomBound E true p B) :
    CubeBound ℂ E (ENNReal.ofReal p) (A * B) := by
  rw [cubeBound_iff]
  intro n v c hc
  let Ω := Fin n → Bool
  let e := (Fintype.equivFin Ω).symm
  let μ : Measure (Fin (Fintype.card Ω)) := uniformOn Set.univ
  let ν : Measure Ω := uniformOn Set.univ
  let F := (binaryFiltration (fun _ ↦ Measurable.of_discrete :
    ∀ k, Measurable (finiteWordBits n k))).comp Nat.mono_cast
  let d (i : Fin n) := paleyWalshIncrement (finiteWordBits n) v i
  have he := e.measurePreserving_uniformOn_univ Measurable.of_discrete
  have hd := lpDifferences_paleyWalshIncrement_finiteWordBits n v (ENNReal.ofReal p)
  have hd' : LpDifferences μ (F.comap (f := e) Measurable.of_discrete) (ENNReal.ofReal p)
      (fun i ω ↦ d i (e ω)) := hd.comap_of_measurePreserving he
  have hnorm (a : Fin n → ℂ) :
      eLpNorm (fun ω ↦ ∑ i, a i • d i (e ω)) (ENNReal.ofReal p) μ =
        eLpNorm (fun ω ↦ ∑ i, a i • d i ω) (ENNReal.ofReal p) ν :=
    eLpNorm_comp_measurePreserving (g := fun ω ↦ ∑ i, a i • d i ω) .of_discrete he
  have hplain := hnorm (fun _ ↦ 1)
  simp only [one_smul] at hplain
  have ht := hA.eLpNorm_sum_circle_smul_le hB _ μ _ _ hd'
    (fun i ↦ ⟨c i, mem_sphere_zero_iff_norm.mpr (hc i)⟩)
  simp only [hnorm, hplain, ← ENNReal.coe_mul] at ht
  have hsum : paleyWalshCube 0 v n = (fun ω ↦ ∑ i, d i ω) := by
    simpa only [one_smul] using
      (paleyWalshCube_zero_smul_eq_sum (S := ℂ) n v (fun _ ↦ 1))
  simpa only [paleyWalshCube_zero_smul_eq_sum, hsum] using ht

end TauCeti.UMD
