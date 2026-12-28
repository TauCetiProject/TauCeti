/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.PaleyWalsh.Steinhaus
public import TauCeti.Probability.Martingale.PaleyWalsh.FiniteModel
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Upper Steinhaus estimates on Paley–Walsh cubes

A deterministic complex UMD bound supplies the upper phase test used for Haar
generations, by integrating over independent phases. Only finite binary cubes
enter this test, so completeness of the fibre is unnecessary. The bound transfers
to any subfamily of the differences of a finite binary model, including models
with nonzero initial value.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 5.1.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {p : ℝ} {q C : ℝ≥0∞}

/-- Upper phase test on uniform finite Boolean cubes. The spatial `L^q` norm of
the pointwise Steinhaus `p`-moment of the increments is bounded by `C` times
the spatial `L^q` norm of the zero-start terminal value. -/
def SteinhausCubeUpperBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p : ℝ) (q C : ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → X),
    eLpNorm (fun ω ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin n ↦
      paleyWalshIncrement (finiteWordBits n) v i ω))) q (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshCube 0 v n) q (uniformOn Set.univ)

/-- Characterization by the individual Paley–Walsh tests. -/
theorem steinhausCubeUpperBound_iff : SteinhausCubeUpperBound X p q C ↔
    ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → X),
      eLpNorm (fun ω ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin n ↦
        paleyWalshIncrement (finiteWordBits n) v i ω))) q (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshCube 0 v n) q (uniformOn Set.univ) := Iff.rfl

/-- Increasing the constant preserves the upper phase estimate. -/
theorem SteinhausCubeUpperBound.mono (h : SteinhausCubeUpperBound X p q C)
    {D : ℝ≥0∞} (hCD : C ≤ D) : SteinhausCubeUpperBound X p q D :=
  fun n v ↦ (h n v).trans (mul_le_mul_left hCD _)

/-- A deterministic complex cube bound controls the Steinhaus moment of the
Paley–Walsh increments with the same constant. -/
theorem CubeBound.steinhausCubeUpperBound {B : ℝ≥0} (hC : CubeBound ℂ X (ENNReal.ofReal p) B) :
    SteinhausCubeUpperBound X p (ENNReal.ofReal p) B := by
  intro n v
  let d (i : Fin n) := paleyWalshIncrement (finiteWordBits n) v i
  let ε (i : Fin n) (z : Fin n → AddCircle (1 : ℝ)) := ((z i).toCircle : ℂ)
  have hm := aestronglyMeasurable_sum_smul_prod ε d (μ := volume) (ν := uniformOn Set.univ)
    (fun i ↦ (by fun_prop : Continuous (ε i)).aestronglyMeasurable) (fun _ ↦ .of_discrete)
  have hmoment (ω : Fin n → Bool) :
      ENNReal.ofReal (steinhausMoment p (fun i ↦ d i ω)) =
        eLpNorm (fun z ↦ ∑ i, ε i z • d i ω) (ENNReal.ofReal p) volume :=
    (independentPhases_addCircle.eLpNorm_sum_smul_eq_ofReal_steinhausMoment
      (Equiv.refl _) (fun i ↦ d i ω) p).symm
  have hbound (z : Fin n → AddCircle (1 : ℝ)) :
      eLpNorm (fun ω ↦ ∑ i, ε i z • d i ω) (ENNReal.ofReal p) (uniformOn Set.univ) ≤
        B * eLpNorm (paleyWalshCube 0 v n) (ENNReal.ofReal p) (uniformOn Set.univ) := by
    let a (k : ℕ) : ℂ := if h : k < n then ε ⟨k, h⟩ z else 1
    have ha (k : ℕ) : ‖a k‖ = 1 := by simp [a, ε, apply_dite norm]
    simpa only [paleyWalshCube_zero_smul_eq_sum, a, dite_eq_left (Fin.isLt _)] using
      (cubeBound_iff.mp hC n v a ha)
  refine le_of_eq_of_le (congrArg (fun g ↦ eLpNorm g (ENNReal.ofReal p) (uniformOn Set.univ))
    (funext hmoment)) ?_
  rw [← eLpNorm_prod_eq_eLpNorm_eLpNorm_left hm, eLpNorm_prod_eq_eLpNorm_eLpNorm hm]
  have := (independentPhases_addCircle (ι := Fin n)).independent.isProbabilityMeasure
  simpa [measure_univ] using eLpNorm_le_of_ae_eNorm_bound (p := ENNReal.ofReal p)
    (hm.eLpNorm_prod_right (p := ENNReal.ofReal p))
    (.of_forall fun z ↦ (eNorm_eq_self _).le.trans (hbound z))

end TauCeti.UMD

namespace TauCeti

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An upper Steinhaus bound for zero-start Paley–Walsh cubes controls any subfamily
of the differences of a finite binary model by its terminal value.
The model may start at a nonzero constant and only needs fair bits through the horizon. -/
theorem BinaryModel.eLpNorm_steinhausMoment_sub_le [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {g : ℕ → Ω → E} (hg : BinaryModel μ Set.univ n g)
    {p : ℝ} (hp : 1 ≤ p) {q C : ℝ≥0∞}
    (hC : UMD.SteinhausCubeUpperBound E p q C)
    {m : ℕ} (e : Fin m ↪ Fin n) :
    eLpNorm (fun ω ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin m ↦
      g ((e i).val + 1) ω - g (e i) ω))) q μ ≤ C * eLpNorm (g n) q μ := by
  obtain ⟨b, x, v, hb, hmass, hrepr⟩ := hg.exists_bit_ae_eq_paleyWalshProcess
  have hm := (measurable_bitPrefix (n := n) fun i ↦ hb i).aemeasurable (μ := μ)
  have hlaw := map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton hb (hmass n le_rfl)
  let R (w : Fin n → Bool) := ENNReal.ofReal (steinhausMoment p (fun i : Fin m ↦
    paleyWalshIncrement (finiteWordBits n) v (e i) w))
  have heq : (fun ω ↦ ENNReal.ofReal (steinhausMoment p (fun i : Fin m ↦
      g ((e i).val + 1) ω - g (e i) ω))) =ᵐ[μ] R ∘ bitPrefix b n := by
    filter_upwards [ae_all_iff.2 fun i : Fin n ↦ hrepr (i.val + 1) i.isLt,
      ae_all_iff.2 fun i : Fin n ↦ hrepr i i.isLt.le] with ω hs hi
    refine congrArg ENNReal.ofReal (congrArg (steinhausMoment p) (funext fun j ↦ ?_))
    let i := e j
    have hprefix : bitPrefix (finiteWordBits n) i (bitPrefix b n ω) = bitPrefix b i ω := by
      funext j
      simp only [bitPrefix_apply, finiteWordBits_apply (j.isLt.trans i.isLt)]
    rw [hs i, hi i, Nat.cast_add_one, paleyWalshProcess_natCast_add_one, add_sub_cancel_left]
    rw [paleyWalshIncrement_apply, hprefix, finiteWordBits_apply i.isLt, bitPrefix_apply]
  rw [eLpNorm_congr_ae heq, ← eLpNorm_map_measure (.of_discrete) hm, hlaw,
    eLpNorm_congr_ae (hrepr n le_rfl), eLpNorm_paleyWalshProcess_eq_cube x v n q hm hlaw]
  refine le_trans (eLpNorm_mono_eNorm .of_discrete fun w ↦ ?_)
    (eLpNorm_steinhausMoment_paleyWalshIncrement_le_with_initial_value hp
      (UMD.steinhausCubeUpperBound_iff.mp hC) n x v)
  simp only [eNorm_eq_self]
  exact ENNReal.ofReal_le_ofReal (steinhausMoment_comp_embedding_le hp
    (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i w) e)

end TauCeti
