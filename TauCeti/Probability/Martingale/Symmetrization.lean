/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
public import Mathlib.Probability.Process.Adapted

/-!
# Symmetrizing the initial value of a martingale

Adjoin an independent fair Boolean sign, start the new path at zero, and then follow that
sign times the original path. Strong adaptedness is preserved for the filtration that
reveals the sign together with the original initial information at time one.

The terminal Lᵖ seminorm is preserved. Randomizing the new increments has the same seminorm
as randomizing all original differences, including the initial value. Real signs also apply
to complex spaces through their underlying real structure.

For martingales on a cover with a σ-finite initial level and an Lᵖ terminal value (`1 ≤ p`),
`TauCeti.MartingaleOnCover.exists_lpDifferences_signSymmetrized` in
`TauCeti.Probability.Martingale.Difference.Symmetrization` gives the Lᵖ difference sequence
for an enlarged filtration that retains the original initial information at time zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2–4.3, pp. 281–286, 311–313.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory.Filtration

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The filtration on the product with a Boolean sign that starts with trivial information
and reveals both the sign and the original level `n` at time `n + 1`. -/
def signSymmetrized (F : Filtration ℕ (inferInstance : MeasurableSpace Ω)) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω × Bool)) where
  seq n := if n = 0 then ⊥ else
    (F (n - 1)).comap Prod.fst ⊔ (inferInstance : MeasurableSpace Bool).comap Prod.snd
  mono' := by
    intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp only [hi, hj, ↓reduceIte]
      exact sup_le_sup (MeasurableSpace.comap_mono (F.mono (by omega))) le_rfl
  le' n := by
    split
    · exact bot_le
    · exact sup_le ((MeasurableSpace.comap_mono (F.le _)).trans measurable_fst.comap_le)
        measurable_snd.comap_le

/-- The symmetrized filtration starts with trivial information. -/
@[simp] theorem signSymmetrized_zero (F : Filtration ℕ (inferInstance : MeasurableSpace Ω)) :
    F.signSymmetrized 0 = ⊥ := by simp [signSymmetrized]

/-- At time `n + 1`, the sign and the original level `n` are known. -/
@[simp] theorem signSymmetrized_succ (F : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (n : ℕ) : F.signSymmetrized (n + 1) =
      (F n).comap Prod.fst ⊔ (inferInstance : MeasurableSpace Bool).comap Prod.snd := by
  simp [signSymmetrized]

end MeasureTheory.Filtration

namespace TauCeti

variable {Ω E : Type*}

/-- The zero-start path obtained by multiplying every original value by one auxiliary real
sign. The Boolean values `true` and `false` represent `1` and `-1`, respectively. -/
def signSymmetrized [Zero E] [SMul ℝ E] (f : ℕ → Ω → E) : ℕ → Ω × Bool → E
  | 0 => 0
  | n + 1 => fun z => (if z.2 then (1 : ℝ) else -1) • f n z.1

/-- The symmetrized path starts at zero. -/
@[simp] theorem signSymmetrized_zero [Zero E] [SMul ℝ E] (f : ℕ → Ω → E) :
    signSymmetrized f 0 = 0 := (rfl)

/-- Each later value is the auxiliary sign times the preceding original value. -/
@[simp] theorem signSymmetrized_succ [Zero E] [SMul ℝ E] (f : ℕ → Ω → E) (n : ℕ)
    (z : Ω × Bool) :
    signSymmetrized f (n + 1) z = (if z.2 then (1 : ℝ) else -1) • f n z.1 := (rfl)

/-- The new increments are the original differences, including the initial value,
multiplied by the same auxiliary sign. -/
theorem signSymmetrized_succ_sub [AddCommGroup E] [Module ℝ E]
    (f : ℕ → Ω → E) (n : ℕ) (z : Ω × Bool) :
    signSymmetrized f (n + 1) z - signSymmetrized f n z =
      (if z.2 then (1 : ℝ) else -1) • jumpDiff f n z.1 := by
  cases n <;> simp [smul_sub]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

/-- Multiplication by the auxiliary fair sign preserves each terminal Lᵖ seminorm.
The original measure is arbitrary, and every extended exponent is allowed. -/
theorem eLpNorm_signSymmetrized_succ {f : ℕ → Ω → E} {n : ℕ}
    (hf : AEStronglyMeasurable (f n) μ) :
    eLpNorm (signSymmetrized f (n + 1)) p (μ.prod (uniformOn Set.univ)) =
      eLpNorm (f n) p μ := by
  have hfst := hf.comp_quasiMeasurePreserving
    (measurePreserving_fst (μ := μ) (ν := uniformOn (univ : Set Bool))).quasiMeasurePreserving
  have ha : StronglyMeasurable (fun z : Ω × Bool => if z.2 then (1 : ℝ) else -1) :=
    (StronglyMeasurable.of_discrete : StronglyMeasurable
      (fun b : Bool => if b then (1 : ℝ) else -1)).comp_measurable measurable_snd
  calc
    _ = eLpNorm (f n ∘ Prod.fst) p (μ.prod (uniformOn (univ : Set Bool))) :=
      eLpNorm_congr_norm_ae (ha.aestronglyMeasurable.smul hfst) hfst
        (.of_forall fun z => by
          simp only [Pi.smul_apply', Function.comp_apply, norm_smul]
          split <;> simp)
    _ = _ := eLpNorm_comp_measurePreserving hf (measurePreserving_fst (ν := uniformOn univ))

/-- Randomizing the increments of the symmetrized path is equivalent to randomizing all
original differences, including the initial value. -/
theorem rademacherELpNorm_signSymmetrized {f : ℕ → Ω → E} {n : ℕ}
    (hf : ∀ j ≤ n, AEStronglyMeasurable (f j) μ) :
    rademacherELpNorm (fun i : Fin (n + 1) =>
      signSymmetrized f (i + 1) - signSymmetrized f i) p (μ.prod (uniformOn Set.univ)) =
      rademacherELpNorm (fun (i : Fin (n + 1)) ω => jumpDiff f i ω) p μ := by
  rw [rademacherELpNorm_def, rademacherELpNorm_def]
  congr 1
  funext ε
  have heq : (fun z : Ω × Bool => ∑ i : Fin (n + 1), ε i •
      (signSymmetrized f (i + 1) - signSymmetrized f i) z) =
      signSymmetrized (fun _ ω => ∑ i : Fin (n + 1), ε i • jumpDiff f i ω) 1 := by
    ext z
    simp only [Pi.sub_apply, signSymmetrized_succ_sub]
    simp only [signSymmetrized_succ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [heq]
  apply eLpNorm_signSymmetrized_succ
  simp only [← Finset.sum_fn]
  apply Finset.aestronglyMeasurable_sum
  intro i _
  apply AEStronglyMeasurable.const_smul
  cases hi : i.val with
  | zero =>
    exact (hf 0 (Nat.zero_le n)).congr (.of_forall fun ω => (jumpDiff_zero f ω).symm)
  | succ j =>
    exact ((hf (j + 1) (by omega)).sub (hf j (by omega))).congr
      (.of_forall fun ω => (jumpDiff_succ f j ω).symm)

variable {F : Filtration ℕ (inferInstance : MeasurableSpace Ω)} {f : ℕ → Ω → E}

/-- Strong adaptedness is preserved by initial-sign symmetrization. -/
theorem _root_.MeasureTheory.StronglyAdapted.signSymmetrized (hf : StronglyAdapted F f) :
    StronglyAdapted F.signSymmetrized (signSymmetrized f) := by
  intro n
  cases n with
  | zero => exact stronglyMeasurable_zero
  | succ n =>
    rw [Filtration.signSymmetrized_succ]
    have ha : StronglyMeasurable[(inferInstance : MeasurableSpace Bool).comap Prod.snd]
        (fun z : Ω × Bool => if z.2 then (1 : ℝ) else -1) :=
      (StronglyMeasurable.of_discrete : StronglyMeasurable
        (fun b : Bool => if b then (1 : ℝ) else -1)).comp_measurable (comap_measurable _)
    exact (ha.mono le_sup_right).smul
      (((hf n).comp_measurable (comap_measurable _)).mono le_sup_left)

end TauCeti
