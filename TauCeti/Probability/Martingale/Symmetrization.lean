/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
public import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Basic

/-!
# Symmetrizing the initial value of a martingale

Adjoin an independent fair Boolean sign, start the new path at zero, and then follow that
sign times the original path. The resulting process is a martingale for the filtration that
reveals the sign together with the original initial information at time one.

The terminal Lᵖ seminorm is preserved. Randomizing the new increments has the same seminorm
as randomizing all original differences, including the initial value. Thus estimates stated
for zero-start martingales apply to paths with arbitrary initial values without loss in the
constant. Real signs also apply to complex spaces through their underlying real structure.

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

/-- If the terminal seminorm is infinite, the randomized seminorm of all jumps is infinite
as well, since the all-positive sign vector recovers the terminal value. -/
theorem rademacherELpNorm_jumpDiff_eq_top [SeminormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} {f : ℕ → Ω → E} {n : ℕ}
    (hp : p ≠ 0) (ht : eLpNorm (f n) p μ = ∞) :
    rademacherELpNorm (fun i : Fin (n + 1) ↦ jumpDiff f i) p μ = ∞ := by
  by_contra h
  rw [rademacherELpNorm_def] at h
  have h1 := ae_iff_of_countable.mp (ae_lt_top_of_eLpNorm_ne_top hp h)
    (1 : Fin (n + 1) → ℤˣ) (Probability.uniformOn_univ_singleton_ne_zero _)
  simp only [Pi.one_apply, one_smul, sum_jumpDiff, ht, lt_self_iff_false] at h1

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

/-- An integrable original value remains integrable after adjoining the independent sign. -/
theorem integrable_signSymmetrized_succ {n : ℕ} (hf : Integrable (f n) μ) :
    Integrable (signSymmetrized f (n + 1)) (μ.prod (uniformOn Set.univ)) := by
  rw [← memLp_one_iff_integrable] at hf ⊢
  rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
    eLpNorm_signSymmetrized_succ hf.aestronglyMeasurable]
  exact hf.eLpNorm_lt_top

variable [CompleteSpace E] [IsProbabilityMeasure μ]

/-- Initial-sign symmetrization turns a martingale on a probability space into a zero-start
martingale on its product with an independent fair sign. -/
theorem _root_.MeasureTheory.Martingale.signSymmetrized (hf : Martingale f F μ) :
    Martingale (signSymmetrized f) F.signSymmetrized (μ.prod (uniformOn Set.univ)) := by
  let ν : Measure Bool := uniformOn Set.univ
  let ρ := μ.prod ν
  let a : Ω × Bool → ℝ := fun z => if z.2 then 1 else -1
  have ha : StronglyMeasurable[(inferInstance : MeasurableSpace Bool).comap Prod.snd] a :=
    (StronglyMeasurable.of_discrete : StronglyMeasurable
      (fun b : Bool => if b then (1 : ℝ) else -1)).comp_measurable (comap_measurable _)
  have hint (n : ℕ) : Integrable (a • (f n ∘ Prod.fst)) ρ :=
    integrable_signSymmetrized_succ (hf.integrable n)
  apply martingale_nat hf.stronglyAdapted.signSymmetrized
    (fun n => by cases n <;> first | exact integrable_zero _ _ _ | exact hint _)
  intro n
  cases n with
  | zero =>
    rw [Filtration.signSymmetrized_zero, condExp_bot]
    have hz : ∫ z, TauCeti.signSymmetrized f 1 z ∂ρ = 0 := by
      rw [integral_prod _ (integrable_signSymmetrized_succ (hf.integrable 0))]
      simp only [signSymmetrized_succ, Probability.integral_uniformOn_univ,
        Fintype.card_bool, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
        one_smul, neg_smul, add_neg_cancel, smul_zero, integral_zero]
    exact Filter.Eventually.of_forall fun _ => hz.symm
  | succ n =>
    rw [Filtration.signSymmetrized_succ]
    have hind : Indep ((inferInstance : MeasurableSpace Ω).comap Prod.fst)
        ((inferInstance : MeasurableSpace Bool).comap Prod.snd) ρ :=
      indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    have hb := hind.condExp_sup_eq (MeasurableSpace.comap_mono (F.le n))
      measurable_fst.comap_le measurable_snd.comap_le
      (((hf.stronglyAdapted (n + 1)).mono (F.le _)).comp_measurable
        (comap_measurable _)).aestronglyMeasurable
    have hc := (measurePreserving_fst (μ := μ) (ν := ν)).condExp_comap (F.le n)
      ((hf.stronglyAdapted (n + 1)).mono (F.le _)).aestronglyMeasurable
    have hd := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq_comp
      (hf.condExp_ae_eq n.le_succ)
    have ha' : AEStronglyMeasurable[(F n).comap Prod.fst ⊔
        (inferInstance : MeasurableSpace Bool).comap Prod.snd] a ρ :=
      ha.aestronglyMeasurable.mono le_sup_right
    have hpull := condExp_smul_of_aestronglyMeasurable_left ha' (hint (n + 1))
      ((measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable
        (hf.integrable (n + 1)))
    exact (hpull.trans ((Filter.EventuallyEq.refl (ae ρ) a).smul
      (hb.trans (hc.trans hd)))).symm

end TauCeti
