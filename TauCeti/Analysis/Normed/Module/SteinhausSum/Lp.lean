/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import Mathlib.MeasureTheory.Group.Circle
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi

/-!
# Rademacher bounds on Bochner spaces

Rademacher bounds tested on vectors also control the corresponding diagonal action on
functions, with the same exponent in the spatial and phase variables. These estimates
allow operator-valued coefficients to be inserted into randomized Fourier estimates.
The phases may use any invariant probability measure on the unit circle.

For a moment exponent `p ≥ 1`, each member of a finite family of functions is dominated by the
pointwise Steinhaus `p`-th moment of the family, so the `Lʳ` norm of that moment bounds the `Lʳ`
norm of every almost everywhere strongly measurable member
(`TauCeti.eLpNorm_le_eLpNorm_steinhausMoment`). When it is finite and `r ≠ 0`, every almost
everywhere strongly measurable member is in `Lʳ`
(`TauCeti.memLp_of_eLpNorm_steinhausMoment_lt_top`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Chapter 5 (operator-valued multiplier estimates).
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X Y S : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- A Rademacher bound controls sums with product-circle phases. -/
theorem RadBound.eLpNorm_sum_le {p : ℝ} {C : ℝ≥0} {s : Set (X →L[ℂ] Y)}
    (h : RadBound p s C) {ι : Type*} [Fintype ι] (A : ι → X →L[ℂ] Y)
    (hA : ∀ i, A i ∈ s) (x : ι → X) :
    eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • A i (x i)) (ENNReal.ofReal p)
      (Measure.pi fun _ ↦ ν) ≤
      C * eLpNorm (fun ω : ι → Circle ↦ ∑ i, (ω i : ℂ) • x i)
        (ENNReal.ofReal p) (Measure.pi fun _ ↦ ν) := by
  let e := Fintype.equivFin ι
  rw [(independentPhases_pi ν).eLpNorm_sum_smul_eq_ofReal_steinhausMoment e,
    (independentPhases_pi ν).eLpNorm_sum_smul_eq_ofReal_steinhausMoment e]
  simpa only [Function.comp_def, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal
      (radBound_iff.mp h _ (fun j ↦ A (e.symm j)) (fun j ↦ x (e.symm j)) (fun j ↦ hA (e.symm j)))

omit [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] in
private theorem aestronglyMeasurable_sum_circle_smul
    {ι : Type*} [Fintype ι] [MeasurableSpace S] {σ : Measure S}
    (g : ι → S → X) (hg : ∀ i, AEStronglyMeasurable (g i) σ) :
    AEStronglyMeasurable (fun z : S × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) • g i z.1) (σ.prod (Measure.pi fun _ ↦ ν)) := by
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (by fun_prop : Continuous (fun ω : ι → Circle ↦ (ω i : ℂ)))
      |>.aestronglyMeasurable.comp_snd.smul ((hg i).comp_fst)

/-- The joint spatial and phase seminorm of a finite randomized sum equals the spatial
seminorm of its pointwise Steinhaus moment, in any enumeration of the coefficients.
The coefficient functions need only be almost everywhere strongly measurable. -/
theorem eLpNorm_sum_circle_smul_prod_eq_eLpNorm_steinhausMoment
    {ι : Type*} [Fintype ι] [MeasurableSpace S] {σ : Measure S} {n : ℕ}
    (e : ι ≃ Fin n) {f : ι → S → X} (hf : ∀ i, AEStronglyMeasurable (f i) σ) (p : ℝ) :
    eLpNorm (fun z : S × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • f i z.1)
        (.ofReal p) (σ.prod (Measure.pi fun _ ↦ ν)) =
      eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ f (e.symm j) x)) (.ofReal p) σ := by
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm (aestronglyMeasurable_sum_circle_smul f hf),
    ← eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _)]
  exact eLpNorm_congr_ae (.of_forall fun x ↦
    (independentPhases_pi ν).eLpNorm_sum_smul_eq_ofReal_steinhausMoment e (fun i ↦ f i x) p)

/-- Rademacher bounds lift to diagonal actions on Bochner functions, with the same
exponent in the spatial and independent phase variables. No integrability is required. -/
theorem RadBound.eLpNorm_sum_apply_prod_le [MeasurableSpace S] {σ : Measure S}
    {p : ℝ} {C : ℝ≥0} {s : Set (X →L[ℂ] Y)} (h : RadBound p s C) {ι : Type*} [Fintype ι]
    (A : ι → X →L[ℂ] Y) (hA : ∀ i, A i ∈ s)
    (f : ι → S → X) (hf : ∀ i, AEStronglyMeasurable (f i) σ) :
    eLpNorm (fun z : S × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • A i (f i z.1))
      (ENNReal.ofReal p) (σ.prod (Measure.pi fun _ ↦ ν)) ≤
      C * eLpNorm (fun z : S × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) • f i z.1)
        (ENNReal.ofReal p) (σ.prod (Measure.pi fun _ ↦ ν)) := by
  have hleft := aestronglyMeasurable_sum_circle_smul (ν := ν) (fun i z ↦ A i (f i z))
    (fun i ↦ (A i).continuous.comp_aestronglyMeasurable (hf i))
  have hright := aestronglyMeasurable_sum_circle_smul (ν := ν) f hf
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hleft,
    eLpNorm_prod_eq_eLpNorm_eLpNorm hright, ← eLpNorm_const_mul_ennreal hright.eLpNorm_prod_right]
  exact eLpNorm_mono_eNorm_ae hleft.eLpNorm_prod_right
    (.of_forall fun x ↦ by simpa only [eNorm_eq_self] using h.eLpNorm_sum_le A hA (fun i ↦ f i x))

section Family

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Separating the first coordinate in a randomized family costs at most its own
spatial seminorm. The moment and spatial exponents may differ. -/
theorem eLpNorm_steinhausMoment_le_add {p : ℝ} (hp : 1 ≤ p) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {n : ℕ} {g : Fin (n + 1) → α → X} (hg : ∀ i, AEStronglyMeasurable (g i) μ) :
    eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) r μ ≤ eLpNorm (g 0) r μ +
      eLpNorm (fun x ↦ steinhausMoment p (fun i : Fin n ↦ g i.succ x)) r μ := by
  have hm : AEStronglyMeasurable (fun x i ↦ g i x) μ := .of_eval hg
  rw [← eLpNorm_norm _ (hg 0)]
  refine le_trans (eLpNorm_mono_real
    ((continuous_steinhausMoment hp _).comp_aestronglyMeasurable hm) ?_) (eLpNorm_add_le hr)
  intro x
  have he : (fun i ↦ g i x) = Pi.single 0 (g 0 x) +
      Fin.cons 0 (fun i : Fin n ↦ g i.succ x) := by
    funext i
    cases i using Fin.cases <;> simp
  simp only [Pi.add_apply, Real.norm_of_nonneg (steinhausMoment_nonneg _)]
  rw [he]
  simpa only [steinhausMoment_single (zero_lt_one.trans_le hp), steinhausMoment_fin_cons_zero]
    using steinhausMoment_add_le hp (Pi.single (0 : Fin (n + 1)) (g 0 x))
      (Fin.cons 0 (fun i : Fin n ↦ g i.succ x))

/-- Restricting a finite family along an embedding decreases the spatial seminorm of
its Steinhaus moment. Only the selected coordinates need to be almost everywhere
strongly measurable, and the spatial exponent is arbitrary. -/
theorem eLpNorm_steinhausMoment_comp_embedding_le {p : ℝ} (hp : 1 ≤ p)
    {m n : ℕ} {g : Fin n → α → X} (e : Fin m ↪ Fin n)
    (hg : ∀ i, AEStronglyMeasurable (g (e i)) μ) (r : ℝ≥0∞) :
    eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g (e i) x)) r μ ≤
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) r μ := by
  have hm : AEStronglyMeasurable (fun x i ↦ g (e i) x) μ := .of_eval hg
  refine eLpNorm_mono_real ((continuous_steinhausMoment hp m).comp_aestronglyMeasurable hm)
    fun x ↦ ?_
  rw [Real.norm_of_nonneg (steinhausMoment_nonneg _)]
  exact steinhausMoment_comp_embedding_le hp (fun i ↦ g i x) e

/-- For `p ≥ 1`, the `Lʳ` norm of an almost everywhere strongly measurable member of a finite
family of functions is at most the `Lʳ` norm of the pointwise Steinhaus `p`-th moment of the
family. -/
theorem eLpNorm_le_eLpNorm_steinhausMoment {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {g : Fin n → α → X}
    {j : Fin n} (hg : AEStronglyMeasurable (g j) μ) (r : ℝ≥0∞) :
    eLpNorm (g j) r μ ≤ eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) r μ :=
  eLpNorm_mono_real hg fun x ↦ norm_le_steinhausMoment hp (fun i ↦ g i x) j

/-- If, for some `p ≥ 1`, the pointwise Steinhaus `p`-th moment of a finite family of functions
has finite `Lʳ` norm, `r ≠ 0`, then every almost everywhere strongly measurable member of the
family is in `Lʳ`. -/
theorem memLp_of_eLpNorm_steinhausMoment_lt_top {p : ℝ} (hp : 1 ≤ p) {r : ℝ≥0∞} (hr : r ≠ 0)
    {n : ℕ} {g : Fin n → α → X} {j : Fin n} (hg : AEStronglyMeasurable (g j) μ)
    (hfin : eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) r μ < ∞) :
    MemLp (g j) r μ :=
  (memLp_iff_eLpNorm_of_ne_zero hr).2 <|
    (eLpNorm_le_eLpNorm_steinhausMoment hp hg r).trans_lt hfin

end Family

end TauCeti
