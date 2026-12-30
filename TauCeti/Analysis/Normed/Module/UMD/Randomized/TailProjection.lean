/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic
public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.Probability.Martingale.Transform.OperatorField.Basic
public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.RandomSums.RademacherSpan
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Normed.Operator.RBounded.ConditionalExpectation
import TauCeti.Data.Int.Interval
import TauCeti.Probability.Martingale.OnCover.OperatorField
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Probability.Martingale.Transform.Boundedness
import TauCeti.Probability.Martingale.Transform.Maximal.WeakOne.TwoSided

/-!
# Stein's inequality as a martingale transform on the Rademacher span

Give each coordinate of a finite Rademacher sum a time `τ i`. The tail projection at time
`j` keeps exactly the coordinates with `j ≤ τ i`. Using these projections on the jumps of
a martingale and the identity on its initial value stops each coordinate at its own time.
The terminal estimate is Stein's inequality for arbitrarily ordered times, with the upper randomized
bound of the fibre and no loss in the constant.

The maximal estimates below vary the exponent on the base space while keeping the moment
of the Rademacher sum fixed. The maximum is over times of the transform, taken after the
Rademacher norm. Only the upper randomized estimate at the fixed moment is needed.
The filtration need only be σ-finite at the initial time. The input may vary outside
the test window.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 3.5.4 and 4.2.23–4.2.24, pp. 298–300.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {ι Ω E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

variable {h₀ : eLpNorm id q Probability.rademacherMeasure ≠ 0}

/-- The transform by tail projections stops each coefficient of the input path at its
assigned time, clamped to the test window. This identity holds for arbitrary paths and
arbitrary assignments, including repeated times. -/
theorem martingaleTransform_rademacherTailProjection (τ : ι → ℤ) (a b : ℤ)
    (f : ℤ → Ω → ι → E) (ω : Ω) :
    martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
      (fun j _ ↦ rademacherTailProjection q E τ j) a
      (fun k u ↦ finiteCoefficientEquiv (isUnitLaw_rademacherMeasure.memLp_id q) h₀ (f k u))
      b ω = finiteCoefficientEquiv (isUnitLaw_rademacherMeasure.memLp_id q) h₀
        (fun i ↦ f (max a (min (τ i) b)) ω i) := by
  simp only [martingaleTransform_apply, ContinuousLinearMap.id_apply, ← map_sub,
    rademacherTailProjection_apply, ← _root_.map_sum, ← map_add]
  congr 1
  funext i
  simp only [Pi.add_apply, Finset.sum_apply, Set.indicator, Set.mem_ofPred_eq, Pi.sub_apply]
  rw [sum_Ioc_ite_le_sub_sub_one (fun j ↦ f j ω i), add_sub_cancel]

variable {m : MeasurableSpace Ω} {μ : Measure Ω}

variable [CompleteSpace E]

variable {F : Filtration ℤ m} {C : ℝ≥0}
  {a b : ℤ} {f : ℤ → Ω → rademacherSpan q ι E}

/-- At the end of the window, each coordinate of the tail transform is the relative
conditional expectation of the corresponding terminal coefficient at its clamped time.
This identification needs no randomized bound on the coefficient space. -/
theorem MartingaleOnCover.isRelativeCondExp_martingaleTransform_rademacherTailProjection
    (hf : MartingaleOnCover f F μ) (hab : a ≤ b) (τ : ι → ℤ) (i : ι) :
    let h₀ := (isUnitLaw_rademacherMeasure.eLpNorm_id
      (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').trans_ne one_ne_zero
    let e := finiteCoefficientContinuousLinearEquiv (ι := ι) (X := E)
      (isUnitLaw_rademacherMeasure.memLp_id q) h₀
    IsRelativeCondExp (F.le (max a (min (τ i) b))) μ (fun ω ↦ e.symm (f b ω) i)
      (fun ω ↦ e.symm (martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
        (fun j _ ↦ rademacherTailProjection q E τ j) a f b ω) i) := by
  intro h₀ e
  let L := (ContinuousLinearMap.proj i).comp e.symm.toContinuousLinearMap
  have hi : max a (min (τ i) b) ≤ b := max_le hab (min_le_right _ _)
  have hid (ω : Ω) := martingaleTransform_rademacherTailProjection (h₀ := h₀)
    τ a b (fun k u ↦ e.symm (f k u)) ω
  simp only [e, coe_finiteCoefficientContinuousLinearEquiv_symm,
    LinearEquiv.apply_symm_apply] at hid
  simpa only [hid, LinearEquiv.symm_apply_apply, L, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, e,
    coe_finiteCoefficientContinuousLinearEquiv_symm] using
    (hf.continuousLinearMap_comp L).isRelativeCondExp hi

namespace UMD

/-- **Stein's inequality on the finite Rademacher span.** The transform retaining at step
`j` the coordinates with time at least `j` has the upper randomized bound of the fibre.
The initial value is included. Only the conditioning level at the start of the window
needs to be σ-finite. -/
theorem RandomBound.eLpNorm_martingaleTransform_rademacherTailProjection_le
    [SigmaFinite (μ.trim (F.le a))] (hC : RandomBound E true q C) (hq : q ≠ ∞)
    (τ : ι → ℤ) (hf : MartingaleOnCover f F μ) (hab : a ≤ b) (hfb : MemLp (f b) q μ) :
    eLpNorm (martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
      (fun j _ ↦ rademacherTailProjection q E τ j) a f b) q μ ≤ C * eLpNorm (f b) q μ := by
  have h₀ := (isUnitLaw_rademacherMeasure.eLpNorm_id
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').trans_ne one_ne_zero
  let e := finiteCoefficientContinuousLinearEquiv (ι := ι) (X := E)
    (isUnitLaw_rademacherMeasure.memLp_id q) h₀
  let L (i : ι) := (ContinuousLinearMap.proj i).comp e.symm.toContinuousLinearMap
  have hx (i : ι) : MemLp (fun ω ↦ L i (f b ω)) q μ := (L i).comp_memLp' hfb
  let x (i : ι) := (hx i).toLp _
  -- Freeze the filtration below the initial time so all its levels are σ-finite.
  let t (i : ι) := min (τ i) b
  have ht : Monotone (fun k : ℤ ↦ max a k) := monotone_const.max monotone_id
  have := Filtration.sigmaFiniteFiltration_comp_of_le (μ := μ) (ℱ := F) (n := a) ht
    (fun _ ↦ le_max_left _ _)
  let G := F.comp ht
  let y (i : ι) := relativeCondExpLpCLM ℝ q (G.le (t i)) (x i)
  let T := martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
    (fun j _ ↦ rademacherTailProjection q E τ j) a f b
  have hy (i : ι) : y i =ᵐ[μ] fun ω ↦ L i (T ω) := by
    apply relativeCondExpLpCLM_ae_eq
    have hG : G (t i) = F (max a (t i)) := F.comp_apply ht _
    convert (hf.isRelativeCondExp_martingaleTransform_rademacherTailProjection
      hab τ i).congr_left (hx i).coeFn_toLp.symm using 1
    simp [L, e, T]
  have h : lawNorm Probability.rademacherMeasure q y ≤
      C * lawNorm Probability.rademacherMeasure q x := by
    let σ := (Fintype.equivFin ι).symm
    rw [← lawNorm_comp_equiv σ y, ← lawNorm_comp_equiv σ x]
    exact hC.lawNorm_relativeCondExpLpCLM_le (F := G) hq (t ∘ σ) (x ∘ σ)
  -- Transfer the random-sum estimate back to the span by synthesis and Fubini.
  have he (u : rademacherSpan q ι E) :
      finiteCoefficientEquiv (isUnitLaw_rademacherMeasure.memLp_id q) h₀
        (fun i ↦ L i u) = u := by
    simp [e, L]
  have hm := stronglyMeasurable_martingaleTransform (ℱ := F) (f := f)
    (z := fun _ ↦ ContinuousLinearMap.id ℝ _)
    (v := fun j _ ↦ rademacherTailProjection q E τ j)
    (fun j _ ↦ hf.stronglyAdapted j) hab (fun _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ stronglyMeasurable_const)
  rw [← eLpNorm_eNorm _ (hm.mono (F.le b)).aestronglyMeasurable,
    ← eLpNorm_eNorm _ hfb.aestronglyMeasurable]
  rw [lawNorm_Lp_eq_eLpNorm_lawNorm hq, lawNorm_Lp_eq_eLpNorm_lawNorm hq] at h
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (h.trans_eq (congrArg ((C : ℝ≥0∞) * ·)
    (eLpNorm_congr_ae ?_)))
  · filter_upwards [ae_all_iff.2 hy] with ω hω
    rw [← eNorm_finiteCoefficientEquiv (isUnitLaw_rademacherMeasure.memLp_id q) h₀]
    simp only [hω, he, T]
  · filter_upwards [ae_all_iff.2 fun i ↦ (hx i).coeFn_toLp] with ω hω
    rw [← eNorm_finiteCoefficientEquiv (isUnitLaw_rademacherMeasure.memLp_id q) h₀]
    simp only [x, hω, he]

private theorem RandomBound.tailProjection_weak_hardy [SigmaFinite (μ.trim (F.le a))]
    (hC : RandomBound E true q C) (hq : q ≠ ∞) (τ : ι → ℤ)
    (hf : MartingaleOnCover f F μ) (hab : a ≤ b) (hfb : MemLp (f b) q μ) :
    eLorentzNorm (martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
      (fun j _ ↦ rademacherTailProjection q E τ j) a f b) q ∞ μ ≤
      C * eLpNorm (runningMax f b) q μ :=
  eLorentzNorm_top_le_eLpNorm.trans
    ((hC.eLpNorm_martingaleTransform_rademacherTailProjection_le hq τ hf hab hfb).trans
      (mul_le_mul_right (eLpNorm_le_eLpNorm_runningMax (f := f) le_rfl
        hfb.aestronglyMeasurable) _))

variable [SigmaFinite (μ.trim (F.le a))]

omit [CompleteSpace E] in
/-- Clamping the input and filtration gives the constant tails required by extrapolation
and preserves both maxima tested on the window. -/
private theorem exists_tailProjection_window (τ : ι → ℤ) (hf : MartingaleOnCover f F μ)
    (hab : a ≤ b) :
    ∃ (G : Filtration ℤ m) (g : ℤ → Ω → rademacherSpan q ι E),
      SigmaFiniteFiltration μ G ∧ MartingaleOnCover g G μ ∧
      (∀ j ≤ a, g j =ᵐ[μ] g a) ∧ (∀ j, b ≤ j → g j =ᵐ[μ] g b) ∧ g b = f b ∧
      (fun ω ↦ ⨆ j ∈ Icc a b, ‖g j ω‖ₑ) = (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) ∧
      (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
        (fun k _ ↦ rademacherTailProjection q E τ k) a g j ω‖ₑ) =
      (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
        (fun k _ ↦ rademacherTailProjection q E τ k) a f j ω‖ₑ) := by
  let t (j : ℤ) := max a (min j b)
  have ht : Monotone t := monotone_const.max (monotone_id.min monotone_const)
  have he (j : ℤ) (hj : j ∈ Icc a b) : t j = j := by
    obtain ⟨hl, hr⟩ := mem_Icc.1 hj
    exact (congrArg (max a) (min_eq_left hr)).trans (max_eq_right hl)
  refine ⟨F.comp ht, fun j ↦ f (t j),
    Filtration.sigmaFiniteFiltration_comp_of_le (n := a) ht (fun _ ↦ le_max_left _ _),
    hf.comp ht, ?_, ?_, congrArg f (he b (right_mem_Icc.2 hab)), ?_, ?_⟩
  · intro j hj
    exact .of_eq (congrArg f (by unfold t; omega))
  · intro j hj
    exact .of_eq (congrArg f (by unfold t; omega))
  · exact funext fun ω ↦ biSup_congr fun j hj ↦ by simp only [he j hj]
  · funext ω
    refine biSup_congr fun j hj ↦ ?_
    rw [martingaleTransform_apply, martingaleTransform_apply, he a (left_mem_Icc.2 hab)]
    congr 2
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := Ioc_subset_Ioc_right (mem_Icc.1 hj).2 hk
    rw [he k (Ioc_subset_Icc_self hk'), he (k - 1) (sub_one_mem_Icc_of_mem_Ioc hk')]

/-- The maximal tail transform on the Lᵠ Rademacher span satisfies a strong Hardy estimate
at every finite outer exponent at least one, including the Hardy space endpoint. -/
theorem RandomBound.eLpNorm_iSup_rademacherTailProjection_le_iSup
    (hC : RandomBound E true q C) (hq : q ≠ ∞) (τ : ι → ℤ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hf : MartingaleOnCover f F μ) (hab : a ≤ b)
    (hfb : MemLp (f b) p μ) :
    eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
      (fun k _ ↦ rademacherTailProjection q E τ k) a f j ω‖ₑ) p μ ≤
      ENNReal.ofReal (113 * p.toReal * (1 + p.toReal / q.toReal)) * C *
        eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ := by
  obtain ⟨G, g, hG, hg, ha, hb, hgb, hmax, hT⟩ := exists_tailProjection_window τ hf hab
  rw [← hT, ← hmax]
  exact hg.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy
    (z := fun _ ↦ ContinuousLinearMap.id ℝ _) (K := C)
    (v := fun j _ ↦ rademacherTailProjection q E τ j) Fact.out hq hp hp_top
    (fun _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ h _ hg _ _ hgq ↦ hC.tailProjection_weak_hardy hq τ hg h hgq)
    hab ha hb (hgb.symm ▸ hfb)

/-- The maximal tail transform on the Lᵠ Rademacher span is bounded at every interior
outer exponent, uniformly in the number of signs and the choice of times. -/
theorem RandomBound.eLpNorm_iSup_rademacherTailProjection_le
    (hC : RandomBound E true q C) (hq : q ≠ ∞) (τ : ι → ℤ) {p : ℝ} (hp : 1 < p)
    (hf : MartingaleOnCover f F μ) (hab : a ≤ b)
    (hfb : MemLp (f b) (.ofReal p) μ) :
    eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
      (fun k _ ↦ rademacherTailProjection q E τ k) a f j ω‖ₑ) (.ofReal p) μ ≤
      ENNReal.ofReal (113 * p * (1 + p / q.toReal) * (p / (p - 1))) * C *
        eLpNorm (f b) (.ofReal p) μ := by
  obtain ⟨G, g, hG, hg, ha, hb, hgb, -, hT⟩ := exists_tailProjection_window τ hf hab
  rw [← hT, ← hgb]
  exact hg.eLpNorm_iSup_eNorm_martingaleTransform_le_eLpNorm_terminal_of_weak_hardy
    (z := fun _ ↦ ContinuousLinearMap.id ℝ _) (K := C)
    (v := fun j _ ↦ rademacherTailProjection q E τ j)
    Fact.out hq hp (fun _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ h _ hg _ _ hgq ↦ hC.tailProjection_weak_hardy hq τ hg h hgq)
    hab ha hb (hgb.symm ▸ hfb)

/-- The maximal tail transform on the Lᵠ Rademacher span is of weak type `(1, 1)`
for integrable terminal values. -/
theorem RandomBound.eLorentzNorm_iSup_rademacherTailProjection_le
    (hC : RandomBound E true q C) (hq : q ≠ ∞) (τ : ι → ℤ)
    (hf : MartingaleOnCover f F μ) (hab : a ≤ b)
    (hfb : Integrable (f b) μ) :
    eLorentzNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform (fun _ ↦ ContinuousLinearMap.id ℝ _)
      (fun k _ ↦ rademacherTailProjection q E τ k) a f j ω‖ₑ) 1 ∞ μ ≤
      (if q = 1 then 48 else 1632) * C * eLpNorm (f b) 1 μ := by
  obtain ⟨G, g, hG, hg, ha, -, hgb, -, hT⟩ := exists_tailProjection_window τ hf hab
  rw [iSup_le_eNorm_martingaleTransform_eq_iSup_Icc hab, ← hT,
    ← iSup_le_eNorm_martingaleTransform_eq_iSup_Icc hab, ← hgb]
  have he := ENNReal.ofReal_toReal hq
  have h := hg.eLorentzNorm_iSup_transform_le (z := fun _ ↦ ContinuousLinearMap.id ℝ _)
    (v := fun j _ ↦ rademacherTailProjection q E τ j) hab ha (hgb.symm ▸ hfb)
    (fun _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (q := q.toReal) (by simpa using ENNReal.toReal_mono hq (Fact.out : 1 ≤ q)) (K := C)
    (fun c d h g hg _ _ hgq ↦ by
      rw [he] at hgq ⊢
      rw [← funext (martingaleTransform_apply (fun _ ↦ ContinuousLinearMap.id ℝ _)
        (fun j _ ↦ rademacherTailProjection q E τ j) c g d)]
      exact eLorentzNorm_top_le_eLpNorm.trans
        (hC.eLpNorm_martingaleTransform_rademacherTailProjection_le hq τ hg h hgq))
  simpa only [martingaleTransform_apply, ENNReal.toReal_eq_one_iff] using h

end UMD

end TauCeti
