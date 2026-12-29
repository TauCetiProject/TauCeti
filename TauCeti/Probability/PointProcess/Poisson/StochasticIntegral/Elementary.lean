/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.PointProcess.Poisson.Filtered
public import TauCeti.Probability.Process.Predictable.ElementaryField
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.Probability.PointProcess.Poisson.Covariance
import TauCeti.Probability.PointProcess.Poisson.Intensity

/-!
# Compensated integrals of elementary fields against a Poisson random measure

Let `N` be a Poisson random measure on `ℝ≥0 × E` of intensity `ds ⊗ ν` relative to a filtration `ℱ`.
The compensated sum of a random field `g` is the process
`t ↦ ∫_{(0, t] × E} g dN - ∫_{(0, t] × E} g ds dν`. For the elementary field
`1_{(r, r']}(s) a(ω) 1_A(y)` it is `a (N((r, r' ∧ t] × A) - (r' ∧ t - r) ν(A))`.

For an elementary field this process is almost surely càdlàg, is a martingale up to
indistinguishability, and satisfies the isometry
`E[(∫_{(0, T] × E} g d(N - ds ⊗ ν))²] = E ∫_{(0, T] × E} g² ds dν`. Both the martingale property
and the isometry follow from the independence of the points after a time `u` from `ℱ u`: on
sets after `u`, the centred counts have mean zero, and the covariance of two of them is the
intensity of the intersection. The isometry is what extends the integral to predictable fields of
finite mean energy.

The compensated sum is defined by Bochner integrals, so it is additive in the field only almost
surely: on the null event where `N` has infinitely many points in a set of finite intensity, the
integrals may take the default value `0`.

## Main definitions

* `TauCeti.Probability.compensatedSum N ν g`: the process
  `t ↦ ∫_{(0, t] × E} g dN - ∫_{(0, t] × E} g ds dν`.

## Main results

* `TauCeti.Probability.compensatedSum_step`: the compensated sum of `1_{(r, r']}(s) a(ω) 1_A(y)`.
* `IsPoissonRandomMeasure.ae_isCadlag_compensatedSum`: the paths are almost surely càdlàg.
* `IsFilteredPoissonRandomMeasure.exists_martingale_indist_compensatedSum`: the compensated sum of
  an elementary field is indistinguishable from a martingale.
* `IsFilteredPoissonRandomMeasure.integral_compensatedSum_mul_compensatedSum`: the isometry for
  elementary fields, in polarized form, and
  `IsFilteredPoissonRandomMeasure.eLpNorm_compensatedSum`, as an equality of `L²` norms.

## References

* J. Poisat, *Lecture notes on jump processes*, §5.1.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} {f g h : ℝ≥0 → E → Ω → ℝ}

/-- The **compensated sum** of the random field `g` over the points of `N`: the process
`t ↦ ∫_{(0, t] × E} g dN - ∫_{(0, t] × E} g ds dν`. -/
noncomputable def compensatedSum (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E)
    (g : ℝ≥0 → E → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ z in Ioc 0 t ×ˢ univ, g z.1 z.2 ω ∂N ω -
    ∫ z in Ioc 0 t ×ˢ univ, g z.1 z.2 ω ∂nnvolume.prod ν

/-- The defining formula of the compensated sum. -/
theorem compensatedSum_def (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    compensatedSum N ν g t ω = ∫ z in Ioc 0 t ×ˢ univ, g z.1 z.2 ω ∂N ω -
      ∫ z in Ioc 0 t ×ˢ univ, g z.1 z.2 ω ∂nnvolume.prod ν :=
  (rfl)

/-- The compensated sum of the zero field is zero. -/
@[simp]
theorem compensatedSum_zero (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) :
    compensatedSum N ν 0 = 0 := by
  ext t ω
  simp [compensatedSum_def]

/-- Compensated sums start at zero. -/
@[simp]
theorem compensatedSum_apply_zero (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E)
    (g : ℝ≥0 → E → Ω → ℝ) : compensatedSum N ν g 0 = 0 := by
  ext ω
  simp [compensatedSum_def]

/-- Constant factors come out of the compensated sum. -/
theorem compensatedSum_const_smul (N : Ω → Measure (ℝ≥0 × E)) (ν : Measure E) (c : ℝ)
    (g : ℝ≥0 → E → Ω → ℝ) : compensatedSum N ν (c • g) = c • compensatedSum N ν g := by
  ext t ω
  simp [compensatedSum_def, integral_const_mul, mul_sub]

/-- At a sample point at which both fields are integrable on `(0, t] × E` for `N` and for its
intensity, the compensated sum is additive. -/
theorem compensatedSum_add_apply {t : ℝ≥0} {ω : Ω}
    (hf : IntegrableOn (fun z ↦ f z.1 z.2 ω) (Ioc 0 t ×ˢ univ) (N ω))
    (hf' : IntegrableOn (fun z ↦ f z.1 z.2 ω) (Ioc 0 t ×ˢ univ) (nnvolume.prod ν))
    (hg : IntegrableOn (fun z ↦ g z.1 z.2 ω) (Ioc 0 t ×ˢ univ) (N ω))
    (hg' : IntegrableOn (fun z ↦ g z.1 z.2 ω) (Ioc 0 t ×ˢ univ) (nnvolume.prod ν)) :
    compensatedSum N ν (f + g) t ω = compensatedSum N ν f t ω + compensatedSum N ν g t ω := by
  simp only [compensatedSum_def, Pi.add_apply]
  rw [integral_add hf hg, integral_add hf' hg']
  ring

/-- The integral of the field `1_{(r, r']}(s) a(ω) 1_A(y)` over `(0, t] × E`. -/
private theorem setIntegral_step (μ : Measure (ℝ≥0 × E)) (r r' t : ℝ≥0) (c : ℝ) {A : Set E}
    (hA : MeasurableSet A) :
    ∫ z in Ioc 0 t ×ˢ univ, (Ioc r r').indicator 1 z.1 * c * A.indicator 1 z.2 ∂μ =
      c * μ.real (Ioc r (min r' t) ×ˢ A) := by
  have hS : Ioc r r' ×ˢ A ∩ Ioc 0 t ×ˢ univ = Ioc r (min r' t) ×ˢ A := by
    ext z
    simp only [mem_inter_iff, mem_prod, mem_Ioc, mem_univ, and_true, le_min_iff]
    exact ⟨fun h ↦ ⟨⟨h.1.1.1, h.1.1.2, h.2.2⟩, h.1.2⟩,
      fun h ↦ ⟨⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, zero_le.trans_lt h.1.1, h.1.2.2⟩⟩
  have hf : (fun z : ℝ≥0 × E ↦ (Ioc r r').indicator 1 z.1 * c * A.indicator 1 z.2) =
      fun z ↦ c * (Ioc r r' ×ˢ A).indicator 1 z := by
    ext z
    by_cases h₁ : z.1 ∈ Ioc r r' <;> by_cases h₂ : z.2 ∈ A <;> simp [h₁, h₂, -mem_Ioc]
  rw [hf, integral_const_mul, integral_indicator_one (measurableSet_Ioc.prod hA),
    measureReal_restrict_apply (measurableSet_Ioc.prod hA), hS]

/-- The intensity of a window. -/
private theorem measureReal_nnvolume_prod_Ioc [SFinite ν] (v w : ℝ≥0) (A : Set E) :
    (nnvolume.prod ν).real (Ioc v w ×ˢ A) = (w - v : ℝ≥0) * ν.real A := by
  rw [measureReal_def, measureReal_def, Measure.nnvolume_prod_Ioc, ENNReal.toReal_mul,
    ENNReal.coe_toReal]

/-- The intensity of a window over a set of finite measure is finite. -/
private theorem nnvolume_prod_Ioc_ne_top [SFinite ν] (v w : ℝ≥0) {A : Set E} (hνA : ν A ≠ ∞) :
    nnvolume.prod ν (Ioc v w ×ˢ A) ≠ ∞ := by
  rw [Measure.nnvolume_prod_Ioc]
  finiteness

/-- The compensated sum of the field `1_{(r, r']}(s) a(ω) 1_A(y)` is
`a (N((r, r' ∧ t] × A) - (r' ∧ t - r) ν(A))`. -/
theorem compensatedSum_step [SFinite ν] (N : Ω → Measure (ℝ≥0 × E)) (r r' : ℝ≥0) (a : Ω → ℝ)
    {A : Set E} (hA : MeasurableSet A) (t : ℝ≥0) (ω : Ω) :
    compensatedSum N ν (fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y) t ω =
      a ω * ((N ω).real (Ioc r (min r' t) ×ˢ A) - (min r' t - r : ℝ≥0) * ν.real A) := by
  rw [compensatedSum_def, setIntegral_step _ _ _ _ _ hA, setIntegral_step _ _ _ _ _ hA, ← mul_sub,
    measureReal_nnvolume_prod_Ioc]

/-! ### Integrability and paths -/

namespace IsPoissonRandomMeasure

/-- Almost surely the section of an elementary field is integrable for the Poisson random
measure. -/
theorem ae_integrable_section [SFinite ν] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hg : g ∈ elementaryField ℱ ν) :
    ∀ᵐ ω ∂P, Integrable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) (N ω) := by
  induction hg using elementaryField.induction_on with
  | step r r' _ a _ _ A hA hνA =>
    have hint : Integrable ((Ioc r r' ×ˢ A).indicator (1 : ℝ≥0 × E → ℝ)) (nnvolume.prod ν) :=
      (integrable_indicator_iff (measurableSet_Ioc.prod hA)).2
        (integrableOn_const (nnvolume_prod_Ioc_ne_top r r' hνA))
    filter_upwards [hN.ae_integrable hint] with ω hω
    refine (hω.const_mul (a ω)).congr (.of_forall fun z ↦ ?_)
    by_cases h₁ : z.1 ∈ Ioc r r' <;> by_cases h₂ : z.2 ∈ A <;> simp [h₁, h₂, -mem_Ioc]
  | zero => exact .of_forall fun ω ↦ integrable_zero _ _ _
  | add f g _ _ hf hg => exact hf.mp (hg.mono fun ω h h' ↦ h'.add h)
  | smul c f _ hf => exact hf.mono fun ω h ↦ h.const_mul c

/-- Almost surely the compensated sum is additive on elementary fields, at all times. -/
theorem ae_forall_compensatedSum_add [SFinite ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hf : f ∈ elementaryField ℱ ν)
    (hg : g ∈ elementaryField ℱ ν) :
    ∀ᵐ ω ∂P, ∀ t, compensatedSum N ν (f + g) t ω =
      compensatedSum N ν f t ω + compensatedSum N ν g t ω := by
  filter_upwards [hN.ae_integrable_section hf, hN.ae_integrable_section hg] with ω hfω hgω t
  exact compensatedSum_add_apply hfω.integrableOn
    (elementaryField.integrable_section hf ω).integrableOn hgω.integrableOn
    (elementaryField.integrable_section hg ω).integrableOn

/-- Almost surely the compensated sum of a difference of elementary fields is the difference of the
compensated sums, at all times. -/
theorem ae_forall_compensatedSum_sub [SFinite ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hf : f ∈ elementaryField ℱ ν)
    (hg : g ∈ elementaryField ℱ ν) :
    ∀ᵐ ω ∂P, ∀ t, compensatedSum N ν (f - g) t ω =
      compensatedSum N ν f t ω - compensatedSum N ν g t ω := by
  filter_upwards [hN.ae_forall_compensatedSum_add (sub_mem hf hg) hg] with ω hω t
  rw [eq_sub_iff_add_eq, ← hω t, sub_add_cancel]

/-- Almost every path of the compensated sum of an elementary field is càdlàg. -/
theorem ae_isCadlag_compensatedSum [SFinite ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (hg : g ∈ elementaryField ℱ ν) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ compensatedSum N ν g t ω := by
  filter_upwards [hN.ae_integrable_section hg] with ω hω
  simp only [compensatedSum_def]
  exact (isCadlag_setIntegral_Ioc_prod .univ fun _ ↦ hω.integrableOn).sub
    (isCadlag_setIntegral_Ioc_prod .univ fun _ ↦
      (elementaryField.integrable_section hg ω).integrableOn)

end IsPoissonRandomMeasure

/-! ### Centred counts after a time -/

namespace IsFilteredPoissonRandomMeasure

variable {u : ℝ≥0} {c : Ω → ℝ} {D D' : Set (ℝ≥0 × E)}

/-- The centred count of a set after the time `u` has mean zero, also after multiplication by a
random variable known at the time `u`. -/
private theorem integral_mul_real_sub (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hc : Measurable[ℱ u] c) (hD : MeasurableSet D) (hDfin : nnvolume.prod ν D ≠ ∞)
    (hDu : D ⊆ Ioi u ×ˢ univ) :
    ∫ ω, c ω * ((N ω).real D - (nnvolume.prod ν).real D) ∂P = 0 := by
  have := hN.isProbabilityMeasure
  have hφ : Measurable fun μ : Measure (ℝ≥0 × E) ↦ μ.real D - (nnvolume.prod ν).real D :=
    (Measure.measurable_coe hD).ennreal_toReal.sub_const _
  have hind := hN.indepFun_comp_restrict_Ioi hc hφ
  simp only [measureReal_restrict_apply hD, inter_eq_left.2 hDu] at hind
  rw [hind.integral_fun_mul_eq_mul_integral (hc.mono (ℱ.le u) le_rfl).aestronglyMeasurable
    (hφ.comp hN.measurable).aestronglyMeasurable,
    integral_sub (hN.isPoissonRandomMeasure.memLp_two_measureReal hD hDfin
      |>.integrable one_le_two) (integrable_const _),
    hN.isPoissonRandomMeasure.integral_measureReal hD hDfin]
  simp

/-- The centred counts of two sets after the time `u` have the intensity of their intersection as
covariance, also after multiplication by a random variable known at the time `u`. -/
private theorem integral_mul_real_sub_mul_real_sub_of_subset
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hc : Measurable[ℱ u] c) (hD : MeasurableSet D) (hDfin : nnvolume.prod ν D ≠ ∞)
    (hDu : D ⊆ Ioi u ×ˢ univ) (hD' : MeasurableSet D') (hDfin' : nnvolume.prod ν D' ≠ ∞)
    (hDu' : D' ⊆ Ioi u ×ˢ univ) :
    ∫ ω, c ω * (((N ω).real D - (nnvolume.prod ν).real D) *
      ((N ω).real D' - (nnvolume.prod ν).real D')) ∂P =
      (∫ ω, c ω ∂P) * (nnvolume.prod ν).real (D ∩ D') := by
  have := hN.isProbabilityMeasure
  have hφ : Measurable fun μ : Measure (ℝ≥0 × E) ↦ (μ.real D - (nnvolume.prod ν).real D) *
      (μ.real D' - (nnvolume.prod ν).real D') :=
    ((Measure.measurable_coe hD).ennreal_toReal.sub_const _).mul
      ((Measure.measurable_coe hD').ennreal_toReal.sub_const _)
  have hind := hN.indepFun_comp_restrict_Ioi hc hφ
  simp only [measureReal_restrict_apply hD, measureReal_restrict_apply hD', inter_eq_left.2 hDu,
    inter_eq_left.2 hDu'] at hind
  have hcov := hN.isPoissonRandomMeasure.covariance_measureReal hD hDfin hD' hDfin'
  rw [covariance, hN.isPoissonRandomMeasure.integral_measureReal hD hDfin,
    hN.isPoissonRandomMeasure.integral_measureReal hD' hDfin'] at hcov
  rw [hind.integral_fun_mul_eq_mul_integral (hc.mono (ℱ.le u) le_rfl).aestronglyMeasurable
    (hφ.comp hN.measurable).aestronglyMeasurable, hcov]

/-- The centred counts of two sets of which one lies after the time `u` have the intensity of the
intersection as covariance, also after multiplication by a bounded random variable known at the time
`u`. -/
private theorem integral_mul_real_sub_mul_real_sub (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hc : Measurable[ℱ u] c) {C : ℝ} (hC : ∀ ω, |c ω| ≤ C) (hD : MeasurableSet D)
    (hDfin : nnvolume.prod ν D ≠ ∞) (hD' : MeasurableSet D') (hDfin' : nnvolume.prod ν D' ≠ ∞)
    (hDu' : D' ⊆ Ioi u ×ˢ univ) :
    ∫ ω, c ω * (((N ω).real D - (nnvolume.prod ν).real D) *
      ((N ω).real D' - (nnvolume.prod ν).real D')) ∂P =
      (∫ ω, c ω ∂P) * (nnvolume.prod ν).real (D ∩ D') := by
  have := hN.isProbabilityMeasure
  set S : Set (ℝ≥0 × E) := Ioi u ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Ioi.prod .univ
  -- split `D` into the part up to `u`, which is known at `u`, and the part after `u`
  have h₁ := measure_ne_top_of_subset (sdiff_subset (s := D) (t := S)) hDfin
  have h₂ := measure_ne_top_of_subset (inter_subset_left (s := D) (t := S)) hDfin
  have hL {B : Set (ℝ≥0 × E)} (hB : MeasurableSet B) (hBfin : nnvolume.prod ν B ≠ ∞) :
      MemLp (fun ω ↦ (N ω).real B - (nnvolume.prod ν).real B) 2 P :=
    (hN.isPoissonRandomMeasure.memLp_two_measureReal hB hBfin).sub (memLp_const _)
  have hcm := (hc.mono (ℱ.le u) le_rfl).aestronglyMeasurable (μ := P)
  have hint {B : Set (ℝ≥0 × E)} (hB : MeasurableSet B) (hBfin : nnvolume.prod ν B ≠ ∞) :
      Integrable (fun ω ↦ c ω * (((N ω).real B - (nnvolume.prod ν).real B) *
        ((N ω).real D' - (nnvolume.prod ν).real D'))) P :=
    ((hL hB hBfin).integrable_mul (hL hD' hDfin')).bdd_mul hcm (.of_forall hC)
  have hsplit : ∀ᵐ ω ∂P, c ω * (((N ω).real D - (nnvolume.prod ν).real D) *
      ((N ω).real D' - (nnvolume.prod ν).real D')) =
      c ω * (((N ω).real (D \ S) - (nnvolume.prod ν).real (D \ S)) *
        ((N ω).real D' - (nnvolume.prod ν).real D')) +
      c ω * (((N ω).real (D ∩ S) - (nnvolume.prod ν).real (D ∩ S)) *
        ((N ω).real D' - (nnvolume.prod ν).real D')) := by
    filter_upwards [hN.isPoissonRandomMeasure.ae_lt_top hD hDfin.lt_top] with ω hω
    rw [← measureReal_sdiff_add_inter (μ := N ω) hS hω.ne,
      ← measureReal_sdiff_add_inter (μ := nnvolume.prod ν) hS hDfin]
    ring
  have hpast : ∫ ω, c ω * (((N ω).real (D \ S) - (nnvolume.prod ν).real (D \ S)) *
      ((N ω).real D' - (nnvolume.prod ν).real D')) ∂P = 0 := by
    have hsub : D \ S ⊆ Iic u ×ˢ univ := fun z hz ↦ by simpa [S] using hz.2
    have hcD : Measurable[ℱ u] fun ω ↦ c ω * ((N ω).real (D \ S) -
        (nnvolume.prod ν).real (D \ S)) :=
      hc.mul ((hN.measurable_apply (hD.diff hS) hsub).ennreal_toReal.sub_const _)
    simpa only [mul_assoc] using hN.integral_mul_real_sub hcD hD' hDfin' hDu'
  rw [integral_congr_ae hsplit, integral_add (hint (hD.diff hS) h₁) (hint (hD.inter hS) h₂),
    hpast, zero_add, hN.integral_mul_real_sub_mul_real_sub_of_subset hc (hD.inter hS) h₂
      inter_subset_right hD' hDfin' hDu', inter_assoc, inter_eq_right.2 hDu']

/-! ### The martingale property -/

/-- The part of the window `(r, r'] × A` in the times `(s, t]` is `(max r s, min r' t] × A`. -/
private theorem measureReal_Ioc_min_prod_sub {μ : Measure (ℝ≥0 × E)} {r r' s t : ℝ≥0} (hst : s ≤ t)
    {A : Set E} (hA : MeasurableSet A) (hμ : μ (Ioc r (min r' t) ×ˢ A) ≠ ∞) :
    μ.real (Ioc r (min r' t) ×ˢ A) - μ.real (Ioc r (min r' s) ×ˢ A) =
      μ.real (Ioc (max r s) (min r' t) ×ˢ A) := by
  have hU : Ioc r (min r' t) ×ˢ A = Ioc r (min r' s) ×ˢ A ∪ Ioc (max r s) (min r' t) ×ˢ A := by
    rw [← union_prod]
    congr 1
    ext x
    simp only [mem_union, mem_Ioc, le_min_iff, max_lt_iff]
    grind
  have hd : Disjoint (Ioc r (min r' s) ×ˢ A) (Ioc (max r s) (min r' t) ×ˢ A) :=
    Disjoint.set_prod_left (Set.disjoint_left.2 fun x hx hx' ↦
      (hx.2.trans (min_le_right _ _)).not_gt ((le_max_right _ _).trans_lt hx'.1)) _ _
  rw [hU] at hμ ⊢
  rw [measureReal_union hd (measurableSet_Ioc.prod hA)
    (measure_ne_top_of_subset subset_union_left hμ)
    (measure_ne_top_of_subset subset_union_right hμ), add_sub_cancel_left]

/-- The compensated sum of the field `1_{(r, r']}(s) a(ω) 1_A(y)` is a martingale. -/
private theorem martingale_compensatedSum_step [SFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) {r r' : ℝ≥0} {a : Ω → ℝ}
    (haC : ∃ C, ∀ ω, |a ω| ≤ C) (ha : Measurable[ℱ r] a) {A : Set E} (hA : MeasurableSet A)
    (hνA : ν A ≠ ∞) :
    Martingale (compensatedSum N ν fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y)
      ℱ P := by
  have := hN.isProbabilityMeasure
  obtain ⟨C, hC⟩ := haC
  set M := compensatedSum N ν fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y
  have hfin (v w : ℝ≥0) := nnvolume_prod_Ioc_ne_top v w hνA
  have hM (t : ℝ≥0) (ω : Ω) : M t ω = a ω * ((N ω).real (Ioc r (min r' t) ×ˢ A) -
      (nnvolume.prod ν).real (Ioc r (min r' t) ×ˢ A)) := by
    rw [measureReal_nnvolume_prod_Ioc, ← compensatedSum_step N r r' a hA t ω]
  have hadapt : StronglyAdapted ℱ M := fun t ↦ by
    refine Measurable.stronglyMeasurable ?_
    rw [funext (hM t)]
    rcases le_total r t with hrt | htr
    · exact (ha.mono (ℱ.mono hrt) le_rfl).mul ((hN.measurable_apply (measurableSet_Ioc.prod hA)
        (prod_mono (fun _ hs ↦ hs.2.trans (min_le_right _ _))
          (subset_univ A))).ennreal_toReal.sub_const _)
    · simp only [Ioc_eq_empty ((min_le_right r' t).trans htr).not_gt, empty_prod,
        measureReal_empty, sub_zero, mul_zero]
      exact measurable_const
  have hint (t : ℝ≥0) : Integrable (M t) P := by
    rw [funext (hM t)]
    exact (((hN.isPoissonRandomMeasure.memLp_two_measureReal (measurableSet_Ioc.prod hA)
      (hfin _ _)).integrable one_le_two).sub (integrable_const _)).bdd_mul
      (ha.mono (ℱ.le r) le_rfl).aestronglyMeasurable (.of_forall hC)
  refine ⟨hadapt, fun {s t} hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun _ _ _ ↦ (hint s).integrableOn) (fun F hF _ ↦ ?_) (hadapt s).aestronglyMeasurable).symm⟩
  -- the increment is the centred count of a window after `max r s`, times `a`
  have hinc : ∀ᵐ ω ∂P, F.indicator (fun ω ↦ M t ω - M s ω) ω = F.indicator a ω *
      ((N ω).real (Ioc (max r s) (min r' t) ×ˢ A) -
        (nnvolume.prod ν).real (Ioc (max r s) (min r' t) ×ˢ A)) := by
    filter_upwards [hN.isPoissonRandomMeasure.ae_lt_top (measurableSet_Ioc.prod hA)
      (hfin r (min r' t)).lt_top] with ω hω
    by_cases hωF : ω ∈ F
    · simp only [indicator_of_mem hωF, hM, ← measureReal_Ioc_min_prod_sub hst hA hω.ne,
        ← measureReal_Ioc_min_prod_sub hst hA (hfin r (min r' t))]
      ring
    · simp [hωF]
  rw [eq_comm, ← sub_eq_zero, ← integral_sub (hint t).integrableOn (hint s).integrableOn,
    ← integral_indicator (ℱ.le s _ hF), integral_congr_ae hinc]
  exact hN.integral_mul_real_sub (u := max r s)
    ((ha.mono (ℱ.mono (le_max_left r s)) le_rfl).indicator (ℱ.mono (le_max_right r s) _ hF))
    (measurableSet_Ioc.prod hA) (hfin _ _)
    (prod_mono Ioc_subset_Ioi_self (subset_univ A))

/-- The compensated sum of an elementary field is indistinguishable from a martingale. -/
theorem exists_martingale_indist_compensatedSum [SFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) (hg : g ∈ elementaryField ℱ ν) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ P ∧ ∀ᵐ ω ∂P, ∀ t, M t ω = compensatedSum N ν g t ω := by
  induction hg using elementaryField.induction_on with
  | step r r' _ a haC ha A hA hνA =>
    exact ⟨_, hN.martingale_compensatedSum_step haC ha hA hνA, .of_forall fun _ _ ↦ rfl⟩
  | zero => exact ⟨0, martingale_zero _ _ _, by simp⟩
  | add f g hf hg h h' =>
    obtain ⟨M, hM, hMf⟩ := h
    obtain ⟨M', hM', hMg⟩ := h'
    refine ⟨M + M', hM.add hM', ?_⟩
    filter_upwards [hMf, hMg, hN.isPoissonRandomMeasure.ae_forall_compensatedSum_add hf hg]
      with ω h₁ h₂ h₃ t
    simp only [Pi.add_apply, h₁, h₂, h₃]
  | smul c f _ h =>
    obtain ⟨M, hM, hMf⟩ := h
    exact ⟨c • M, hM.smul c, hMf.mono fun ω hω t ↦ by
      simp only [compensatedSum_const_smul, Pi.smul_apply, hω]⟩

/-! ### The isometry -/

/-- The compensated sums of elementary fields are square integrable. -/
theorem memLp_two_compensatedSum [SFinite ν] (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hg : g ∈ elementaryField ℱ ν) (T : ℝ≥0) : MemLp (compensatedSum N ν g T) 2 P := by
  have := hN.isProbabilityMeasure
  induction hg using elementaryField.induction_on with
  | step r r' _ a haC ha A hA hνA =>
    obtain ⟨C, hC⟩ := haC
    rw [funext (compensatedSum_step N r r' a hA T)]
    have hL := (hN.isPoissonRandomMeasure.memLp_two_measureReal (measurableSet_Ioc.prod hA)
      (nnvolume_prod_Ioc_ne_top r (min r' T) hνA)).sub
        (memLp_const ((min r' T - r : ℝ≥0) * ν.real A))
    refine hL.of_le_mul (c := C)
      ((ha.mono (ℱ.le r) le_rfl).aestronglyMeasurable.mul hL.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)
  | zero => simp
  | add f g hf hg h h' =>
    exact (h.add h').ae_eq <| (hN.isPoissonRandomMeasure.ae_forall_compensatedSum_add hf hg).mono
      fun ω hω ↦ (hω T).symm
  | smul c f _ h =>
    rw [compensatedSum_const_smul]
    exact h.const_smul c

/-- The isometry in polarized form for two generators of the elementary fields. -/
private theorem integral_compensatedSum_mul_compensatedSum_step [SFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) {r r' u u' : ℝ≥0} {a b : Ω → ℝ}
    (haC : ∃ C, ∀ ω, |a ω| ≤ C) (hbC : ∃ C, ∀ ω, |b ω| ≤ C) (ha : Measurable[ℱ r] a)
    (hb : Measurable[ℱ u] b) {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hνA : ν A ≠ ∞) (hνB : ν B ≠ ∞) (T : ℝ≥0) :
    ∫ ω, compensatedSum N ν (fun s y ω ↦ (Ioc r r').indicator 1 s * a ω * A.indicator 1 y) T ω *
        compensatedSum N ν (fun s y ω ↦ (Ioc u u').indicator 1 s * b ω * B.indicator 1 y) T ω ∂P =
      ∫ z : (ℝ≥0 × Ω) × E, (Ioc r r').indicator 1 z.1.1 * a z.1.2 * A.indicator 1 z.2 *
          ((Ioc u u').indicator 1 z.1.1 * b z.1.2 * B.indicator 1 z.2)
        ∂((timeMeasure T).prod P).prod ν := by
  have := hN.isProbabilityMeasure
  -- by symmetry, `(u, u']` starts after `(r, r']`
  wlog hru : r ≤ u generalizing r r' u u' a b A B
  · simpa only [mul_comm] using this hbC haC hb ha hB hA hνB hνA (le_of_not_ge hru)
  obtain ⟨C, hC⟩ := haC
  obtain ⟨C', hC'⟩ := hbC
  have hS : Ioc r (min r' T) ×ˢ A ∩ Ioc u (min u' T) ×ˢ B =
      ((Ioc r r' ∩ Ioc u u') ∩ Ioc 0 T) ×ˢ (A ∩ B) := by
    ext z
    have h0 : z.1 ≤ r ∨ 0 < z.1 := (le_or_gt z.1 r).imp_right zero_le.trans_lt
    simp only [mem_inter_iff, mem_prod, mem_Ioc, le_min_iff]
    grind
  rw [elementaryField.integral_step_mul_step P ν r r' u u' T a b hA hB]
  simp only [compensatedSum_step N _ _ _ hA, compensatedSum_step N _ _ _ hB,
    ← measureReal_nnvolume_prod_Ioc,
    mul_mul_mul_comm (a _) _ (b _)]
  rw [hN.integral_mul_real_sub_mul_real_sub (c := fun ω ↦ a ω * b ω) (C := C * C')
    ((ha.mono (ℱ.mono hru) le_rfl).mul hb) (fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hC ω) (hC' ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω)))
    (measurableSet_Ioc.prod hA) (nnvolume_prod_Ioc_ne_top _ _ hνA)
    (measurableSet_Ioc.prod hB) (nnvolume_prod_Ioc_ne_top _ _ hνB)
    (prod_mono Ioc_subset_Ioi_self (subset_univ B)), hS, measureReal_prod_prod,
    timeMeasure_eq_nnvolume_restrict,
    measureReal_restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc)]
  ring

/-- Products of compensated sums of elementary fields are integrable. -/
private theorem integrable_compensatedSum_mul [SFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) (hf : f ∈ elementaryField ℱ ν)
    (hg : g ∈ elementaryField ℱ ν) (T : ℝ≥0) :
    Integrable (fun ω ↦ compensatedSum N ν f T ω * compensatedSum N ν g T ω) P :=
  (hN.memLp_two_compensatedSum hf T).integrable_mul (hN.memLp_two_compensatedSum hg T)

/-- If the isometry holds for `h` with `f` and with `g`, it holds for `h` with `f + g`. -/
private theorem integral_compensatedSum_mul_add [SFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) (hh : h ∈ elementaryField ℱ ν)
    (hf : f ∈ elementaryField ℱ ν) (hg : g ∈ elementaryField ℱ ν) (T : ℝ≥0)
    (h₁ : ∫ ω, compensatedSum N ν h T ω * compensatedSum N ν f T ω ∂P =
      ∫ z, h z.1.1 z.2 z.1.2 * f z.1.1 z.2 z.1.2 ∂((timeMeasure T).prod P).prod ν)
    (h₂ : ∫ ω, compensatedSum N ν h T ω * compensatedSum N ν g T ω ∂P =
      ∫ z, h z.1.1 z.2 z.1.2 * g z.1.1 z.2 z.1.2 ∂((timeMeasure T).prod P).prod ν) :
    ∫ ω, compensatedSum N ν h T ω * compensatedSum N ν (f + g) T ω ∂P =
      ∫ z, h z.1.1 z.2 z.1.2 * (f + g) z.1.1 z.2 z.1.2 ∂((timeMeasure T).prod P).prod ν := by
  have := hN.isProbabilityMeasure
  have hadd := (hN.isPoissonRandomMeasure.ae_forall_compensatedSum_add hf hg).mono
    fun ω hω ↦ congrArg (compensatedSum N ν h T ω * ·) (hω T)
  simp only [mul_add] at hadd
  simp only [Pi.add_apply, mul_add]
  rw [integral_congr_ae hadd, integral_add (hN.integrable_compensatedSum_mul hh hf T)
    (hN.integrable_compensatedSum_mul hh hg T), h₁, h₂]
  exact (integral_add
    ((elementaryField.memLp_two hh T).integrable_mul (elementaryField.memLp_two hf T))
    ((elementaryField.memLp_two hh T).integrable_mul (elementaryField.memLp_two hg T))).symm

/-- **The isometry for elementary fields**, in polarized form: the covariance of two compensated
sums at the time `T` is the scalar product of the fields in `L²((0, T] × Ω × E)`. -/
theorem integral_compensatedSum_mul_compensatedSum [SFinite ν]
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν) (hf : f ∈ elementaryField ℱ ν)
    (hg : g ∈ elementaryField ℱ ν) (T : ℝ≥0) :
    ∫ ω, compensatedSum N ν f T ω * compensatedSum N ν g T ω ∂P =
      ∫ z, f z.1.1 z.2 z.1.2 * g z.1.1 z.2 z.1.2 ∂((timeMeasure T).prod P).prod ν := by
  induction hg using elementaryField.induction_on with
  | step u u' hu b hbC hb B hB hνB =>
    have hstep := elementaryField.step_mem hu hbC hb hB hνB
    simp only [mul_comm (compensatedSum N ν f T _), mul_comm (f _ _ _)]
    induction hf using elementaryField.induction_on with
    | step r r' _ a haC ha A hA hνA =>
      exact hN.integral_compensatedSum_mul_compensatedSum_step hbC haC hb ha hB hA hνB hνA T
    | zero => simp
    | add f g hf hg h₁ h₂ => exact hN.integral_compensatedSum_mul_add hstep hf hg T h₁ h₂
    | smul c f _ h₁ =>
      simp only [compensatedSum_const_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
        integral_const_mul, h₁]
  | zero => simp
  | add g h hg hh h₁ h₂ => exact hN.integral_compensatedSum_mul_add hf hg hh T h₁ h₂
  | smul c g _ h₁ =>
    simp only [compensatedSum_const_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
      integral_const_mul, h₁]

/-- **The isometry for elementary fields**, as an equality of `L²` norms. -/
theorem eLpNorm_compensatedSum [SFinite ν] (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hg : g ∈ elementaryField ℱ ν) (T : ℝ≥0) :
    eLpNorm (compensatedSum N ν g T) 2 P = eLpNorm (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2) 2
      (((timeMeasure T).prod P).prod ν) := by
  have := hN.isProbabilityMeasure
  rw [(hN.memLp_two_compensatedSum hg T).eLpNorm_two_eq_ofReal_sqrt_integral,
    (elementaryField.memLp_two hg T).eLpNorm_two_eq_ofReal_sqrt_integral]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [pow_two, hN.integral_compensatedSum_mul_compensatedSum hg hg]

end IsFilteredPoissonRandomMeasure

end TauCeti.Probability
