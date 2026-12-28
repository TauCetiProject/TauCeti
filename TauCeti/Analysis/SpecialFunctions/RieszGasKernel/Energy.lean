/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Truncation
public import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.Instances.EReal

/-!
# Coercivity of the Coulomb and Riesz gas energy

The energy of a probability measure is the lower-truncated integral of the symmetrized kernel
`½ (g(x - y) + V(x) + V(y))` against the square of the measure. A confining field is lower
semicontinuous and bounded below, and satisfies `κₛ g + V → ∞` outside compact sets. Under these
hypotheses the energy is lower semicontinuous for weak convergence, bounded below, and has compact
sublevel sets. An admissible field additionally has positive capacity on `{V < ⊤}`; normalizing a
suitable restriction gives a probability measure of finite energy, so the infimum is finite and
bounded below by a real constant.

The compactness argument uses coercivity of the pair kernel directly: outside a compact rectangle,
one coordinate is large, and the double integral then bounds the escaping mass. No moment or
absolute-integrability assumption is needed.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, Remark 2.3 and
  Lemmas 2.4 and 2.6.
* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, §4.1.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The one-variable confinement `κₛ g + V` of a gas field. -/
def gasConfinement (s : ℝ) (V : E → EReal) (x : E) : EReal :=
  (gasKernel.kappa s : EReal) * gasKernel s x + V x

/-- The symmetrized pair kernel whose integral is the gas energy. -/
def gasEnergyKernel (s : ℝ) (V : E → EReal) (p : E × E) : EReal :=
  (2⁻¹ : ℝ) * (gasKernel s (p.1 - p.2) + V p.1 + V p.2)

/-- The energy of a probability measure, as the infimum of integrals of the kernel truncated
below at a real level. -/
def gasEnergy (s : ℝ) (V : E → EReal) (μ : ProbabilityMeasure E) : EReal :=
  ⨅ a : ℝ, ((∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + a

/-- Hypotheses (A1) and (A2): the field is lower semicontinuous and bounded below, and `κₛ g + V`
tends to infinity outside compact sets. -/
structure IsGasConfining (s : ℝ) (V : E → EReal) : Prop where
  lowerSemicontinuous : LowerSemicontinuous V
  bddBelow : ∃ c : ℝ, ∀ x, (c : EReal) ≤ V x
  tendsto_top : Tendsto (gasConfinement s V) (cocompact E) (𝓝 ⊤)

/-- A confining field is admissible when `{V < ⊤}` has positive capacity (A3): some compact
subset carries a probability measure of finite interaction. -/
structure IsGasAdmissible (s : ℝ) (V : E → EReal) : Prop extends IsGasConfining s V where
  exists_finite_interaction : ∃ μ : ProbabilityMeasure E, ∃ K : Set E,
    IsCompact K ∧ K ⊆ {x | V x < ⊤} ∧ (μ : Measure E) Kᶜ = 0 ∧ gasEnergy s 0 μ < ⊤

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pair kernel is symmetric. -/
@[simp] theorem gasEnergyKernel_swap (s : ℝ) (V : E → EReal) (p : E × E) :
    gasEnergyKernel s V p.swap = gasEnergyKernel s V p := by
  rcases p with ⟨x, y⟩
  simp only [gasEnergyKernel, Prod.swap_prod_mk, sub_eq_add_neg]
  rw [show y + -x = -(x + -y) by abel, gasKernel_neg]
  ac_rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A confining field has a lower semicontinuous confinement. -/
theorem IsGasConfining.lowerSemicontinuous_gasConfinement {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : LowerSemicontinuous (gasConfinement s V) := by
  have hk : 0 < gasKernel.kappa s := lt_of_lt_of_le zero_lt_one (gasKernel.one_le_kappa s)
  exact (LowerSemicontinuous.ereal_const_mul hk (lowerSemicontinuous_gasKernel s)).ereal_add
    hV.lowerSemicontinuous

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symmetrized pair kernel is lower semicontinuous for a confining field. -/
theorem IsGasConfining.lowerSemicontinuous_gasEnergyKernel {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : LowerSemicontinuous (gasEnergyKernel s V) := by
  have hg : Continuous fun p : E × E ↦ gasKernel s (p.1 - p.2) := by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact (continuous_gasKernel_of_neg hs).comp (continuous_fst.sub continuous_snd)
    · exact continuous_gasKernel_zero.comp (continuous_fst.sub continuous_snd)
    · exact (continuous_gasKernel_of_pos hs).comp (continuous_fst.sub continuous_snd)
  exact LowerSemicontinuous.ereal_const_mul (by norm_num)
    ((hg.lowerSemicontinuous.ereal_add (hV.lowerSemicontinuous.comp continuous_fst)).ereal_add
      (hV.lowerSemicontinuous.comp continuous_snd))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Below a real lower bound for the pair kernel, the infimum defining the energy collapses to the
integral at that level. -/
theorem gasEnergy_eq_lintegral_sub_add {s : ℝ} {V : E → EReal} (μ : ProbabilityMeasure E)
    {a : ℝ} (ha : ∀ p, (a : EReal) ≤ gasEnergyKernel s V p) :
    gasEnergy s V μ =
      ((∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + a :=
  iInf_coe_lintegral_toENNReal_sub_add_eq_of_ae_le (.of_forall ha)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A lower semicontinuous confinement tending to infinity has a real lower bound. -/
theorem IsGasConfining.exists_le_gasConfinement {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : ∃ b : ℝ, ∀ x, (b : EReal) ≤ gasConfinement s V x := by
  obtain ⟨c, hc⟩ := hV.bddBelow
  have hbot (x : E) : gasConfinement s V x ≠ ⊥ := by
    rw [gasConfinement, EReal.add_ne_bot_iff]
    have hk : 0 < (gasKernel.kappa s : EReal) :=
      EReal.coe_pos.mpr (lt_of_lt_of_le zero_lt_one (gasKernel.one_le_kappa s))
    refine ⟨?_, ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (hc x)⟩
    rw [EReal.mul_ne_bot]
    simp [hk.le, gasKernel_ne_bot]
  obtain ⟨K, hK, hle⟩ := mem_cocompact.mp
    (EReal.tendsto_nhds_top_iff_real.mp hV.tendsto_top 0)
  obtain ⟨b, hb⟩ := LowerSemicontinuousOn.exists_forall_coe_le (K := insert 0 K)
    (hK.insert 0) (hV.lowerSemicontinuous_gasConfinement.lowerSemicontinuousOn _)
    (fun x _ ↦ hbot x)
  refine ⟨min b 0, fun x ↦ ?_⟩
  rw [show ((min b 0 : ℝ) : EReal) = min (b : EReal) 0 by norm_cast]
  by_cases hx : x ∈ K
  · exact (min_le_left _ _).trans (hb x (mem_insert_of_mem 0 hx))
  · have hx' : (0 : EReal) < gasConfinement s V x := hle hx
    exact (min_le_right _ _).trans hx'.le

omit [MeasurableSpace E] [BorelSpace E] in
/-- Confinement of `κₛ g + V` forces the field itself to tend to infinity. -/
theorem IsGasConfining.tendsto_top_field {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : Tendsto V (cocompact E) (𝓝 ⊤) := by
  have hk : 0 < (gasKernel.kappa s : EReal) :=
    EReal.coe_pos.mpr (lt_of_lt_of_le zero_lt_one (gasKernel.one_le_kappa s))
  have hcancel (x : E) (hx : gasKernel s x ≠ ⊤) :
      gasConfinement s V x - (gasKernel.kappa s : EReal) * gasKernel s x = V x := by
    induction hg : gasKernel s x using EReal.rec <;> induction hvv : V x using EReal.rec <;>
      simp_all [gasConfinement, gasKernel_ne_bot, ← EReal.coe_add, ← EReal.coe_mul,
        ← EReal.coe_sub]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hg : Tendsto (fun x : E ↦ (gasKernel.kappa s : EReal) * gasKernel s x)
        (cocompact E) (𝓝 ⊥) := by
      simpa [EReal.coe_mul_bot_of_pos
        (lt_of_lt_of_le zero_lt_one (gasKernel.one_le_kappa s))] using
        EReal.Tendsto.const_mul (a := (gasKernel.kappa s : EReal))
        (tendsto_gasKernel_cocompact_of_neg (F := E) hs)
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
    have hsum := EReal.Tendsto.add hV.tendsto_top hg.neg (Or.inr top_ne_bot) (Or.inl top_ne_bot)
    apply hsum.congr'
    filter_upwards with x
    simpa only [sub_eq_add_neg] using hcancel x (by simp [gasKernel_of_neg hs])
  · have hg : Tendsto (fun x : E ↦ (gasKernel.kappa 0 : EReal) * gasKernel 0 x)
        (cocompact E) (𝓝 ⊥) := by
      simpa [gasKernel.kappa_of_neg_one_le (show -1 ≤ (0 : ℝ) by norm_num)] using
        EReal.Tendsto.const_mul (a := (gasKernel.kappa 0 : EReal))
        (tendsto_gasKernel_cocompact_zero (F := E)) (Or.inl (EReal.coe_ne_bot _))
        (Or.inl (EReal.coe_ne_top _))
    have hsum := EReal.Tendsto.add hV.tendsto_top hg.neg (Or.inr top_ne_bot) (Or.inl top_ne_bot)
    apply hsum.congr'
    filter_upwards [(tendsto_norm_cocompact_atTop (E := E)).eventually_gt_atTop 0] with x hx
    simpa only [sub_eq_add_neg] using
      hcancel x (by simp [gasKernel_zero_apply_of_ne_zero (norm_pos_iff.mp hx)])
  · have hg : Tendsto (fun x : E ↦ (gasKernel.kappa s : EReal) * gasKernel s x)
        (cocompact E) (𝓝 0) := by
      simpa using EReal.Tendsto.const_mul (a := (gasKernel.kappa s : EReal))
        (tendsto_gasKernel_cocompact_of_pos (F := E) hs)
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
    have hsum := EReal.Tendsto.add hV.tendsto_top hg.neg
      (Or.inr (by simp : (-0 : EReal) ≠ ⊥)) (Or.inl top_ne_bot)
    apply hsum.congr'
    filter_upwards [(tendsto_norm_cocompact_atTop (E := E)).eventually_gt_atTop 0] with x hx
    simpa only [sub_eq_add_neg, neg_zero, add_zero] using
      hcancel x (by simp [gasKernel_of_ne_zero hs.ne' (norm_pos_iff.mp hx)])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem half_gasConfinement_add_le_gasEnergyKernel_of_neg {s : ℝ} (hs : s < 0)
    (V : E → EReal) (x y : E) :
    (2⁻¹ : ℝ) * (gasConfinement s V x + gasConfinement s V y) ≤
      gasEnergyKernel s V (x, y) := by
  apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
  calc
    gasConfinement s V x + gasConfinement s V y =
        (gasKernel.kappa s : EReal) * (gasKernel s x + gasKernel s y) + (V x + V y) := by
      simp only [gasConfinement]
      rw [EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.mpr (zero_le_one.trans (gasKernel.one_le_kappa s)))
        (EReal.coe_ne_top _)]
      ac_rfl
    _ ≤ gasKernel s (x - y) + (V x + V y) :=
      add_le_add (kappa_mul_gasKernel_add_le_gasKernel_sub hs x y) le_rfl
    _ = gasKernel s (x - y) + V x + V y := by ac_rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem half_field_add_le_gasEnergyKernel_of_pos {s : ℝ} (hs : 0 < s)
    (V : E → EReal) (x y : E) :
    (2⁻¹ : ℝ) * (V x + V y) ≤ gasEnergyKernel s V (x, y) := by
  apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
  exact add_le_add (le_add_of_nonneg_left (zero_le_gasKernel_of_pos hs (x - y))) le_rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem half_gasConfinement_add_const_le_gasEnergyKernel_zero {V : E → EReal}
    {c : ℝ} (hc : ∀ x, (c : EReal) ≤ V x) {x y : E} (hxy : gasKernel 0 x ≤ gasKernel 0 y) :
    (2⁻¹ : ℝ) * (gasConfinement 0 V x + c - (Real.log 2 : ℝ)) ≤
      gasEnergyKernel 0 V (x, y) := by
  have h := min_gasKernel_sub_log_two_le x y
  rw [min_eq_left hxy] at h
  have heq : gasConfinement 0 V x + V y - (Real.log 2 : ℝ) =
      gasKernel 0 x - (Real.log 2 : ℝ) + V x + V y := by
    simp only [gasConfinement, gasKernel.kappa_of_neg_one_le (show -1 ≤ (0 : ℝ) by norm_num),
      EReal.coe_one, one_mul, sub_eq_add_neg]
    ac_rfl
  calc
    (2⁻¹ : ℝ) * (gasConfinement 0 V x + c - (Real.log 2 : ℝ)) ≤
        (2⁻¹ : ℝ) * (gasConfinement 0 V x + V y - (Real.log 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (EReal.sub_le_sub (add_le_add le_rfl (hc y)) le_rfl)
        (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
    _ = (2⁻¹ : ℝ) * (gasKernel 0 x - (Real.log 2 : ℝ) + V x + V y) := by rw [heq]
    _ ≤ gasEnergyKernel 0 V (x, y) := by
      exact mul_le_mul_of_nonneg_left
        (by simpa only [add_assoc] using add_le_add h (le_refl (V x + V y)))
        (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem half_const_add_field_le_gasEnergyKernel_zero {V : E → EReal}
    {b : ℝ} (hb : ∀ x, (b : EReal) ≤ gasConfinement 0 V x) {x y : E}
    (hxy : gasKernel 0 y ≤ gasKernel 0 x) :
    (2⁻¹ : ℝ) * (b + V x - (Real.log 2 : ℝ)) ≤ gasEnergyKernel 0 V (x, y) := by
  have h := min_gasKernel_sub_log_two_le x y
  rw [min_eq_right hxy] at h
  have heq : gasConfinement 0 V y + V x - (Real.log 2 : ℝ) =
      gasKernel 0 y - (Real.log 2 : ℝ) + V x + V y := by
    simp only [gasConfinement, gasKernel.kappa_of_neg_one_le (show -1 ≤ (0 : ℝ) by norm_num),
      EReal.coe_one, one_mul, sub_eq_add_neg]
    ac_rfl
  calc
    (2⁻¹ : ℝ) * (b + V x - (Real.log 2 : ℝ)) ≤
        (2⁻¹ : ℝ) * (gasConfinement 0 V y + V x - (Real.log 2 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (EReal.sub_le_sub (add_le_add (hb y) le_rfl) le_rfl)
        (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
    _ = (2⁻¹ : ℝ) * (gasKernel 0 y - (Real.log 2 : ℝ) + V x + V y) := by rw [heq]
    _ ≤ gasEnergyKernel 0 V (x, y) := by
      exact mul_le_mul_of_nonneg_left
        (by simpa only [add_assoc] using add_le_add h (le_refl (V x + V y)))
        (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem half_min_le_gasEnergyKernel_zero {V : E → EReal}
    {b c : ℝ} (hb : ∀ x, (b : EReal) ≤ gasConfinement 0 V x)
    (hc : ∀ x, (c : EReal) ≤ V x) (x y : E) :
    (2⁻¹ : ℝ) * (min (gasConfinement 0 V x + c) (b + V x) - (Real.log 2 : ℝ)) ≤
      gasEnergyKernel 0 V (x, y) := by
  rcases le_total (gasKernel 0 x) (gasKernel 0 y) with hxy | hxy
  · exact (mul_le_mul_of_nonneg_left (EReal.sub_le_sub (min_le_left _ _) le_rfl)
      (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).trans
      (half_gasConfinement_add_const_le_gasEnergyKernel_zero hc hxy)
  · exact (mul_le_mul_of_nonneg_left (EReal.sub_le_sub (min_le_right _ _) le_rfl)
      (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).trans
      (half_const_add_field_le_gasEnergyKernel_zero hb hxy)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pair kernel of a confining field has a real lower bound. -/
theorem IsGasConfining.exists_le_gasEnergyKernel {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : ∃ a : ℝ, ∀ p, (a : EReal) ≤ gasEnergyKernel s V p := by
  obtain ⟨b, hb⟩ := hV.exists_le_gasConfinement
  obtain ⟨c, hc⟩ := hV.bddBelow
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine ⟨b, fun ⟨x, y⟩ ↦ ?_⟩
    calc
      (b : EReal) = (2⁻¹ : ℝ) * (b + b) := by norm_cast; ring
      _ ≤ (2⁻¹ : ℝ) * (gasConfinement s V x + gasConfinement s V y) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hb x) (hb y))
          (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      _ ≤ gasEnergyKernel s V (x, y) := half_gasConfinement_add_le_gasEnergyKernel_of_neg hs V x y
  · refine ⟨2⁻¹ * (b + c - Real.log 2), fun ⟨x, y⟩ ↦ ?_⟩
    have hmin : (b + c : EReal) ≤ min (gasConfinement 0 V x + c) (b + V x) :=
      le_min (add_le_add (hb x) le_rfl) (add_le_add le_rfl (hc x))
    calc
      ((2⁻¹ * (b + c - Real.log 2) : ℝ) : EReal) =
          (2⁻¹ : ℝ) * ((b + c : EReal) - (Real.log 2 : ℝ)) := by norm_cast
      _ ≤ (2⁻¹ : ℝ) * (min (gasConfinement 0 V x + c) (b + V x) - (Real.log 2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (EReal.sub_le_sub hmin le_rfl)
          (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      _ ≤ gasEnergyKernel 0 V (x, y) := half_min_le_gasEnergyKernel_zero hb hc x y
  · refine ⟨c, fun ⟨x, y⟩ ↦ ?_⟩
    calc
      (c : EReal) = (2⁻¹ : ℝ) * (c + c) := by norm_cast; ring
      _ ≤ (2⁻¹ : ℝ) * (V x + V y) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hc x) (hc y))
          (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      _ ≤ gasEnergyKernel s V (x, y) := half_field_add_le_gasEnergyKernel_of_pos hs V x y

omit [MeasurableSpace E] [BorelSpace E] in
private theorem tendsto_gasEnergyKernel_cocompact {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : Tendsto (gasEnergyKernel s V) (cocompact (E × E)) (𝓝 ⊤) := by
  obtain ⟨b, hb⟩ := hV.exists_le_gasConfinement
  obtain ⟨c, hc⟩ := hV.bddBelow
  have hU : ∃ U : E → EReal, Tendsto U (cocompact E) (𝓝 ⊤) ∧
      ∀ p : E × E, U p.1 ≤ gasEnergyKernel s V p := by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · refine ⟨fun x ↦ (2⁻¹ : ℝ) * (gasConfinement s V x + b),
        EReal.Tendsto.const_mul_top (by norm_num)
          (EReal.Tendsto.add_const_top hV.tendsto_top b), fun ⟨x, y⟩ ↦ ?_⟩
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb y))
        (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).trans
        (half_gasConfinement_add_le_gasEnergyKernel_of_neg hs V x y)
    · refine ⟨fun x ↦ (2⁻¹ : ℝ) *
          (min (gasConfinement 0 V x + c) (b + V x) - (Real.log 2 : ℝ)), ?_,
        fun ⟨x, y⟩ ↦ half_min_le_gasEnergyKernel_zero hb hc x y⟩
      have hleft : Tendsto (fun x : E ↦ gasConfinement 0 V x + c) (cocompact E) (𝓝 ⊤) :=
        EReal.Tendsto.add_const_top hV.tendsto_top c
      have hright : Tendsto (fun x : E ↦ b + V x) (cocompact E) (𝓝 ⊤) := by
        simpa only [add_comm] using EReal.Tendsto.add_const_top hV.tendsto_top_field b
      have hmin : Tendsto (fun x : E ↦ min (gasConfinement 0 V x + c) (b + V x))
          (cocompact E) (𝓝 ⊤) := by simpa using hleft.min hright
      exact EReal.Tendsto.const_mul_top (by norm_num)
        (by simpa only [sub_eq_add_neg, ← EReal.coe_neg] using
          EReal.Tendsto.add_const_top hmin (-Real.log 2))
    · refine ⟨fun x ↦ (2⁻¹ : ℝ) * (V x + c),
        EReal.Tendsto.const_mul_top (by norm_num)
          (EReal.Tendsto.add_const_top hV.tendsto_top_field c), fun ⟨x, y⟩ ↦ ?_⟩
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hc y))
        (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).trans
        (half_field_add_le_gasEnergyKernel_of_pos hs V x y)
  obtain ⟨U, hU, hbound⟩ := hU
  rw [← Filter.coprod_cocompact, Filter.coprod, Filter.tendsto_sup]
  constructor
  · exact tendsto_nhds_top_mono' (by
      simpa only [Function.comp_def] using hU.comp (tendsto_comap (f := Prod.fst))) hbound
  · apply tendsto_nhds_top_mono' (by
      simpa only [Function.comp_def] using hU.comp (tendsto_comap (f := Prod.snd))) ?_
    intro p
    have h := hbound p.swap
    rw [gasEnergyKernel_swap] at h
    exact h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gasEnergyKernel_le_interaction_add {s : ℝ} {V : E → EReal} {M : ℝ}
    {p : E × E} (hx : V p.1 ≤ M) (hy : V p.2 ≤ M) :
    gasEnergyKernel s V p ≤ gasEnergyKernel s 0 p + M := by
  have hhalf : (0 : EReal) ≤ (2⁻¹ : ℝ) := EReal.coe_nonneg.mpr (by norm_num)
  simp only [gasEnergyKernel, Pi.zero_apply, add_zero]
  calc
    (2⁻¹ : ℝ) * (gasKernel s (p.1 - p.2) + V p.1 + V p.2) ≤
        (2⁻¹ : ℝ) * (gasKernel s (p.1 - p.2) + (M + M : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hhalf
      simpa only [EReal.coe_add, add_assoc] using add_le_add (add_le_add le_rfl hx) hy
    _ = (2⁻¹ : ℝ) * gasKernel s (p.1 - p.2) + M := by
      rw [EReal.coe_add, EReal.left_distrib_of_nonneg_of_ne_top hhalf (EReal.coe_ne_top _)]
      congr 1
      norm_cast
      ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private theorem iUnion_compact_inter_field_sublevel {V : E → EReal} {K : Set E}
    (hK : K ⊆ {x | V x < ⊤}) : (⋃ n : ℕ, K ∩ {x | V x ≤ (n : EReal)}) = K := by
  apply (iUnion_subset fun _ ↦ inter_subset_left).antisymm
  intro x hx
  have htop := hK hx
  induction hval : V x using EReal.rec with
  | bot => exact mem_iUnion.mpr ⟨0, hx, by simp [hval]⟩
  | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_gt r
      have hn' : (r : EReal) ≤ (n : EReal) := by exact_mod_cast hn.le
      exact mem_iUnion.mpr ⟨n, hx, by simpa [hval] using hn'⟩
  | top => simp [hval] at htop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem toMeasure_prod_normalize_restrict (μ : ProbabilityMeasure E) (A : Set E)
    (hν : μ.toFiniteMeasure.restrict A ≠ 0) :
    let ν := μ.toFiniteMeasure.restrict A
    (ν.normalize.prod ν.normalize).toMeasure = (ν.mass⁻¹ * ν.mass⁻¹) •
      (((μ : Measure E).prod μ).restrict (A ×ˢ A)) := by
  let ν := μ.toFiniteMeasure.restrict A
  let ρ := ν.normalize
  have hρ : (ρ : Measure E) = ν.mass⁻¹ • (ν : Measure E) :=
    FiniteMeasure.toMeasure_normalize_eq_of_ne_zero ν hν
  change (ρ.prod ρ).toMeasure = _
  rw [ProbabilityMeasure.toMeasure_prod, hρ, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul]
  dsimp only [ν]
  rw [FiniteMeasure.restrict_measure_eq, Measure.prod_restrict]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem lintegral_gasEnergyKernel_normalize_restrict_le {s : ℝ} {V : E → EReal}
    (μ : ProbabilityMeasure E) (A : Set E) (n : ℕ)
    (hA : A ⊆ {x | V x ≤ (n : EReal)}) (hAm : MeasurableSet A)
    (hν : μ.toFiniteMeasure.restrict A ≠ 0) (a : ℝ) :
    let ν := μ.toFiniteMeasure.restrict A
    let ρ := ν.normalize
    let C : ℝ≥0∞ := ↑(ν.mass⁻¹ * ν.mass⁻¹)
    (∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(ρ.prod ρ).toMeasure) ≤
      C * (∫⁻ p, (gasEnergyKernel s 0 p - a).toENNReal ∂(μ.prod μ).toMeasure) +
        ENNReal.ofReal n := by
  let ν := μ.toFiniteMeasure.restrict A
  let ρ := ν.normalize
  let C : ℝ≥0∞ := ↑(ν.mass⁻¹ * ν.mass⁻¹)
  change (∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(ρ.prod ρ).toMeasure) ≤ _
  have hρprod : (ρ.prod ρ).toMeasure = (ν.mass⁻¹ * ν.mass⁻¹) •
      (((μ : Measure E).prod μ).restrict (A ×ˢ A)) := by
    simpa only [ν, ρ] using toMeasure_prod_normalize_restrict μ A hν
  have hmem : ∀ᵐ p ∂(ρ.prod ρ).toMeasure, p ∈ A ×ˢ A := by
    rw [hρprod]
    exact Measure.ae_smul_measure (ae_restrict_mem (hAm.prod hAm)) _
  calc
    _ ≤ ∫⁻ p, (gasEnergyKernel s 0 p - a).toENNReal + ENNReal.ofReal n
        ∂(ρ.prod ρ).toMeasure := by
      apply lintegral_mono_ae
      filter_upwards [hmem] with p hp
      have hle := gasEnergyKernel_le_interaction_add (s := s) (V := V) (M := (n : ℝ))
        (hA hp.1) (hA hp.2)
      have hsub := EReal.sub_le_sub hle (le_refl (a : EReal))
      rw [show gasEnergyKernel s 0 p + ((n : ℝ) : EReal) - a =
        gasEnergyKernel s 0 p - a + ((n : ℝ) : EReal) by
          rw [add_comm (gasEnergyKernel s 0 p), add_sub_assoc,
            add_comm ((n : ℝ) : EReal)]] at hsub
      exact (EReal.toENNReal_le_toENNReal hsub).trans (by
        simpa only [EReal.real_coe_toENNReal] using
          EReal.toENNReal_add_le (x := gasEnergyKernel s 0 p - a) (y := ((n : ℝ) : EReal)))
    _ ≤ _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        hρprod, lintegral_smul_measure]
      change C * _ + _ ≤ C * _ + _
      gcongr
      exact Measure.restrict_le_self

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Positive capacity supplies a probability measure of finite total energy. -/
theorem IsGasAdmissible.exists_finite {s : ℝ} {V : E → EReal}
    (hV : IsGasAdmissible s V) : ∃ μ : ProbabilityMeasure E, gasEnergy s V μ < ⊤ := by
  obtain ⟨μ, K, hK, hKV, hμK, hμ⟩ := hV.exists_finite_interaction
  have hμK1 : (μ : Measure E) K = 1 := (prob_compl_eq_zero_iff hK.isClosed.measurableSet).mp hμK
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (μ := (μ : Measure E)) (s := fun n : ℕ ↦ K ∩ {x | V x ≤ (n : EReal)}) (by
      rw [iUnion_compact_inter_field_sublevel hKV, hμK1]
      exact one_ne_zero)
  let A := K ∩ {x | V x ≤ (n : EReal)}
  let ν := μ.toFiniteMeasure.restrict A
  have hν : ν ≠ 0 := (FiniteMeasure.restrict_ne_zero_iff _ _).mpr (by
    rw [← ENNReal.coe_ne_zero, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    rw [show (μ.toFiniteMeasure : Measure E) = μ from rfl]
    simpa only [A] using hn.ne')
  let ρ := ν.normalize
  have hAm : MeasurableSet A := hK.isClosed.measurableSet.inter
    (hV.lowerSemicontinuous.isClosed_preimage _).measurableSet
  rw [gasEnergy] at hμ
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp hμ
  let C : ℝ≥0∞ := ↑(ν.mass⁻¹ * ν.mass⁻¹)
  have hbound :
      (∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(ρ.prod ρ).toMeasure) ≤
        C * (∫⁻ p, (gasEnergyKernel s 0 p - a).toENNReal ∂(μ.prod μ).toMeasure) +
          ENNReal.ofReal n := by
    simpa only [ν, ρ, C] using
      lintegral_gasEnergyKernel_normalize_restrict_le μ A n (fun _ hx ↦ hx.2) hAm hν a
  have hJ : (∫⁻ p, (gasEnergyKernel s 0 p - a).toENNReal ∂(μ.prod μ).toMeasure) ≠ ∞ := by
    intro hJ
    rw [hJ, EReal.coe_ennreal_top, EReal.top_add_coe] at ha
    exact (lt_irrefl _ ha)
  have hI : (∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(ρ.prod ρ).toMeasure) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by dsimp only [C]; exact ENNReal.coe_ne_top) hJ,
        ENNReal.ofReal_ne_top⟩) hbound
  refine ⟨ρ, ?_⟩
  rw [gasEnergy]
  apply (iInf_le _ a).trans_lt
  exact EReal.add_lt_top (fun htop ↦ hI (EReal.coe_ennreal_eq_top_iff.mp htop))
    (EReal.coe_ne_top a)

/-- The gas energy is lower semicontinuous for weak convergence of probability measures. -/
theorem lowerSemicontinuous_gasEnergy {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : LowerSemicontinuous (gasEnergy s V) := by
  obtain ⟨a, ha⟩ := hV.exists_le_gasEnergyKernel
  have hprod : Continuous (fun μ : ProbabilityMeasure E ↦ μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have htrunc : LowerSemicontinuous (fun p ↦ (gasEnergyKernel s V p - (a : EReal)).toENNReal) := by
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    exact (hV.lowerSemicontinuous_gasEnergyKernel.ereal_add
      lowerSemicontinuous_const).ereal_toENNReal
  have hlin := (lowerSemicontinuous_lintegral_probabilityMeasure htrunc).comp hprod
  rw [show gasEnergy s V = fun μ ↦
      ((∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + a
    from funext fun μ ↦ gasEnergy_eq_lintegral_sub_add μ ha]
  exact (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlin
    EReal.coe_ennreal_strictMono.monotone).ereal_add lowerSemicontinuous_const

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The gas energy of a confining field is uniformly bounded below by a real constant. -/
theorem bddBelow_range_gasEnergy {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : ∃ a : ℝ, ∀ μ, (a : EReal) ≤ gasEnergy s V μ := by
  obtain ⟨a, ha⟩ := hV.exists_le_gasEnergyKernel
  refine ⟨a, fun μ ↦ ?_⟩
  rw [gasEnergy_eq_lintegral_sub_add μ ha]
  exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An admissible field has a real-bounded, finite infimum of its gas energy. -/
theorem IsGasAdmissible.iInf_gasEnergy_lt_top {s : ℝ} {V : E → EReal}
    (hV : IsGasAdmissible s V) : ⊥ < (⨅ μ, gasEnergy s V μ) ∧ (⨅ μ, gasEnergy s V μ) < ⊤ := by
  obtain ⟨a, ha⟩ := bddBelow_range_gasEnergy hV.toIsGasConfining
  obtain ⟨μ, hμ⟩ := hV.exists_finite
  exact ⟨(bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot a)).trans_le (le_iInf ha),
    (iInf_le (fun ν ↦ gasEnergy s V ν) μ).trans_lt hμ⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem lintegral_gasEnergyKernel_sub_le_of_gasEnergy_le {s : ℝ} {V : E → EReal}
    (μ : ProbabilityMeasure E) {a : ℝ} (ha : ∀ p, (a : EReal) ≤ gasEnergyKernel s V p)
    {c : ℝ} (hμ : gasEnergy s V μ ≤ (c : EReal)) :
    (∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure) ≤
      ((c - a : ℝ) : EReal).toENNReal := by
  have hle : ((∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) :
      EReal) ≤ (c - a : ℝ) := (EReal.le_sub_iff_add_le (b := (a : EReal)) (c := (c : EReal))
    (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a))).mpr <| by
      rw [← gasEnergy_eq_lintegral_sub_add μ ha]; exact hμ
  simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hle

private theorem isTightMeasureSet_setOf_gasEnergy_le {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) (c : ℝ) :
    IsTightMeasureSet {ρ : Measure E | ∃ μ : ProbabilityMeasure E,
      gasEnergy s V μ ≤ (c : EReal) ∧ (μ : Measure E) = ρ} := by
  obtain ⟨a, ha⟩ := hV.exists_le_gasEnergyKernel
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ ?_
  by_cases ht : ε = ∞
  · exact ⟨∅, isCompact_empty, by simp [ht]⟩
  let B := ((c - a : ℝ) : EReal).toENNReal
  let T := (B + 1) / ε
  have hTtop : T ≠ ∞ := ENNReal.div_ne_top (by simp [B]) hε.ne'
  have hT0 : T ≠ 0 := by simp [T, ht]
  obtain ⟨D, hD, hKD⟩ := mem_cocompact.mp (EReal.tendsto_nhds_top_iff_real.mp
    (tendsto_gasEnergyKernel_cocompact hV) (a + T.toReal))
  have hTcoe : (((a + T.toReal : ℝ) : EReal) - a).toENNReal = T := by
    rw [← EReal.coe_sub, EReal.real_coe_toENNReal, show a + T.toReal - a = T.toReal by ring,
      ENNReal.ofReal_toReal hTtop]
  have hmeas : Measurable (fun p ↦ (gasEnergyKernel s V p - (a : EReal)).toENNReal) := by
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    exact ((hV.lowerSemicontinuous_gasEnergyKernel.ereal_add
      lowerSemicontinuous_const).ereal_toENNReal).measurable
  refine ⟨Prod.fst '' D, hD.image continuous_fst, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hboundB : (∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure) ≤ B :=
    lintegral_gasEnergyKernel_sub_le_of_gasEnergy_le μ ha hμ
  have htail : T * (μ : Measure E) (Prod.fst '' D)ᶜ ≤
      ∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_prod]
    calc
      T * (μ : Measure E) (Prod.fst '' D)ᶜ =
          ∫⁻ _p in (Prod.fst '' D)ᶜ ×ˢ univ, T ∂(μ : Measure E).prod (μ : Measure E) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Measure.prod_prod, measure_univ, mul_one]
      _ ≤ ∫⁻ p in (Prod.fst '' D)ᶜ ×ˢ univ,
          (gasEnergyKernel s V p - a).toENNReal ∂(μ : Measure E).prod (μ : Measure E) := by
        apply setLIntegral_mono hmeas
        intro p hp
        have hpD : p ∉ D := fun hpD ↦ hp.1 ⟨p, hpD, rfl⟩
        have hk : ((a + T.toReal : ℝ) : EReal) ≤ gasEnergyKernel s V p := (hKD hpD).le
        rw [← hTcoe]
        exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub hk le_rfl)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  calc
    (μ : Measure E) (Prod.fst '' D)ᶜ ≤ B / T :=
      (ENNReal.le_div_iff_mul_le (.inl hT0) (.inl hTtop)).mpr
        (by simpa only [mul_comm T] using htail.trans hboundB)
    _ ≤ ε := (ENNReal.div_le_iff hT0 hTtop).mpr (by
      dsimp only [T]
      rw [ENNReal.mul_div_cancel hε.ne' ht]
      exact le_self_add)

/-- Every real sublevel set of the gas energy is compact for weak convergence. -/
theorem isCompact_sublevel_gasEnergy {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) (c : ℝ) :
    IsCompact {μ : ProbabilityMeasure E | gasEnergy s V μ ≤ (c : EReal)} := by
  let S : Set (ProbabilityMeasure E) := {μ | gasEnergy s V μ ≤ (c : EReal)}
  change IsCompact S
  have hcompact : IsCompact (closure S) := by
    apply isCompact_closure_of_isTightMeasureSet
    simpa only [S, mem_ofPred_eq] using isTightMeasureSet_setOf_gasEnergy_le hV c
  exact hcompact.of_isClosed_subset ((lowerSemicontinuous_gasEnergy hV).isClosed_preimage _)
    subset_closure

end TauCeti
