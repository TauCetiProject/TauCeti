/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.EssSup.Iic
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative

/-!
# Negative powers of the mass of the sublevel set through a point

Let `ν` be a measure on `α` and let `φ` map `α` to a linear order with a second-countable order
topology. For `y : α` let `G y = ν {z | φ z ≤ φ y}` be the mass of the sublevel set of `φ` through
`y`. Then `ν {G ≤ c} ≤ c` for every `c` (`MeasureTheory.Measure.measure_setOf_sublevel_le_le`), so
`G⁻¹` satisfies the weak-type bound `ν {G⁻¹ > t} ≤ t⁻¹`. Kolmogorov's inequality therefore gives,
for `0 ≤ a < 1`,

`∫ G ^ (-a) dν ≤ (1 - a)⁻¹ ν(univ) ^ (1 - a)`

(`MeasureTheory.Measure.lintegral_sublevel_rpow_neg_le`). Neither `φ` nor `G` needs to be
measurable, and `ν` may be infinite or have atoms.

For `ν = g μ` on a half-line of `ℝ`, with `g` almost everywhere measurable, these are the estimates

`∫_{t ≤ x} g(t) (∫_{s ≤ t} g) ^ (-a) dμ(t) ≤ (1 - a)⁻¹ (∫_{t ≤ x} g) ^ (1 - a)`

(`TauCeti.setLIntegral_Iic_mul_rpow_neg_le`) and its mirror image for `[x, ∞)`
(`TauCeti.setLIntegral_Ici_mul_rpow_neg_le`). They replace the integration of the derivative of
`(∫_{s ≤ t} g) ^ (1 - a)`.

Combined with Hölder's inequality, the first estimate bounds `(∫_{t ≤ x} u f) ^ p` by a weighted
integral of `f ^ p` (`TauCeti.setLIntegral_Iic_mul_rpow_le`). This is the first step in the proof
of the weighted Hardy inequality with a sharp constant.

## References

* A. A. Balinsky, W. D. Evans, R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Springer, 2015, Remark 1.2.4, p. 8, for the auxiliary weight in Hölder's inequality.
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

section Sublevel

variable {α β : Type*} [MeasurableSpace α] [LinearOrder β] [TopologicalSpace β]
  [OrderTopology β] [SecondCountableTopology β]

namespace MeasureTheory.Measure

/-- The points whose sublevel set `{z | φ z ≤ φ y}` has measure at most `c` form a set of measure
at most `c`. -/
theorem measure_setOf_sublevel_le_le (ν : Measure α) (φ : α → β) (c : ℝ≥0∞) :
    ν {y | ν (φ ⁻¹' Iic (φ y)) ≤ c} ≤ c :=
  TauCeti.measure_le_of_forall_inter_preimage_Iic φ fun _ hy ↦
    (measure_mono inter_subset_right).trans hy

/-- **Negative powers of the mass of the sublevel set through a point.** For `0 ≤ a < 1`,
`∫ ν {z | φ z ≤ φ y} ^ (-a) dν(y) ≤ (1 - a)⁻¹ ν(univ) ^ (1 - a)`. -/
theorem lintegral_sublevel_rpow_neg_le (ν : Measure α) (φ : α → β) {a : ℝ} (ha : 0 ≤ a)
    (ha1 : a < 1) :
    ∫⁻ y, ν (φ ⁻¹' Iic (φ y)) ^ (-a) ∂ν ≤ ENNReal.ofReal (1 - a)⁻¹ * ν univ ^ (1 - a) := by
  have h := TauCeti.lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow ν
    (u := fun y ↦ (ν (φ ⁻¹' Iic (φ y)))⁻¹) ha ha1 (W := 1) fun t ht ↦ by
      rw [mul_one, Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos ht]
      refine (measure_mono fun y hy ↦ ?_).trans (ν.measure_setOf_sublevel_le_le φ _)
      exact (ENNReal.lt_inv_iff_lt_inv.1 hy).le
  simpa only [ENNReal.inv_rpow, ← ENNReal.rpow_neg, div_one, ENNReal.one_rpow, mul_one,
    one_div] using h

end MeasureTheory.Measure

/-- If `g` is almost everywhere measurable, then almost everywhere `g` vanishes where its integral
over the sublevel set `{s | φ s ≤ φ t}` does. -/
theorem TauCeti.ae_eq_zero_of_setLIntegral_sublevel_eq_zero {μ : Measure α} {g : α → ℝ≥0∞}
    (φ : α → β) (hg : AEMeasurable g μ) :
    ∀ᵐ t ∂μ, ∫⁻ s in φ ⁻¹' Iic (φ t), g s ∂μ = 0 → g t = 0 := by
  refine nonpos_iff_eq_zero.1 (measure_le_of_forall_inter_preimage_Iic φ fun t ht ↦ ?_)
  obtain ⟨h0, -⟩ := Classical.not_imp.1 ht
  have h1 := (ae_restrict_iff₀ (p := fun s ↦ g s = 0)
    (hg.restrict.nullMeasurableSet_preimage (measurableSet_singleton 0))).1
    ((lintegral_eq_zero_iff' hg.restrict).1 h0)
  have hsub : {s | ¬(∫⁻ r in φ ⁻¹' Iic (φ s), g r ∂μ = 0 → g s = 0)} ∩ φ ⁻¹' Iic (φ t) ⊆
      {s | ¬(s ∈ φ ⁻¹' Iic (φ t) → g s = 0)} := fun s hs h ↦ hs.1 fun _ ↦ h hs.2
  exact (measure_mono hsub).trans_eq h1

end Sublevel

namespace TauCeti

variable {μ : Measure ℝ} {g : ℝ → ℝ≥0∞} {a : ℝ}

/-- For `0 ≤ a < 1` and `g` almost everywhere measurable on `(-∞, x]`,
`∫_{t ≤ x} g(t) (∫_{s ≤ t} g) ^ (-a) dμ(t) ≤ (1 - a)⁻¹ (∫_{t ≤ x} g) ^ (1 - a)`. -/
theorem setLIntegral_Iic_mul_rpow_neg_le (ha : 0 ≤ a) (ha1 : a < 1) (x : ℝ)
    (hg : AEMeasurable g (μ.restrict (Iic x))) :
    ∫⁻ t in Iic x, g t * (∫⁻ s in Iic t, g s ∂μ) ^ (-a) ∂μ ≤
      ENNReal.ofReal (1 - a)⁻¹ * (∫⁻ t in Iic x, g t ∂μ) ^ (1 - a) := by
  set ν := (μ.restrict (Iic x)).withDensity g
  have hν (t : ℝ) (ht : t ≤ x) : ν (id ⁻¹' Iic (id t)) = ∫⁻ s in Iic t, g s ∂μ := by
    rw [preimage_id, id, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict
      measurableSet_Iic, inter_eq_left.2 (Iic_subset_Iic.2 ht)]
  have hmono : Monotone fun t ↦ ν (id ⁻¹' Iic (id t)) := fun _ _ hst ↦
    measure_mono (Iic_subset_Iic.2 hst)
  calc _ = ∫⁻ t in Iic x, (g * fun t ↦ ν (id ⁻¹' Iic (id t)) ^ (-a)) t ∂μ :=
        setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
          simp only [Pi.mul_apply, hν t ht]
    _ = ∫⁻ t, ν (id ⁻¹' Iic (id t)) ^ (-a) ∂ν :=
        (lintegral_withDensity_eq_lintegral_mul₀ hg
          (hmono.measurable.pow_const _).aemeasurable).symm
    _ ≤ _ := (ν.lintegral_sublevel_rpow_neg_le id ha ha1).trans_eq (by
        rw [withDensity_apply _ .univ, Measure.restrict_univ])

/-- For `0 ≤ a < 1` and `g` almost everywhere measurable on `[x, ∞)`,
`∫_{t ≥ x} g(t) (∫_{s ≥ t} g) ^ (-a) dμ(t) ≤ (1 - a)⁻¹ (∫_{t ≥ x} g) ^ (1 - a)`. -/
theorem setLIntegral_Ici_mul_rpow_neg_le (ha : 0 ≤ a) (ha1 : a < 1) (x : ℝ)
    (hg : AEMeasurable g (μ.restrict (Ici x))) :
    ∫⁻ t in Ici x, g t * (∫⁻ s in Ici t, g s ∂μ) ^ (-a) ∂μ ≤
      ENNReal.ofReal (1 - a)⁻¹ * (∫⁻ t in Ici x, g t ∂μ) ^ (1 - a) := by
  -- Reflect the line.
  let e := MeasurableEquiv.neg ℝ
  have he (t : ℝ) : e ⁻¹' Iic t = Ici (-t) := by ext; simp [e]
  have hF (F : ℝ → ℝ≥0∞) (t : ℝ) : ∫⁻ s in Iic t, F s ∂μ.map e = ∫⁻ s in Ici (-t), F (-s) ∂μ := by
    rw [e.restrict_map, he, lintegral_map_equiv]
    rfl
  have h := setLIntegral_Iic_mul_rpow_neg_le (μ := μ.map e) (g := fun t ↦ g (-t)) ha ha1 (-x) (by
    rw [e.restrict_map, he, neg_neg, e.measurableEmbedding.aemeasurable_map_iff]
    simpa [Function.comp_def, e] using hg)
  simpa only [hF, neg_neg] using h

/-- `TauCeti.setLIntegral_Iic_mul_rpow_le` with a finite upper bound `c` of
`U x = ∫_{t ≤ x} u ^ q` in place of `U x` in the last factor. -/
private theorem setLIntegral_Iic_mul_rpow_le_of_le {p q : ℝ} (hpq : p.HolderConjugate q)
    {u : ℝ → ℝ≥0∞} (f : ℝ → ℝ≥0∞) {x : ℝ} (hu : AEMeasurable u (μ.restrict (Iic x)))
    {c : ℝ≥0} (hc : ∫⁻ t in Iic x, u t ^ q ∂μ ≤ c) :
    (∫⁻ t in Iic x, u t * f t ∂μ) ^ p ≤
      (∫⁻ t in Iic x, f t ^ p * (∫⁻ s in Iic t, u s ^ q ∂μ) ^ q⁻¹ ∂μ) *
        (ENNReal.ofReal q * (c : ℝ≥0∞) ^ q⁻¹) ^ (p / q) := by
  have hx := ne_top_of_le_ne_top ENNReal.coe_ne_top hc
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hU := monotone_setLIntegral_Iic (μ := μ) fun s ↦ u s ^ q
  have hsecond := setLIntegral_Iic_mul_rpow_neg_le hpq.inv_nonneg (inv_lt_one_of_one_lt₀ hpq.lt) x
    (hu.pow_const q)
  rw [hpq.one_sub_inv, inv_inv] at hsecond
  replace hsecond := hsecond.trans
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hc hpq.symm.inv_nonneg))
  -- Replace `f` by the quotient `k / u` of a measurable minorant `k` of `u f`.
  obtain ⟨k, hk, hkle, hkint⟩ := exists_measurable_le_lintegral_eq (μ := μ.restrict (Iic x))
    fun t ↦ u t * f t
  have hkf (t : ℝ) : k t / u t ≤ f t := ENNReal.div_le_of_le_mul' (hkle t)
  have hu0 := ae_eq_zero_of_setLIntegral_sublevel_eq_zero id (hu.pow_const q)
  have hutop := ae_lt_top' (hu.pow_const q) hx
  set U : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ s in Iic t, u s ^ q ∂μ
  have hUm (e : ℝ) : AEMeasurable (fun t ↦ U t ^ e) (μ.restrict (Iic x)) :=
    (hU.measurable.pow_const e).aemeasurable
  -- Hölder's inequality for `(k / u) U ^ e` and `u U ^ (-e)`, where `e = 1 / (p q)`.
  set e := p⁻¹ * q⁻¹
  have hep : e * p = q⁻¹ := by simp only [e]; field_simp
  have heq : -e * q = -p⁻¹ := by simp only [e]; field_simp
  have hsplit : ∫⁻ t in Iic x, k t ∂μ ≤
      ∫⁻ t in Iic x, ((fun t ↦ k t / u t * U t ^ e) * fun t ↦ u t * U t ^ (-e)) t ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hu0, hutop, ae_restrict_mem measurableSet_Iic] with t ht httop htx
    rw [preimage_id, id, Measure.restrict_restrict measurableSet_Iic,
      inter_eq_left.2 (Iic_subset_Iic.2 htx), ENNReal.rpow_eq_zero_iff_of_pos hq] at ht
    rcases eq_or_ne (u t) 0 with h | h
    · exact (hkle t).trans (by simp [h])
    · rw [Pi.mul_apply, mul_mul_mul_comm, ← ENNReal.rpow_add _ _ (fun h0 ↦ h (ht h0))
        (ne_top_of_le_ne_top hx (hU htx)), add_neg_cancel, ENNReal.rpow_zero, mul_one,
        ENNReal.div_mul_cancel h fun h0 ↦ by simp [h0, hq] at httop]
  have hholder := hsplit.trans <| ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (Iic x)) hpq
    ((hk.aemeasurable.div hu).mul (hUm e)) (hu.mul (hUm (-e)))
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    ← ENNReal.rpow_mul, hep, heq] at hholder
  calc (∫⁻ t in Iic x, u t * f t ∂μ) ^ p
      ≤ ((∫⁻ t in Iic x, f t ^ p * U t ^ q⁻¹ ∂μ) ^ (1 / p) *
          (ENNReal.ofReal q * (c : ℝ≥0∞) ^ q⁻¹) ^ (1 / q)) ^ p := by
        rw [hkint]
        refine ENNReal.rpow_le_rpow (hholder.trans ?_) hp.le
        gcongr with t
        exact hkf t
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp.ne', ENNReal.rpow_one, one_div_mul_eq_div]

/-- **Hölder's inequality with a cumulative weight.** Let `p` and `q` be conjugate exponents, let
`u` be almost everywhere measurable on `(-∞, x]` and write `U t = ∫_{s ≤ t} u ^ q`. Then
`(∫_{t ≤ x} u f) ^ p ≤ (∫_{t ≤ x} f ^ p U ^ (1 / q)) (q U(x) ^ (1 / q)) ^ (p / q)`, for every `f`,
measurable or not. -/
theorem setLIntegral_Iic_mul_rpow_le {p q : ℝ} (hpq : p.HolderConjugate q) {u : ℝ → ℝ≥0∞}
    (f : ℝ → ℝ≥0∞) (x : ℝ) (hu : AEMeasurable u (μ.restrict (Iic x))) :
    (∫⁻ t in Iic x, u t * f t ∂μ) ^ p ≤
      (∫⁻ t in Iic x, f t ^ p * (∫⁻ s in Iic t, u s ^ q ∂μ) ^ q⁻¹ ∂μ) *
        (ENNReal.ofReal q * (∫⁻ t in Iic x, u t ^ q ∂μ) ^ q⁻¹) ^ (p / q) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  rcases ne_or_eq (∫⁻ t in Iic x, u t ^ q ∂μ) ⊤ with hx | hx
  · simpa only [ENNReal.coe_toNNReal hx] using
      setLIntegral_Iic_mul_rpow_le_of_le hpq f hu (ENNReal.coe_toNNReal hx).ge
  rcases eq_or_ne (∫⁻ t in Iic x, f t ^ p * (∫⁻ s in Iic t, u s ^ q ∂μ) ^ q⁻¹ ∂μ) 0 with hK | hK
  swap
  · rw [hx, ENNReal.top_rpow_of_pos (inv_pos.2 hq), ENNReal.mul_top (ENNReal.ofReal_pos.2 hq).ne',
      ENNReal.top_rpow_of_pos (div_pos hp hq), ENNReal.mul_top hK]
    exact le_top
  -- The integral of `u f` vanishes, both where `U` is finite and where it is infinite.
  suffices h0 : ∫⁻ t in Iic x, u t * f t ∂μ = 0 by
    rw [h0, ENNReal.zero_rpow_of_pos hp]
    exact zero_le
  have hU := monotone_setLIntegral_Iic (μ := μ) fun s ↦ u s ^ q
  set S : Set ℝ := {t | ∫⁻ s in Iic t, u s ^ q ∂μ ≠ ⊤}
  have hS : MeasurableSet S := hU.measurable (measurableSet_singleton ⊤).compl
  rw [← lintegral_add_compl _ hS, add_eq_zero]
  constructor
  · rw [← withDensity_apply _ hS]
    refine nonpos_iff_eq_zero.1 (measure_le_of_forall_inter_preimage_Iic id fun t ht ↦ ?_)
    have htx : t ≤ x := le_of_not_ge fun h ↦ ht (top_unique (hx.ge.trans (hU h)))
    have hKt : ∫⁻ s in Iic t, f s ^ p * (∫⁻ r in Iic s, u r ^ q ∂μ) ^ q⁻¹ ∂μ = 0 :=
      nonpos_iff_eq_zero.1 ((lintegral_mono_set (Iic_subset_Iic.2 htx)).trans_eq hK)
    have h := setLIntegral_Iic_mul_rpow_le_of_le hpq f
      (hu.mono_measure (Measure.restrict_mono_set _ (Iic_subset_Iic.2 htx)))
      (ENNReal.coe_toNNReal ht).ge
    rw [hKt, zero_mul, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff_of_pos hp] at h
    refine (measure_mono inter_subset_right).trans_eq ?_
    rw [preimage_id, id, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, inter_eq_left.2 (Iic_subset_Iic.2 htx), h]
  · refine nonpos_iff_eq_zero.1 (le_trans ?_ ((setLIntegral_le_lintegral Sᶜ _).trans_eq hK))
    refine setLIntegral_mono' hS.compl fun t ht ↦ ?_
    rw [not_not.1 ht, ENNReal.top_rpow_of_pos (inv_pos.2 hq)]
    rcases eq_or_ne (f t) 0 with h | h
    · simp [h]
    · rw [ENNReal.mul_top ((ENNReal.rpow_eq_zero_iff_of_pos hp).not.2 h)]
      exact le_top

end TauCeti
