/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.OfReal
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Bounds for Mellin transforms on vertical strips

Absolute convergence at the two real endpoints implies absolute convergence throughout
the strip and bounds the transform uniformly there, as needed for three-lines arguments.
In particular absolute convergence at a point depends only on its real part.

`MellinConvergent.norm_mellin_sub_le` bounds `‖𝓜f(σ + iτ) - 𝓜f(σ' + iτ)‖` uniformly in `τ`.
On an open strip of absolute convergence, `TauCeti.equicontinuousAt_mellin` deduces
equicontinuity in `σ` for the family indexed by `τ`. This gives the equicontinuity needed
for the uniform Riemann–Lebesgue lemma.
-/

public section

open Complex Filter MeasureTheory Set

/-- The norm of the Mellin integrand on a closed strip is bounded by the sum of its norms
at the two real endpoints. -/
theorem TauCeti.norm_mellinIntegrand_le_on_strip {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (x : E) {a b u : ℝ} (hu : 0 < u) {s : ℂ} (hs : s.re ∈ Icc a b) :
    ‖(u : ℂ) ^ (s - 1) • x‖ ≤
      ‖(u : ℂ) ^ ((a : ℂ) - 1) • x‖ + ‖(u : ℂ) ^ ((b : ℂ) - 1) • x‖ := by
  simp only [norm_smul, ← add_mul, ← ofReal_one, ← ofReal_sub]
  refine mul_le_mul_of_nonneg_right (norm_ofReal_cpow_le_add_of_re_mem_Icc hu ?_) (norm_nonneg _)
  rw [sub_re, ofReal_re]
  exact ⟨sub_le_sub_right hs.1 1, sub_le_sub_right hs.2 1⟩

/-- Absolute convergence of the Mellin transform at `s` depends only on `s.re`. -/
theorem MellinConvergent.of_re_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {s t : ℂ} (hf : MellinConvergent f s) (h : t.re = s.re) :
    MellinConvergent f t := by
  have hm := hf.locallyIntegrableOn.aestronglyMeasurable
  rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hm] at hf ⊢
  rwa [h]

/-- Absolute convergence at both real edges gives absolute convergence at every point of the
closed vertical strip. -/
theorem MellinConvergent.of_re_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {a b : ℝ}
    (ha : MellinConvergent f a) (hb : MellinConvergent f b) {s : ℂ} (hs : s.re ∈ Icc a b) :
    MellinConvergent f s := by
  have ha' : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ ((a : ℂ) - 1) • f u) (Ioi 0) := ha
  have hm : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (s - a)) (Ioi 0) :=
    continuous_ofReal.continuousOn.cpow_const fun u hu ↦
      Or.inl (by simpa only [ofReal_re] using mem_Ioi.mp hu)
  refine (ha.norm.add hb.norm).mono' ?_ ?_
  · refine ((hm.aestronglyMeasurable measurableSet_Ioi).smul ha'.1).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    -- The measurable scalar action is pointwise; expose the two factors at `u`.
    change (u : ℂ) ^ (s - a) • ((u : ℂ) ^ ((a : ℂ) - 1) • f u) = (u : ℂ) ^ (s - 1) • f u
    rw [← mul_smul, ← cpow_add _ _ (ofReal_ne_zero.mpr (mem_Ioi.mp hu).ne'), sub_add_sub_cancel]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact TauCeti.norm_mellinIntegrand_le_on_strip (f u) hu hs

/-- Absolute convergence at `a` and `b` bounds the Mellin transform on the entire strip
`a ≤ Re s ≤ b`. -/
theorem MellinConvergent.exists_norm_mellin_le_on_strip {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {a b : ℝ}
    (ha : MellinConvergent f a) (hb : MellinConvergent f b) :
    ∃ C : ℝ, ∀ s : ℂ, s.re ∈ Icc a b → ‖mellin f s‖ ≤ C := by
  let p (s : ℂ) (u : ℝ) := ‖(u : ℂ) ^ (s - 1) • f u‖
  refine ⟨∫ u in Ioi 0, p a u + p b u, fun s hs ↦ ?_⟩
  rw [mellin]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (ha.of_re_mem_Icc hb hs).norm (ha.norm.add hb.norm) ?_)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  exact TauCeti.norm_mellinIntegrand_le_on_strip (f u) hu hs

open Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Asymptotics in
/-- A power bound at infinity gives a uniform bound for the Mellin integral over `(1, ∞)`
on any closed strip strictly to the left of `Re z = a`. -/
theorem TauCeti.exists_norm_integral_Ioi_cpow_smul_le_of_isBigO {g : ℝ → E} {a p q : ℝ}
    (hg : g =O[atTop] (· ^ (-a))) (hqa : q < a) :
    ∃ C : ℝ, ∀ z ∈ {z : ℂ | z.re ∈ Icc p q},
      ‖∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) • g t‖ ≤ C := by
  let f := (Ioi 1).indicator g
  have he : mellin f = fun z ↦ ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) • g t :=
    funext (mellin_indicator_Ioi g zero_le_one)
  by_cases hi : LocallyIntegrableOn f (Ioi 0); swap
  · refine ⟨0, fun z _ ↦ ?_⟩
    rw [← congrFun he z, mellin, integral_undef (fun hs ↦
      hi (MellinConvergent.locallyIntegrableOn (s := z) hs)), norm_zero]
  have hconv {σ : ℝ} (hσ : σ < a) : MellinConvergent f σ := by
    obtain ⟨ht, h₀⟩ := TauCeti.isBigO_indicator_Ioi_one hg (σ - 1)
    exact mellinConvergent_of_isBigO_rpow hi ht (by simpa using hσ) h₀ (by simp)
  obtain ⟨C, hC⟩ := (hconv ((min_le_right p q).trans_lt hqa)).exists_norm_mellin_le_on_strip
    (hconv hqa)
  rw [he] at hC
  exact ⟨C, fun z hz ↦ hC z ⟨(min_le_left _ _).trans hz.1, hz.2⟩⟩

/-- For `f ∈ X_σ ∩ X_{σ'}`, the Mellin transforms at `σ + iτ` and `σ' + iτ` differ by at most
`∫₀^∞ |x^{σ-1} - x^{σ'-1}| ‖f(x)‖ dx`, uniformly in `τ`. -/
theorem MellinConvergent.norm_mellin_sub_le {f : ℝ → E} {σ σ' : ℝ} (hσ : MellinConvergent f σ)
    (hσ' : MellinConvergent f σ') (τ : ℝ) :
    ‖mellin f (σ + τ * I) - mellin f (σ' + τ * I)‖ ≤
      ∫ x in Ioi 0, |x ^ (σ - 1) - x ^ (σ' - 1)| * ‖f x‖ := by
  rw [mellin, mellin, ← integral_sub (hσ.of_re_eq (by simp))
    (hσ'.of_re_eq (by simp))]
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_)
  simpa only [ofReal_sub, ofReal_one, add_sub_right_comm] using
    norm_ofReal_cpow_smul_sub_cpow_smul (mem_Ioi.mp hx) (σ - 1) (σ' - 1) τ (f x)

/-- If `f ∈ X_(a,b)` and `σ₀ ∈ (a, b)`, the family `σ ↦ 𝓜f(σ + iτ)` indexed by `τ : ℝ`
is equicontinuous at `σ₀`. -/
theorem TauCeti.equicontinuousAt_mellin {f : ℝ → E} {a b σ₀ : ℝ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (hσ₀ : σ₀ ∈ Ioo a b) :
    EquicontinuousAt (fun (τ σ : ℝ) ↦ mellin f (σ + τ * I)) σ₀ := by
  obtain ⟨a', ha', ha'σ⟩ := exists_between hσ₀.1
  obtain ⟨b', hσb', hb'⟩ := exists_between hσ₀.2
  have hX (σ : ℝ) (hσ : σ ∈ Icc a' b') : MellinConvergent f σ :=
    hf σ ⟨ha'.trans_le hσ.1, hσ.2.trans_lt hb'⟩
  have hmeas := (hf σ₀ hσ₀).locallyIntegrableOn.aestronglyMeasurable
  have hI (σ : ℝ) (hσ : σ ∈ Icc a' b') :
      IntegrableOn (fun x : ℝ ↦ x ^ (σ - 1) * ‖f x‖) (Ioi 0) := by
    have := (mellin_convergent_iff_norm subset_rfl measurableSet_Ioi hmeas).1 (hX σ hσ)
    rwa [ofReal_re] at this
  -- The integral bounding the difference vanishes at σ₀ and is continuous there.
  have hD : ContinuousAt (fun σ ↦ ∫ x in Ioi 0, |x ^ (σ - 1) - x ^ (σ₀ - 1)| * ‖f x‖) σ₀ := by
    refine continuousAt_of_dominated (bound := fun x ↦ x ^ (a' - 1) * ‖f x‖ +
        x ^ (b' - 1) * ‖f x‖) (Eventually.of_forall fun σ ↦ ?_) ?_
      ((hI a' (left_mem_Icc.2 (ha'σ.trans hσb').le)).add
        (hI b' (right_mem_Icc.2 (ha'σ.trans hσb').le))) ?_
    · exact (by fun_prop : Measurable fun x : ℝ ↦
        |x ^ (σ - 1) - x ^ (σ₀ - 1)|).aestronglyMeasurable.mul hmeas.norm
    · filter_upwards [Ioo_mem_nhds ha'σ hσb'] with σ hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hle (c : ℝ) (hc : c ∈ Ioo a' b') : x ^ (c - 1) ≤ x ^ (a' - 1) + x ^ (b' - 1) :=
        Real.rpow_le_rpow_add_rpow_of_mem_Icc hx ⟨by linarith [hc.1], by linarith [hc.2]⟩
      rw [Real.norm_of_nonneg (by positivity), ← add_mul]
      exact mul_le_mul_of_nonneg_right
        (abs_sub_le_of_nonneg_of_le (Real.rpow_nonneg hx.le _) (hle σ hσ)
          (Real.rpow_nonneg hx.le _) (hle σ₀ ⟨ha'σ, hσb'⟩)) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (((Real.continuousAt_const_rpow hx.ne').comp
        (continuousAt_id.sub continuousAt_const)).sub continuousAt_const).abs.mul
          continuousAt_const
  refine Metric.equicontinuousAt_of_continuity_modulus
    (fun σ ↦ ∫ x in Ioi 0, |x ^ (σ - 1) - x ^ (σ₀ - 1)| * ‖f x‖) ?_ _ ?_
  · simpa using hD.tendsto
  filter_upwards [Ioo_mem_nhds ha'σ hσb'] with σ hσ τ
  rw [dist_comm, dist_eq_norm]
  exact (hX σ (Ioo_subset_Icc_self hσ)).norm_mellin_sub_le (hX σ₀ ⟨ha'σ.le, hσb'.le⟩) τ
