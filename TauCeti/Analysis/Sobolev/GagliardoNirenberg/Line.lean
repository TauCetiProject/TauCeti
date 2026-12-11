/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, PDEAtlas Team
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# The Gagliardo–Nirenberg inequality in dimension one

Let `F` be a real normed space, for instance `ℂ`. A function `u ∈ L²(ℝ, F)` with a weak
derivative `u' ∈ L²` satisfies

`‖u‖_∞ ≤ ‖u‖₂ ^ (1 / 2) ‖u'‖₂ ^ (1 / 2)`,

and, by interpolation between `L²` and `L^∞`, for every `2 ≤ p ≤ ∞`,

`‖u‖_p ≤ ‖u‖₂ ^ (1 / 2 + 1 / p) ‖u'‖₂ ^ (1 / 2 - 1 / p)`.

The constant `1` is sharp in the first inequality. The proof is pointwise. Composing with a
norming functional from the Hahn–Banach theorem reduces it to real-valued functions, or more
generally to functions valued in a real inner product space. There, for the continuous
representative `v` of `u`, `‖v‖²` is absolutely continuous with derivative `2 ⟪v, u'⟫`, so

`‖v x‖² = ‖v a‖² + ∫ t in a..x, 2 ⟪v t, u' t⟫ = ‖v b‖² - ∫ t in x..b, 2 ⟪v t, u' t⟫`

for `a ≤ x ≤ b`. Since `v ∈ L²`, both `a` and `b` can be chosen with `‖v a‖²` and `‖v b‖²` as
small as we like, and averaging the two identities gives `‖v x‖² ≤ ∫ ‖v‖ ‖u'‖ ≤ ‖u‖₂ ‖u'‖₂` by
the Cauchy–Schwarz inequality.

In dimension `d ≥ 2` the inequality `‖u‖_p ≤ C ‖u‖₂ ^ (1 - θ) ‖∇u‖₂ ^ θ` is
`TauCeti.HasWeakFDerivOn.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow` (`d ≥ 3`) and
`TauCeti.HasWeakFDerivOn.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_two`
(`d = 2`). The last result below is the case `d = 1` on a one-dimensional real inner product
space `E`, in the same form.

## Main results

* `TauCeti.HasWeakLineDerivOn.enorm_sq_le_eLpNorm_mul_eLpNorm`: the pointwise bound
  `‖v x‖² ≤ ‖u‖₂ ‖u'‖₂` for the continuous representative `v` of `u`.
* `TauCeti.HasWeakLineDerivOn.eLpNorm_top_le_eLpNorm_rpow_mul_eLpNorm_rpow`:
  `‖u‖_∞ ≤ ‖u‖₂ ^ (1 / 2) ‖u'‖₂ ^ (1 / 2)`.
* `TauCeti.HasWeakLineDerivOn.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`:
  `‖u‖_p ≤ ‖u‖₂ ^ (1 / 2 + 1 / p) ‖u'‖₂ ^ (1 / 2 - 1 / p)` for `2 ≤ p ≤ ∞`.
* `TauCeti.HasWeakFDerivOn.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_one`: the same
  inequality for a weak derivative `U` on a real inner product space `E` of dimension one.

## Provenance

The pointwise bound follows the proof of `sq_apply_le_l2_mul_l2` in the PDEAtlas project
(`github.com/lean-dojo/PDEAtlas`, Apache-2.0), at commit `69b65dd`, file
`PDE/Spaces/Sobolev/Inequalities/Morrey/FiniteExponent/OneDimensional/WeakProductBound.lean`,
where it is proved for real-valued functions. Here it is restated for
functions valued in a real inner product space, on the weak derivatives of
`TauCeti/Analysis/Sobolev/WeakDeriv/Interval.lean`, and extended to real normed spaces by the
Hahn–Banach theorem.

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Theorem 1.3.7.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 8.8.
-/

public section

open MeasureTheory Module Set Filter
open scoped ENNReal InnerProductSpace

namespace TauCeti

section InnerProductSpace

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {u u' v : ℝ → G}

omit [InnerProductSpace ℝ G] in
/-- A function in `L²(ℝ)` takes values of arbitrarily small norm on every set of infinite
measure. -/
private theorem exists_mem_norm_sq_lt (hv : MemLp v 2) {ε : ℝ} (hε : 0 < ε) {s : Set ℝ}
    (hs : volume s = ∞) : ∃ t ∈ s, ‖v t‖ ^ 2 < ε := by
  have hv' := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have hfin := hv'.measure_norm_ge_lt_top hε
  by_contra! h
  exact (measure_mono (fun t ht ↦ by simpa using h t ht) |>.trans_lt hfin).ne hs

/-- The fundamental theorem of calculus for `‖v‖²`, where `v` is a continuous representative of
a function with weak derivative `u'`. -/
private theorem HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_integral
    (h : HasWeakLineDerivOn volume ⊤ u u' 1) (hv : Continuous v) (hae : u =ᵐ[volume] v)
    {a b : ℝ} (hab : a ≤ b) :
    ‖v b‖ ^ 2 - ‖v a‖ ^ 2 = ∫ t in a..b, 2 * ⟪v t, u' t⟫_ℝ := by
  have hu' : IntegrableOn u' (Ioo a b) :=
    (h.locallyIntegrableOn_deriv.integrableOn_compact_subset (fun _ _ ↦ trivial)
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hac := (h.mono (Ω' := ⟨Ioo a b, isOpen_Ioo⟩) le_top).absolutelyContinuousOnInterval hu'
    hv.continuousOn (ae_restrict_of_ae hae) hab
  have := hac.integral_fderiv_apply_eq_sub ((h.ae_hasDerivAt_top hv hae).mono fun t ht _ ↦ ht)
    (contDiff_norm_sq ℝ)
  simpa [fderiv_norm_sq_apply] using this.symm

/-- The pointwise bound `‖v x‖² ≤ ∫ ‖v‖ ‖u'‖` for a continuous representative `v ∈ L²` of a
function with weak derivative `u'`. -/
private theorem HasWeakLineDerivOn.norm_sq_le_integral_norm_mul_norm
    (h : HasWeakLineDerivOn volume ⊤ u u' 1) (hv2 : MemLp v 2)
    (hg : Integrable fun t ↦ ‖v t‖ * ‖u' t‖) (hv : Continuous v) (hae : u =ᵐ[volume] v)
    (x : ℝ) : ‖v x‖ ^ 2 ≤ ∫ t, ‖v t‖ * ‖u' t‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a, ha, hva⟩ := exists_mem_norm_sq_lt hv2 hε (s := Iio x) Real.volume_Iio
  obtain ⟨b, hb, hvb⟩ := exists_mem_norm_sq_lt hv2 hε (s := Ioi x) Real.volume_Ioi
  have hgi (c d : ℝ) : IntervalIntegrable (fun t ↦ ‖v t‖ * ‖u' t‖) volume c d :=
    hg.intervalIntegrable
  -- Each half of the line contributes at most twice its share of `∫ ‖v‖ ‖u'‖`.
  have hle {c d : ℝ} (hcd : c ≤ d) :
      |∫ t in c..d, 2 * ⟪v t, u' t⟫_ℝ| ≤ 2 * ∫ t in c..d, ‖v t‖ * ‖u' t‖ := by
    rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hcd (ae_of_all _ fun t _ ↦ ?_)
      ((hgi c d).const_mul 2)
    rw [norm_mul, Real.norm_two]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) zero_le_two
  have hsplit : (∫ t in a..x, ‖v t‖ * ‖u' t‖) + ∫ t in x..b, ‖v t‖ * ‖u' t‖ ≤
      ∫ t, ‖v t‖ * ‖u' t‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hgi a x) (hgi x b),
      intervalIntegral.integral_of_le ((mem_Iio.1 ha).le.trans (mem_Ioi.1 hb).le)]
    exact setIntegral_le_integral hg (ae_of_all _ fun t ↦ by positivity)
  have h₁ := h.norm_sq_sub_norm_sq_eq_integral hv hae (mem_Iio.1 ha).le
  have h₂ := h.norm_sq_sub_norm_sq_eq_integral hv hae (mem_Ioi.1 hb).le
  have h₃ := abs_le.1 (hle (mem_Iio.1 ha).le)
  have h₄ := abs_le.1 (hle (mem_Ioi.1 hb).le)
  linarith [h₃.2, h₄.1]

/-- The pointwise bound `‖v x‖² ≤ ‖u‖₂ ‖u'‖₂` for functions valued in a real inner product
space. -/
private theorem HasWeakLineDerivOn.enorm_sq_le_eLpNorm_mul_eLpNorm_of_inner
    (h : HasWeakLineDerivOn volume ⊤ u u' 1) (hu : MemLp u 2) (hv : Continuous v)
    (hae : u =ᵐ[volume] v) (x : ℝ) :
    ‖v x‖ₑ ^ 2 ≤ eLpNorm u 2 volume * eLpNorm u' 2 volume := by
  have hv2 : MemLp v 2 := hu.ae_eq hae
  by_cases hu0 : eLpNorm u 2 volume = 0
  · -- Then `u = 0` almost everywhere, so its continuous representative vanishes.
    rw [eLpNorm_eq_zero_iff two_ne_zero] at hu0
    have hv0 : v = 0 := (hv.ae_eq_iff_eq volume continuous_const).1 (hae.symm.trans hu0)
    simp [hv0]
  by_cases hu'top : eLpNorm u' 2 volume = ∞
  · simp [hu'top, ENNReal.mul_top hu0]
  have hu' : MemLp u' 2 := lt_top_iff_ne_top.2 hu'top
  have hg : Integrable fun t ↦ ‖v t‖ * ‖u' t‖ := hv2.norm.integrable_mul hu'.norm
  -- Hölder's inequality bounds `∫ ‖v‖ ‖u'‖` by `‖u‖₂ ‖u'‖₂`.
  have hH := enorm_integral_mul_le (μ := volume) (p := 2) (q := 2) (u := fun t ↦ ‖v t‖)
    (v := fun t ↦ ‖u' t‖)
  rw [eLpNorm_norm _ hv2.aestronglyMeasurable, eLpNorm_norm _ hu'.aestronglyMeasurable,
    ← eLpNorm_congr_ae hae,
    Real.eNorm_of_nonneg (integral_nonneg fun t ↦ by positivity)] at hH
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal (h.norm_sq_le_integral_norm_mul_norm hv2 hg hv hae x)).trans hH

end InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u u' v : ℝ → F}

/-- **The pointwise Gagliardo–Nirenberg bound on the line.** If `u ∈ L²(ℝ)` has weak derivative
`u'` on `ℝ` and `v` is a continuous representative of `u`, then `‖v x‖² ≤ ‖u‖₂ ‖u'‖₂` for
every `x`. The constant `1` is sharp. -/
theorem HasWeakLineDerivOn.enorm_sq_le_eLpNorm_mul_eLpNorm
    (h : HasWeakLineDerivOn volume ⊤ u u' 1) (hu : MemLp u 2) (hv : Continuous v)
    (hae : u =ᵐ[volume] v) (x : ℝ) :
    ‖v x‖ₑ ^ 2 ≤ eLpNorm u 2 volume * eLpNorm u' 2 volume := by
  -- A norming functional `L` at `v x` reduces the bound to the real-valued function `L ∘ u`.
  obtain ⟨L, hL, hLx⟩ := exists_dual_vector'' ℝ (v x)
  have hLy (y : F) : ‖L y‖ ≤ ‖y‖ :=
    (L.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have hu' : AEStronglyMeasurable u' volume := by
    simpa using h.locallyIntegrableOn_deriv.aestronglyMeasurable
  calc ‖v x‖ₑ ^ 2 = ‖L (v x)‖ₑ ^ 2 := by rw [hLx]; simp
    _ ≤ eLpNorm (fun t ↦ L (u t)) 2 volume * eLpNorm (fun t ↦ L (u' t)) 2 volume :=
        (h.clm_comp L).enorm_sq_le_eLpNorm_mul_eLpNorm_of_inner (L.comp_memLp' hu)
          (L.continuous.comp hv) (hae.fun_comp L) x
    _ ≤ eLpNorm u 2 volume * eLpNorm u' 2 volume :=
        mul_le_mul' (eLpNorm_mono (L.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
          fun t ↦ hLy (u t))
          (eLpNorm_mono (L.continuous.comp_aestronglyMeasurable hu') fun t ↦ hLy (u' t))

/-- **The Gagliardo–Nirenberg inequality on the line at `p = ∞`.** A function `u ∈ L²(ℝ)` with
weak derivative `u'` on `ℝ` satisfies `‖u‖_∞ ≤ ‖u‖₂ ^ (1 / 2) ‖u'‖₂ ^ (1 / 2)`. The constant `1`
is sharp. -/
theorem HasWeakLineDerivOn.eLpNorm_top_le_eLpNorm_rpow_mul_eLpNorm_rpow
    (h : HasWeakLineDerivOn volume ⊤ u u' 1) (hu : MemLp u 2) :
    eLpNorm u ∞ volume ≤ eLpNorm u 2 volume ^ (2⁻¹ : ℝ) * eLpNorm u' 2 volume ^ (2⁻¹ : ℝ) := by
  have := h.completeSpace
  obtain ⟨c, hc⟩ := h.exists_ae_eq_add_intervalIntegral_top 0
  have hint (a b : ℝ) : IntervalIntegrable u' volume a b :=
    (h.locallyIntegrableOn_deriv.integrableOn_compact_subset (fun _ _ ↦ trivial)
      isCompact_uIcc).intervalIntegrable
  have hv : Continuous fun t ↦ c + ∫ s in 0..t, u' s :=
    continuous_const.add (intervalIntegral.continuous_primitive hint 0)
  rw [eLpNorm_congr_ae hc, eLpNorm_exponent_top hv.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_le_rpow_iff two_pos,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_two]
  exact h.enorm_sq_le_eLpNorm_mul_eLpNorm hu hv hc x

private theorem toReal_inv_le_inv_two {p : ℝ≥0∞} (hp : 2 ≤ p) : p.toReal⁻¹ ≤ 2⁻¹ := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · simp
  exact inv_anti₀ two_pos (by simpa using ENNReal.toReal_mono hp' hp)

/-- **The Gagliardo–Nirenberg inequality on the line.** For `2 ≤ p ≤ ∞`, a function `u ∈ L²(ℝ)`
with weak derivative `u'` on `ℝ` satisfies

`‖u‖_p ≤ ‖u‖₂ ^ (1 / 2 + 1 / p) ‖u'‖₂ ^ (1 / 2 - 1 / p)`.

It follows from the case `p = ∞`,
`TauCeti.HasWeakLineDerivOn.eLpNorm_top_le_eLpNorm_rpow_mul_eLpNorm_rpow`, by interpolation
between `L²` and `L^∞`. -/
theorem HasWeakLineDerivOn.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow
    (h : HasWeakLineDerivOn volume ⊤ u u' 1) (hu : MemLp u 2) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    eLpNorm u p volume ≤
      eLpNorm u 2 volume ^ (2⁻¹ + p.toReal⁻¹) * eLpNorm u' 2 volume ^ (2⁻¹ - p.toReal⁻¹) := by
  have hp₂ := toReal_inv_le_inv_two hp
  have hθ : 1 - 2 * p.toReal⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [inv_nonneg.2 p.toReal_nonneg]⟩
  have hpθ : p⁻¹ = ENNReal.ofReal (1 - (1 - 2 * p.toReal⁻¹)) * 2⁻¹ +
      ENNReal.ofReal (1 - 2 * p.toReal⁻¹) * ∞⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, sub_sub_cancel, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, mul_right_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_mul, ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2
        (two_pos.trans_le hp).ne')]
  calc eLpNorm u p volume
      ≤ eLpNorm u 2 volume ^ (1 - (1 - 2 * p.toReal⁻¹)) *
          eLpNorm u ∞ volume ^ (1 - 2 * p.toReal⁻¹) :=
        MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ hpθ
    _ ≤ eLpNorm u 2 volume ^ (1 - (1 - 2 * p.toReal⁻¹)) *
          (eLpNorm u 2 volume ^ (2⁻¹ : ℝ) * eLpNorm u' 2 volume ^ (2⁻¹ : ℝ)) ^
            (1 - 2 * p.toReal⁻¹) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow
          (h.eLpNorm_top_le_eLpNorm_rpow_mul_eLpNorm_rpow hu) hθ.1) _
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _
            (by linarith [inv_nonneg.2 p.toReal_nonneg])
            (by linarith [inv_nonneg.2 p.toReal_nonneg])]
        congr 2 <;> ring

/-- **The Gagliardo–Nirenberg inequality in dimension one.** Let `E` be a real inner product space
of dimension one. For `2 ≤ p ≤ ∞`, a field `u ∈ L²(E)` with values in a real normed space and
with a weak derivative `U` on `E` satisfies

`‖u‖_p ≤ ‖u‖₂ ^ (1 / 2 + 1 / p) ‖U‖₂ ^ (1 / 2 - 1 / p)`,

where `‖U‖₂` is the `L²` norm of the pointwise operator norm. For `p = ∞` this is
`‖u‖_∞ ≤ ‖u‖₂ ^ (1 / 2) ‖U‖₂ ^ (1 / 2)`. -/
theorem HasWeakFDerivOn.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hE : finrank ℝ E = 1) {p : ℝ≥0∞} (hp : 2 ≤ p)
    {u : E → F} {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) :
    eLpNorm u p volume ≤
      eLpNorm u 2 volume ^ (2⁻¹ + p.toReal⁻¹) * eLpNorm U 2 volume ^ (2⁻¹ - p.toReal⁻¹) := by
  -- Identify `E` with `ℝ` by a linear isometry `e`, which carries volume to volume.
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hb : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, hw]
  have hspan : ℝ ∙ (‖w‖⁻¹ • w) = ⊤ := (Submodule.span_singleton_eq_top_iff ℝ _).2
    (exists_smul_eq_of_finrank_eq_one hE (by simpa using hw))
  let e : ℝ ≃ₗᵢ[ℝ] E :=
    (LinearIsometryEquiv.toSpanUnitSingleton _ hb).trans (LinearIsometryEquiv.ofTop _ _ hspan)
  have he : MeasurePreserving e.toContinuousLinearEquiv := e.measurePreserving
  have hU : AEStronglyMeasurable U volume := by
    simpa using hu.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hl := (hu.comp_continuousLinearEquiv (U := ⊤) e.toContinuousLinearEquiv he
    fun _ _ ↦ trivial).hasWeakLineDerivOn 1
  have key := hl.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (hu2.comp_measurePreserving he) hp
  rw [eLpNorm_comp_measurePreserving hu2.aestronglyMeasurable he,
    eLpNorm_comp_measurePreserving hu2.aestronglyMeasurable he] at key
  refine key.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_
    (sub_nonneg.2 (toReal_inv_le_inv_two hp))) _)
  -- In the direction `e 1`, a unit vector, the derivative is bounded by the operator norm.
  calc _ ≤ eLpNorm (U ∘ e.toContinuousLinearEquiv) 2 volume :=
        eLpNorm_mono (by simpa using hl.locallyIntegrableOn_deriv.aestronglyMeasurable)
          fun x ↦ by simpa using (U (e x)).le_opNorm (e 1)
    _ = eLpNorm U 2 volume := eLpNorm_comp_measurePreserving hU he

end TauCeti
