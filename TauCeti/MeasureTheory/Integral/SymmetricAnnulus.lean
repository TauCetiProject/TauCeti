/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals over symmetric annuli of the line

Principal values with two cutoffs are limits of integrals over the symmetric annuli
`{t | ε < |t| ∧ |t| < R}` of the line. Such an integral is the difference of the integrals over
`[-R, R]` and `[-ε, ε]` (`TauCeti.setIntegral_lt_abs_lt_eq_sub`). For a locally integrable function
the inner integral vanishes in the limit `ε → 0⁺`, so the integrals over the annuli converge, for
independent cutoffs, as soon as the symmetric integrals over `[-R, R]` do
(`TauCeti.tendsto_setIntegral_lt_abs_lt`).
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}

/-- The integral over the symmetric annulus `{t | ε < |t| ∧ |t| < R}` is the difference of the
integrals over the symmetric intervals of radii `R` and `ε`. -/
theorem setIntegral_lt_abs_lt_eq_sub {ε R : ℝ} (hε : 0 ≤ ε) (hεR : ε ≤ R)
    (hg : IntegrableOn g (Icc (-R) R)) :
    ∫ t in {t : ℝ | ε < |t| ∧ |t| < R}, g t = (∫ t in (-R)..R, g t) - ∫ t in (-ε)..ε, g t := by
  have hset : {t : ℝ | ε < |t| ∧ |t| < R} = Ioo (-R) R \ Icc (-ε) ε := by
    ext t
    rw [mem_ofPred_eq, Set.mem_sdiff, mem_Ioo, mem_Icc, ← abs_lt, ← abs_le, not_le, and_comm]
  rcases hεR.eq_or_lt with rfl | hlt
  · have hempty : Ioo (-ε) ε \ Icc (-ε) ε = ∅ := sdiff_eq_empty.2 Ioo_subset_Icc_self
    rw [hset, hempty, setIntegral_empty, sub_self]
  · rw [hset, setIntegral_sdiff measurableSet_Icc (hg.mono_set Ioo_subset_Icc_self)
        (Icc_subset_Ioo (neg_lt_neg hlt) hlt),
      ← integral_Ioc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]

/-- If the integrals of a locally integrable function over `[-R, R]` converge as `R → ∞`, then its
integrals over the annuli `{t | ε < |t| ∧ |t| < R}` converge to the same limit when `ε → 0⁺` and
`R → ∞` independently. -/
theorem tendsto_setIntegral_lt_abs_lt (hg : LocallyIntegrable g) {L : E}
    (h : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, g t) atTop (𝓝 L)) :
    Tendsto (fun r : ℝ × ℝ ↦ ∫ t in {t : ℝ | r.1 < |t| ∧ |t| < r.2}, g t)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 L) := by
  have hint (a b : ℝ) : IntervalIntegrable g volume a b :=
    (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hinner : Tendsto (fun ε : ℝ ↦ ∫ t in (-ε)..ε, g t) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun ε : ℝ ↦ ∫ t in (-ε)..ε, g t := by
      have hprim := intervalIntegral.continuous_primitive hint 0
      refine (hprim.sub (hprim.comp continuous_neg)).congr fun ε ↦ ?_
      exact intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsub := (h.comp tendsto_snd).sub (hinner.comp (tendsto_fst (g := (atTop : Filter ℝ))))
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) (eventually_ge_atTop (1 : ℝ))]
    with r hr
  exact (setIntegral_lt_abs_lt_eq_sub hr.1.1.le (hr.1.2.le.trans hr.2)
    (hg.integrableOn_isCompact isCompact_Icc)).symm

end TauCeti
