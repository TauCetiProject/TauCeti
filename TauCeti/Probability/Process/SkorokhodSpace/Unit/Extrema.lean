/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.MaxJump
public import TauCeti.Probability.Process.SkorokhodSpace.Path.Inf
public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Restriction

import TauCeti.Data.Real.Supremum
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRightLim
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Extrema and the largest jump of càdlàg paths on the unit interval

For real càdlàg paths `f` on the unit interval, the supremum `⨆ t, f t` and the infimum `⨅ t, f t`
are Lipschitz functions of `f` for Billingsley's J1 distance, with constant `1`. For paths in any
pseudo-metric space, the largest jump `TauCeti.CadlagUnit.maxJump f` is Lipschitz with constant `2`.
In particular these functionals are continuous at every path. On the half-line, the supremum and the
largest jump up to a fixed time `T` are continuous at paths continuous at `T`
(`TauCeti.Cadlag.continuousAt_runningSup_apply`, `TauCeti.Cadlag.continuousAt_maxJump_apply`), but
need not be at a path that jumps at `T`: time changes of `[0,1]` fix the final time, while time
changes of the half-line need not fix `T`.

The largest jump of a half-line path `x` on `[0, T]` is that of its rescaled restriction
`x.restrictUnit T` to the unit interval, and for real paths so are the supremum and the infimum.

## Main declarations

* `TauCeti.CadlagUnit.maxJump`: the largest jump of a path on the unit interval.
* `TauCeti.CadlagUnit.dist_iSup_le`, `TauCeti.CadlagUnit.dist_iInf_le`,
  `TauCeti.CadlagUnit.dist_maxJump_le`: the Lipschitz bounds.
* `TauCeti.CadlagUnit.continuous_iSup`, `TauCeti.CadlagUnit.continuous_iInf`,
  `TauCeti.CadlagUnit.continuous_maxJump`: continuity for the J1 topology.
* `TauCeti.Cadlag.iSup_restrictUnit`, `TauCeti.Cadlag.iInf_restrictUnit`,
  `TauCeti.Cadlag.maxJump_restrictUnit`, `TauCeti.Cadlag.maxJump_extendUnit`: comparison with the
  half-line.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  Example 12.1, p. 125, for the largest jump.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`, `BGW/Skorokhod/Jump.lean`: an earlier
  formalization for real paths on `[0,T]`, with the largest jump `BGW.Skorokhod.maxAbsJump` and its
  Lipschitz bound `BGW.Skorokhod.lipschitzWith_two_maxAbsJump` (statement reference only).
-/

public section

open Function Set
open scoped NNReal unitInterval

namespace TauCeti

namespace Cadlag

/-- The supremum of the rescaled restriction to `[0, T]` is the running supremum at `T`. -/
theorem iSup_restrictUnit (x : Cadlag ℝ) (T : ℝ≥0) :
    ⨆ s, restrictUnit T x s = x.runningSup T := by
  rw [runningSup_apply, ← unitInterval.range_mul_toNNReal, ← range_comp, sSup_range]
  simp only [restrictUnit_apply, comp_def]

/-- The infimum of the rescaled restriction to `[0, T]` is the infimum of the path over
`[0, T]`. -/
theorem iInf_restrictUnit (x : Cadlag ℝ) (T : ℝ≥0) :
    ⨅ s, restrictUnit T x s = x.pathInf 0 T := by
  have h : Icc 0 T = range fun s ↦ T * unitInterval.toNNReal s := by
    rw [unitInterval.range_mul_toNNReal, ← Icc_bot, bot_eq_zero]
  rw [pathInf_def, h, ← range_comp, sInf_range]
  simp only [restrictUnit_apply, comp_def]

end Cadlag

namespace CadlagUnit

section Extrema

/-- The suprema of two paths are at most their J1 distance apart. -/
theorem dist_iSup_le (f g : CadlagUnit ℝ) : dist (⨆ t, f t) (⨆ t, g t) ≤ dist f g := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, -, hr⟩ := exists_orderIso_of_dist_lt hc
  simp only [Real.dist_eq] at hr
  rw [← r.surjective.iSup_comp g]
  simpa only [image_univ, sSup_range, Real.dist_eq] using
    Real.abs_sSup_image_sub_sSup_image_le_of_abs_le (U := univ) (dist_nonneg.trans hc.le)
      fun t _ ↦ (hr t).le

/-- The infima of two paths are at most their J1 distance apart. -/
theorem dist_iInf_le (f g : CadlagUnit ℝ) : dist (⨅ t, f t) (⨅ t, g t) ≤ dist f g := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, -, hr⟩ := exists_orderIso_of_dist_lt hc
  simp only [Real.dist_eq] at hr
  rw [← r.surjective.iInf_comp g]
  simpa only [image_univ, sInf_range, Real.dist_eq] using
    Real.abs_sInf_image_sub_sInf_image_le_of_abs_le (U := univ) (dist_nonneg.trans hc.le)
      fun t _ ↦ (hr t).le

/-- The supremum of a path is a J1-continuous function of the path. -/
theorem continuous_iSup : Continuous fun f : CadlagUnit ℝ ↦ ⨆ t, f t :=
  (LipschitzWith.mk_one dist_iSup_le).continuous

/-- The infimum of a path is a J1-continuous function of the path. -/
theorem continuous_iInf : Continuous fun f : CadlagUnit ℝ ↦ ⨅ t, f t :=
  (LipschitzWith.mk_one dist_iInf_le).continuous

end Extrema

section MaxJump

variable {E : Type*} [PseudoMetricSpace E] {f : CadlagUnit E} {a : ℝ}

/-- The largest jump of `f`, including a possible jump at the final time `1`. -/
noncomputable def maxJump (f : CadlagUnit E) : ℝ :=
  ⨆ t, f.jumpSize t

/-- The largest jump is the supremum of the jump sizes. -/
theorem maxJump_def (f : CadlagUnit E) : f.maxJump = ⨆ t, f.jumpSize t := (rfl)

/-- The largest jump of the rescaled restriction to `[0, T]` is the largest jump of the path up
to `T`. -/
@[simp] theorem _root_.TauCeti.Cadlag.maxJump_restrictUnit (x : Cadlag E) (T : ℝ≥0) :
    (x.restrictUnit T).maxJump = x.maxJump T := by
  have h : x.maxJump T = sSup (x.jumpSize '' Iic T) := by rw [Cadlag.maxJump_def, sSup_image']
  rw [maxJump_def, h, ← unitInterval.range_mul_toNNReal, ← range_comp, sSup_range]
  simp only [Cadlag.jumpSize_restrictUnit, comp_def]

/-- The largest jump of the extension up to time `1` is the largest jump of the path. -/
@[simp] theorem _root_.TauCeti.Cadlag.maxJump_extendUnit (f : CadlagUnit E) :
    (Cadlag.extendUnit f).maxJump 1 = f.maxJump := by
  rw [← Cadlag.maxJump_restrictUnit, Cadlag.restrictUnit_one_extendUnit]

/-- The largest jump is bounded by `a` exactly when every jump is. -/
theorem maxJump_le_iff : f.maxJump ≤ a ↔ ∀ t, f.jumpSize t ≤ a := by
  rw [← Cadlag.maxJump_extendUnit, Cadlag.maxJump_le_iff]
  simp only [← unitInterval.mem_range_toNNReal, forall_mem_range,
    Cadlag.jumpSize_extendUnit]

/-- The largest jump exceeds `a` exactly when some jump does. -/
theorem lt_maxJump_iff : a < f.maxJump ↔ ∃ t, a < f.jumpSize t := by
  simpa only [not_le, not_forall] using maxJump_le_iff.not

/-- Every jump is bounded by the largest jump. -/
theorem le_maxJump (f : CadlagUnit E) (t : I) : f.jumpSize t ≤ f.maxJump :=
  maxJump_le_iff.1 le_rfl t

/-- The largest jump is nonnegative. -/
@[simp] theorem maxJump_nonneg (f : CadlagUnit E) : 0 ≤ f.maxJump :=
  (f.jumpSize_nonneg 0).trans (f.le_maxJump 0)

/-- The largest jump vanishes exactly when the path is continuous. -/
@[simp] theorem maxJump_eq_zero_iff : f.maxJump = 0 ↔ Continuous f := by
  simp only [continuous_iff_continuousAt, ← jumpSize_eq_zero_iff,
    ← (f.jumpSize_nonneg _).ge_iff_eq', ← f.maxJump_nonneg.ge_iff_eq', maxJump_le_iff]

/-- The largest jump of a constant path is zero. -/
@[simp] theorem maxJump_const (e : E) : (const e).maxJump = 0 := by
  rw [maxJump_def]
  simp

/-- The largest jump is attained. -/
theorem exists_jumpSize_eq_maxJump (f : CadlagUnit E) : ∃ t, f.jumpSize t = f.maxJump := by
  obtain ⟨t, ht, h⟩ := (Cadlag.extendUnit f).exists_jumpSize_eq_maxJump 1
  obtain ⟨s, rfl⟩ := unitInterval.mem_range_toNNReal.2 ht
  exact ⟨s, by rwa [Cadlag.jumpSize_extendUnit, Cadlag.maxJump_extendUnit] at h⟩

/-- The largest jumps of two paths are at most twice their J1 distance apart. -/
theorem dist_maxJump_le (f g : CadlagUnit E) : dist f.maxJump g.maxJump ≤ 2 * dist f g := by
  rw [← div_le_iff₀' two_pos]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨r, -, hr⟩ := exists_orderIso_of_dist_lt hc
  -- The jumps of `g ∘ r` are those of `g`, carried by the time change `r`.
  obtain ⟨g', hg'⟩ : ∃ g' : CadlagUnit E, ⇑g' = g ∘ r :=
    ⟨⟨_, g.isCadlag.comp_strictMono r.strictMono r.continuous⟩, coe_mk _ _⟩
  have hjump : g'.maxJump = g.maxJump := by
    rw [maxJump_def, maxJump_def, ← r.surjective.iSup_comp g.jumpSize]
    simp only [jumpSize_eq_dist, hg', r.leftLim_comp, comp_apply]
  rw [div_le_iff₀' two_pos, ← hjump, ← Cadlag.maxJump_extendUnit,
    ← Cadlag.maxJump_extendUnit]
  refine Cadlag.dist_maxJump_le fun s _ ↦ ?_
  simpa only [Cadlag.extendUnit_apply, hg', comp_apply] using (hr _).le

/-- The largest jump is a J1-continuous function of the path. -/
theorem continuous_maxJump : Continuous (maxJump : CadlagUnit E → ℝ) :=
  (LipschitzWith.of_dist_le' dist_maxJump_le).continuous

end MaxJump

end CadlagUnit

end TauCeti
