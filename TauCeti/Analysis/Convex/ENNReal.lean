/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Data.EReal.Module
import Mathlib.Analysis.MeanInequalities
import TauCeti.Topology.Instances.ENNReal.Dense
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Convex and concave functions on `[0, ∞]` and with values in `[0, ∞]`

A continuous function `f : [0, ∞] → [-∞, ∞]` which is finite on `(0, ∞)` is concave, with weights
in `ℝ≥0`, if and only if the real function which it defines on `(0, ∞)` is concave
(`Continuous.concaveOn_ennreal_ereal_iff`). The restriction to `(0, ∞)` of a concave function is
concave also without the continuity (`ConcaveOn.real_of_ennreal_ereal`). So a concavity inequality
at `0` or `∞`, where `f` may be infinite, follows from the inequality for real functions.

The powers `x ↦ x ^ r` with `r ≤ 0` are convex on `[0, ∞]` (`ENNReal.convexOn_rpow_of_nonpos`), by
the weighted inequality between the geometric and the arithmetic mean. Extended by the value `∞` to
the negative reals, they are convex on the whole real line
(`Real.convexOn_ennreal_ofReal_rpow_of_nonpos`). The positive part of a real convex function is
convex as a function with values in `[0, ∞]` (`ConvexOn.ennreal_ofReal`).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

/-- For a function `f` on `[0, ∞]` with real values on `(0, ∞)` given by a function `g`, a concavity
inequality for `f` between two points of `(0, ∞)` is the one for `g`. -/
private theorem smul_add_smul_le_iff {f : ℝ≥0∞ → EReal} {g : ℝ → ℝ}
    (hfg : ∀ x, 0 < x → f (ENNReal.ofReal x) = g x) {a b : ℝ≥0} (hab : a + b = 1) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    a • f (ENNReal.ofReal x) + b • f (ENNReal.ofReal y) ≤
      f (a • ENNReal.ofReal x + b • ENNReal.ofReal y) ↔
    (a : ℝ) • g x + (b : ℝ) • g y ≤ g ((a : ℝ) • x + (b : ℝ) • y) := by
  have hcomb : a • ENNReal.ofReal x + b • ENNReal.ofReal y = ENNReal.ofReal (a * x + b * y) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_mul, NNReal.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def,
      smul_eq_mul]
  have hpos : 0 < (a : ℝ) * x + b * y :=
    convex_Ioi (0 : ℝ) hx hy a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)
  simp only [hcomb, hfg _ hpos, hfg x hx, hfg y hy, smul_eq_mul]
  norm_cast

/-- If a function on `[0, ∞]`, with real values on `(0, ∞)` given by a function `g`, is concave,
then `g` is concave on `(0, ∞)`. The function need not be continuous. -/
theorem ConcaveOn.real_of_ennreal_ereal {f : ℝ≥0∞ → EReal} {g : ℝ → ℝ} (hf : ConcaveOn ℝ≥0 univ f)
    (hfg : ∀ x, 0 < x → f (ENNReal.ofReal x) = g x) : ConcaveOn ℝ (Ioi 0) g := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have hab' : a + b = 1 := by exact_mod_cast hab
  exact (smul_add_smul_le_iff hfg hab' hx hy).1
    (hf.2 (mem_univ _) (mem_univ _) zero_le zero_le hab')

/-- A continuous function on `[0, ∞]`, with real values on `(0, ∞)` given by a function `g`, is
concave if and only if `g` is concave on `(0, ∞)`. -/
theorem Continuous.concaveOn_ennreal_ereal_iff {f : ℝ≥0∞ → EReal} {g : ℝ → ℝ} (hf : Continuous f)
    (hfg : ∀ x, 0 < x → f (ENNReal.ofReal x) = g x) :
    ConcaveOn ℝ≥0 univ f ↔ ConcaveOn ℝ (Ioi 0) g := by
  refine ⟨fun h ↦ h.real_of_ennreal_ereal hfg,
    fun h ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩⟩
  -- The inequality is a closed condition on `(x, y)`, since addition on `EReal` is lower
  -- semicontinuous. So it passes to the limit from `(0, ∞)`.
  have hright : Continuous fun p : ℝ≥0∞ × ℝ≥0∞ ↦ f (a • p.1 + b • p.2) := by
    simp only [ENNReal.smul_def, smul_eq_mul]
    fun_prop (disch := simp)
  refine (ENNReal.dense_image_ofReal_Ioi.prod ENNReal.dense_image_ofReal_Ioi).induction
    (P := fun p ↦ a • f p.1 + b • f p.2 ≤ f (a • p.1 + b • p.2)) ?_
    (EReal.lowerSemicontinuous_add.isClosed_epigraph.preimage
      ((((hf.const_smul a).comp continuous_fst).prodMk
        ((hf.const_smul b).comp continuous_snd)).prodMk hright))
    (x, y)
  rintro ⟨_, _⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  exact (smul_add_smul_le_iff hfg hab hu hv).2
    (h.2 hu hv a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab))

/-- The positive part of a real convex function is convex as a function with values in `[0, ∞]`,
with weights in `ℝ≥0`. -/
theorem ConvexOn.ennreal_ofReal {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} {g : E → ℝ}
    (hg : ConvexOn ℝ s g) : ConvexOn ℝ≥0 s fun x ↦ ENNReal.ofReal (g x) := by
  refine ⟨fun x hx y hy a b _ _ hab ↦ hg.1 hx hy a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab),
    fun x hx y hy a b _ _ hab ↦ ?_⟩
  calc ENNReal.ofReal (g (a • x + b • y)) ≤ ENNReal.ofReal (a * g x + b * g y) :=
        ENNReal.ofReal_le_ofReal
          (hg.2 hx hy a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab))
    _ ≤ ENNReal.ofReal (a * g x) + ENNReal.ofReal (b * g y) := ENNReal.ofReal_add_le
    _ = a • ENNReal.ofReal (g x) + b • ENNReal.ofReal (g y) := by
        simp only [ENNReal.ofReal_mul, NNReal.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.smul_def, smul_eq_mul]

/-- For `r ≤ 0` the power `x ↦ x ^ r` is convex on `[0, ∞]`, with `0 ^ r = ∞` for `r < 0`. -/
theorem ENNReal.convexOn_rpow_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    ConvexOn ℝ≥0 univ fun x : ℝ≥0∞ ↦ x ^ r := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [ENNReal.smul_def, smul_eq_mul]
  rcases hr.eq_or_lt with rfl | hr
  · simp only [ENNReal.rpow_zero, mul_one]
    exact_mod_cast hab.ge
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simp
  rcases eq_or_ne b 0 with rfl | hb
  · obtain rfl : a = 1 := by simpa using hab
    simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp [ENNReal.zero_rpow_of_neg hr, ha]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [ENNReal.zero_rpow_of_neg hr, hb]
  have hpow {z : ℝ≥0∞} (hz : z ≠ 0) (c : ℝ≥0) : z ^ (c : ℝ) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hz, c.coe_nonneg.not_gt]
  -- Raise the inequality between the geometric and the arithmetic mean to the power `r`.
  calc (a * x + b * y) ^ r ≤ (x ^ (a : ℝ) * y ^ (b : ℝ)) ^ r := by
        rw [← neg_neg r, ENNReal.rpow_neg _ (-r), ENNReal.rpow_neg _ (-r), ENNReal.inv_le_inv]
        exact ENNReal.rpow_le_rpow (ENNReal.geom_mean_le_arith_mean2_weighted a b x y hab)
          (neg_nonneg.2 hr.le)
    _ = (x ^ r) ^ (a : ℝ) * (y ^ r) ^ (b : ℝ) := by
        rw [ENNReal.mul_rpow_of_ne_zero (hpow hx a) (hpow hy b)]
        simp only [← ENNReal.rpow_mul, mul_comm]
    _ ≤ a * x ^ r + b * y ^ r := ENNReal.geom_mean_le_arith_mean2_weighted a b _ _ hab

/-- For `r ≤ 0` the power `t ↦ t ^ r` on `(0, ∞)`, extended to the real line by the value of
`0 ^ r` in `[0, ∞]`, which is `∞` for `r < 0`, is convex. -/
theorem Real.convexOn_ennreal_ofReal_rpow_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    ConvexOn ℝ≥0 univ fun t : ℝ ↦ ENNReal.ofReal t ^ r := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr'
  · simp only [ENNReal.rpow_zero, ENNReal.smul_def, smul_eq_mul, mul_one]
    exact_mod_cast hab.ge
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simp
  rcases eq_or_ne b 0 with rfl | hb
  · obtain rfl : a = 1 := by simpa using hab
    simp
  rcases le_or_gt x 0 with hx | hx
  · simp [ENNReal.ofReal_of_nonpos hx, ENNReal.zero_rpow_of_neg hr', ENNReal.smul_def, ha]
  rcases le_or_gt y 0 with hy | hy
  · simp [ENNReal.ofReal_of_nonpos hy, ENNReal.zero_rpow_of_neg hr', ENNReal.smul_def, hb]
  have h : ENNReal.ofReal (a • x + b • y) = a • ENNReal.ofReal x + b • ENNReal.ofReal y := by
    simp only [NNReal.smul_def, smul_eq_mul, ENNReal.smul_def]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul a.coe_nonneg,
      ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  beta_reduce
  rw [h]
  exact (ENNReal.convexOn_rpow_of_nonpos hr).2 (mem_univ _) (mem_univ _) zero_le zero_le hab
