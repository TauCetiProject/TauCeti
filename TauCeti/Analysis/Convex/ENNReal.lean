/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Data.EReal.Module
import TauCeti.Topology.Instances.ENNReal.Dense
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Concave functions on `[0, ∞]`

A continuous function `f : [0, ∞] → [-∞, ∞]` which is finite on `(0, ∞)` is concave, with weights
in `ℝ≥0`, if and only if the real function which it defines on `(0, ∞)` is concave
(`Continuous.concaveOn_ennreal_ereal_iff`). So a concavity inequality at `0` or `∞`, where `f` may
be infinite, follows from the inequality for real functions.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

/-- A continuous function on `[0, ∞]`, with real values on `(0, ∞)` given by a function `g`, is
concave if and only if `g` is concave on `(0, ∞)`. -/
theorem Continuous.concaveOn_ennreal_ereal_iff {f : ℝ≥0∞ → EReal} {g : ℝ → ℝ} (hf : Continuous f)
    (hfg : ∀ x, 0 < x → f (ENNReal.ofReal x) = g x) :
    ConcaveOn ℝ≥0 univ f ↔ ConcaveOn ℝ (Ioi 0) g := by
  have hcomb (a b : ℝ≥0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      a • ENNReal.ofReal x + b • ENNReal.ofReal y = ENNReal.ofReal (a * x + b * y) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul a.coe_nonneg,
      ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    simp only [ENNReal.smul_def, smul_eq_mul]
  have hiff (a b : ℝ≥0) (hab : a + b = 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      a • f (ENNReal.ofReal x) + b • f (ENNReal.ofReal y) ≤
        f (a • ENNReal.ofReal x + b • ENNReal.ofReal y) ↔
      (a : ℝ) • g x + (b : ℝ) • g y ≤ g ((a : ℝ) • x + (b : ℝ) • y) := by
    have hpos : 0 < (a : ℝ) * x + b * y :=
      convex_Ioi (0 : ℝ) hx hy a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)
    rw [hcomb a b hx hy, hfg _ hpos, hfg x hx, hfg y hy, EReal.nnreal_smul_def,
      EReal.nnreal_smul_def]
    simp only [smul_eq_mul]
    norm_cast
  refine ⟨fun h ↦ ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun h ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩⟩
  · lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    have hab' : a + b = 1 := by exact_mod_cast hab
    exact (hiff a b hab' hx hy).1 (h.2 (mem_univ _) (mem_univ _) zero_le zero_le hab')
  · -- The inequality is a closed condition on `(x, y)`, since addition on `EReal` is lower
    -- semicontinuous. So it passes to the limit from `(0, ∞)`.
    have hsmul (c : ℝ≥0) : Continuous fun z ↦ c • f z := by
      simp only [EReal.nnreal_smul_def]
      exact (EReal.continuous_coe_mul c).comp hf
    have hright : Continuous fun p : ℝ≥0∞ × ℝ≥0∞ ↦ f (a • p.1 + b • p.2) := by
      simp only [ENNReal.smul_def, smul_eq_mul]
      fun_prop (disch := simp)
    refine (ENNReal.dense_image_ofReal_Ioi.prod ENNReal.dense_image_ofReal_Ioi).induction
      (P := fun p ↦ a • f p.1 + b • f p.2 ≤ f (a • p.1 + b • p.2)) ?_
      (EReal.lowerSemicontinuous_add.isClosed_epigraph.preimage
        ((((hsmul a).comp continuous_fst).prodMk ((hsmul b).comp continuous_snd)).prodMk hright))
      (x, y)
    rintro ⟨_, _⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    exact (hiff a b hab hu hv).2 (h.2 hu hv a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab))
