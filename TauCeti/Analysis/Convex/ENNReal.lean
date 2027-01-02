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
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Data.ENNReal.Weights
import TauCeti.Topology.Instances.ENNReal.Dense
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Convexity and `[0, ∞]`

Convexity with weights in `ℝ≥0∞` is convexity with weights in `ℝ≥0`, since two weights with sum `1`
are finite. This is `ENNReal.convex_iff` for sets, and `ENNReal.convexOn_iff` and
`ENNReal.concaveOn_iff` for functions, for example with values in `ℝ≥0∞` or in `EReal`. So a concave
function with weights in `ℝ≥0`, such as the logarithm on `[0, ∞]`, can be used on a set of measures
or of functions which is convex with weights in `ℝ≥0∞`.

On `[0, ∞]`, the powers `t ↦ t ^ p` with a real exponent `p ≥ 1` (`ENNReal.convexOn_rpow`) and with
a natural exponent (`ENNReal.convexOn_pow`) are convex over `ℝ≥0`. By `ConvexOn.const_mul`, so are
their multiples by constants of `[0, ∞]`.

A continuous function `f : [0, ∞] → [-∞, ∞]` which is finite on `(0, ∞)` is concave, with weights
in `ℝ≥0`, if and only if the real function which it defines on `(0, ∞)` is concave
(`Continuous.concaveOn_ennreal_ereal_iff`). The restriction to `(0, ∞)` of a concave function is
concave also without the continuity (`ConcaveOn.real_of_ennreal_ereal`). So a concavity inequality
at `0` or `∞`, where `f` may be infinite, follows from the inequality for real functions.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace ENNReal

variable {E β : Type*} [AddCommMonoid E] [MulAction ℝ≥0∞ E] {s : Set E}

/-- A set is convex with weights in `ℝ≥0∞` if and only if it is convex with weights in `ℝ≥0`. -/
protected theorem convex_iff : Convex ℝ≥0∞ s ↔ Convex ℝ≥0 s :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by
    simpa only [zero_le, true_imp_iff, smul_def] using forall_add_eq_one_iff

variable [AddCommMonoid β] [PartialOrder β] [MulAction ℝ≥0∞ β] {f : E → β}

/-- A function is convex with weights in `ℝ≥0∞` if and only if it is convex with weights in
`ℝ≥0`. -/
protected theorem convexOn_iff : ConvexOn ℝ≥0∞ s f ↔ ConvexOn ℝ≥0 s f :=
  and_congr ENNReal.convex_iff <|
    forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by
      simpa only [zero_le, true_imp_iff, smul_def] using forall_add_eq_one_iff

/-- A function is concave with weights in `ℝ≥0∞` if and only if it is concave with weights in
`ℝ≥0`. -/
protected theorem concaveOn_iff : ConcaveOn ℝ≥0∞ s f ↔ ConcaveOn ℝ≥0 s f :=
  and_congr ENNReal.convex_iff <|
    forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by
      simpa only [zero_le, true_imp_iff, smul_def] using forall_add_eq_one_iff

/-- The power `t ↦ t ^ p` with a real exponent `p ≥ 1` is convex on `[0, ∞]`. -/
theorem convexOn_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ≥0 Set.univ fun t : ℝ≥0∞ ↦ t ^ p :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦
    rpow_arith_mean_le_arith_mean2_rpow a b x y (by exact_mod_cast hab) hp⟩

/-- The power `t ↦ t ^ n` with a natural exponent is convex on `[0, ∞]`. -/
theorem convexOn_pow (n : ℕ) : ConvexOn ℝ≥0 Set.univ fun t : ℝ≥0∞ ↦ t ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa only [pow_zero] using convexOn_const (1 : ℝ≥0∞) convex_univ
  · simpa only [rpow_natCast] using convexOn_rpow (p := n) (by exact_mod_cast hn)

end ENNReal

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
