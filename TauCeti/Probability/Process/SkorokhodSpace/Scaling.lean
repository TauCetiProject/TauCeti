/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.Probability.Process.SkorokhodSpace.Lifetime

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Topology.Order.Cadlag

/-!
# Self-similar scaling of real càdlàg paths

For a power `a : ℝ` and a factor `c : ℝ≥0`, `TauCeti.Cadlag.scale a c w` is the real càdlàg path
`t ↦ c * w (t * c ^ (-a))`: its values are multiplied by `c` and it runs `c ^ a` times more
slowly. A family `P` of laws on paths, indexed by the starting point, is self-similar with clock
power `a` (`TauCeti.Cadlag.IsSelfSimilar`) when the image of `P x` under `scale a c` is `P (c * x)`
for every factor `c ≠ 0`. Together with the strong Markov property and absorption at zero, this
defines the positive self-similar Markov processes of Lamperti. The clock power `a` is the
reciprocal of Lamperti's order of self-similarity, and power zero expresses invariance under
multiplication of the values alone.

## Main results

* `TauCeti.Cadlag.scale_scale`, `TauCeti.Cadlag.scale_inv_scale` and
  `TauCeti.Cadlag.scale_scale_inv`: scalings with a common power compose by multiplying the
  factors, and the scaling by a nonzero factor is inverted by the scaling by its inverse.
* `Measurable.cadlagScale`: the scaled path is jointly Borel measurable in the power, the factor
  and the path.
* `TauCeti.Cadlag.life_scale`: for `c ≠ 0` the lifetime of `scale a c w` is `c ^ a` times the
  lifetime of `w`, and `TauCeti.Cadlag.regular_scale_iff`: scaling by a nonzero factor preserves
  regularity in both directions.
* `TauCeti.Cadlag.isSelfSimilar_iff`: a family is self-similar exactly when its laws from positive
  starting points are the images of the law from `1`, and the law from `0` is invariant under
  scaling. `TauCeti.Cadlag.isSelfSimilar_map_scale`: every law on paths generates a self-similar
  family in this way.

## References

* J. Lamperti, *Semi-stable Markov processes. I*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 22
  (1972), 205–225, §§2–3.
* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, §13.3.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

namespace Cadlag

variable {a : ℝ} {c x : ℝ≥0} {w : Cadlag ℝ}

/-- The self-similar scaling of a real càdlàg path with power `a` by the factor `c`: the path
`t ↦ c * w (t * c ^ (-a))`, which multiplies the values by `c` and runs `c ^ a` times more slowly.
For `c = 0` it is the zero path. -/
noncomputable def scale (a : ℝ) (c : ℝ≥0) (w : Cadlag ℝ) : Cadlag ℝ where
  toFun t := c * w (t * c ^ (-a))
  isCadlag' := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact (w.isCadlag.comp_strictMono (g := (· * c ^ (-a)))
        (strictMono_mul_right_of_pos (NNReal.rpow_pos (pos_iff_ne_zero.2 hc)))
        (continuous_id.mul continuous_const)).const_smul (c : ℝ)

/-- The value of a scaled path at time `t` is `c` times the value of the path at `t * c ^ (-a)`. -/
@[simp] theorem scale_apply (a : ℝ) (c : ℝ≥0) (w : Cadlag ℝ) (t : ℝ≥0) :
    scale a c w t = c * w (t * c ^ (-a)) := (rfl)

/-- Scaling by `1` is the identity. -/
@[simp] theorem scale_one (a : ℝ) (w : Cadlag ℝ) : scale a 1 w = w := by
  ext t
  simp

/-- Scaling by `0` gives the zero path. -/
@[simp] theorem scale_zero (a : ℝ) (w : Cadlag ℝ) : scale a 0 w = const 0 := by
  ext t
  simp

/-- Scaling a constant path multiplies its value by the factor. -/
@[simp] theorem scale_const (a : ℝ) (c : ℝ≥0) (y : ℝ) : scale a c (const y) = const (c * y) := by
  ext t
  simp

/-- Scalings with a common power compose by multiplying the factors. -/
@[simp] theorem scale_scale (a : ℝ) (c d : ℝ≥0) (w : Cadlag ℝ) :
    scale a c (scale a d w) = scale a (c * d) w := by
  ext t
  simp [NNReal.mul_rpow, mul_assoc, mul_comm (c ^ (-a))]

/-- Scaling by `c⁻¹` undoes scaling by a nonzero factor `c`. -/
theorem scale_inv_scale (a : ℝ) (hc : c ≠ 0) (w : Cadlag ℝ) :
    scale a c⁻¹ (scale a c w) = w := by
  rw [scale_scale, inv_mul_cancel₀ hc, scale_one]

/-- Scaling by a nonzero factor `c` undoes scaling by `c⁻¹`. -/
theorem scale_scale_inv (a : ℝ) (hc : c ≠ 0) (w : Cadlag ℝ) :
    scale a c (scale a c⁻¹ w) = w := by
  rw [scale_scale, mul_inv_cancel₀ hc, scale_one]

/-! ### Measurability -/

/-- The scaled path is jointly Borel measurable in the power, the factor and the path. -/
@[fun_prop]
theorem _root_.Measurable.cadlagScale {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → ℝ≥0}
    {h : α → Cadlag ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun p ↦ scale (f p) (g p) (h p) := by
  refine measurable_iff_eval.2 fun t ↦ ?_
  simp only [scale_apply]
  exact hg.coe_nnreal_real.mul
    (measurable_eval₂.comp (hh.prodMk (measurable_const.mul (hg.pow hf.neg))))

/-- Scaling with a fixed power and factor is Borel measurable on the Skorokhod space. -/
@[fun_prop]
theorem measurable_scale (a : ℝ) (c : ℝ≥0) : Measurable (scale a c) :=
  measurable_const.cadlagScale measurable_const measurable_id

/-! ### Lifetime and regularity -/

/-- A finite time is before the lifetime of `scale a c w` exactly when the corresponding time of
`w` is before its lifetime. -/
theorem coe_lt_life_scale_iff (hc : c ≠ 0) (t : ℝ≥0) :
    (t : ℝ≥0∞) < life (scale a c w) ↔ ((t * c ^ (-a) : ℝ≥0) : ℝ≥0∞) < life w := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hr : 0 < c ^ (-a) := NNReal.rpow_pos (pos_iff_ne_zero.2 hc)
  simp only [coe_lt_life_iff, scale_apply]
  constructor
  · rintro ⟨ε, hε, hle⟩
    refine ⟨ε / c, div_pos hε hc', fun u hu ↦ ?_⟩
    have hu' : u * (c ^ (-a))⁻¹ ≤ t := by
      rwa [← div_eq_mul_inv, div_le_iff₀ hr]
    have := hle _ hu'
    rw [inv_mul_cancel_right₀ hr.ne'] at this
    rwa [div_le_iff₀ hc', mul_comm]
  · rintro ⟨ε, hε, hle⟩
    exact ⟨c * ε, mul_pos hc' hε, fun s hs ↦ by gcongr; exact hle _ (by gcongr)⟩

/-- Scaling by a nonzero factor `c` multiplies the lifetime by `c ^ a`. -/
@[simp] theorem life_scale (a : ℝ) (hc : c ≠ 0) (w : Cadlag ℝ) :
    life (scale a c w) = (c ^ a : ℝ≥0) * life w := by
  have hk : c ^ a ≠ 0 := (NNReal.rpow_pos (pos_iff_ne_zero.2 hc)).ne'
  have key (t : ℝ≥0) : (t : ℝ≥0∞) < life (scale a c w) ↔ (t : ℝ≥0∞) < (c ^ a : ℝ≥0) * life w := by
    rw [coe_lt_life_scale_iff hc, NNReal.rpow_neg, ENNReal.coe_mul, ENNReal.coe_inv hk,
      ← div_eq_mul_inv, ENNReal.div_lt_iff (.inl (by simpa using hk)) (.inl ENNReal.coe_ne_top),
      mul_comm]
  exact le_antisymm (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ((key t).1 ht).le)
    (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ((key t).2 ht).le)

/-- Scaling preserves regularity. -/
theorem Regular.scale (hw : Regular w) (a : ℝ) (c : ℝ≥0) : Regular (scale a c w) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine regular_iff.2 fun t ht ↦ ?_
  rw [scale_apply, hw.apply_eq_zero, mul_zero]
  exact not_lt.1 fun h ↦ not_lt.2 ht ((coe_lt_life_scale_iff hc t).2 h)

/-- Scaling by a nonzero factor preserves and reflects regularity. -/
@[simp] theorem regular_scale_iff (hc : c ≠ 0) : Regular (scale a c w) ↔ Regular w :=
  ⟨fun h ↦ scale_inv_scale a hc w ▸ h.scale a c⁻¹, fun h ↦ h.scale a c⟩

/-! ### Self-similar families of laws -/

/-- A family `P` of measures on real càdlàg paths, indexed by the starting point, is
*self-similar with clock power `a`* if for every nonzero factor `c` the image of `P x` under
`scale a c` is `P (c * x)`. -/
def IsSelfSimilar (a : ℝ) (P : ℝ≥0 → Measure (Cadlag ℝ)) : Prop :=
  ∀ x c : ℝ≥0, c ≠ 0 → (P x).map (scale a c) = P (c * x)

variable {P : ℝ≥0 → Measure (Cadlag ℝ)}

/-- Unfolding lemma for `IsSelfSimilar`: the image of every law under the scaling by every nonzero
factor is the law from the scaled starting point. -/
theorem isSelfSimilar_def :
    IsSelfSimilar a P ↔ ∀ x c : ℝ≥0, c ≠ 0 → (P x).map (scale a c) = P (c * x) :=
  Iff.rfl

/-- The image of the law from `x` under the scaling by a nonzero factor `c` is the law from
`c * x`. -/
theorem IsSelfSimilar.map_scale (h : IsSelfSimilar a P) (x : ℝ≥0) (hc : c ≠ 0) :
    (P x).map (scale a c) = P (c * x) :=
  h x c hc

/-- In a self-similar family, the law from a nonzero starting point `x` is the image of the law
from `1` under the scaling by `x`. -/
theorem IsSelfSimilar.eq_map_scale_one (h : IsSelfSimilar a P) (hx : x ≠ 0) :
    P x = (P 1).map (scale a x) := by
  rw [h.map_scale 1 hx, mul_one]

/-- The images of a single measure under all scalings form a self-similar family. -/
theorem isSelfSimilar_map_scale (a : ℝ) (μ : Measure (Cadlag ℝ)) :
    IsSelfSimilar a fun x ↦ μ.map (scale a x) := fun x c _ ↦ by
  rw [Measure.map_map (measurable_scale a c) (measurable_scale a x)]
  congr 1
  funext w
  exact scale_scale a c x w

/-- A family is self-similar exactly when its law from each nonzero starting point is the image of
the law from `1` under the scaling by that point, and its law from `0` is invariant under the
scalings by nonzero factors. -/
theorem isSelfSimilar_iff : IsSelfSimilar a P ↔
    (∀ x : ℝ≥0, x ≠ 0 → P x = (P 1).map (scale a x)) ∧
      ∀ c : ℝ≥0, c ≠ 0 → (P 0).map (scale a c) = P 0 := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ h.eq_map_scale_one hx, fun c hc ↦ by rw [h.map_scale 0 hc, mul_zero]⟩,
    ?_⟩
  rintro ⟨hpos, hzero⟩ x c hc
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero c hc, mul_zero]
  · rw [hpos (c * x) (mul_ne_zero hc hx), hpos x hx]
    exact isSelfSimilar_map_scale a (P 1) x c hc

end Cadlag

end TauCeti
