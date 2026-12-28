/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Almost everywhere equalities from `Lᵖ` bounds

* `MeasureTheory.ae_eq_of_tendsto_eLpNorm_sub`: if a family `w j` converges to `f` in `Lᵖ(μ)` and
  to `g` in `Lᵖ(ν)` along a nontrivial filter, where `μ ≤ ν` and `p ≠ 0`, then `f = g` `μ`-almost
  everywhere.
* `MeasureTheory.ae_eq_zero_of_le_eLpNormEssSup`: an operator bounded on `L^∞` maps a.e. strongly
  measurable functions whose norm vanishes almost everywhere to functions vanishing almost
  everywhere.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {F : Type*} [NormedAddCommGroup F]
  {p : ℝ≥0∞}

/-- If `w j` converges to `f` in `Lᵖ(μ)` and to `g` in `Lᵖ(ν)` along a nontrivial filter, where
`μ ≤ ν` and `p ≠ 0`, then `f = g` `μ`-almost everywhere. -/
theorem ae_eq_of_tendsto_eLpNorm_sub {ι : Type*} {l : Filter ι} [l.NeBot]
    (hp : p ≠ 0) (hμν : μ ≤ ν) {w : ι → X → F} {f g : X → F}
    (hwf : Tendsto (fun j => eLpNorm (w j - f) p μ) l (𝓝 0))
    (hwg : Tendsto (fun j => eLpNorm (w j - g) p ν) l (𝓝 0)) :
    f =ᵐ[μ] g := by
  have hle (j : ι) : eLpNorm (f - g) p μ ≤
      ENNReal.LpAddConst p * (eLpNorm (w j - f) p μ + eLpNorm (w j - g) p ν) := by
    calc eLpNorm (f - g) p μ = eLpNorm ((w j - g) - (w j - f)) p μ := by
          rw [sub_sub_sub_cancel_left]
      _ ≤ ENNReal.LpAddConst p * (eLpNorm (w j - g) p μ + eLpNorm (w j - f) p μ) :=
          eLpNorm_sub_le' p
      _ ≤ _ := by
          rw [add_comm (eLpNorm (w j - f) p μ)]
          gcongr
  have h0 : eLpNorm (f - g) p μ = 0 := by
    have hlim := ENNReal.Tendsto.const_mul (hwf.add hwg)
      (.inr (ENNReal.LpAddConst_lt_top p).ne)
    rw [add_zero, mul_zero] at hlim
    exact le_antisymm (ge_of_tendsto' hlim hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff hp).1 h0] with y hy
  simpa [sub_eq_zero] using hy

/-- Let `T` be bounded on `L^∞`, in the sense that `T g ≤ B ‖g‖_∞` `ρ`-almost everywhere for every
`g ∈ L^∞(μ)`. Then `T f = 0` `ρ`-almost everywhere for every a.e. strongly measurable `f` whose
norm vanishes `μ`-almost everywhere. Nothing else is assumed of `T`, and `B = ∞` is allowed. -/
theorem ae_eq_zero_of_le_eLpNormEssSup {Y ε : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    [TopologicalSpace ε] [ENorm ε] {T : (X → ε) → Y → ℝ≥0∞} {B : ℝ≥0∞}
    (hT : ∀ g, MemLp g ∞ μ → T g ≤ᵐ[ρ] fun _ => B * eLpNormEssSup g μ) {f : X → ε}
    (hf : AEStronglyMeasurable f μ) (h0 : (‖f ·‖ₑ) =ᵐ[μ] 0) : T f =ᵐ[ρ] 0 := by
  have hsup : eLpNormEssSup f μ = 0 := by
    rw [eLpNormEssSup_eq_essSup_eNorm]
    exact (essSup_congr_ae h0).trans (by simp)
  have hf' : MemLp f ∞ μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, eLpNorm_exponent_top hf, hsup]
    exact ENNReal.zero_lt_top
  exact (hT f hf').mono fun y hy => nonpos_iff_eq_zero.1 (by simpa [hsup] using hy)

end MeasureTheory
