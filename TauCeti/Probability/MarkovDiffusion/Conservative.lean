/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.SubMarkov
public import TauCeti.MarkovDiffusionOperators.Basic
import TauCeti.MeasureTheory.Function.Lp.MonotoneConvergence

/-!
# Conservative diffusion triples

A diffusion triple is conservative when its semigroup sends an exhaustion by test functions
increasing to `1` to an almost everywhere approximation to `1`, at every time
[Bakry–Gentil–Ledoux, Definition 3.1.12]. This condition is independent of the exhaustion.
In fact it then holds for every increasing `L²` exhaustion, without a test-algebra condition.

When the measure is finite, conservativeness is equivalent to `P_t 1 = 1` for every time.
This characterization connects exhaustion limits with the fixed constants used in ergodic
limits and in criteria for mass conservation.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: Definition 3.1.12.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E}

variable (T) in
/-- A diffusion triple is **conservative** if, for some exhaustion by test functions increasing
almost everywhere to `1`, `P_t uₖ → 1` almost everywhere for every `t`.
The exhaustion can equivalently be arbitrary (`conservative_iff_forall_exhaustion`). -/
def Conservative : Prop :=
  ∃ (u : ℕ → E → ℝ) (hu : T.μ.IsExhaustion T.A₀ u),
    ∀ t : ℝ≥0, ∀ᵐ x ∂T.μ,
      Tendsto (fun n ↦ T.semigroup t (T.toL2 ⟨u n, hu.mem n⟩) x) atTop (𝓝 1)

/-- Conservativeness is witnessed by a single test exhaustion, valid at every time. -/
theorem conservative_iff :
    T.Conservative ↔ ∃ (u : ℕ → E → ℝ) (hu : T.μ.IsExhaustion T.A₀ u),
      ∀ t : ℝ≥0, ∀ᵐ x ∂T.μ,
        Tendsto (fun n ↦ T.semigroup t (T.toL2 ⟨u n, hu.mem n⟩) x) atTop (𝓝 1) :=
  Iff.rfl

/-- **Independence of the exhaustion.** On a conservative triple, the semigroup sends every
increasing `L²` exhaustion to `1` almost everywhere at each fixed time. -/
theorem Conservative.tendsto_semigroup (hT : T.Conservative) (t : ℝ≥0)
    {v : ℕ → Lp ℝ 2 T.μ}
    (hv : ∀ᵐ x ∂T.μ, Monotone (fun n ↦ v n x) ∧
      Tendsto (fun n ↦ v n x) atTop (𝓝 1)) :
    ∀ᵐ x ∂T.μ, Tendsto (fun n ↦ T.semigroup t (v n) x) atTop (𝓝 1) := by
  obtain ⟨u, hu, hPu⟩ := hT
  have hule : ∀ n, ∀ᵐ x ∂T.μ, T.toL2 ⟨u n, hu.mem n⟩ x ≤ 1 := by
    intro n
    filter_upwards [hu.ae_monotone_tendsto, coeFn_toL2 ⟨u n, hu.mem n⟩] with x hx hux
    rw [hux]
    exact hx.1.ge_of_tendsto hx.2 n
  exact ae_tendsto_one_of_Lp_exhaustion ENNReal.ofNat_ne_top
    (T.semigroup t).continuous (T.semigroup_mono t) hule hv
    (fun n ↦ ae_semigroup_le t zero_le_one
      (hv.mono fun x hx ↦ hx.1.ge_of_tendsto hx.2 n)) (hPu t)

/-- Conservativeness can be tested on every test exhaustion, rather than a chosen one. -/
theorem conservative_iff_forall_exhaustion :
    T.Conservative ↔ ∀ (u : ℕ → E → ℝ) (hu : T.μ.IsExhaustion T.A₀ u),
      ∀ t : ℝ≥0, ∀ᵐ x ∂T.μ,
        Tendsto (fun n ↦ T.semigroup t (T.toL2 ⟨u n, hu.mem n⟩) x) atTop (𝓝 1) := by
  constructor
  · intro hT u hu t
    apply hT.tendsto_semigroup t
    filter_upwards [hu.ae_monotone_tendsto,
      ae_all_iff.2 (fun n ↦ coeFn_toL2 ⟨u n, hu.mem n⟩)] with x hx hxu
    simpa only [hxu] using hx
  · intro h
    obtain ⟨u, humem, humono, hulim⟩ := T.exists_exhaustion
    have hu : T.μ.IsExhaustion T.A₀ u := ⟨humem, by
      filter_upwards [ae_all_iff.2 humono, hulim] with x hx hlim
      exact ⟨monotone_nat_of_le_succ hx, hlim⟩⟩
    exact ⟨u, hu, h u hu⟩

/-- **Finite-measure characterization.** A diffusion triple with finite measure is conservative
exactly when its semigroup fixes the constant `1` at every time. -/
theorem conservative_iff_semigroup_const_one [IsFiniteMeasure T.μ] :
    T.Conservative ↔ ∀ t : ℝ≥0,
      T.semigroup t (Lp.const 2 T.μ (1 : ℝ)) = Lp.const 2 T.μ (1 : ℝ) := by
  constructor
  · intro hT t
    have hlim := hT.tendsto_semigroup t (v := fun _ ↦ Lp.const 2 T.μ (1 : ℝ))
      ((Lp.coeFn_const 2 T.μ (1 : ℝ)).mono fun x hx ↦ by
        simp only [hx, Function.const_apply]
        exact ⟨monotone_const, tendsto_const_nhds⟩)
    apply Lp.ext
    filter_upwards [hlim, Lp.coeFn_const 2 T.μ (1 : ℝ)] with x hx hc
    exact (tendsto_nhds_unique tendsto_const_nhds hx).trans hc.symm
  · intro h1
    apply conservative_iff_forall_exhaustion.2
    intro u hu t
    have hv : ∀ᵐ x ∂T.μ, Monotone (fun n ↦ T.toL2 ⟨u n, hu.mem n⟩ x) ∧
        Tendsto (fun n ↦ T.toL2 ⟨u n, hu.mem n⟩ x) atTop (𝓝 1) := by
      filter_upwards [hu.ae_monotone_tendsto,
        ae_all_iff.2 (fun n ↦ coeFn_toL2 ⟨u n, hu.mem n⟩)] with x hx hxu
      simpa only [hxu] using hx
    apply ae_tendsto_one_of_Lp_exhaustion ENNReal.ofNat_ne_top
      (T.semigroup t).continuous (T.semigroup_mono t)
      (u := fun _ ↦ Lp.const 2 T.μ (1 : ℝ))
      (fun _ ↦ (Lp.coeFn_const 2 T.μ (1 : ℝ)).mono fun x hx ↦ hx.le) hv
      (fun n ↦ ae_semigroup_le t zero_le_one
        (hv.mono fun x hx ↦ hx.1.ge_of_tendsto hx.2 n))
    filter_upwards [Lp.coeFn_const 2 T.μ (1 : ℝ)] with x hx
    simpa only [h1 t, hx, Function.const_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))

end TauCeti.DiffusionTriple
