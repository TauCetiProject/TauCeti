/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Linear rates along a reparametrization

If a sequence `f` grows at the linear rate `L`, that is `f n / n → L`, then along indices `m i → ∞`
that are asymptotic to `c * d i` the values `f (m i)` are asymptotic to `L * c * d i`. This is how
the rate of a subadditive sequence, given by Fekete's lemma, is read off along a subsequence such as
`n ↦ 2 * n` or `n ↦ ⌊c * n⌋₊`.
-/

public section

open Filter Topology

/-- If `f n / n → L` and `m i / d i → c` with `m i → ∞`, then `f (m i) / d i → L * c`. -/
theorem Filter.Tendsto.comp_div_of_tendsto_div {ι 𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [ContinuousMul 𝕜] {l : Filter ι} {f : ℕ → 𝕜} {m : ι → ℕ} {d : ι → 𝕜}
    {L c : 𝕜} (hf : Tendsto (fun n ↦ f n / n) atTop (𝓝 L)) (hm : Tendsto m l atTop)
    (hc : Tendsto (fun i ↦ (m i : 𝕜) / d i) l (𝓝 c)) :
    Tendsto (fun i ↦ f (m i) / d i) l (𝓝 (L * c)) := by
  refine ((hf.comp hm).mul hc).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with i hi
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.2 hi.ne')
