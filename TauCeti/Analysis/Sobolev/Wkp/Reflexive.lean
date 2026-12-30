/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Prod
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Reflexivity of `W^{k,p}(Ω)`

For `1 < p < ∞`, every order `k` and every open set `Ω` of a finite-dimensional real inner product
space, the Sobolev space `W^{k,p}(Ω)` is reflexive (`TauCeti.Wkp.surjective_inclusionInDoubleDual`).
Consequently every bounded sequence in `W^{k,p}(Ω)` has a weakly convergent subsequence
(`TauCeti.tendsto_subseq_toWeakSpace_of_isBounded`). This is the compactness that the
contradiction arguments for a priori estimates use: a sequence of solutions normalized in
`W^{k,p}(Ω)` has a weak limit, which a compact embedding then upgrades to a strong limit in the
lower-order norms.

Reflexivity also makes the norm of `W^{k,p}(Ω)` lower semicontinuous along sequences whose values
converge in `Lᵖ(Ω)`: the limit of the values of a bounded family of elements of `W^{k,p}(Ω)` is
again the value of an element, with the limiting norm bound
(`TauCeti.Wkp.exists_value_eq_and_norm_le_of_tendsto`). A priori estimates for approximate problems
pass to the limit in this way.

## The argument

By induction on `k`. At order `0` the space is `Lᵖ(Ω)`, which is uniformly convex, hence reflexive
(`MeasureTheory.Lp.surjective_inclusionInDoubleDual`). At order `k + 1`, the map
`u ↦ (lowerOrder k u, iteratedGradient k u)` into `W^{k,p}(Ω) × Lᵖ(Ω; ∇ᵏ)` is antilipschitz
(`TauCeti.Wkp.antilipschitzWith_lowerOrderL_prod_iteratedGradientL`).
Its target is reflexive: `W^{k,p}(Ω)` by induction, `Lᵖ` with values in the finite-dimensional
space of `k + 1`-st derivatives by
`MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_finiteDimensional`, and their product by
`TauCeti.surjective_inclusionInDoubleDual_prod`. A Banach space embedded
antilipschitz in a reflexive space is reflexive
(`ContinuousLinearMap.surjective_inclusionInDoubleDual_of_antilipschitz`).

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 3.6.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.1 and Theorem 3.18.
-/

public section

open Function NormedSpace

namespace TauCeti

namespace Wkp

open Filter MeasureTheory Metric TopologicalSpace
open scoped Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- **`W^{k,p}(Ω)` is reflexive for `1 < p < ∞`**, at every order `k` and on every open set `Ω`. -/
theorem surjective_inclusionInDoubleDual (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∀ k : ℕ, Surjective (inclusionInDoubleDual ℝ (Wkp mu Omega p k))
  | 0 => Lp.surjective_inclusionInDoubleDual (E := ℝ) hp hp_top
  | k + 1 => by
    exact ContinuousLinearMap.surjective_inclusionInDoubleDual_of_antilipschitz _
      (antilipschitzWith_lowerOrderL_prod_iteratedGradientL k)
      (surjective_inclusionInDoubleDual_prod (surjective_inclusionInDoubleDual hp hp_top k)
        (Lp.surjective_inclusionInDoubleDual_of_finiteDimensional hp hp_top))

/-- **Weak lower semicontinuity of the norm of `W^{k,p}(Ω)`.** Let `1 < p < ∞`, let the values of
`w i ∈ W^{k,p}(Ω)` converge to `f` in `Lᵖ(Ω)`, and let `‖w i‖ ≤ r i` eventually, with `r i → M`.
Then `f` is the value of some `v ∈ W^{k,p}(Ω)` with `‖v‖ ≤ M`. -/
theorem exists_value_eq_and_norm_le_of_tendsto (hp : 1 < p) (hp_top : p ≠ ⊤) {k : ℕ} {I : Type*}
    {l : Filter I} [l.NeBot] {w : I → Wkp mu Omega p k} {f : Lp ℝ p (mu.restrict Omega)}
    {r : I → ℝ} {M : ℝ} (hw : ∀ᶠ i in l, ‖w i‖ ≤ r i) (hr : Tendsto r l (𝓝 M))
    (hf : Tendsto (fun i ↦ value k (w i)) l (𝓝 f)) :
    ∃ v : Wkp mu Omega p k, value k v = f ∧ ‖v‖ ≤ M := by
  have h : ∀ ε > 0, ∃ v : Wkp mu Omega p k, value k v = f ∧ ‖v‖ ≤ M + ε := fun ε hε ↦ by
    have hcl := (valueL (mu := mu) (Omega := Omega) (p := p) k).isClosed_image_closedBall
      (surjective_inclusionInDoubleDual hp hp_top k) 0 (M + ε)
    obtain ⟨v, hv, hvf⟩ := hcl.mem_of_tendsto hf (by
      filter_upwards [hw, hr.eventually (gt_mem_nhds (lt_add_of_pos_right M hε))] with i hi hiM
      exact ⟨w i, mem_closedBall_zero_iff.2 (hi.trans hiM.le), valueL_apply k (w i)⟩)
    exact ⟨v, by rw [← hvf, valueL_apply], mem_closedBall_zero_iff.1 hv⟩
  obtain ⟨v, hv, -⟩ := h 1 one_pos
  refine ⟨v, hv, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨v', hv', hle⟩ := h ε hε
  rwa [ext k (hv.trans hv'.symm)]

end Wkp

end TauCeti
