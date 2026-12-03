/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.NonlinearProgramming.LinearizedCone
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Calculus.TangentCone.LevelSet
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# The tangent cone of a feasible set under the Mangasarian–Fromovitz condition

Consider the feasible set `{y | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}` of finitely many inequality
constraints `g i` and equality constraints `h j` on a real Banach space, and a feasible point `x`
at which every equality constraint is strictly differentiable, with linearly independent
derivatives. The *Mangasarian–Fromovitz condition* asks moreover for a direction `d₀` that
strictly decreases every active inequality constraint to first order
(`fderiv ℝ (g i) x d₀ < 0` when `g i x = 0`) and keeps every equality constraint stationary to
first order (`fderiv ℝ (h j) x d₀ = 0`).

This file proves that under this condition, when the inactive inequality constraints are
continuous at `x`, the tangent cone of the feasible set at `x` equals the linearized cone
`TauCeti.NonlinearProgramming.linearizedCone g h x`: *Abadie's constraint qualification* holds.
Through Abadie's condition, the Mangasarian–Fromovitz condition yields Karush–Kuhn–Tucker
multipliers at a local minimizer.

## Main statements

* `TauCeti.NonlinearProgramming.mem_posTangentConeAt_feasibleSet_of_fderiv_lt`: a direction
  strictly decreasing every active inequality constraint and stationary for every equality
  constraint is tangent to the feasible set.
* `TauCeti.NonlinearProgramming.posTangentConeAt_feasibleSet_eq_linearizedCone`: the
  Mangasarian–Fromovitz condition implies Abadie's condition.

## Implementation notes

The argument has two steps. First, a direction `d` with the strict inequalities of `d₀` is
tangent: the implicit function theorem, applied to the map `y ↦ (h j y)ⱼ` whose strict derivative
is onto by linear independence, gives a curve `c` through `x` inside `{h = 0}` with velocity `d`
(`HasStrictFDerivAt.exists_hasDerivAt_eventually_mem_preimage_singleton`); for small `t > 0` the
point `c t` is feasible, the active constraints by their negative derivatives along `c` and the
inactive ones by continuity. Second, a general direction `d` of the linearized cone is the limit
of `d + ε • d₀` as `ε → 0⁺`, and the tangent cone is closed.

## References

* N. Andréasson, A. Evgrafov and M. Patriksson, *An Introduction to Optimization: Foundations
  and Fundamental Algorithms*, Chalmers University of Technology, 2005, Proposition 5.36, p. 134.
* D. P. Bertsekas and A. E. Ozdaglar, Pseudonormality and a Lagrange multiplier theory for
  constrained optimization, *J. Optim. Theory Appl.* 114 (2002), 287–343, pp. 290–291.
* O. L. Mangasarian and S. Fromovitz, The Fritz John necessary optimality conditions in the
  presence of equality and inequality constraints, *J. Math. Anal. Appl.* 17 (1967), 37–47.
-/

public section

open Filter Set Topology

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Finite ι] [Finite κ] {g : ι → E → ℝ} {h : κ → E → ℝ} {x d : E}

/-- **Strictly decreasing directions are tangent.** Let `x` be feasible, every inactive
inequality constraint continuous at `x`, and every equality constraint strictly differentiable
at `x` with linearly independent derivatives. Then a direction `d` with
`fderiv ℝ (g i) x d < 0` for every active `i` and `fderiv ℝ (h j) x d = 0` for every `j` lies in
the tangent cone of the feasible set at `x`. -/
theorem mem_posTangentConeAt_feasibleSet_of_fderiv_lt (hx : x ∈ feasibleSet g h)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x)
    (hli : LinearIndependent ℝ fun j ↦ fderiv ℝ (h j) x)
    (hdg : ∀ i, g i x = 0 → fderiv ℝ (g i) x d < 0) (hdh : ∀ j, fderiv ℝ (h j) x d = 0) :
    d ∈ posTangentConeAt (feasibleSet g h) x := by
  cases nonempty_fintype κ
  obtain ⟨hxg, hxh⟩ := mem_feasibleSet.1 hx
  -- The equality constraints form one map `H` to `κ → ℝ`, whose strict derivative is onto.
  let H : E → κ → ℝ := fun y j ↦ h j y
  let H' : E →L[ℝ] κ → ℝ := ContinuousLinearMap.pi fun j ↦ fderiv ℝ (h j) x
  have hH : HasStrictFDerivAt H H' x := hasStrictFDerivAt_pi.2 hh
  have hsurj : H'.range = ⊤ := by
    have hli' : LinearIndependent ℝ fun j ↦ (fderiv ℝ (h j) x : E →ₗ[ℝ] ℝ) :=
      hli.map' (ContinuousLinearMap.coeLM ℝ)
        (LinearMap.ker_eq_bot.mpr ContinuousLinearMap.coe_injective)
    refine LinearMap.range_eq_top.mpr fun w ↦ ?_
    obtain ⟨u, hu⟩ := hli'.pi_surjective w
    exact ⟨u, by simpa only [← ContinuousLinearMap.coe_pi, ContinuousLinearMap.coe_coe] using hu⟩
  have hd : d ∈ H'.ker := by
    ext j
    exact hdh j
  -- A curve `c` through `x` with velocity `d` along which the equality constraints vanish.
  obtain ⟨c, hc0, hc, hch⟩ := hH.exists_hasDerivAt_eventually_mem_preimage_singleton hsurj
    H'.ker_closedComplemented_of_finiteDimensional_range hd
  -- Each active constraint is negative along `c` just after `0`, since its derivative is.
  have hgact : ∀ i, g i x = 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), g i (c t) < 0 := by
    intro i hi
    have hgi : DifferentiableAt ℝ (g i) x := by
      by_contra hnd
      simpa [fderiv_zero_of_not_differentiableAt hnd] using hdg i hi
    have hslope := (hasDerivAt_iff_tendsto_slope.1
      (HasFDerivAt.comp_hasDerivAt_of_eq 0 hgi.hasFDerivAt hc hc0.symm)).mono_left
        (nhdsGT_le_nhdsNE 0)
    filter_upwards [hslope.eventually (gt_mem_nhds (hdg i hi)), self_mem_nhdsWithin]
      with t hs (ht : 0 < t)
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hc0, hi, sub_zero,
      sub_zero] at hs
    simpa using (div_lt_iff₀ ht).1 hs
  -- Each inactive constraint is negative along `c` near `0`, by continuity.
  have hginact : ∀ i, g i x ≠ 0 → ∀ᶠ t in 𝓝 (0 : ℝ), g i (c t) < 0 := by
    intro i hi
    have hcont : ContinuousAt (fun t ↦ g i (c t)) 0 :=
      ContinuousAt.comp_of_eq (hgc i hi) hc.continuousAt hc0
    exact hcont.eventually_lt continuousAt_const (hc0 ▸ (hxg i).lt_of_ne hi)
  have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ feasibleSet g h := by
    have hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, g i (c t) ≤ 0 := eventually_all.2 fun i ↦ by
      by_cases hi : g i x = 0
      · exact (hgact i hi).mono fun _ ht ↦ ht.le
      · exact nhdsWithin_le_nhds ((hginact i hi).mono fun _ ht ↦ ht.le)
    filter_upwards [hg, nhdsWithin_le_nhds hch] with t hgt hht
    exact mem_feasibleSet.2 ⟨hgt, fun j ↦ by simpa [H, hxh j] using congrFun hht j⟩
  simpa [hc0] using hc.hasDerivWithinAt.mem_posTangentConeAt hfeas.frequently

/-- **The Mangasarian–Fromovitz condition implies Abadie's condition.** Let `x` be feasible,
every inactive inequality constraint continuous at `x`, and every equality constraint strictly
differentiable at `x` with linearly independent derivatives. If some direction `d₀` has
`fderiv ℝ (g i) x d₀ < 0` for every active `i` and `fderiv ℝ (h j) x d₀ = 0` for every `j`, then
the tangent cone of the feasible set at `x` is the linearized cone. -/
theorem posTangentConeAt_feasibleSet_eq_linearizedCone (hx : x ∈ feasibleSet g h)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x)
    (hli : LinearIndependent ℝ fun j ↦ fderiv ℝ (h j) x)
    (hmf : ∃ d₀, (∀ i, g i x = 0 → fderiv ℝ (g i) x d₀ < 0) ∧ ∀ j, fderiv ℝ (h j) x d₀ = 0) :
    posTangentConeAt (feasibleSet g h) x = linearizedCone g h x := by
  refine (posTangentConeAt_feasibleSet_subset_linearizedCone g h x).antisymm fun d hd ↦ ?_
  obtain ⟨hdg, hdh⟩ := mem_linearizedCone.1 hd
  obtain ⟨d₀, hd₀g, hd₀h⟩ := hmf
  have hclosed : IsClosed (posTangentConeAt (feasibleSet g h) x) := by
    rw [posTangentConeAt, tangentConeAt_eq_biInter_closure]
    exact isClosed_biInter fun _ _ ↦ isClosed_closure
  -- For `ε > 0` the direction `d + ε • d₀` is strictly decreasing, and it tends to `d`.
  have hlim : Tendsto (fun ε : ℝ ↦ d + ε • d₀) (𝓝[>] 0) (𝓝 d) := by
    simpa using (tendsto_const_nhds.add (tendsto_id.smul_const d₀)).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)))
  refine hclosed.mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine mem_posTangentConeAt_feasibleSet_of_fderiv_lt hx hgc hh hli (fun i hi ↦ ?_) fun j ↦ ?_
  · rw [map_add, map_smul, smul_eq_mul]
    exact add_neg_of_nonpos_of_neg (hdg i hi) (mul_neg_of_pos_of_neg hε (hd₀g i hi))
  · rw [map_add, map_smul, hdh j, hd₀h j, smul_zero, add_zero]

end TauCeti.NonlinearProgramming
