/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.Sobolev.Local.MollificationAbs
public import TauCeti.Geometry.Manifold.Sobolev.FirstOrder.SmoothApproximation
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Check: smooth approximation of the absolute value

The function `u(x) = |x|` on the line, seen as a manifold, is in `W^{1,p}_loc` for every `p`, with
weak differential `sign x`, and is smooth off the origin.

* For `p < ∞` there are smooth functions converging to `|x|` uniformly on the line, with
  derivatives converging to `sign x` in `Lᵖ_loc`, which are all equal to `|x|` on one neighbourhood
  of `{x | 1 ≤ |x|}` (`TauCeti.Examples.exists_seq_contMDiff_tendsto_abs`).
* For `p = ∞` there are none: the differentials of `C¹` functions never converge to `sign x` in
  `L^∞_loc` (`TauCeti.Examples.not_tendstoLpLocMFDeriv_top_abs`).

So the hypothesis `p ≠ ∞` of `TauCeti.MemW1pLocM.exists_seq_contMDiff_tendsto` cannot be dropped.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Examples

/-- The function `|x|` has the weak differential `sign x` on the line seen as a manifold. -/
theorem hasWeakMFDerivFun_abs : HasWeakMFDerivFun 𝓘(ℝ, ℝ) (fun x : ℝ ↦ |x|) signForm :=
  hasWeakMFDerivFun_modelWithCornersSelf_iff.2 (hasWeakFDerivOn_abs ⊤)

/-- The function `|x|` is in `W^{1,p}_loc` of the line seen as a manifold, for every `p`. -/
theorem memW1pLocM_abs (p : ℝ≥0∞) : MemW1pLocM 𝓘(ℝ, ℝ) p fun x : ℝ ↦ |x| :=
  memW1pLocM_modelWithCornersSelf_iff.2 (memW1pLoc_abs p ⊤)

/-- For `p < ∞`, the function `|x|` is the uniform limit of smooth functions whose derivatives
converge to `sign x` in `Lᵖ_loc`, and which all agree with `|x|` near `{x | 1 ≤ |x|}`. -/
theorem exists_seq_contMDiff_tendsto_abs {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    ∃ v : ℕ → ℝ → ℝ, (∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (v j)) ∧
      (∀ j x, ‖v j x - |x|‖ < 1 / ((j : ℝ) + 1)) ∧
      TendstoLpLocMFDeriv 𝓘(ℝ, ℝ) p (fun j x ↦ mvfderiv 𝓘(ℝ, ℝ) (v j) x) atTop signForm ∧
      ∃ V : Set ℝ, IsOpen V ∧ {x | 1 ≤ |x|} ⊆ V ∧ ∀ j, EqOn (v j) (fun x ↦ |x|) V := by
  obtain ⟨v, hv, hvu, hlim, V, hV, hAV, -, hvV⟩ :=
    (memW1pLocM_abs p).exists_seq_contMDiff_tendsto_rel hasWeakMFDerivFun_abs continuous_abs hp
      (isClosed_le continuous_const continuous_abs) (isOpen_ne (x := (0 : ℝ)))
      (fun x hx ↦ abs_pos.1 (one_pos.trans_le hx))
      (contMDiffOn_iff_contDiffOn.2 fun x hx ↦ (contDiffAt_abs hx).contDiffWithinAt)
      (ε := fun j _ ↦ 1 / ((j : ℝ) + 1)) (fun _ ↦ continuous_const)
      fun j _ ↦ Nat.one_div_pos_of_nat
  exact ⟨v, hv, hvu, hlim, V, hV, hAV, hvV⟩

/-- For `p = ∞` the function `|x|` has no approximation by `C¹` functions: their differentials do
not converge to `sign x` in `L^∞_loc`, along any nontrivial filter. -/
theorem not_tendstoLpLocMFDeriv_top_abs {ι : Type*} {l : Filter ι} [l.NeBot] {v : ι → ℝ → ℝ}
    (hv : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (v i)) :
    ¬TendstoLpLocMFDeriv 𝓘(ℝ, ℝ) ∞ (fun i x ↦ mvfderiv 𝓘(ℝ, ℝ) (v i) x) l signForm := fun h ↦ by
  have hlim := tendstoLpLocMFDeriv_modelWithCornersSelf_iff.1 h _
    (isCompact_closedBall (0 : ℝ) 1)
  obtain ⟨i, hi⟩ := (hlim.eventually_lt_const one_pos).exists
  refine (one_le_eLpNorm_sub_signForm (g := fderiv ℝ (v i))
    ((hv i).contDiff.continuous_fderiv one_ne_zero).continuousAt
    (closedBall_mem_nhds (0 : ℝ) one_pos)).not_gt (lt_of_eq_of_lt ?_ hi)
  have hd : fderiv ℝ (v i) = fun x ↦ mvfderiv 𝓘(ℝ, ℝ) (v i) x := funext fun x ↦
    ContinuousLinearMap.ext fun w ↦ (mvfderiv_eq_fderiv_apply (v i) x w).symm
  -- `hlim` is stated for fields of linear maps on `E = ℝ`, while `hd` has values on the spaces
  -- `TangentSpace 𝓘(ℝ, ℝ) x`. These are `ℝ` by definition, so `hd` applies as a term, but rewriting
  -- with it would not find its left side.
  exact congrArg (fun g : ℝ → ℝ →L[ℝ] ℝ ↦ eLpNorm (g - signForm) ∞ _) hd

end TauCeti.Examples
