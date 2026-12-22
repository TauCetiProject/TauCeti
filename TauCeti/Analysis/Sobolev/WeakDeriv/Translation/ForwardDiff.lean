/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient

/-!
# Forward differences along a weakly differentiable direction

An order `r` difference along `v` is controlled by the weak derivative of order `r` along
that same direction. This directional form of the Sobolev estimate for moduli of smoothness
needs no control of transverse derivatives. The intermediate weak derivatives need only be
locally integrable, since the first-order translation estimate
`TauCeti.HasWeakLineDerivOn.eLpNorm_comp_add_smul_sub_le` applies to differences themselves.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Chapter 2 (moduli of smoothness).
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal fwdDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : E → F} {v : E}

/-- Weak directional differentiation on the whole space commutes with iterated forward
differences, even when the step and differentiation directions differ. -/
theorem HasWeakLineDerivOn.fwdDiff_iter (hfg : HasWeakLineDerivOn μ ⊤ f g v) (h : E) (r : ℕ) :
    HasWeakLineDerivOn μ ⊤ (Δ_[h]^[r] f) (Δ_[h]^[r] g) v := by
  induction r with
  | zero => exact hfg
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ih.comp_add_right (h := h) (V := ⊤) (fun _ _ => Opens.mem_top _)).sub ih

variable [FiniteDimensional ℝ E] {r : ℕ} {p : ℝ≥0∞}

/-- If `g` is the `r`-th weak derivative along `v` and the lower directional derivatives
exist, then `‖Δ_{t v}^r f‖ₚ ≤ |t|^r ‖g‖ₚ` for `1 ≤ p ≤ ∞`. No global integrability of `f` or
of the intermediate derivatives is required. -/
theorem HasWeakIteratedLineDerivOn.eLpNorm_fwdDiff_iter_smul_le
    (hfg : HasWeakIteratedLineDerivOn μ ⊤ f g (fun _ : Fin r => v))
    (hlower : ∀ j : ℕ, 0 < j → j < r → ∃ d, HasWeakIteratedLineDerivOn μ ⊤ f d
      (fun _ : Fin j => v)) (t : ℝ) (hp : 1 ≤ p) :
    eLpNorm (Δ_[t • v]^[r] f) p μ ≤ ‖t‖ₑ ^ r * eLpNorm g p μ := by
  induction r generalizing f with
  | zero =>
    have heq := ((hasWeakIteratedLineDerivOn_fin_zero_iff _).mp hfg).2.2
    rw [Opens.coe_top, Measure.restrict_univ] at heq
    simpa using (eLpNorm_congr_ae (p := p) heq.symm).le
  | succ r ih =>
    -- Peel off the first direction, leaving the other differences on its derivative.
    obtain ⟨d, hd⟩ : ∃ d, HasWeakLineDerivOn μ ⊤ f d v := by
      cases r with
      | zero => exact ⟨g, (hasWeakIteratedLineDerivOn_one_iff _).mp hfg⟩
      | succ r =>
        obtain ⟨d, hd⟩ := hlower 1 (by decide) (by omega)
        exact ⟨d, (hasWeakIteratedLineDerivOn_one_iff _).mp hd⟩
    have peel {j : ℕ} {u : E → F}
        (hu : HasWeakIteratedLineDerivOn μ ⊤ f u (fun _ : Fin (j + 1) => v)) :
        HasWeakIteratedLineDerivOn μ ⊤ d u (fun _ : Fin j => v) := by
      rw [← Fin.cons_self_tail (fun _ : Fin (j + 1) => v)] at hu
      exact hu.of_cons hd
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    refine ((hd.fwdDiff_iter (t • v) r).eLpNorm_comp_add_smul_sub_le t hp).trans ?_
    refine mul_le_mul_right (ih (peel hfg) ?_) _
    intro j _ hj
    obtain ⟨u, hu⟩ := hlower (j + 1) (by omega) (by omega)
    exact ⟨u, peel hu⟩

end TauCeti
