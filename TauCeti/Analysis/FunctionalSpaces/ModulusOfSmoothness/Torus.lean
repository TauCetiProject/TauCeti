/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness
public import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Torus
import TauCeti.Analysis.Normed.Group.AddCircle.Basic

/-!
# Sobolev estimates for periodic moduli of smoothness

On the unit torus with its Haar probability measure and the sup norm on steps,
`ωᵣ(f, t)ₚ ≤ t^r ‖Dʳf‖ₚ` for `t ≥ 0` and `1 ≤ p ≤ ∞`. Here the norm on multilinear maps uses
the sup norm on the covering space `d → ℝ`. This choice gives constant one, since every
step lifts to a vector of the same norm.

Weak derivatives are taken on the periodic lift to the covering space. As in the
whole-space estimate, only the diagonal evaluations of the top field are needed.
The translation estimate on a single cell applies because every translate of the lift
has the same norm on the cell.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Chapter 2.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.UnitAddTorus

variable {d F : Type*} [Fintype d] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} {r : ℕ} {f : UnitAddTorus d → F}
  {D : UnitAddTorus d → (d → ℝ) [×r]→L[ℝ] F}

/-- **Sobolev bound on the torus.** If the diagonal of `D` gives the order `r` weak directional
derivatives of the periodic lift of `f`, its `Lᵖ` seminorm controls the modulus with constant one.
For negative radii the supremum is empty. -/
theorem modulusOfSmoothness_le_of_hasWeakIteratedLineDerivOn (hp : 1 ≤ p)
    (hD : ∀ v : d → ℝ, HasWeakIteratedLineDerivOn volume ⊤
      (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle))
      (fun x : d → ℝ ↦ D (fun i ↦ (x i : UnitAddCircle)) (fun _ ↦ v)) (fun _ : Fin r ↦ v))
    (t : ℝ) :
    volume.modulusOfSmoothness p r f t ≤ ENNReal.ofReal t ^ r * eLpNorm D p volume := by
  refine Measure.modulusOfSmoothness_le_iff.mpr fun h hh ↦ ?_
  obtain ⟨v, rfl, _, hv⟩ := h.exists_coe_pi_eq
  refine (eLpNorm_fwdDiff_iter_le_of_hasWeakIteratedLineDerivOn (D := D) (hD v) hp).trans ?_
  rw [← ofReal_norm, hv]
  gcongr

end TauCeti.UnitAddTorus
