/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Analysis.Fourier.Torus.UnitCube
import TauCeti.Analysis.Normed.Group.AddCircle.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.ForwardDiff
import TauCeti.MeasureTheory.Function.LpSeminorm.Multilinear
import TauCeti.MeasureTheory.Function.Lp.Translation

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
open scoped ENNReal fwdDiff TauCeti.UnitAddTorus.Haar

namespace TauCeti.UnitAddTorus

variable {d F : Type*} [Fintype d] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} {r : ℕ} {f g : UnitAddTorus d → F}

/-- The difference with step `t • v` reduced modulo one is controlled by the repeated weak
derivative along `v`. No intermediate weak derivatives are required. -/
theorem eLpNorm_fwdDiff_iter_smul_le {v : d → ℝ}
    (hfg : HasWeakIteratedLineDerivOn volume ⊤
      (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle))
      (fun x : d → ℝ ↦ g fun i ↦ (x i : UnitAddCircle)) (fun _ : Fin r ↦ v))
    (t : ℝ) (hp : 1 ≤ p) :
    eLpNorm (Δ_[fun i ↦ ((t • v) i : UnitAddCircle)]^[r] f) p volume ≤
      ‖t‖ₑ ^ r * eLpNorm g p volume := by
  let π : (d → ℝ) →+ UnitAddTorus d :=
    AddMonoidHom.pi fun i ↦ (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (Pi.evalAddMonoidHom _ i)
  have hπ (x : d → ℝ) : π x = fun i ↦ (x i : UnitAddCircle) := by rfl
  rw [← eLpNorm_comp_coe_pi (Δ_[fun i ↦ ((t • v) i : UnitAddCircle)]^[r] f)]
  simp_rw [← hπ, ← fwdDiff_iter_comp_addMonoidHom]
  refine hfg.eLpNorm_fwdDiff_iter_smul_restrict_le_of_forall t hp fun s _ ↦ ?_
  simp_rw [← hπ, map_add]
  rw [hπ]
  exact (eLpNorm_comp_coe_pi (fun x ↦ g (x + π (s • t • v))) p).trans_le
    (eLpNorm_comp_add_right g _).le

variable {D : UnitAddTorus d → (d → ℝ) [×r]→L[ℝ] F}

/-- The order `r` difference at a torus step `h` is bounded by `‖h‖^r` times the `Lᵖ`
seminorm of the field of order `r` weak derivatives. -/
theorem _root_.UnitAddTorus.eLpNorm_fwdDiff_iter_le (hp : 1 ≤ p)
    (hD : ∀ v : d → ℝ, HasWeakIteratedLineDerivOn volume ⊤
      (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle))
      (fun x : d → ℝ ↦ D (fun i ↦ (x i : UnitAddCircle)) (fun _ ↦ v)) (fun _ : Fin r ↦ v))
    (h : UnitAddTorus d) :
    eLpNorm (Δ_[h]^[r] f) p volume ≤ ‖h‖ₑ ^ r * eLpNorm D p volume := by
  obtain ⟨v, rfl, _, hv⟩ := h.exists_coe_pi_eq
  have hdiff := eLpNorm_fwdDiff_iter_smul_le (g := fun x ↦ D x fun _ ↦ v)
    (hD v) 1 hp
  simp only [one_smul, eNorm_one, one_pow, one_mul] at hdiff
  refine hdiff.trans ?_
  rw [← ofReal_norm, ← hv, ofReal_norm]
  simpa using eLpNorm_cmlm_apply_const_le (μ := volume) (p := p) (H := D) (fun _ ↦ v)

/-- **Sobolev bound on the torus.** If the diagonal of `D` gives the order `r` weak directional
derivatives of the periodic lift of `f`, its `Lᵖ` seminorm controls the modulus with constant one.
For negative radii the supremum is empty. -/
theorem modulusOfSmoothness_le (hp : 1 ≤ p)
    (hD : ∀ v : d → ℝ, HasWeakIteratedLineDerivOn volume ⊤
      (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle))
      (fun x : d → ℝ ↦ D (fun i ↦ (x i : UnitAddCircle)) (fun _ ↦ v)) (fun _ : Fin r ↦ v))
    (t : ℝ) :
    volume.modulusOfSmoothness p r f t ≤ ENNReal.ofReal t ^ r * eLpNorm D p volume := by
  refine Measure.modulusOfSmoothness_le_iff.mpr fun h hh ↦ ?_
  refine (h.eLpNorm_fwdDiff_iter_le hp hD).trans ?_
  rw [← ofReal_norm]
  gcongr

end TauCeti.UnitAddTorus
