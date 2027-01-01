/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.ForwardDiff
import TauCeti.MeasureTheory.Function.LpSeminorm.Multilinear
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Forward differences of periodic functions

On the unit torus the order `r` difference along a covering vector is controlled by the
order `r` weak derivative of the periodic lift along that vector. As in
`TauCeti.UnitAddTorus.setIntegral_unitCube_comp_add_right`, translation invariance on a
single cell follows from translation invariance of Haar probability on the torus.
`TauCeti.UnitAddTorus.eLpNorm_comp_coe_pi_restrict` applies the same measure-preserving
transport to `Lᵖ` seminorms.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Chapter 2.
-/

public section

open MeasureTheory
open scoped ENNReal fwdDiff

namespace TauCeti.UnitAddTorus

variable {d F : Type*} [Fintype d] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} {r : ℕ} {f g : UnitAddTorus d → F}

/-- For `1 ≤ p ≤ ∞`, if the lift of `g` is the order `r` weak derivative of the lift of `f`
along `v`, the order `r` difference with step `t • v` reduced modulo one has `Lᵖ` seminorm
for Haar probability at most `|t|^r ‖g‖ₚ`. -/
theorem eLpNorm_fwdDiff_iter_smul_le_of_hasWeakIteratedLineDerivOn {v : d → ℝ}
    (hfg : HasWeakIteratedLineDerivOn volume ⊤
      (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle))
      (fun x : d → ℝ ↦ g fun i ↦ (x i : UnitAddCircle)) (fun _ : Fin r ↦ v))
    (t : ℝ) (hp : 1 ≤ p) :
    eLpNorm (Δ_[fun i ↦ ((t • v) i : UnitAddCircle)]^[r] f) p volume ≤
      ‖t‖ₑ ^ r * eLpNorm g p volume := by
  let π : (d → ℝ) →+ UnitAddTorus d :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).compLeft d
  have hπ (x : d → ℝ) : π x = fun i ↦ (x i : UnitAddCircle) := by
    funext i
    simp only [π, AddMonoidHom.compLeft_apply, Function.comp_apply, QuotientAddGroup.mk'_apply]
  rw [← eLpNorm_comp_coe_pi_restrict (Δ_[fun i ↦ ((t • v) i : UnitAddCircle)]^[r] f) p 0]
  simp_rw [← hπ, ← fwdDiff_iter_comp_addMonoidHom]
  simp_rw [← hπ] at hfg
  refine hfg.eLpNorm_fwdDiff_iter_smul_restrict_le_of_forall t hp (V := ⊤)
    (fun _ _ ↦ TopologicalSpace.Opens.mem_top _)
    (fun _ _ _ _ ↦ TopologicalSpace.Opens.mem_top _) fun s _ ↦ ?_
  simp_rw [map_add, hπ]
  exact (eLpNorm_comp_coe_pi_restrict
    (fun x ↦ g (x + fun i ↦ ((s • t • v) i : UnitAddCircle))) p 0).trans_le
    (eLpNorm_comp_add_right g _).le

variable {D : UnitAddTorus d → (d → ℝ) [×r]→L[ℝ] F}

/-- For `1 ≤ p ≤ ∞`, if the diagonal of `D` at `v` lifts to the order `r` weak derivative
along `v`, the difference with step `v` modulo one has `Lᵖ` seminorm for Haar probability
at most `‖v‖^r ‖D‖ₚ`. Only this direction is needed. -/
theorem eLpNorm_fwdDiff_iter_le_of_hasWeakIteratedLineDerivOn {v : d → ℝ}
    (hD : HasWeakIteratedLineDerivOn volume ⊤
      (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle))
      (fun x : d → ℝ ↦ D (fun i ↦ (x i : UnitAddCircle)) (fun _ ↦ v)) (fun _ : Fin r ↦ v))
    (hp : 1 ≤ p) :
    eLpNorm (Δ_[fun i ↦ (v i : UnitAddCircle)]^[r] f) p volume ≤
      ‖v‖ₑ ^ r * eLpNorm D p volume := by
  have hdiff := eLpNorm_fwdDiff_iter_smul_le_of_hasWeakIteratedLineDerivOn
    (g := fun x ↦ D x fun _ ↦ v) hD 1 hp
  simp only [one_smul, eNorm_one, one_pow, one_mul] at hdiff
  refine hdiff.trans ?_
  simpa using eLpNorm_continuousMultilinearMap_apply_const_le
    (μ := volume) (p := p) (H := D) (fun _ ↦ v)

end TauCeti.UnitAddTorus
