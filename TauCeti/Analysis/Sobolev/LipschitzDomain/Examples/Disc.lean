/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Euclidean.Plane
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sobolev analysis on the closed unit disc

The open unit disc `unitDisc` of the Euclidean plane `WithLp 2 (ℝ × ℝ)` is a bounded Lipschitz
domain (`TauCeti.isLipschitzDomainWith_ball`), so the general theory of
`TauCeti.Analysis.Sobolev.LipschitzDomain` applies to it. This file records the consequences used
for the closed disc in the analysis of pseudoholomorphic curves:

* Rellich compactness: for `1 ≤ p ≤ ∞`, the value map `W^{1,p}(D) → Lᵖ(D)` is compact;
* a bounded extension operator `W^{1,p}(D) → W^{1,p}(ℝ²)` that is a right inverse of restriction;
* a bounded trace operator `W^{1,p}(D) → Lᵖ(S¹)` for arc-length measure on the unit circle, which
  restricts functions continuous on the closed disc to the circle;
* the identity of `W^{1,p}(D)` is not compact, so Rellich compactness genuinely loses a derivative.

Under the coordinates `Complex.equivRealProdL2`, the Euclidean disc is the complex unit disc
`unitBallOpens ℂ` (`TauCeti.unitDisc_eq_preimage_equivRealProdL2`), which transports these results
to functions on the complex disc. In particular, for finite `p` the unit-circle trace
`TauCeti.W1p.complexUnitDiscFrontierTraceL` of a real Sobolev function on the complex disc vanishes
exactly on the zero-boundary submodule
(`TauCeti.W1p.mem_w1p0Submodule_iff_complexUnitDiscFrontierTraceL_eq_zero`), and on a function
continuous on the closed disc it is the restriction to the circle
(`TauCeti.W1p.complexUnitDiscFrontierTraceL_ae_eq_of_continuousOn`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix B.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5 and §5.7.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Metric MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

/-- The open unit disc of the Euclidean plane `WithLp 2 (ℝ × ℝ)`, as an open set. -/
def unitDisc : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨ball 0 1, isOpen_ball⟩

@[simp]
theorem coe_unitDisc : (unitDisc : Set (WithLp 2 (ℝ × ℝ))) = ball 0 1 :=
  (rfl)

/-- In the coordinates `z ↦ (re z, im z)`, the Euclidean unit disc is the complex unit disc. -/
theorem unitDisc_eq_preimage_equivRealProdL2 :
    (unitDisc : Set (WithLp 2 (ℝ × ℝ))) =
      Complex.equivRealProdL2.symm ⁻¹' (unitBallOpens ℂ : Set ℂ) := by
  rw [coe_unitDisc, coe_unitBallOpens, LinearIsometryEquiv.preimage_ball,
    LinearIsometryEquiv.symm_symm, map_zero]

/-- The frontier of the unit disc is the unit circle. -/
theorem frontier_unitDisc : frontier (unitDisc : Set (WithLp 2 (ℝ × ℝ))) = sphere 0 1 :=
  frontier_ball 0 one_ne_zero

/-- The closure of the unit disc is the closed unit disc. -/
theorem closure_unitDisc : closure (unitDisc : Set (WithLp 2 (ℝ × ℝ))) = closedBall 0 1 :=
  closure_ball 0 one_ne_zero

/-- The unit disc is a Lipschitz domain with every positive Lipschitz constant. -/
theorem isLipschitzDomainWith_unitDisc {L : ℝ≥0} (hL : 0 < L) :
    (unitDisc : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L :=
  isLipschitzDomainWith_ball 0 one_pos hL

/-- The unit disc is bounded. -/
theorem isBounded_unitDisc : IsBounded (unitDisc : Set (WithLp 2 (ℝ × ℝ))) :=
  isBounded_ball

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich compactness on the closed disc.** For `1 ≤ p ≤ ∞`, the value map
`W^{1,p}(D) → Lᵖ(D)` of the unit disc is a compact operator. -/
theorem W1p.isCompactOperator_valueL_unitDisc :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := unitDisc) (p := p)) :=
  W1p.isCompactOperator_valueL_of_isLipschitzDomainWith
    (isLipschitzDomainWith_unitDisc one_pos) isBounded_unitDisc

/-- **Extension from the closed disc.** There is a bounded linear extension operator
`W^{1,p}(D) → W^{1,p}(ℝ²)` whose composite with restriction to the disc is the identity
and which preserves almost-everywhere nonnegativity. -/
theorem W1p.exists_extensionL_unitDisc :
    ∃ T : W1p volume unitDisc p →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × ℝ))) p,
      (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume unitDisc p) ∧
      ∀ u, (∀ᵐ x ∂volume.restrict unitDisc, 0 ≤ W1p.value u x) →
        ∀ᵐ x ∂volume, 0 ≤ W1p.value (T u) x :=
  W1p.exists_extensionL_of_isLipschitzDomainWith (isLipschitzDomainWith_unitDisc one_pos)
    isBounded_unitDisc

/-- **Trace on the unit circle.** For `1 ≤ p < ∞` there is a bounded linear trace operator from
`W^{1,p}(D)` to `Lᵖ` of the unit circle with its arc-length measure, which sends every function
continuous on the closed disc to its restriction to the circle. -/
theorem W1p.exists_trace_unitDisc (hp : p ≠ ∞) :
    ∃ T : W1p volume unitDisc p →L[ℝ]
        Lp ℝ p ((μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (sphere 0 1)),
      ∀ (u : W1p volume unitDisc p) (f : WithLp 2 (ℝ × ℝ) → ℝ),
        ContinuousOn f (closedBall 0 1) →
        W1p.value u =ᵐ[volume.restrict (unitDisc : Set (WithLp 2 (ℝ × ℝ)))] f →
        T u =ᵐ[(μHE[1] : Measure (WithLp 2 (ℝ × ℝ))).restrict (sphere 0 1)] f := by
  have h := W1p.exists_frontierTrace (p := p) hp (isLipschitzDomainWith_unitDisc one_pos)
    isBounded_unitDisc
  rwa [finrank_self, frontier_unitDisc, closure_unitDisc] at h

/-- In the coordinates `z ↦ (re z, im z)`, viewed as an affine isometry, the Euclidean unit disc
is the complex unit disc. -/
private theorem unitDisc_eq_preimage_toAffineIsometryEquiv :
    (unitDisc : Set (WithLp 2 (ℝ × ℝ))) =
      Complex.equivRealProdL2.toAffineIsometryEquiv.symm ⁻¹' (unitBallOpens ℂ : Set ℂ) := by
  rw [unitDisc_eq_preimage_equivRealProdL2]
  ext x
  have hx : Complex.equivRealProdL2.toAffineIsometryEquiv.symm x =
      Complex.equivRealProdL2.symm x :=
    Complex.equivRealProdL2.toAffineIsometryEquiv.symm_apply_eq.2 (by
      rw [LinearIsometryEquiv.coe_toAffineIsometryEquiv, LinearIsometryEquiv.apply_symm_apply])
  rw [mem_preimage, mem_preimage, hx]

/-- The arc-length trace on the unit circle of a real Sobolev function on the complex unit disc
`unitBallOpens ℂ`, read in the coordinates `z ↦ (re z, im z)`. -/
def W1p.complexUnitDiscFrontierTraceL (hp : p ≠ ∞) : W1p volume (unitBallOpens ℂ) p →L[ℝ]
    Lp ℝ p ((μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
      (frontier (unitDisc : Set (WithLp 2 (ℝ × ℝ))))) :=
  (W1p.frontierTrace hp (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc).comp
    (W1p.compAffineIsometryEquivL Complex.equivRealProdL2.toAffineIsometryEquiv.symm
      unitDisc_eq_preimage_toAffineIsometryEquiv)

/-- The unit-circle trace of a Sobolev function on the complex unit disc that agrees with a
function `f` continuous on the closed disc is `f`, read in the coordinates `z ↦ (re z, im z)`. -/
theorem W1p.complexUnitDiscFrontierTraceL_ae_eq_of_continuousOn (hp : p ≠ ∞)
    {v : W1p volume (unitBallOpens ℂ) p} {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1))
    (hv : W1p.value v =ᵐ[volume.restrict (unitBallOpens ℂ : Set ℂ)] f) :
    W1p.complexUnitDiscFrontierTraceL hp v
      =ᵐ[(μHE[finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (frontier (unitDisc : Set (WithLp 2 (ℝ × ℝ))))]
      fun x ↦ f (Complex.equivRealProdL2.symm x) := by
  set g := Complex.equivRealProdL2.toAffineIsometryEquiv.symm
  have hg (x : WithLp 2 (ℝ × ℝ)) : g x = Complex.equivRealProdL2.symm x :=
    g.symm.symm_apply_eq.2 (by
      rw [AffineIsometryEquiv.symm_symm, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        LinearIsometryEquiv.apply_symm_apply])
  have hcont : ContinuousOn (fun x ↦ f (Complex.equivRealProdL2.symm x))
      (closure (unitDisc : Set (WithLp 2 (ℝ × ℝ)))) := by
    rw [closure_unitDisc]
    exact hf.comp Complex.equivRealProdL2.symm.continuous.continuousOn fun x hx ↦ by
      simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx
  have hmp := g.measurePreserving.restrict_of_preimage_eq (unitBallOpens ℂ).isOpen.measurableSet
    unitDisc_eq_preimage_toAffineIsometryEquiv
  refine W1p.frontierTrace_ae_eq_of_continuousOn hp _ _ hcont ?_
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae g unitDisc_eq_preimage_toAffineIsometryEquiv
    v, hmp.quasiMeasurePreserving.ae hv] with x h₁ h₂
  exact h₁.trans (h₂.trans (congrArg f (hg x)))

/-- For finite `p`, the zero-boundary Sobolev submodule of the complex unit disc is the kernel of
the unit-circle trace `W1p.complexUnitDiscFrontierTraceL`. -/
theorem W1p.mem_w1p0Submodule_iff_complexUnitDiscFrontierTraceL_eq_zero (hp : p ≠ ∞)
    (v : W1p volume (unitBallOpens ℂ) p) :
    v ∈ w1p0Submodule volume (unitBallOpens ℂ) p ↔ W1p.complexUnitDiscFrontierTraceL hp v = 0 :=
  W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero hp
    (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc
    Complex.equivRealProdL2.toAffineIsometryEquiv unitDisc_eq_preimage_toAffineIsometryEquiv v

/-- **The identity of `W^{1,p}(D)` is not compact.** Unlike the value map into `Lᵖ(D)`, the
identity of the infinite-dimensional space `W^{1,p}(D)` is not a compact operator. -/
theorem W1p.not_isCompactOperator_id_unitDisc :
    ¬IsCompactOperator (id : W1p volume unitDisc p → W1p volume unitDisc p) :=
  W1p.not_isCompactOperator_id ⟨0, by simp⟩

end TauCeti
