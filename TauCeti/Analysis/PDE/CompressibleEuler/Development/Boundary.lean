/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Basic
import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Boundary

/-!
# The boundary of an Euler development

At a regular boundary point after the initial time, the outward conormal is future causal
for the limiting sound cone. Thus the boundary is spacelike or null, with the development
on its past side. This is the one-sided inequality in the study of null boundaries of
maximal developments. It requires neither maximality nor an extension of the fluid solution.

## References

* D. Christodoulou, *The Shock Development Problem*, arXiv:1705.00828v1, introduction.
* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*,
  arXiv:1212.2867v2, Chapter 1.
-/

public section

open Set Filter Topology

namespace TauCeti.CompressibleEuler.EquationOfState

/-- **The boundary of a development is future causal.** Suppose the development is locally
given by `φ < 0` at a boundary point `q` after the initial time, and the sound speed and velocity
have limits `c > 0` and `v` from inside. If `φ` is differentiable at `q`, then
`∂ₜφ + v · ∇φ ≥ c ‖∇φ‖` there. For a regular defining function this says that the outward
conormal is future causal. If `φ` is not differentiable at `q`, then `fderiv ℝ φ q` is zero
and the formal inequality reduces to `0 ≤ 0`. -/
theorem boundary_futureCausal {n : ℕ} (e : EquationOfState) {t₀ : ℝ}
    {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {S : Set (EuclideanSpace ℝ (Fin n))}
    {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : e.IsDevelopment t₀ Λ S Ubar D U) {q : ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ frontier D) (hqt : t₀ < q.1) {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : ∀ᶠ p in 𝓝 q, p ∈ D ↔ φ p < 0) {c : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hc : 0 < c) (hκ : Tendsto (e.acousticalCone U) (𝓝[D] q) (𝓝 (c, v))) :
    c * ‖(fderiv ℝ φ q).comp (.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ fderiv ℝ φ q (1, v) := by
  by_cases hd : DifferentiableAt ℝ φ q
  swap
  · simp [fderiv_zero_of_not_differentiableAt hd]
  have hqD : q ∉ D := fun hmem ↦
    hq.2 (mem_interior_iff_mem_nhds.2 (h.isHalfSpaceDomain.mem_nhds hmem hqt))
  have hle : φ q ≤ 0 := by
    apply le_of_tendsto_of_frequently hd.continuousAt.tendsto
    exact ((mem_closure_iff_frequently.1 hq.1).and_eventually hD).mono
      fun _ hp ↦ (hp.2.mp hp.1).le
  refine mul_norm_comp_inr_le_of_futureDomainOfDependence_eq h.futureDomainOfDependence_eq
    hqD (fun p hp ↦ (mem_singleton_iff.1 hp.1).trans_le hqt.le) hc hκ ?_
    hd.hasFDerivAt.hasFDerivWithinAt
  filter_upwards [self_mem_nhdsWithin, hD.filter_mono nhdsWithin_le_nhds] with p hp hpD
  exact hle.trans (not_lt.1 fun hneg ↦ hp (hpD.2 hneg))

end TauCeti.CompressibleEuler.EquationOfState
