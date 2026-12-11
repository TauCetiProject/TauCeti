/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity.Smooth
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.BranchValue

/-!
# Removal of a branch point of a pseudoholomorphic curve

Let `u : S → N` be a nonconstant closed pseudoholomorphic curve factoring as `u = v ∘ π` through a
finite holomorphic branched cover `π : S → S₀`, such as the quotient of `S` by the coincident
branches of `u` (`TauCeti.CoincidentBranchQuotient`). Off the finitely many branch values of `π`,
the curve `v` is a local composite of `u` with holomorphic local inverses of `π`, hence
pseudoholomorphic. At a branch value, in centred holomorphic coordinates in which `π` reads
`χ ↦ χ ^ e`, the curve `v` is only known to satisfy `v (χ ^ e) = f χ` for a smooth `f`, the
reading of `u`. This file shows that this suffices for `v` to extend across the branch value: its
Dirichlet energy is finite there, so the removal of singularities theorem applies.

**The energy near a branch value.** If `v` solves `∂ₜv = J ∂ₛv` on the punctured disc
`B(z₀, ρ ^ e) \ {z₀}`, with `J² = -1` and `‖J‖ ≤ M` along `v`, and the pullback
`χ ↦ v (z₀ + χ ^ e)` has bounded derivative on the punctured disc `B(0, ρ) \ {0}`, then the
energy density `‖∂ₛv‖ ^ 2` is integrable near `z₀`
(`TauCeti.integrableOn_norm_fderiv_apply_one_sq_of_comp_pow`, in
`TauCeti.Analysis.Complex.CauchyRiemann.BranchValue`): it is bounded by a power of the distance to
`z₀` of exponent greater than `-2`.

**The extension.** With the finite energy, the removal of singularities theorem
(`TauCeti.SymplecticForm.exists_contDiffOn_update_of_finite_energy`) fills the branch value: if
`v` is `C³` on the punctured disc with image in a compact set on which a `C^ℓ` structure `J`
is tamed, and `χ ↦ v (z₀ + χ ^ e)` agrees on the punctured disc with a map `C¹` on the closed disc
`‖χ‖ ≤ ρ`, then `v` has a limit at `z₀` and the filled map is a `C^ℓ` solution of the
Cauchy--Riemann equation on the whole disc
(`TauCeti.SymplecticForm.exists_contDiffOn_update_of_comp_pow`).

This is the local step in the normalization of a closed pseudoholomorphic curve through a simple
curve: the curve `v` on the quotient by coincident branches is smooth and pseudoholomorphic at the
images of the critical values of `u` (McDuff--Salamon, proof of Proposition 2.5.1).

## Main results

* `TauCeti.SymplecticForm.exists_contDiffOn_update_of_comp_pow`: a pseudoholomorphic curve on a
  punctured disc whose pullback by `χ ↦ z₀ + χ ^ e` extends `C¹` across `0` extends to a `C^ℓ`
  solution across `z₀`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof, and
  Theorem 4.1.2 (removal of singularities).
-/

public section

open Complex Filter Metric Set Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {u f : ℂ → V} {J : V → V →L[ℝ] V} {z₀ : ℂ} {ρ c : ℝ} {W K : Set V} {ℓ : ℕ∞} {e : ℕ}

open Classical in
/-- **Removal of a branch point.** Let `J` be `C^ℓ`, `2 ≤ ℓ ≤ ∞`, near a compact set `K` on which
`J² = -1`, and let `u` be a `C³` solution of `∂ₜu = J(u) ∂ₛu` on the punctured disc
`B(z₀, ρ ^ e) \ {z₀}`, `0 < e`, with image in `K` and tamed by `ω` with a uniform constant. If the
pullback `χ ↦ u (z₀ + χ ^ e)` agrees on the punctured disc `B(0, ρ) \ {0}` with a map `f` that is
`C¹` on the closed disc `‖χ‖ ≤ ρ`, then `u` has a limit `q ∈ K` at `z₀`, and the filling
`Function.update u z₀ q` is of class `C^ℓ` on `B(z₀, ρ ^ e)`, with image in `K`, and solves the
Cauchy--Riemann equation at every point of `B(z₀, ρ ^ e)`, the branch point included. -/
theorem exists_contDiffOn_update_of_comp_pow (hℓ : 2 ≤ ℓ)
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hc : 0 < c) (hρ : 0 < ρ) (he : 0 < e)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hu : ContDiffOn ℝ 3 u (ball z₀ (ρ ^ e) \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ (ρ ^ e) \ {z₀}, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (huK : MapsTo u (ball z₀ (ρ ^ e) \ {z₀}) K)
    (htame : ∀ z ∈ ball z₀ (ρ ^ e) \ {z₀}, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (hf : ContDiffOn ℝ 1 f (closedBall 0 ρ))
    (hfu : ∀ χ ∈ ball (0 : ℂ) ρ \ {0}, u (z₀ + χ ^ e) = f χ) :
    ∃ q ∈ K, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧ MapsTo (Function.update u z₀ q) (ball z₀ (ρ ^ e)) K ∧
      ContDiffOn ℝ ℓ (Function.update u z₀ q) (ball z₀ (ρ ^ e)) ∧
      ∀ z ∈ ball z₀ (ρ ^ e), fderiv ℝ (Function.update u z₀ q) z I =
        J (Function.update u z₀ q z) (fderiv ℝ (Function.update u z₀ q) z 1) := by
  refine exists_contDiffOn_update_of_finite_energy hℓ hg hc (by positivity) hW hJ hK hKW hJsq hu
    hCR huK htame ?_
  -- `J` is bounded on the compact set `K`, and the derivative of `f` on the closed disc.
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKW)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hf.continuousOn_fderivWithin (TauCeti.uniqueDiffOn_closedBall 0 hρ) le_rfl)
  refine integrableOn_norm_fderiv_apply_one_sq_of_comp_pow he hρ.le
    (hu.differentiableOn (by norm_num)) hCR (fun w hw ↦ hJsq _ (huK hw))
    (fun w hw ↦ hM _ (huK hw)) (B := B) fun χ hχ ↦ ?_
  -- On the open punctured disc the pullback is `f`, whose derivative is its derivative within the
  -- closed disc.
  have hopen : IsOpen (ball (0 : ℂ) ρ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have heq : (fun χ ↦ u (z₀ + χ ^ e)) =ᶠ[𝓝 χ] f :=
    eventually_of_mem (hopen.mem_nhds hχ) hfu
  rw [heq.fderiv_eq, ← fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hχ.1)]
  calc ‖fderivWithin ℝ f (closedBall 0 ρ) χ 1‖
      ≤ ‖fderivWithin ℝ f (closedBall 0 ρ) χ‖ * ‖(1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ B := by simpa using hB χ (ball_subset_closedBall hχ.1)

end TauCeti.SymplecticForm
