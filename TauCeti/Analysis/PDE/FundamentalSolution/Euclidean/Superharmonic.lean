/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.EReal
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.BallPotential
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# The fundamental solution is superharmonic

Let `Φ = TauCeti.fundamentalSolution n` be the fundamental solution of `-Δ` on `ℝⁿ`, with the
value `⊤` at the origin. For `n ≥ 2` it is continuous as an `EReal`-valued function
(`TauCeti.continuous_fundamentalSolution`), and for every pole `a` the function `x ↦ Φ(x - a)`
is superharmonic on every open set (`TauCeti.isSuperharmonicOn_fundamentalSolution_sub`), in
the sense of `TauCeti.IsSuperharmonicOn`. In the plane this says that `log ‖x - a‖`, with the
value `-∞` at `a`, is subharmonic, the basic example of a subharmonic function with a pole.

## The argument

Off the pole, `Φ(· - a)` agrees with its real kernel `k = TauCeti.fundamentalSolutionKernel n`:
the Newtonian kernel for `n ≥ 3` and `-(2π)⁻¹ log ‖·‖` for `n = 2`. The kernel is locally
integrable, and for a ball `B(x, r)` whose centre is not the pole its average is at most its value
at the centre. Outside the ball this is the mean-value property of the harmonic kernel; when the
ball contains the pole it is Newton's computation of the potential of a uniform ball
(`TauCeti.setAverage_ball_newtonianKernel_sub_le`, and
`TauCeti.setAverage_ball_planarNewtonianKernel_sub_le` transported from `ℂ` along a linear
isometry). Every continuous minorant of `Φ(· - a)` on the closed ball lies below `k(· - a)`
almost everywhere, so the ball mean is at most this average
(`TauCeti.ballMean_le_coe_setAverage_of_ae_le`). At the pole the inequality is trivial, the
value there being `⊤`.

In dimension one the value `⊤` at the origin is not lower semicontinuous, since the Newtonian
kernel `-|x| / 2` is bounded near `0`; this is why `n ≥ 2` is assumed.

## Main statements

* `TauCeti.fundamentalSolutionKernel_two_eq`: in the plane, the real kernel is the planar
  Newtonian kernel after any linear isometry onto `ℂ`.
* `TauCeti.locallyIntegrable_fundamentalSolutionKernel`: the real kernel is locally integrable.
* `TauCeti.setAverage_ball_fundamentalSolutionKernel_sub_le`: the super-mean-value inequality of
  the real kernel on the balls whose centre is not the pole.
* `TauCeti.isSuperharmonicOn_fundamentalSolution_sub`: for `n ≥ 2`, `Φ(· - a)` is superharmonic
  on every open set.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, 2001, Section 3.1.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology

variable {n : ℕ}

/-- In the plane, the real kernel of `Φ` is the planar Newtonian kernel after any linear isometry
onto `ℂ`. -/
theorem fundamentalSolutionKernel_two_eq (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) :
    fundamentalSolutionKernel 2 = planarNewtonianKernel ∘ e := by
  ext v
  simp [fundamentalSolutionKernel_def, planarNewtonianKernel_def, e.norm_map]

/-- **Super-mean-value inequality of the real kernel.** In every dimension, the real kernel
`k = TauCeti.fundamentalSolutionKernel n` of `Φ` dominates its averages over the balls whose centre
is not the pole: `⨍_{B(x, r)} k(y - a) dy ≤ k(x - a)` for `x ≠ a`. -/
theorem setAverage_ball_fundamentalSolutionKernel_sub_le
    {x a : EuclideanSpace ℝ (Fin n)} (hxa : x ≠ a) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball x r, fundamentalSolutionKernel n (y - a) ≤
      fundamentalSolutionKernel n (x - a) := by
  rcases eq_or_ne n 2 with rfl | h2
  · -- In the plane, transport Newton's computation for discs from `ℂ`.
    set e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    simp_rw [fundamentalSolutionKernel_two_eq e, Function.comp_apply, map_sub,
      planarNewtonianKernel_sub_comm _ (e a)]
    have hpre : e.toHomeomorph.toMeasurableEquiv ⁻¹' ball (e x) r = ball x r := by
      simp [e.preimage_ball]
    have h := setAverage_comp_preimage_of_map_eq_smul (e := e.toHomeomorph.toMeasurableEquiv)
      (μ := volume) (ν := volume) (by simpa using e.measurePreserving.map_eq) one_ne_zero
      ENNReal.one_ne_top (fun z ↦ planarNewtonianKernel (e a - z)) (ball (e x) r)
    rw [hpre] at h
    refine h.le.trans ?_
    exact setAverage_ball_planarNewtonianKernel_sub_le (e.injective.ne hxa.symm) hr
  · simp_rw [fundamentalSolutionKernel_of_ne_two h2, newtonianKernel_sub_comm n _ a]
    exact setAverage_ball_newtonianKernel_sub_le hxa.symm hr

/-- The real kernel `TauCeti.fundamentalSolutionKernel n` of `Φ` is locally integrable in every
dimension. -/
theorem locallyIntegrable_fundamentalSolutionKernel (n : ℕ) :
    LocallyIntegrable (fundamentalSolutionKernel n) := by
  rcases eq_or_ne n 2 with rfl | h2
  · rw [fundamentalSolutionKernel_two_eq Complex.orthonormalBasisOneI.repr.symm]
    exact locallyIntegrable_planarNewtonianKernel_comp _
  · rw [fundamentalSolutionKernel_of_ne_two h2]
    exact locallyIntegrable_newtonianKernel n

/-- **The fundamental solution is superharmonic.** For `n ≥ 2` and any pole `a`, the function
`x ↦ Φ(x - a)`, equal to `⊤` at `a`, is superharmonic on every open set `Ω ⊆ ℝⁿ`. For `n = 2`
this is the subharmonicity of `x ↦ log ‖x - a‖`, with the value `-∞` at `a`. -/
theorem isSuperharmonicOn_fundamentalSolution_sub (hn : 2 ≤ n) (a : EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) :
    IsSuperharmonicOn (fun x ↦ fundamentalSolution n (x - a)) Ω := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- Off the pole the function is the real kernel `k(· - a)`.
  have hcoe : ∀ {y}, y ≠ a →
      fundamentalSolution n (y - a) = fundamentalSolutionKernel n (y - a) :=
    fun hy ↦ fundamentalSolution_eq_coe_fundamentalSolutionKernel (sub_ne_zero.2 hy)
  refine
    { lowerSemicontinuousOn := ((continuous_fundamentalSolution hn).comp
        (continuous_sub_right a)).lowerSemicontinuous.lowerSemicontinuousOn Ω
      ne_bot := fun x _ ↦ ?_
      ballMean_le := fun x r hr _ ↦ ?_
      exists_ne_top := fun x hx ↦ ?_ }
  · rcases eq_or_ne x a with rfl | hxa
    · simp
    · exact hcoe hxa ▸ EReal.coe_ne_bot _
  · rcases eq_or_ne x a with rfl | hxa
    · simp
    -- The pole is a null set, so `k(· - a)` lies above every continuous minorant almost everywhere.
    have hae : ∀ᵐ y ∂(volume.restrict (ball x r)),
        fundamentalSolution n (y - a) ≤ fundamentalSolutionKernel n (y - a) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton a)] with y hy
      exact (hcoe hy).le
    have hint : IntegrableOn (fun y ↦ fundamentalSolutionKernel n (y - a)) (ball x r) :=
      (by simpa only [fundamentalSolutionKernel_sub_comm _ _ a] using
          (locallyIntegrable_fundamentalSolutionKernel n).comp_sub_left a :
        LocallyIntegrable fun y ↦ fundamentalSolutionKernel n (y - a)).integrableOn_isCompact
        (isCompact_closedBall x r) |>.mono_set ball_subset_closedBall
    calc ballMean (fun y ↦ fundamentalSolution n (y - a)) x r
        ≤ ((⨍ y in ball x r, fundamentalSolutionKernel n (y - a) : ℝ) : EReal) :=
          ballMean_le_coe_setAverage_of_ae_le hint hae
      _ ≤ fundamentalSolutionKernel n (x - a) :=
          EReal.coe_le_coe_iff.2 (setAverage_ball_fundamentalSolutionKernel_sub_le hxa hr)
      _ = fundamentalSolution n (x - a) := (hcoe hxa).symm
  · -- The component of `x` is open, so it contains a point other than `a`.
    have hmem : connectedComponentIn Ω x ∈ 𝓝 x :=
      hΩ.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)
    obtain ⟨y, hy, hyx⟩ := ((eventually_nhdsWithin_of_eventually_nhds hmem).and
      self_mem_nhdsWithin).exists (f := 𝓝[≠] x)
    rcases eq_or_ne x a with rfl | hxa
    · exact ⟨y, hy, hcoe hyx ▸ EReal.coe_ne_top _⟩
    · exact ⟨x, mem_connectedComponentIn hx, hcoe hxa ▸ EReal.coe_ne_top _⟩

end TauCeti
