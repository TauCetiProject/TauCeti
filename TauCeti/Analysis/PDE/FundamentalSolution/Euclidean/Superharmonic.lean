/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.EReal
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.BallPotential
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# The fundamental solution is superharmonic

Let `Φ = TauCeti.fundamentalSolution n` be the fundamental solution of `-Δ` on `ℝⁿ`, with the
value `⊤` at the origin. For `n ≥ 2` it tends to `+∞` at the origin, so it is continuous as an
`EReal`-valued function (`TauCeti.continuous_fundamentalSolution`), and for every pole `a` the
function `x ↦ Φ(x - a)` is superharmonic on every open set
(`TauCeti.isSuperharmonicOn_fundamentalSolution_sub`), in the sense of
`TauCeti.IsSuperharmonicOn`. In the plane this says that `log ‖x - a‖`, with the value `-∞` at
`a`, is subharmonic, the basic example of a subharmonic function with a pole.

## The argument

Off the pole, `Φ(· - a)` agrees with a real kernel `k`: the Newtonian kernel for `n ≥ 3` and
`-(2π)⁻¹ log ‖·‖` for `n = 2`. The kernel is locally integrable, and for a ball `B(x, r)` whose
centre is not the pole its average is at most its value at the centre. Outside the ball this is
the mean-value property of the harmonic kernel; when the ball contains the pole it is Newton's
computation of the potential of a uniform ball (`TauCeti.setAverage_ball_newtonianKernel_sub_le`,
and `TauCeti.setAverage_ball_planarNewtonianKernel_sub_le` transported from `ℂ` along a linear
isometry). Every continuous minorant of `Φ(· - a)` on the closed ball lies below `k(· - a)`
almost everywhere, so the ball mean is at most this average
(`TauCeti.ballMean_le_coe_setAverage_of_ae_le`). At the pole the inequality is trivial, the
value there being `⊤`.

In dimension one the value `⊤` at the origin is not lower semicontinuous, since the Newtonian
kernel `-|x| / 2` is bounded near `0`; this is why `n ≥ 2` is assumed.

## Main statements

* `TauCeti.continuous_fundamentalSolution`: for `n ≥ 2`, `Φ` is continuous into `EReal`.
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

/-- The real kernel that `Φ` agrees with off the origin. -/
private noncomputable def kernel (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if n = 2 then -(2 * Real.pi)⁻¹ * Real.log ‖v‖ else newtonianKernel n v

private theorem fundamentalSolution_eq_coe_kernel {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    fundamentalSolution n v = kernel n v := by
  unfold kernel
  rw [fundamentalSolution_def]
  split_ifs <;> first | rfl | contradiction

private theorem kernel_sub_comm (y a : EuclideanSpace ℝ (Fin n)) :
    kernel n (y - a) = kernel n (a - y) := by
  unfold kernel
  split_ifs
  · rw [norm_sub_rev]
  · exact newtonianKernel_sub_comm n y a

private theorem continuousAt_kernel {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ContinuousAt (kernel n) v := by
  unfold kernel
  split_ifs
  · exact (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hv)).const_mul _
  · exact (contDiffAt_newtonianKernel n hv).continuousAt

private theorem tendsto_kernel_nhdsNE_zero (hn : 2 ≤ n) :
    Tendsto (kernel n) (𝓝[≠] (0 : EuclideanSpace ℝ (Fin n))) atTop := by
  unfold kernel
  split_ifs with h2
  · subst h2
    have hnorm : Tendsto (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_norm_nhdsNE_zero
    exact (Real.tendsto_log_nhdsGT_zero.comp hnorm).const_mul_atBot_of_neg
      (neg_neg_of_pos (by positivity))
  · exact tendsto_newtonianKernel_nhdsNE_zero_atTop n (by omega)

/-- **The fundamental solution is continuous** as an `EReal`-valued function for `n ≥ 2`: it is a
continuous real function off the origin and tends to `⊤ = Φ(0)` there. -/
theorem continuous_fundamentalSolution (hn : 2 ≤ n) : Continuous (fundamentalSolution n) := by
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, fundamentalSolution_zero, EReal.tendsto_nhds_top_iff_real]
    intro c
    have hev := eventually_nhdsWithin_iff.1 ((tendsto_kernel_nhdsNE_zero hn).eventually
      (eventually_gt_atTop c))
    filter_upwards [hev] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · rw [fundamentalSolution_eq_coe_kernel hw0, EReal.coe_lt_coe_iff]
      exact hw hw0
  · refine (continuous_coe_real_ereal.continuousAt.comp (continuousAt_kernel hv)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw
    exact (fundamentalSolution_eq_coe_kernel hw).symm

/-- The kernel dominates its averages over the balls whose centre is not the pole. -/
private theorem setAverage_ball_kernel_sub_le {x a : EuclideanSpace ℝ (Fin n)}
    (hxa : x ≠ a) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball x r, kernel n (y - a) ≤ kernel n (x - a) := by
  rcases eq_or_ne n 2 with rfl | h2
  · -- In the plane, transport Newton's computation for discs from `ℂ`.
    set e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have hk : ∀ v, kernel 2 v = planarNewtonianKernel (e v) := fun v ↦ by
      simp [kernel, planarNewtonianKernel_def, e.norm_map]
    simp_rw [hk, map_sub, planarNewtonianKernel_sub_comm _ (e a)]
    have hpre : e.toHomeomorph.toMeasurableEquiv ⁻¹' ball (e x) r = ball x r := by
      simp [e.preimage_ball]
    have h := setAverage_comp_preimage_of_map_eq_smul (e := e.toHomeomorph.toMeasurableEquiv)
      (μ := volume) (ν := volume) (by simpa using e.measurePreserving.map_eq) one_ne_zero
      ENNReal.one_ne_top (fun z ↦ planarNewtonianKernel (e a - z)) (ball (e x) r)
    rw [hpre] at h
    refine h.le.trans ?_
    exact setAverage_ball_planarNewtonianKernel_sub_le (e.injective.ne hxa.symm) hr
  · simp only [kernel, h2, ite_false]
    simp_rw [newtonianKernel_sub_comm n _ a]
    exact setAverage_ball_newtonianKernel_sub_le h2 hxa.symm hr

private theorem locallyIntegrable_kernel (n : ℕ) : LocallyIntegrable (kernel n) := by
  rcases eq_or_ne n 2 with rfl | h2
  · have h := locallyIntegrable_planarNewtonianKernel_comp
      (Complex.orthonormalBasisOneI.repr.symm : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ)
    convert h using 1
    ext v
    simp only [kernel, ↓reduceIte, Function.comp_apply, planarNewtonianKernel_def,
      LinearIsometryEquiv.norm_map]
  · convert locallyIntegrable_newtonianKernel n using 1
    ext v
    simp only [kernel, h2, ite_false]

/-- **The fundamental solution is superharmonic.** For `n ≥ 2` and any pole `a`, the function
`x ↦ Φ(x - a)`, equal to `⊤` at `a`, is superharmonic on every open set `Ω ⊆ ℝⁿ`. For `n = 2`
this is the subharmonicity of `x ↦ log ‖x - a‖`, with the value `-∞` at `a`. -/
theorem isSuperharmonicOn_fundamentalSolution_sub (hn : 2 ≤ n) (a : EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) :
    IsSuperharmonicOn (fun x ↦ fundamentalSolution n (x - a)) Ω := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- Off the pole the function is the real kernel `k(· - a)`.
  have hcoe : ∀ {y}, y ≠ a → fundamentalSolution n (y - a) = kernel n (y - a) :=
    fun hy ↦ fundamentalSolution_eq_coe_kernel (sub_ne_zero.2 hy)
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
        fundamentalSolution n (y - a) ≤ kernel n (y - a) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton a)] with y hy
      exact (hcoe hy).le
    have hint : IntegrableOn (fun y ↦ kernel n (y - a)) (ball x r) :=
      (by simpa only [kernel_sub_comm _ a] using (locallyIntegrable_kernel n).comp_sub_left a :
        LocallyIntegrable fun y ↦ kernel n (y - a)).integrableOn_isCompact
        (isCompact_closedBall x r) |>.mono_set ball_subset_closedBall
    calc ballMean (fun y ↦ fundamentalSolution n (y - a)) x r
        ≤ ((⨍ y in ball x r, kernel n (y - a) : ℝ) : EReal) :=
          ballMean_le_coe_setAverage_of_ae_le hint hae
      _ ≤ kernel n (x - a) := EReal.coe_le_coe_iff.2 (setAverage_ball_kernel_sub_le hxa hr)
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
