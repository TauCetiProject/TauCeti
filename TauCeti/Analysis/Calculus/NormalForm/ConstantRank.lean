/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Calculus.NormalForm.Abstract
import TauCeti.Analysis.Calculus.FDeriv.Dimension
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Abstract normal forms of constant rank

Let `A v = T v + s v` be an abstract normal form (`TauCeti.AbstractNormalForm`) of class `C^n`,
`1 ≤ n`, between normed spaces over `ℝ` or `ℂ`, whose linear part `T` has finite rank. If the
derivative of `A` has at most the rank of `T` near `0`, then the singular part `s` vanishes near `0`
(`TauCeti.AbstractNormalForm.eventuallyEq_singular_zero_of_eventually_rank_le`): near `0`, `A` is
its linear part. This is the step from the normal form theorem to the constant rank theorem.

Projecting the derivative of `A` at `v` onto the range of `T` along the cokernel gives `T`. So if
its rank is at most that of `T`, it has the same kernel as `T`, and the derivative of `s` vanishes
along `ker T`. By the mean value theorem `s` is constant along `ker T` near `0`, and it vanishes on
the coimage.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Proposition 3.3(3).
-/

public section

open Filter
open scoped Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If the derivative of an abstract normal form of class `C^n`, `1 ≤ n`, with linear part of finite
rank has near `0` at most the rank of the linear part, then the singular part vanishes near `0`. -/
theorem AbstractNormalForm.eventuallyEq_singular_zero_of_eventually_rank_le
    {n : WithTop ℕ∞} (A : AbstractNormalForm 𝕜 E F n) (hn : 1 ≤ n)
    [FiniteDimensional 𝕜 A.linear.range]
    (hr : ∀ᶠ v in 𝓝 0, Module.rank 𝕜 (fderiv 𝕜 A v).range ≤ Module.rank 𝕜 A.linear.range) :
    A.singular =ᶠ[𝓝 0] 0 := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hr.and (A.isOpen_source.mem_nhds A.zero_mem_source))
  let π := A.coimage.projectionL A.linear.ker A.isTopCompl_ker_coimage.symm
  have hsd : DifferentiableOn 𝕜 A.singular (Metric.ball 0 ε) :=
    (A.contDiffOn_singular.differentiableOn hn0).mono fun v hv ↦ (hball hv).2
  -- The derivative of `A` has the kernel of `A.linear`, so that of the singular part kills it.
  have hker : ∀ u ∈ Metric.ball (0 : E) ε, ∀ v, π v = 0 → fderiv 𝕜 A.singular u v = 0 := by
    intro u hu v hv
    have hTv : A.linear v = 0 := (Submodule.projectionL_apply_eq_zero_iff _).1 hv
    have hs := (hsd.differentiableAt (Metric.isOpen_ball.mem_nhds hu)).hasFDerivAt
    have hA : HasFDerivAt A (A.linear + fderiv 𝕜 A.singular u) u := by
      rw [A.coe_def]
      exact A.linear.hasFDerivAt.add hs
    have hle := (hball hu).1
    rw [hA.fderiv] at hle
    have hfin : FiniteDimensional 𝕜 (A.linear + fderiv 𝕜 A.singular u).range :=
      Module.rank_lt_aleph0_iff.1 (hle.trans_lt (Module.rank_lt_aleph0 𝕜 _))
    have h0 := (hA.apply_eq_zero_iff_of_comp_eventuallyEq
      (.of_forall A.projectionL_range_apply)
      (Module.finrank_le_finrank_of_rank_le_rank (by simpa using hle)
        (Module.rank_lt_aleph0 𝕜 _))).2 hTv
    rwa [add_apply, hTv, zero_add] at h0
  -- Hence the singular part is constant along the kernel, and it vanishes on the coimage.
  have hev : ∀ᶠ v in 𝓝 (0 : E), ‖π v‖ + ‖v - π v‖ < ε :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hε)
  filter_upwards [hev] with v hv
  rw [← apply_proj_eq_of_fderiv_apply_eq_zero (Submodule.isIdempotentElem_projectionL _) hsd hker
    hv, Pi.zero_apply]
  exact A.singular_eq_zero_of_mem_coimage (Submodule.projectionL_apply_mem _ v)

end TauCeti
