/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal

/-!
# Approximation by the functions of a reproducing kernel Hilbert space

Let `H` be a reproducing kernel Hilbert space of scalar functions on a topological space `X`, with
kernel `K(x, y) = RKHS.kernel H x y 1`. Its kernel vector at `x` is the function
`RKHS.kerFun H x 1 = K(·, x)`, which is the section `y ↦ K(y, x)` of the transposed kernel. If the
transposed kernel is universal (`TauCeti.IsUniversalKernel`), its continuous sections span a dense
subspace of `C(X, 𝕜)`, and each finite combination of them is a function of `H`. So the functions
of `H` approximate every continuous function uniformly on compact sets, and, on a compact space,
every function of `Lᵖ(μ)`, `p < ∞`, for a finite weakly regular Borel measure `μ`. For real scalars
the kernel is symmetric (`RKHS.kernel_one_comm`), so the hypothesis is the universality of `K`
itself.

The `L¹(μ)` statement is the approximation step in the consistency of kernel methods: by it, a risk
that is continuous for the `L¹(μ)` seminorm, such as the hinge risk of a support vector machine,
has the same infimum over `H` as over all integrable scores.

## Main results

* `TauCeti.IsUniversalKernel.dense_setOf_exists_rkhs_coe_eq`: the continuous functions that are
  functions of `H` are dense in `C(X, 𝕜)` for the compact-open topology.
* `TauCeti.IsUniversalKernel.exists_rkhs_forall_norm_sub_lt`: uniform approximation on a compact
  set by a continuous function of `H`.
* `TauCeti.IsUniversalKernel.exists_rkhs_eLpNorm_sub_le`: on a compact space, approximation in
  `Lᵖ(μ)`, `p < ∞`, by a continuous function of `H`.
* `TauCeti.IsUniversalKernel.exists_rkhs_integral_norm_sub_le`: the same in `L¹(μ)`, stated with
  the Bochner integral.

## References

* I. Steinwart, *On the influence of the kernel on the consistency of support vector machines*,
  J. Mach. Learn. Res. 2 (2001), 67--93, Definition 4.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [RKHS 𝕜 H X 𝕜] [TopologicalSpace X]

/-- **The functions of a reproducing kernel Hilbert space are dense** when the kernel is universal:
the continuous functions on `X` that are functions of `H` form a dense subset of `C(X, 𝕜)`, for
the compact-open topology. The hypothesis is the universality of the transposed kernel
`(x, y) ↦ K(y, x)`, whose sections are the kernel vectors `RKHS.kerFun H x 1`; for real scalars it
is the universality of `K` (`RKHS.kernel_one_comm`). -/
theorem IsUniversalKernel.dense_setOf_exists_rkhs_coe_eq
    (hk : IsUniversalKernel fun x y ↦ RKHS.kernel H y x 1) :
    Dense {f : C(X, 𝕜) | ∃ h : H, ⇑h = ⇑f} := by
  refine ((isUniversalKernel_def _).1 hk).mono fun f hf ↦ ?_
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, hx⟩ := hf
    exact ⟨RKHS.kerFun H x 1, funext fun y ↦ by rw [RKHS.kerFun_apply, hx]⟩
  | zero => exact ⟨0, by rw [RKHS.coe_zero, FunLike.coe_zero]⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by rw [RKHS.coe_add, FunLike.coe_add, ha, hb]⟩
  | smul c f _ hf =>
    obtain ⟨a, ha⟩ := hf
    exact ⟨c • a, by rw [RKHS.coe_smul, FunLike.coe_smul, ha]⟩

/-- **Uniform approximation on compact sets.** If the kernel is universal, every continuous
function is, on each compact set, uniformly within any `ε > 0` of a continuous function of `H`. -/
theorem IsUniversalKernel.exists_rkhs_forall_norm_sub_lt
    (hk : IsUniversalKernel fun x y ↦ RKHS.kernel H y x 1) {K : Set X} (hK : IsCompact K)
    (f : C(X, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : H, Continuous h ∧ ∀ x ∈ K, ‖f x - h x‖ < ε := by
  have hU := SetRel.ball_mem_nhds f <|
    ContinuousMap.hasBasis_compactConvergenceUniformity.mem_of_mem
      (i := (K, {p : 𝕜 × 𝕜 | dist p.1 p.2 < ε})) ⟨hK, Metric.dist_mem_uniformity hε⟩
  obtain ⟨g, ⟨h, hh⟩, hg⟩ := hk.dense_setOf_exists_rkhs_coe_eq.inter_nhds_nonempty hU
  refine ⟨h, hh ▸ g.continuous, fun x hx ↦ ?_⟩
  rw [← dist_eq_norm, hh, dist_comm]
  exact hg x hx

section Measure

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- **Approximation in `Lᵖ`.** On a compact normal space with a finite weakly regular Borel
measure `μ`, if the kernel is universal, every function of `Lᵖ(μ)` with `p < ∞` is within any
`ε > 0` of a continuous function of `H` in the `Lᵖ(μ)` seminorm. -/
theorem IsUniversalKernel.exists_rkhs_eLpNorm_sub_le [CompactSpace X] [NormalSpace X]
    [μ.WeaklyRegular] [IsFiniteMeasure μ] (hk : IsUniversalKernel fun x y ↦ RKHS.kernel H y x 1)
    {p : ℝ≥0∞} (hp : p ≠ ∞) {g : X → 𝕜} (hg : MemLp g p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ h : H, Continuous h ∧ eLpNorm (g - ⇑h) p μ ≤ ε := by
  -- Split `g - h = (g - f) + (f - h)` through a bounded continuous `f` close to `g` in `Lᵖ(μ)`,
  -- and choose `h` uniformly close to `f`.
  obtain ⟨η, hη, hηε⟩ := exists_Lp_half 𝕜 μ p hε
  obtain ⟨f, hf, -⟩ := hg.exists_boundedContinuous_eLpNorm_sub_le hp hη.ne'
  have hμ : μ Set.univ ^ p.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (measure_ne_top μ _)
  obtain ⟨c, hc, hcη⟩ := ENNReal.exists_pos_mul_lt hμ hη.ne'
  have hδ : 0 < (min c 1).toReal :=
    ENNReal.toReal_pos (lt_min hc one_pos).ne' (min_lt_of_right_lt ENNReal.one_lt_top).ne
  obtain ⟨h, hhc, hh⟩ :=
    hk.exists_rkhs_forall_norm_sub_lt isCompact_univ f.toContinuousMap hδ
  refine ⟨h, hhc, ?_⟩
  have hfh : eLpNorm (⇑f - ⇑h) p μ ≤ η := by
    refine (eLpNorm_le_of_ae_bound (f.continuous.sub hhc).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hh x trivial).le)).trans ?_
    rw [ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.one_lt_top).ne, mul_comm]
    exact (mul_le_mul_left (min_le_left c 1) _).trans hcη.le
  simpa using (hηε _ _ hf hfh).le

/-- **Approximation in `L¹`.** On a compact normal space with a finite weakly regular Borel
measure `μ`, if the kernel is universal, every integrable function `g` satisfies
`∫ ‖g - h‖ dμ ≤ ε` for some continuous function `h` of `H`, for any `ε > 0`. -/
theorem IsUniversalKernel.exists_rkhs_integral_norm_sub_le [CompactSpace X] [NormalSpace X]
    [μ.WeaklyRegular] [IsFiniteMeasure μ] (hk : IsUniversalKernel fun x y ↦ RKHS.kernel H y x 1)
    {g : X → 𝕜} (hg : Integrable g μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : H, Continuous h ∧ ∫ x, ‖g x - h x‖ ∂μ ≤ ε := by
  obtain ⟨h, hhc, hh⟩ := hk.exists_rkhs_eLpNorm_sub_le ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hg) (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨h, hhc, ?_⟩
  have hgh := hg.aestronglyMeasurable.sub hhc.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hgh] at hh
  have := integral_norm_eq_lintegral_eNorm hgh
  simp only [Pi.sub_apply] at this hh
  exact this ▸ ENNReal.toReal_le_of_le_ofReal hε.le hh

end Measure

end TauCeti
