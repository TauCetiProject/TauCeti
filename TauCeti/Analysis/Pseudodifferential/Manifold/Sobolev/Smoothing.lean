/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.ContMDiffMap
public import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
import TauCeti.Analysis.Pseudodifferential.SmoothKernel
import TauCeti.Analysis.Sobolev.BesselPotential.SmoothKernel

/-!
# Operators gaining every Sobolev order have order `-∞`

Let `M` be a compact manifold modelled on `ℝⁿ`, and read the Sobolev spaces `H^s(M)` through
finitely many charts `eᵢ` and cutoffs `ψᵢ` whose readings on `M` add up to `1`
(`TauCeti.chartReading`, `TauCeti.chartSobolevSpace`). An operator `P` on the smooth functions on
`M` that gains every Sobolev order, in the sense that for every real `s` there is a constant `C`
with

`‖P u‖_{H^s(M)} ≤ C ‖u‖_{H^{-s}(M)}`

for every smooth `u`, is an operator of order `-∞`
(`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_norm_chartReading_le`). Conversely,
an operator of order `-∞` is a classical pseudodifferential operator of order `-2s`, so it maps
`H^{-s}(M)` to `H^s(M)` (`TauCeti.exists_norm_chartReading_apply_le`): on a compact manifold the
operators of order `-∞` are exactly the operators gaining every Sobolev order
(`TauCeti.mem_smoothingPseudodifferentialOperators_iff_forall_norm_chartReading_le`).

This is how an operator known only through its mapping properties is recognised as smoothing: for
instance the difference between a spectral power of an elliptic operator and the quantization of an
asymptotic expansion of its symbol, which gains arbitrarily many orders, has order `-∞`.

## The argument

On a compact manifold every operator is properly supported, so it suffices to show that for every
chart `c` and cutoffs `φ`, `χ` in it the chart compression `u ↦ φ · P ((χ u) ∘ c) ∘ c⁻¹` is the
quantization of a smoothing symbol
(`TauCeti.mem_smoothingPseudodifferentialOperators_iff_isSmoothing`). Read as an operator on the
Schwartz functions on `ℝⁿ`, the compression gains every order on the Bessel-potential scale: the
reading in a chart is bounded by the chart readings of `M`
(`TauCeti.exists_norm_chartReading_le`), and so is the pullback from a chart
(`TauCeti.exists_norm_chartReading_complexCutoffPullback_le`). By the Euclidean theorem
(`LinearMap.exists_contDiff_apply_eq_integral_of_forall_norm_le`) it is the integral operator of a
smooth kernel `K`. Cutting `K` off by functions equal to `1` near the supports of `φ` and `χ`
changes neither the compression nor its values, and gives a smooth compactly supported kernel,
whose integral operator is the quantization of a smoothing symbol (`TauCeti.Symbol.ofKernel`).

## Main declarations

* `TauCeti.schwartzCompression`: the chart compression of an operator on `M` by two cutoffs, as an
  operator on the Schwartz functions on `ℝⁿ`.
* `TauCeti.exists_norm_schwartzCompression_le`: Sobolev bounds on `M` pass to chart compressions,
  with a constant that does not depend on the operator.
* `TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_norm_chartReading_le`: an operator
  gaining every Sobolev order on a compact manifold has order `-∞`.
* `TauCeti.mem_smoothingPseudodifferentialOperators_iff_forall_norm_chartReading_le`: on a compact
  manifold, the operators of order `-∞` are the operators gaining every Sobolev order.

## References

* M. E. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II, §2
  (operators of order `-∞`).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, §18.1
  (operators of order `-∞` on a manifold).
-/

public section

open MeasureTheory Set OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

variable {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ χ : 𝓓(⟨c.target, c.open_target⟩, ℝ))
  (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)

/-- The chart compression `u ↦ φ · P ((χ u) ∘ c) ∘ c⁻¹` of `P`, as an operator on the Schwartz
functions on `ℝⁿ`. -/
noncomputable def schwartzCompression :
    𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ) :=
  c.cutoffPushforwardSchwartz hc φ ∘ₗ P ∘ₗ c.complexCutoffPullback hc χ ∘ₗ
    SchwartzMap.toContMDiffMapₗ

theorem schwartzCompression_eq (u : 𝓢(CoordinateSpace n, ℂ)) :
    schwartzCompression hc φ χ P u = c.cutoffPushforwardSchwartz hc φ
      (P (c.complexCutoffPullback hc χ (SchwartzMap.toContMDiffMapₗ u))) :=
  (rfl)

/-- The values of `TauCeti.schwartzCompression` are those of the chart compression. -/
@[simp]
theorem schwartzCompression_apply (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    schwartzCompression hc φ χ P u x =
      c.complexChartCompression hc φ χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  simp [schwartzCompression]

/-- The chart compression depends linearly on the operator. -/
theorem schwartzCompression_sub (P Q : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    schwartzCompression hc φ χ (P - Q) =
      schwartzCompression hc φ χ P - schwartzCompression hc φ χ Q := by
  simp only [schwartzCompression, LinearMap.sub_comp, LinearMap.comp_sub]

/-- **Chart compressions inherit Sobolev bounds.** For all real `s` and `t` there is a constant `D`
such that every operator `P` on the smooth functions on `M` with
`‖P u‖_{H^s(M)} ≤ C ‖u‖_{H^t(M)}` in the chart readings has chart compression bounded by `D C`
from `H^t(ℝⁿ)` to `H^s(ℝⁿ)`. The constant `D` does not depend on `P`. -/
theorem exists_norm_schwartzCompression_le {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (s t : ℝ) :
    ∃ D, 0 ≤ D ∧ ∀ (P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (C : ℝ), 0 ≤ C →
      (∀ u, ‖chartReading he ψ s (P u)‖ ≤ C * ‖chartReading he ψ t u‖) →
      ∀ u, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (schwartzCompression hc φ χ P u)‖ ≤
        D * C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_chartReading_le he ψ (fun _ : Unit ↦ hc) (fun _ ↦ φ) hψ s
  obtain ⟨C₃, hC₃⟩ := exists_norm_chartReading_complexCutoffPullback_le he ψ hc χ t
  refine ⟨|C₁| * |C₃|, by positivity, fun P C hC0 hP u ↦ ?_⟩
  set v := c.complexCutoffPullback hc χ (SchwartzMap.toContMDiffMapₗ u) with hv
  calc ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (schwartzCompression hc φ χ P u)‖
      ≤ ‖chartReading (fun _ : Unit ↦ hc) (fun _ ↦ φ) s (P v)‖ := by
        rw [schwartzCompression, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, ← chartReading_apply (fun _ : Unit ↦ hc) (fun _ ↦ φ) s _ ()]
        exact PiLp.norm_apply_le _ ()
    _ ≤ |C₁| * ‖chartReading he ψ s (P v)‖ := (hC₁ _).trans (by gcongr; exact le_abs_self _)
    _ ≤ |C₁| * (C * ‖chartReading he ψ t v‖) := by
        gcongr
        exact hP v
    _ ≤ |C₁| * (C * (|C₃| * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖)) := by
        gcongr
        rw [hv, SchwartzMap.toContMDiffMapₗ_apply]
        exact (hC₃ u).trans (by gcongr; exact le_abs_self _)
    _ = _ := by ring

/-- **A chart compression only sees its input near the support of the input cutoff.** If `θ = 1`
on the support of `χ`, multiplying the input by `θ` does not change the compression. -/
theorem schwartzCompression_smulLeftCLM {θ : 𝓢(CoordinateSpace n, ℂ)}
    (hθ : ∀ y ∈ tsupport χ, θ y = 1) (u : 𝓢(CoordinateSpace n, ℂ)) :
    schwartzCompression hc φ χ P (SchwartzMap.smulLeftCLM ℂ ⇑θ u) =
      schwartzCompression hc φ χ P u := by
  simp only [schwartzCompression, LinearMap.comp_apply, SchwartzMap.toContMDiffMapₗ_apply]
  congr 2
  ext q
  by_cases hq : q ∈ c.source
  · simp only [complexCutoffPullback_apply_of_mem hc _ _ hq, ContMDiffMap.coe_ofContDiff,
      SchwartzMap.smulLeftCLM_apply_apply θ.hasTemperateGrowth]
    by_cases hχq : χ (c q) = 0
    · simp [hχq]
    · rw [hθ _ (subset_tsupport _ hχq), one_smul]
  · simp [complexCutoffPullback_apply_of_notMem hc _ _ hq]

/-- If a chart compression of `P` is the integral operator of a smooth kernel, it is the
quantization of a smoothing symbol: cutting the kernel off near the supports of the two cutoffs
changes neither the compression nor its values, and makes the kernel compactly supported. -/
private theorem exists_isSmoothing_of_schwartzCompression_eq_integral
    {K : CoordinateSpace n × CoordinateSpace n → ℂ} (hK : ContDiff ℝ ∞ K)
    (hKT : ∀ u x, schwartzCompression hc φ χ P u x = ∫ y, K (x, y) * u y) :
    ∃ r : Symbol n ℂ ℂ 0, r.IsSmoothing ∧ ∀ (u : 𝓢(CoordinateSpace n, ℂ)) x,
      quantizeSchwartzValue r.coefficient u x =
        c.complexChartCompression hc φ χ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  obtain ⟨θ₁, hθ₁⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤)
    (fun _ : Unit ↦ φ)
  obtain ⟨θ₂, hθ₂⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤)
    (fun _ : Unit ↦ χ)
  set K' : CoordinateSpace n × CoordinateSpace n → ℂ := fun p ↦
    ((θ₁ () p.1 * θ₂ () p.2 : ℝ) : ℂ) * K p with hK'
  have hK'c : HasCompactSupport K' := by
    refine ((θ₁ ()).hasCompactSupport.isCompact.prod
      (θ₂ ()).hasCompactSupport.isCompact).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun p hp ↦ ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _)))
    have h : θ₁ () p.1 * θ₂ () p.2 ≠ 0 := fun h ↦ hp (by rw [hK']; simp only [h,
      Complex.ofReal_zero, zero_mul])
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
  have hK's : ContDiff ℝ ∞ K' :=
    (Complex.ofRealCLM.contDiff.comp (((θ₁ ()).contDiff.comp contDiff_fst).mul
      ((θ₂ ()).contDiff.comp contDiff_snd))).mul hK
  refine ⟨Symbol.ofKernel (fun p ↦ K' p • ContinuousLinearMap.id ℂ ℂ)
    (hK's.smul contDiff_const) hK'c.smul_right, Symbol.isSmoothing_ofKernel _ _, fun u x ↦ ?_⟩
  -- The input cutoff does not change the compression, nor the output cutoff its values.
  have hθt : (⇑(θ₂ ()) : CoordinateSpace n → ℝ).HasTemperateGrowth :=
    (θ₂ ()).hasCompactSupport.hasTemperateGrowth (θ₂ ()).contDiff
  have hTθ : schwartzCompression hc φ χ P (SchwartzMap.smulLeftCLM ℂ ⇑(θ₂ ()) u) =
      schwartzCompression hc φ χ P u := by
    simp only [schwartzCompression, LinearMap.comp_apply, SchwartzMap.toContMDiffMapₗ_apply,
      c.complexCutoffPullback_ofContDiff_smulLeftCLM_of_eq_one hc hθt (hθ₂ ()) u]
  have hout : schwartzCompression hc φ χ P u x = θ₁ () x * schwartzCompression hc φ χ P u x := by
    by_cases hφx : φ x = 0
    · simp [schwartzCompression, hφx]
    · rw [hθ₁ () _ (subset_tsupport _ hφx), Complex.ofReal_one, one_mul]
  rw [Symbol.quantizeSchwartzValue_ofKernel, ← schwartzCompression_apply, hout, ← hTθ, hKT,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [hK', smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply hθt, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- **Operators gaining every Sobolev order have order `-∞`.** Let `M` be a compact manifold
modelled on `ℝⁿ`, with finitely many charts `eᵢ` and cutoffs `ψᵢ` whose readings on `M` add up to
`1`. If an operator `P` on the smooth functions on `M` satisfies, for every real `s`,
`‖P u‖_{H^s(M)} ≤ C ‖u‖_{H^{-s}(M)}` in the chart readings for some constant `C`, then `P` is an
operator of order `-∞`. -/
theorem mem_smoothingPseudodifferentialOperators_of_forall_norm_chartReading_le [CompactSpace M]
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : ∀ s : ℝ, ∃ C, ∀ u, ‖chartReading he ψ s (P u)‖ ≤ C * ‖chartReading he ψ (-s) u‖) :
    P ∈ smoothingPseudodifferentialOperators := by
  -- On a compact manifold `P` is properly supported; its chart compressions have smooth kernels.
  refine (mem_smoothingPseudodifferentialOperators_iff_isSmoothing 0).2
    ⟨isProperlySupported_of_compactSpace P, fun c hc φ χ ↦ ?_⟩
  obtain ⟨K, hK, hKT⟩ :=
    (schwartzCompression hc φ χ P).exists_contDiff_apply_eq_integral_of_forall_norm_le fun s ↦ by
      obtain ⟨C, hC⟩ := hP s
      obtain ⟨D, -, hD⟩ := exists_norm_schwartzCompression_le hc φ χ hψ s (-s)
      exact ⟨D * |C|, hD P |C| (abs_nonneg C) fun u ↦
        (hC u).trans (by gcongr; exact le_abs_self C)⟩
  exact exists_isSmoothing_of_schwartzCompression_eq_integral hc φ χ P hK hKT

/-- **The operators of order `-∞` are the operators gaining every Sobolev order.** On a compact
manifold modelled on `ℝⁿ`, with finitely many charts `eᵢ` and cutoffs `ψᵢ` whose readings on `M`
add up to `1`, an operator `P` on the smooth functions has order `-∞` exactly when for every real
`s` there is a constant `C` with `‖P u‖_{H^s(M)} ≤ C ‖u‖_{H^{-s}(M)}` in the chart readings. -/
theorem mem_smoothingPseudodifferentialOperators_iff_forall_norm_chartReading_le [CompactSpace M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} :
    P ∈ smoothingPseudodifferentialOperators ↔
      ∀ s : ℝ, ∃ C, ∀ u, ‖chartReading he ψ s (P u)‖ ≤ C * ‖chartReading he ψ (-s) u‖ :=
  ⟨fun hP s ↦ exists_norm_chartReading_apply_le
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (-(2 * s)) hP)
      hψ (by linarith),
    mem_smoothingPseudodifferentialOperators_of_forall_norm_chartReading_le hψ⟩

end TauCeti
