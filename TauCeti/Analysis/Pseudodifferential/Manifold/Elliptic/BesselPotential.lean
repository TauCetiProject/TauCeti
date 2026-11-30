/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Estimate
public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.KernelProjection
import TauCeti.Analysis.Sobolev.BesselPotential.CompactlySupported

/-!
# The elliptic estimate on `H^{s,p}` without lower-order term

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), and `P` an elliptic classical pseudodifferential
operator of order `m` on `M`. Its kernel `ker P` is a finite-dimensional space of smooth functions
(`TauCeti.IsClassicalElliptic.finiteDimensional_ker`). For `1 < p < ∞` read the `H^{s,p}` norm of a
smooth function `u` through finitely many cutoffs `ψᵢ` in charts `e'ᵢ` whose readings on `M` add up
to `1`, as `∑ᵢ ‖ψᵢ · (u ∘ e'ᵢ⁻¹)‖_{H^{s,p}}`. The elliptic estimate in these norms
(`TauCeti.IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_add`) carries a
lower-order term `‖u‖_{H^{r,p}}`, which cannot be dropped on all smooth functions: on the circle the
Laplacian kills the constant function `1`. This file shows that it can be dropped on the
functions `L²(μ)`-orthogonal to the kernel: there is `C` with

`‖u‖_{H^{s + m,p}} ≤ C ‖P u‖_{H^{s,p}}` if `∫ ⟪v, u⟫ dμ = 0` for every smooth `v` with `P v = 0`

(`IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`, in
the namespace `TauCeti`).
The `L²(μ)`-orthogonal projection of a smooth `u` onto `ker P` is the smooth `w ∈ ker P` with
`u - w` orthogonal to the kernel, and it is bounded in every `H^{σ,p}` norm:
`‖w‖_{H^{σ,p}} ≤ C ‖u‖_{H^{σ,p}}`
(`TauCeti.IsClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`). So
it extends from smooth functions to the `H^{σ,p}` completions, and on its kernel the estimate above
holds; for `W^{k,p}`, `k` a natural number, this is the case `σ = k`.

The orthogonality is an `L²` condition, and the estimate without lower-order term is already known
on the `L²` Sobolev scale, where `P` is Fredholm
(`IsClassicalElliptic.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`, in the
namespace `TauCeti`).
It is transferred to the `Lᵖ` scale with a loss of orders, which the lower-order term absorbs. The
chart readings are supported in the fixed compact supports of the cutoffs, and for such functions
the `H^{σ,p}` norm controls the `H^{τ,q}` norm whenever `τ ≤ σ` and `τ + n (1 / p - 1 / q) ≤ σ`
(`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset`). Let `u` be orthogonal
to the kernel and put `t = s + m - n`, `r = t - n`. Then

`‖u‖_{H^{r,p}} ≲ ‖u‖_{H^t} ≲ ‖P u‖_{H^{t - m}} = ‖P u‖_{H^{s - n}} ≲ ‖P u‖_{H^{s,p}}`,

where `H^t` is the `L²` Sobolev space of the chart readings (`TauCeti.chartSobolevSpace`); inserted
into the elliptic estimate with lower-order term of order `r`, this gives the estimate. The bound on
the projection is proved in the same way: `w` lies in the kernel, so its `H^{σ,p}` norm is bounded
by its `H^{σ - 2n,p}` norm, hence by its `L²` Sobolev norm of order `σ - n`, where the projection
is bounded (`TauCeti.IsClassicalElliptic.isTopCompl_ker_chartSobolevExtension`).

## Main results

* `IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero`, in
  the namespace `TauCeti`: the estimate `‖u‖_{H^{s + m,p}} ≤ C ‖P u‖_{H^{s,p}}` for smooth `u`
  orthogonal to the kernel.
* `TauCeti.IsClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le`: the
  `L²(μ)`-orthogonal projection onto the kernel is bounded in every `H^{σ,p}` norm.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` elliptic estimates).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate on the orthogonal complement of the kernel on a compact manifold).
-/

public section

noncomputable section

open MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal
  InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-! ### Changing the exponent of the chart readings -/

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- In a chart, the `H^{σ,p}` norm of the reading `ψ · (u ∘ e⁻¹)` controls its `H^{τ,q}` norm, for
`τ ≤ σ` and `τ + n (1 / p - 1 / q) ≤ σ`: the readings are supported in the compact support of
`ψ`. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q)
    (hq_top : q ≠ ⊤) {σ τ : ℝ} (hτσ : τ ≤ σ) (hδ : τ + n * (p.toReal⁻¹ - q.toReal⁻¹) ≤ σ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM τ q (e.cutoffPushforwardSchwartz he ψ u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM σ p (e.cutoffPushforwardSchwartz he ψ u)‖ :=
  (SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset (F := ℂ)
    ψ.hasCompactSupport.isCompact hp hp_top hq hq_top hτσ
    (by rwa [finrank_euclideanSpace_fin])).imp fun _ hC u ↦
      hC _ (support_cutoffPushforwardSchwartz_subset he ψ u)

variable {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **From the `L²` Sobolev scale to `H^{τ,p}`.** For `1 < p < ∞`, `τ ≤ t` and
`τ + n (1 / 2 - 1 / p) ≤ t`, the norm of `u` in the `L²` Sobolev space `H^t` of the chart readings
controls `∑ᵢ ‖ψᵢ · (u ∘ e'ᵢ⁻¹)‖_{H^{τ,p}}`. -/
private theorem exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {t τ : ℝ} (hτt : τ ≤ t)
    (hδ : τ + n * ((2 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) ≤ t) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM τ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ ≤
        C * ‖toChartSobolevSpace he' ψ t u‖ := by
  choose C hC using fun i ↦ exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    (he' i) (ψ i) ENNReal.one_lt_two ENNReal.ofNat_ne_top hp hp_top hτt hδ
  refine ⟨∑ i, |C i|, fun u ↦ ?_⟩
  rw [LinearMap.norm_toRangeClosure, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ (hC i u).trans ?_
  rw [← chartReading_apply]
  exact mul_le_mul (le_abs_self _) (PiLp.norm_apply_le _ i) (norm_nonneg _) (abs_nonneg _)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **From `H^{σ,p}` to the `L²` Sobolev scale.** For `1 < p < ∞`, `τ ≤ σ` and
`τ + n (1 / p - 1 / 2) ≤ σ`, the norm of `u` in the `L²` Sobolev space `H^τ` of the chart readings
is controlled by `∑ᵢ ‖ψᵢ · (u ∘ e'ᵢ⁻¹)‖_{H^{σ,p}}`. -/
private theorem exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {σ τ : ℝ} (hτσ : τ ≤ σ)
    (hδ : τ + n * (p.toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) ≤ σ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖toChartSobolevSpace he' ψ τ u‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ := by
  choose C hC using fun i ↦ exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_le
    (he' i) (ψ i) hp hp_top ENNReal.one_lt_two ENNReal.ofNat_ne_top hτσ hδ
  refine ⟨∑ i, |C i|, fun u ↦ ?_⟩
  rw [LinearMap.norm_toRangeClosure]
  refine (PiLp.norm_le_sum_norm _).trans ?_
  simp only [chartReading_apply]
  calc _ ≤ ∑ i, (∑ j, |C j|) * ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ :=
        Finset.sum_le_sum fun i _ ↦ (hC i u).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (C j))
            (Finset.mem_univ i))) (norm_nonneg _))
    _ = _ := Finset.mul_sum ..|>.symm

/-! ### The estimate without lower-order term -/

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}
  {κ : Type*} [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ))

/-- The exponent conditions used below: `n (1 / 2 - 1 / p) ≤ n` and `n (1 / p - 1 / 2) ≤ n` for
`1 < p < ∞`. -/
private theorem mul_inv_sub_inv_le {p : ℝ≥0∞} (hp : 1 < p) :
    (n : ℝ) * ((2 : ℝ≥0∞).toReal⁻¹ - p.toReal⁻¹) ≤ n ∧
      (n : ℝ) * (p.toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp0 : 0 ≤ p.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have hp1 : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp.le)
  rw [ENNReal.toReal_ofNat]
  constructor
  · nlinarith [mul_nonneg hn hp0]
  · nlinarith [mul_le_mul_of_nonneg_left hp1 hn]

/-- **The elliptic estimate on `H^{s,p}` on the orthogonal complement of the kernel.** On a compact
manifold with a finite measure `μ` having a smooth positive density, let `P` be an elliptic
classical pseudodifferential operator of order `m`, and `ψᵢ` finitely many cutoffs in charts `e'ᵢ`
whose readings on `M` add up to `1`. For finitely many cutoffs `φⱼ` in charts `eⱼ`, `1 < p < ∞` and
real `s` there is a constant `C` such that every smooth `u` with `∫ ⟪v, u⟫ dμ = 0` for every smooth
solution `v` of `P v = 0` satisfies

`∑ⱼ ‖φⱼ · (u ∘ eⱼ⁻¹)‖_{H^{s + m,p}} ≤ C ∑ᵢ ‖ψᵢ · ((P u) ∘ e'ᵢ⁻¹)‖_{H^{s,p}}`. -/
theorem IsClassicalElliptic.exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hPe : IsClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      (∀ v, P v = 0 → ∫ x, ⟪v x, u x⟫_ℂ ∂μ = 0) →
      ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) p
          ((e j).cutoffPushforwardSchwartz (he j) (φ j) u)‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) (P u))‖ := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' ψ hψ
  obtain ⟨h₁, h₂⟩ := mul_inv_sub_inv_le (n := n) hp
  -- The elliptic estimate with lower-order term of order `r = s + m - 2n`.
  obtain ⟨A, hA⟩ := hPe.exists_sum_norm_toBesselPotentialSpaceCLM_le_add he φ he' ψ hψ hp hp_top
    s (s + m - n - n)
  -- `‖u‖_{H^{r,p}} ≲ ‖u‖_{H^{s + m - n}}`, on the `L²` scale.
  obtain ⟨B, hB⟩ := exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace he' ψ hp
    hp_top (t := s + m - n) (τ := s + m - n - n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith)
  -- `‖u‖_{H^{s + m - n}} ≲ ‖P u‖_{H^{s - n}}` for `u` orthogonal to the kernel.
  obtain ⟨D, hD0, hD⟩ :=
    hPe.exists_norm_toChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero (c' := e') (φ := ψ)
      hμ hψ hψ (s + m - n)
  -- `‖P u‖_{H^{s - n}} ≲ ‖P u‖_{H^{s,p}}`.
  obtain ⟨G, hG⟩ := exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM he' ψ hp
    hp_top (σ := s) (τ := s + m - n - m) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  refine ⟨|A| * (1 + |B| * D * |G|), fun u hu ↦ ?_⟩
  set X := ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
    ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) (P u))‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR : ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m - n - n) p
      ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ ≤ |B| * D * |G| * X := calc
    _ ≤ |B| * ‖toChartSobolevSpace he' ψ (s + m - n) u‖ :=
        (hB u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _))
    _ ≤ |B| * (D * (|G| * X)) := by
        gcongr
        exact (hD u hu).trans (mul_le_mul_of_nonneg_left
          ((hG (P u)).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hX)) hD0.le)
    _ = |B| * D * |G| * X := by ring
  calc _ ≤ A * (X + _) := hA u
    _ ≤ |A| * (X + |B| * D * |G| * X) :=
        mul_le_mul (le_abs_self A) (add_le_add_right hR X)
          (add_nonneg hX (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (abs_nonneg A)
    _ = |A| * (1 + |B| * D * |G|) * X := by ring

/-- **The kernel projection is bounded on `H^{σ,p}`.** On a compact manifold with a finite measure
`μ` having a smooth positive density, let `P` be an elliptic classical pseudodifferential operator,
and `ψᵢ` finitely many cutoffs in charts `e'ᵢ` whose readings on `M` add up to `1`. For finitely
many cutoffs `φⱼ` in charts `eⱼ`, `1 < p < ∞` and real `σ` there is a constant `C` such that the
`L²(μ)`-orthogonal projection `w` of every smooth `u` onto the kernel of `P`, the smooth solution
of `P w = 0` with `∫ ⟪v, u - w⟫ dμ = 0` for every smooth solution `v` of `P v = 0`, satisfies

`∑ⱼ ‖φⱼ · (w ∘ eⱼ⁻¹)‖_{H^{σ,p}} ≤ C ∑ᵢ ‖ψᵢ · (u ∘ e'ᵢ⁻¹)‖_{H^{σ,p}}`.

The projection `w` is unique: the difference of two such is a solution of `P v = 0` orthogonal to
itself. -/
theorem IsClassicalElliptic.exists_projection_ker_sum_norm_toBesselPotentialSpaceCLM_le
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ) (hPe : IsClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (σ : ℝ) :
    ∃ C, ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, ∃ w, P w = 0 ∧
      (∀ v, P v = 0 → ∫ x, ⟪v x, u x - w x⟫_ℂ ∂μ = 0) ∧
      ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e j).cutoffPushforwardSchwartz (he j) (φ j) w)‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖ := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' ψ hψ
  obtain ⟨h₁, h₂⟩ := mul_inv_sub_inv_le (n := n) hp
  -- On the kernel the elliptic estimate bounds the `H^{σ,p}` norm by the `H^{σ - 2n,p}` norm.
  obtain ⟨A, hA⟩ := hPe.exists_sum_norm_toBesselPotentialSpaceCLM_le_add he φ he' ψ hψ hp hp_top
    (σ - m) (σ - n - n)
  rw [sub_add_cancel] at hA
  -- `‖w‖_{H^{σ - 2n,p}} ≲ ‖w‖_{H^{σ - n}}`, on the `L²` scale.
  obtain ⟨B, hB⟩ := exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_toChartSobolevSpace he' ψ hp
    hp_top (t := σ - n) (τ := σ - n - n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  -- `‖u‖_{H^{σ - n}} ≲ ‖u‖_{H^{σ,p}}`.
  obtain ⟨G, hG⟩ := exists_norm_toChartSobolevSpace_le_sum_norm_toBesselPotentialSpaceCLM he' ψ hp
    hp_top (σ := σ) (τ := σ - n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  -- The projection onto the kernel along the orthogonal complement in `H^{σ - n}`.
  set π := (chartSobolevExtension he' ψ he' ψ P (σ - n) (σ - n - m)).ker.projectionL _
    (hPe.isTopCompl_ker_chartSobolevExtension hμ hψ hψ (σ - n))
  refine ⟨|A| * |B| * ‖π‖ * |G|, fun u ↦ ?_⟩
  obtain ⟨w, hw, hwu, hπ⟩ := hPe.exists_projectionL_toChartSobolevSpace_eq (c' := e') (φ := ψ)
    hμ hψ hψ (σ - n) u
  refine ⟨w, hw, hwu, ?_⟩
  set X := ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM σ p
    ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i) u)‖
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hπw : ‖toChartSobolevSpace he' ψ (σ - n) w‖ ≤ ‖π‖ * (|G| * X) := by
    rw [← hπ]
    exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hG u).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hX)) (norm_nonneg _))
  have hAw := hA w
  simp only [hw, map_zero, norm_zero, Finset.sum_const_zero, zero_add] at hAw
  calc _ ≤ A * _ := hAw
    _ ≤ |A| * (|B| * (‖π‖ * (|G| * X))) :=
        mul_le_mul (le_abs_self A)
          ((hB w).trans (mul_le_mul (le_abs_self B) hπw (norm_nonneg _) (abs_nonneg B)))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (abs_nonneg A)
    _ = |A| * |B| * ‖π‖ * |G| * X := by ring

end TauCeti
