/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Calculus.Deriv.DominatedLinearMap
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Smoothing
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Interpolation
import TauCeti.Analysis.Pseudodifferential.WavePacket

/-!
# A Sobolev criterion for weakly parametric pseudodifferential operators

Let `(A₀(r))`, `r ∈ R`, be a family of operators on the smooth functions on a compact manifold,
where `R` is an open set of parameters that contains, from each of its points, a segment of a fixed
length `δ > 0`. It is a weakly parametric pseudodifferential operator of frequency order `m` and
anisotropy `d` as soon as

* it is infinitely often strongly differentiable in `r` on the Sobolev scale, and each derivative
  `Aⱼ(r)` is bounded from some `H^t(M)` to any given `H^s(M)`, uniformly in `r`;
* for every `s` there is a weakly parametric pseudodifferential operator `(G(r))` of these orders
  with `A₀(r) - G(r)` bounded from `H^{-s}(M)` to `H^s(M)`, uniformly in `r`.

No bound of the parameter derivatives of `A₀(r) - G(r)` is needed, and the number of orders lost by
the derivatives `Aⱼ` is irrelevant. This is what makes the criterion applicable to exact inverses,
which are compared with parametrices only through such estimates.

## Main results

* `TauCeti.mem_weakParameterPseudodifferentialOperators_of_forall_exists_norm_chartReading_sub_le`:
  the criterion.
* `TauCeti.mem_weakParameterPseudodifferentialOperators_of_forall_exists_norm_chartReading_le`: a
  weakly parametric pseudodifferential operator which is smoothing, uniformly in `r`, has every
  frequency order.

## Implementation notes

The symbol of a chart compression of `A₀(r)` is its wave packet symbol
(`LinearMap.wavePacketSymbol`, `TauCeti.coefficient_eq_wavePacketSymbol`), whose derivatives are
controlled by Sobolev bounds. The symbol estimates in the parameter follow by
interpolation (`TauCeti.exists_weakParameterSymbol_of_forall_exists_norm_sub_le`).

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open Set TopologicalSpace OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

/-- Sobolev bounds of two operators on Schwartz functions give one of their difference. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_sub_le
    {T T' : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] 𝓢(CoordinateSpace n, ℂ)} {s : ℝ}
    (hT : ∃ t C : ℝ, ∀ u, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (T u)‖ ≤
      C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖)
    (hT' : ∃ t C : ℝ, ∀ u, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (T' u)‖ ≤
      C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖) :
    ∃ t C : ℝ, ∀ u, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((T - T') u)‖ ≤
      C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨t, C, hC⟩ := hT
  obtain ⟨t', C', hC'⟩ := hT'
  have hle {r r' : ℝ} (h : r ≤ r') (u : 𝓢(CoordinateSpace n, ℂ)) :
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖ ≤
        ‖SchwartzMap.toBesselPotentialSpaceCLM r' 2 u‖ := by
    rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM h]
    exact BesselPotentialSpace.norm_inclusion_apply_le h _
  refine ⟨max t t', |C| + |C'|, fun u ↦ ?_⟩
  rw [LinearMap.sub_apply, map_sub, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((hC u).trans ?_) ((hC' u).trans ?_))
  · exact mul_le_mul (le_abs_self C) (hle (le_max_left t t') u) (norm_nonneg _) (abs_nonneg C)
  · exact mul_le_mul (le_abs_self C') (hle (le_max_right t t') u) (norm_nonneg _) (abs_nonneg C')

section Compression

variable {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ χ : 𝓓(⟨c.target, c.open_target⟩, ℝ)}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ} {b : Symbol n ℂ ℂ m}

/-- A chart compression which is the quantization of a symbol is bounded on the Sobolev scale. -/
private theorem exists_norm_schwartzCompression_le_of_quantize_eq
    (hb : ∀ u x, quantizeSchwartzValue b.coefficient u x = c.schwartzCompression hc φ χ P u x)
    (s : ℝ) : ∃ t C : ℝ, ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (c.schwartzCompression hc φ χ P u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  have hcs : b.HasCompactSpatialSupport := by
    refine Symbol.hasCompactSpatialSupport_iff_exists_tsupport_quantizeSchwartzValue_subset.2
      ⟨tsupport φ, φ.hasCompactSupport.isCompact, fun u _ ↦ ?_⟩
    rw [show quantizeSchwartzValue b.coefficient u = fun y ↦ φ y •
        P (c.complexCutoffPullback hc χ (ContMDiffMap.ofContDiff u (u.smooth ⊤))) (c.symm y) from
      funext fun y ↦ by rw [hb, schwartzCompression_apply, complexChartCompression_apply]]
    exact tsupport_smul_subset_left _ _
  obtain ⟨C, hC⟩ := hcs.isUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le_of_le
    (s := s) (r := s + m) (by linarith) ENNReal.one_lt_two ENNReal.ofNat_ne_top
  refine ⟨s + m, C, fun u ↦ ?_⟩
  have h : Symbol.quantizeUniformCLM b hcs.isUniform u = c.schwartzCompression hc φ χ P u := by
    ext x
    rw [Symbol.quantizeUniformCLM_apply, hb]
  exact h ▸ hC u

/-- If the quantization of a weakly parameter-dependent symbol at the parameter `r` is a chart
compression, then its coefficient at `r` is the wave packet symbol of the compression. -/
private theorem coefficient_eq_wavePacketSymbol_schwartzCompression {R : Opens ℂ} {d : ℝ}
    {θ : 𝓢(CoordinateSpace n, ℂ)} (hθ : ∀ y ∈ tsupport χ, θ y = 1)
    {a : WeakParameterSymbol n R ℂ ℂ d m} {r : ℂ} (hr : r ∈ R)
    (ha : ∀ u x, quantizeSchwartzValue (a.toSymbol hr).coefficient u x =
      c.schwartzCompression hc φ χ P u x) :
    (a.coefficient · r) = (c.schwartzCompression hc φ χ P).wavePacketSymbol θ :=
  (funext fun p ↦ (a.coefficient_toSymbol hr p).symm).trans
    (coefficient_eq_wavePacketSymbol (exists_norm_schwartzCompression_le_of_quantize_eq ha)
      fun u x ↦ by rw [ha, schwartzCompression_smulLeftCLM_of_eq_one hc φ χ _ hθ])

variable (hc φ χ)

variable {R : Opens ℂ} {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)

include hψ

/-- Chart compressions inherit bounds on the Sobolev scale which are uniform in a parameter. -/
private theorem exists_forall_norm_schwartzCompression_le
    {A : ℂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {s : ℝ}
    (hA : ∃ t C : ℝ, ∀ r ∈ R, ∀ u,
      ‖chartReading he ψ s (A r u)‖ ≤ C * ‖chartReading he ψ t u‖) :
    ∃ t C : ℝ, 0 ≤ C ∧ ∀ r ∈ R, ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (c.schwartzCompression hc φ χ (A r) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ := by
  obtain ⟨t, C, hC⟩ := hA
  obtain ⟨D, hD0, hD⟩ := exists_norm_schwartzCompression_le hc φ χ hψ s t
  exact ⟨t, D * |C|, by positivity, fun r hr ↦ hD _ |C| (abs_nonneg C) fun u ↦
    (hC r hr u).trans (by gcongr; exact le_abs_self C)⟩

/-- Chart compressions inherit strong differentiability in a parameter. -/
private theorem hasDerivAt_schwartzCompression
    {A : ℂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {s : ℝ} {r : ℂ}
    (hA : ∀ u, HasDerivAt (fun z ↦ chartReading he ψ s (A z u)) (chartReading he ψ s (P u)) r)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    HasDerivAt (fun z ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2
        (c.schwartzCompression hc φ χ (A z) u))
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 (c.schwartzCompression hc φ χ P u)) r := by
  obtain ⟨C, hC⟩ := exists_norm_chartReading_le he ψ (fun _ : Unit ↦ hc) (fun _ ↦ φ) hψ s
  simp only [schwartzCompression_def, LinearMap.comp_apply]
  refine HasDerivAt.linearMap_of_norm_le (C := C)
    (Φ := (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap ∘ₗ
      c.cutoffPushforwardSchwartz hc φ)
    (fun w ↦ (hC w).trans' ?_) (hA (c.complexCutoffPullback hc χ (SchwartzMap.toContMDiffMapₗ u)))
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact (PiLp.norm_apply_le (chartReading (fun _ : Unit ↦ hc) (fun _ ↦ φ) s w) ()).trans' (by
    rw [chartReading_apply])

/-- The approximation hypothesis for the symbols of chart compressions. If `A(r)` differs from a
weakly parametric pseudodifferential operator by operators gaining every number of orders, then its
wave packet symbol differs from weakly parametric symbols by functions of rapid decay. -/
private theorem exists_norm_mixedDeriv_wavePacketSymbol_sub_le {θ : 𝓢(CoordinateSpace n, ℂ)}
    (hθ : ∀ y ∈ tsupport χ, θ y = 1) {d m : ℝ}
    {A : ℂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ r ∈ R, ∀ s : ℝ, ∃ t C : ℝ, ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (c.schwartzCompression hc φ χ (A r) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖)
    (happrox : ∀ s : ℝ, ∃ G ∈ weakParameterPseudodifferentialOperators (n := n) (M := M) R d m,
      ∃ C : ℝ, ∀ (r : R) u,
        ‖chartReading he ψ s (A r u - G r u)‖ ≤ C * ‖chartReading he ψ (-s) u‖)
    (α β : List (Fin n)) {K : Set (CoordinateSpace n)} (hK : IsCompact K) (N : ℝ) :
    ∃ (b : WeakParameterSymbol n R ℂ ℂ d m) (C : ℝ), ∀ r ∈ R, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β ((c.schwartzCompression hc φ χ (A r)).wavePacketSymbol θ) x ξ -
        mixedDeriv α β (b.coefficient · r) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (-N) := by
  obtain ⟨ℓ, -, hℓ⟩ := exists_norm_mixedDeriv_wavePacketSymbol_le θ α β hK
  set s : ℝ := max (n + α.length + 1) (2 * N + ℓ)
  obtain ⟨G, hG, C, hC⟩ := happrox s
  obtain ⟨b, hb⟩ := (mem_weakParameterPseudodifferentialOperators_iff.1 hG).2 c hc φ χ
  obtain ⟨D₁, hD₁0, hD₁⟩ := exists_norm_schwartzCompression_le hc φ χ hψ s (-s)
  obtain ⟨D, hD0, hD⟩ := hℓ s (-s) (by
    linarith [n.cast_nonneg (α := ℝ), le_max_left (n + α.length + 1 : ℝ) (2 * N + ℓ)])
  refine ⟨b, D * (D₁ * |C|), fun r hr x hx ξ ↦ ?_⟩
  have hbr : ∀ u x, quantizeSchwartzValue (b.toSymbol hr).coefficient u x =
      c.schwartzCompression hc φ χ (G ⟨r, hr⟩) u x := fun u x ↦ by
    rw [schwartzCompression_apply]; exact hb ⟨r, hr⟩ u x
  have hGT := exists_norm_schwartzCompression_le_of_quantize_eq hbr
  rw [coefficient_eq_wavePacketSymbol_schwartzCompression hθ hr hbr,
    ← mixedDeriv_sub (contDiff_wavePacketSymbol (hA r hr)) (contDiff_wavePacketSymbol hGT),
    ← LinearMap.wavePacketSymbol_sub]
  refine (hD _ (fun s ↦ exists_norm_toBesselPotentialSpaceCLM_sub_le (hA r hr s) (hGT s))
    (D₁ * |C|) (by positivity) ?_ x hx ξ).trans ?_
  · rw [← map_sub (c.schwartzCompression hc φ χ)]
    exact hD₁ _ |C| (abs_nonneg C) fun u ↦
      (hC ⟨r, hr⟩ u).trans (by gcongr; exact le_abs_self C)
  · gcongr
    · exact le_add_of_nonneg_right (sq_nonneg ‖ξ‖)
    · linarith [le_max_right (n + α.length + 1 : ℝ) (2 * N + ℓ)]

end Compression

/-- **A Sobolev criterion for weakly parametric pseudodifferential operators.** On a manifold with a
finite chart partition `ψᵢ`, let `A₀(r), A₁(r), …` be operators on the smooth functions, for `r` in
an open set `R` that contains from each of its points a segment of a fixed length `δ`. Suppose that

* for all `j` and `s` there is a `t` with `‖Aⱼ(r) u‖_{H^s} ≤ C ‖u‖_{H^t}` uniformly in `r`;
* `r ↦ Aⱼ(r) u` has the derivative `Aⱼ₊₁(r) u` in every `H^s`;
* for every `s` there is a weakly parametric pseudodifferential operator `(G(r))` of frequency order
  `m` and anisotropy `d` with `‖A₀(r) u - G(r) u‖_{H^s} ≤ C ‖u‖_{H^{-s}}` uniformly in `r`.

Then `(A₀(r))` is a weakly parametric pseudodifferential operator of frequency order `m` and
anisotropy `d`. -/
theorem mem_weakParameterPseudodifferentialOperators_of_forall_exists_norm_chartReading_sub_le
    {R : Opens ℂ} {d m δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ r ∈ R, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) δ, r + t * v ∈ R)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    {A : ℕ → ℂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hbound : ∀ (j : ℕ) (s : ℝ), ∃ t C : ℝ, ∀ r ∈ R, ∀ u,
      ‖chartReading he ψ s (A j r u)‖ ≤ C * ‖chartReading he ψ t u‖)
    (hderiv : ∀ (j : ℕ) (s : ℝ) u, ∀ r ∈ R,
      HasDerivAt (fun z ↦ chartReading he ψ s (A j z u)) (chartReading he ψ s (A (j + 1) r u)) r)
    (happrox : ∀ s : ℝ, ∃ G ∈ weakParameterPseudodifferentialOperators (n := n) (M := M) R d m,
      ∃ C : ℝ, ∀ (r : R) u,
        ‖chartReading he ψ s (A 0 r u - G r u)‖ ≤ C * ‖chartReading he ψ (-s) u‖) :
    (fun r : R ↦ A 0 r) ∈ weakParameterPseudodifferentialOperators R d m := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  refine mem_weakParameterPseudodifferentialOperators_iff.2
    ⟨isUniformlyProperlySupported_of_compactSpace _, fun c hc φ χ ↦ ?_⟩
  obtain ⟨θ, -, -, hθ⟩ :=
    χ.hasCompactSupport.isCompact.exists_schwartzMap_cutoff isOpen_univ (subset_univ _)
  replace hθ : ∀ y ∈ tsupport χ, θ y = 1 := fun y hy ↦ hθ.self_of_nhdsSet y hy
  -- The compressions are bounded on the Sobolev scale, uniformly in the parameter.
  have hT (j : ℕ) (s : ℝ) := exists_forall_norm_schwartzCompression_le hc φ χ hψ (hbound j s)
  have hT' (j : ℕ) (r : ℂ) (hr : r ∈ R) (s : ℝ) : ∃ t C : ℝ, ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (c.schwartzCompression hc φ χ (A j r) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ :=
    let ⟨t, C, _, hC⟩ := hT j s
    ⟨t, C, hC r hr⟩
  have key : ∃ a : WeakParameterSymbol n R ℂ ℂ d m, ∀ r ∈ R, ∀ p,
      a.coefficient p r = (c.schwartzCompression hc φ χ (A 0 r)).wavePacketSymbol θ p := by
    refine exists_weakParameterSymbol_of_forall_exists_norm_sub_le
      (σ := fun j r ↦ (c.schwartzCompression hc φ χ (A j r)).wavePacketSymbol θ) hδ hR
      (fun j r hr ↦ contDiff_wavePacketSymbol (hT' j r hr)) (fun j α β x ξ r hr ↦ ?_)
      (fun j α β K hK ↦ ?_) fun α β K hK N ↦
        exists_norm_mixedDeriv_wavePacketSymbol_sub_le hc φ χ hψ hθ (hT' 0) happrox α β hK N
    · exact hasDerivAt_mixedDeriv_wavePacketSymbol
        (by filter_upwards [R.isOpen.mem_nhds hr] with z hz using hT' j z hz) (hT' (j + 1) r hr)
        (fun s ↦ hasDerivAt_schwartzCompression hc φ χ hψ (hderiv j s · r hr)) θ α β x ξ
    · obtain ⟨ℓ, -, hℓ⟩ := exists_norm_mixedDeriv_wavePacketSymbol_le θ α β hK
      obtain ⟨t, C, hC0, hC⟩ := hT j (n + α.length + 1)
      obtain ⟨D, -, hD⟩ := hℓ (n + α.length + 1) t (by linarith [n.cast_nonneg (α := ℝ)])
      exact ⟨(t + ℓ) / 2, D * C, fun r hr ↦ hD _ (hT' j r hr) C hC0 (hC r hr)⟩
  obtain ⟨a, ha⟩ := key
  refine ⟨a, fun r u x ↦ ?_⟩
  rw [show (a.toSymbol r.property).coefficient =
      (c.schwartzCompression hc φ χ (A 0 r)).wavePacketSymbol θ from
    funext fun p ↦ by rw [WeakParameterSymbol.coefficient_toSymbol, ha r r.property],
    quantizeSchwartzValue_wavePacketSymbol (hT' 0 r r.property),
    schwartzCompression_smulLeftCLM_of_eq_one hc φ χ _ hθ, schwartzCompression_apply]

/-- **Uniformly smoothing families have every frequency order.** Let `(P(r))` be a weakly parametric
pseudodifferential operator on a manifold with a finite chart partition `ψᵢ`, for `r` in an open set
`R` that contains from each of its points a segment of a fixed length `δ`. If

`‖P(r) u‖_{H^s} ≤ C ‖u‖_{H^{-s}}`

for every `s`, uniformly in `r`, then `(P(r))` has every frequency order `m'`, with the same
anisotropy. In particular its parameter derivatives satisfy the corresponding estimates, although
only `P(r)` itself is assumed to be smoothing. -/
theorem mem_weakParameterPseudodifferentialOperators_of_forall_exists_norm_chartReading_le
    {R : Opens ℂ} {d m δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ r ∈ R, ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) δ, r + t * v ∈ R)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    {P : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ weakParameterPseudodifferentialOperators R d m)
    (h : ∀ s : ℝ, ∃ C : ℝ, ∀ (r : R) u,
      ‖chartReading he ψ s (P r u)‖ ≤ C * ‖chartReading he ψ (-s) u‖) (m' : ℝ) :
    P ∈ weakParameterPseudodifferentialOperators R d m' := by
  rw [mem_weakParameterPseudodifferentialOperators_iff] at hP ⊢
  refine ⟨hP.1, fun c hc φ χ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hP.2 c hc φ χ
  obtain ⟨θ, -, -, hθ⟩ :=
    χ.hasCompactSupport.isCompact.exists_schwartzMap_cutoff isOpen_univ (subset_univ _)
  replace hθ : ∀ y ∈ tsupport χ, θ y = 1 := fun y hy ↦ hθ.self_of_nhdsSet y hy
  -- Extend the family to all parameters, to apply the estimates of the wave packet symbols.
  set A := Function.extend Subtype.val P 0
  have hA (r : ℂ) (hr : r ∈ R) : A r = P ⟨r, hr⟩ :=
    Subtype.val_injective.extend_apply P 0 ⟨r, hr⟩
  have har (r : ℂ) (hr : r ∈ R) : ∀ u x, quantizeSchwartzValue (a.toSymbol hr).coefficient u x =
      c.schwartzCompression hc φ χ (A r) u x := fun u x ↦ by
    rw [schwartzCompression_apply, hA r hr]; exact ha ⟨r, hr⟩ u x
  have hT (r : ℂ) (hr : r ∈ R) := exists_norm_schwartzCompression_le_of_quantize_eq (har r hr)
  have hσ (r : ℂ) (hr : r ∈ R) :=
    coefficient_eq_wavePacketSymbol_schwartzCompression hθ hr (har r hr)
  obtain ⟨b, hb⟩ := exists_weakParameterSymbol_of_forall_exists_norm_sub_le (d := d) (m := m')
    (σ := fun j r p ↦ iteratedDeriv j (a.coefficient p) r) hδ hR a.contDiff_iteratedDeriv
    (fun j α β x ξ r hr ↦ a.hasDerivAt_mixedDeriv_iteratedDeriv_coefficient j α β x ξ hr)
    (fun j α β K hK ↦ let ⟨C, _, hC⟩ := a.exists_bound K hK j α β
      ⟨_, C, fun r hr x hx ξ ↦ hC x hx ξ r hr⟩)
    fun α β K hK N ↦ by
      obtain ⟨b, C, hC⟩ := exists_norm_mixedDeriv_wavePacketSymbol_sub_le (d := d) (m := m')
        hc φ χ hψ hθ hT (fun s ↦ ⟨0, zero_mem _, (h s).imp fun C hC r u ↦ by
          simpa [hA r r.property] using hC r u⟩) α β hK N
      exact ⟨b, C, fun r hr x hx ξ ↦ by
        simpa only [iteratedDeriv_zero, hσ r hr] using hC r hr x hx ξ⟩
  refine ⟨b, fun r u x ↦ ?_⟩
  rw [← ha, show (b.toSymbol r.property).coefficient = (a.toSymbol r.property).coefficient from
    funext fun p ↦ by simpa using hb r r.property p]

end TauCeti
