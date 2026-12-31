/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Smoothing
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Interpolation
import TauCeti.Analysis.Pseudodifferential.WavePacket

/-!
# A Sobolev criterion for weakly parametric pseudodifferential operators

Let `(A₀(r))`, `r ∈ R`, be a family of operators on the smooth functions on a compact manifold. It
is a weakly parametric pseudodifferential operator of frequency order `m` and anisotropy `d` as soon
as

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

## Implementation notes

The symbol of a chart compression of `A₀(r)` is its wave packet symbol (`TauCeti.wavePacketSymbol`),
whose derivatives are controlled by Sobolev bounds. The symbol estimates in the parameter follow by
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
    (hb : ∀ u x, quantizeSchwartzValue b.coefficient u x = schwartzCompression hc φ χ P u x)
    (s : ℝ) : ∃ t C : ℝ, ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (schwartzCompression hc φ χ P u)‖ ≤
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
  have h : Symbol.quantizeUniformCLM b hcs.isUniform u = schwartzCompression hc φ χ P u := by
    ext x
    rw [Symbol.quantizeUniformCLM_apply, hb]
  exact h ▸ hC u

/-- The symbol of a chart compression is its wave packet symbol, for every amplitude equal to `1` on
the support of the input cutoff. -/
private theorem coefficient_eq_wavePacketSymbol {θ : 𝓢(CoordinateSpace n, ℂ)}
    (hθ : ∀ y ∈ tsupport χ, θ y = 1)
    (hb : ∀ u x, quantizeSchwartzValue b.coefficient u x = schwartzCompression hc φ χ P u x) :
    b.coefficient = wavePacketSymbol (schwartzCompression hc φ χ P) θ := by
  have hT := exists_norm_schwartzCompression_le_of_quantize_eq hb
  funext ⟨x, ξ⟩
  obtain ⟨C, -, hC⟩ := b.exists_bound {x} isCompact_singleton [] []
  obtain ⟨ℓ, -, hℓ⟩ := exists_norm_mixedDeriv_wavePacketSymbol_le θ [] []
    (isCompact_singleton (x := x))
  obtain ⟨t, C', hC'⟩ := hT (n + 1)
  obtain ⟨D, -, hD⟩ := hℓ (n + 1) t (by simp; linarith [n.cast_nonneg (α := ℝ)])
  refine eq_of_forall_quantizeSchwartzValue_eq
    (b.contDiff_coefficient.continuous.comp (by fun_prop))
    ((contDiff_wavePacketSymbol hT).continuous.comp (by fun_prop))
    (C := C) (m := m) (C' := D * |C'|) (m' := t + ℓ)
    (fun η ↦ by simpa using hC x rfl η)
    (fun η ↦ by
      have := hD _ hT _ (abs_nonneg C') (fun u ↦ (hC' u).trans (by gcongr; exact le_abs_self C'))
        x rfl η
      simpa using this) (fun u _ ↦ ?_) ξ
  rw [hb, quantizeSchwartzValue_wavePacketSymbol hT, schwartzCompression_smulLeftCLM hc φ χ P hθ]

variable (hc φ χ)

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] in
/-- A Schwartz amplitude equal to `1` on the support of a cutoff. -/
private theorem exists_schwartzMap_eq_one_of_mem_tsupport :
    ∃ θ : 𝓢(CoordinateSpace n, ℂ), ∀ y ∈ tsupport χ, θ y = 1 := by
  obtain ⟨χ₁, hχ₁⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤)
    (fun _ : Unit ↦ χ)
  have hc₁ : HasCompactSupport fun y ↦ (χ₁ () y : ℂ) :=
    (χ₁ ()).hasCompactSupport.comp_left Complex.ofReal_zero
  have hs₁ : ContDiff ℝ ∞ fun y ↦ (χ₁ () y : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (χ₁ ()).contDiff
  exact ⟨hc₁.toSchwartzMap hs₁, fun y hy ↦ (hc₁.toSchwartzMap_toFun hs₁ y).trans
    (by rw [hχ₁ () y hy, Complex.ofReal_one])⟩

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
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (schwartzCompression hc φ χ (A r) u)‖ ≤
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
        (schwartzCompression hc φ χ (A z) u))
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 (schwartzCompression hc φ χ P u)) r := by
  obtain ⟨C, hC⟩ := exists_norm_chartReading_le he ψ (fun _ : Unit ↦ hc) (fun _ ↦ φ) hψ s
  have h := hA (c.complexCutoffPullback hc χ (SchwartzMap.toContMDiffMapₗ u))
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (.of_bound C (.of_forall fun z ↦ ?_)) h
  simp only [schwartzCompression_eq, ← map_sub, ← map_smul]
  refine le_trans ?_ (hC _)
  exact (PiLp.norm_apply_le (chartReading (fun _ : Unit ↦ hc) (fun _ ↦ φ) s _) ()).trans' (by
    rw [chartReading_apply])

/-- The approximation hypothesis for the symbols of chart compressions. If `A(r)` differs from a
weakly parametric pseudodifferential operator by operators gaining every number of orders, then its
wave packet symbol differs from weakly parametric symbols by functions of rapid decay. -/
private theorem exists_norm_mixedDeriv_wavePacketSymbol_sub_le {θ : 𝓢(CoordinateSpace n, ℂ)}
    (hθ : ∀ y ∈ tsupport χ, θ y = 1) {d m : ℝ}
    {A : ℂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ r ∈ R, ∀ s : ℝ, ∃ t C : ℝ, ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (schwartzCompression hc φ χ (A r) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖)
    (happrox : ∀ s : ℝ, ∃ G ∈ weakParameterPseudodifferentialOperators (n := n) (M := M) R d m,
      ∃ C : ℝ, ∀ (r : R) u,
        ‖chartReading he ψ s (A r u - G r u)‖ ≤ C * ‖chartReading he ψ (-s) u‖)
    (α β : List (Fin n)) {K : Set (CoordinateSpace n)} (hK : IsCompact K) (N : ℝ) :
    ∃ (b : WeakParameterSymbol n R ℂ ℂ d m) (C : ℝ), ∀ r ∈ R, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (wavePacketSymbol (schwartzCompression hc φ χ (A r)) θ) x ξ -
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
      schwartzCompression hc φ χ (G ⟨r, hr⟩) u x := fun u x ↦ by
    rw [schwartzCompression_apply]; exact hb ⟨r, hr⟩ u x
  have hGT := exists_norm_schwartzCompression_le_of_quantize_eq hbr
  have hσ : (b.coefficient · r) = wavePacketSymbol (schwartzCompression hc φ χ (G ⟨r, hr⟩)) θ :=
    (funext fun p ↦ (b.coefficient_toSymbol hr p).symm).trans
      (coefficient_eq_wavePacketSymbol hθ hbr)
  rw [hσ, ← mixedDeriv_sub (contDiff_wavePacketSymbol (hA r hr)) (contDiff_wavePacketSymbol hGT),
    ← wavePacketSymbol_sub]
  refine (hD _ (fun s ↦ exists_norm_toBesselPotentialSpaceCLM_sub_le (hA r hr s) (hGT s))
    (D₁ * |C|) (by positivity) ?_ x hx ξ).trans ?_
  · rw [← schwartzCompression_sub]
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
  obtain ⟨θ, hθ⟩ := exists_schwartzMap_eq_one_of_mem_tsupport χ
  -- The compressions are bounded on the Sobolev scale, uniformly in the parameter.
  have hT (j : ℕ) (s : ℝ) := exists_forall_norm_schwartzCompression_le hc φ χ hψ (hbound j s)
  have hT' (j : ℕ) (r : ℂ) (hr : r ∈ R) (s : ℝ) : ∃ t C : ℝ, ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (schwartzCompression hc φ χ (A j r) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 u‖ :=
    let ⟨t, C, _, hC⟩ := hT j s
    ⟨t, C, hC r hr⟩
  have key : ∃ a : WeakParameterSymbol n R ℂ ℂ d m, ∀ r ∈ R, ∀ p,
      a.coefficient p r = wavePacketSymbol (schwartzCompression hc φ χ (A 0 r)) θ p := by
    refine exists_weakParameterSymbol_of_forall_exists_norm_sub_le
      (σ := fun j r ↦ wavePacketSymbol (schwartzCompression hc φ χ (A j r)) θ) hδ hR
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
      wavePacketSymbol (schwartzCompression hc φ χ (A 0 r)) θ from
    funext fun p ↦ by rw [WeakParameterSymbol.coefficient_toSymbol, ha r r.property],
    quantizeSchwartzValue_wavePacketSymbol (hT' 0 r r.property),
    schwartzCompression_smulLeftCLM hc φ χ _ hθ, schwartzCompression_apply]

end TauCeti
