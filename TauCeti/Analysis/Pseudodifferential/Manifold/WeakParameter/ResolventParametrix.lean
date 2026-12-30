/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.ChartQuantization

/-!
# Resolvent parametrices as weakly parametric pseudodifferential operators

Let `P` be a classical pseudodifferential operator of order `d` on a compact manifold `M`, with
positive principal symbol. In Seeley's construction, right parametrices `G(r)` of the operators
`1 - r P = 1 - λ⁻¹ P`, for reciprocal spectral parameters `r = 1 / λ` in a sector, are assembled
from symbols in the charts of a finite atlas
(`TauCeti.patchedExpansionRightNormalizedResolventParametrix`). They depend on the atlas, on
cutoffs and on expansions of the chart symbols of `P`. This file shows that they nevertheless belong
to the class of weakly parametric pseudodifferential operators on `M`
(`TauCeti.weakParameterPseudodifferentialOperators`), which is defined without these choices: `G(r)`
has frequency order `0` and anisotropy `d`, and `r G(r)`, which is up to sign the parametrix of the
resolvent `(P - λ)⁻¹`, has frequency order `-d`.

So for every `K` the operators `1 - r P` have a right parametrix in the class, uniformly in `r`
(`TauCeti.exists_mem_weakParameterPseudodifferentialOperators_sub_smul_sub_le_of_pos`): there is
`G` of frequency order `0`, with `r G` of frequency order `-d`, such that for every real `s`

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + K}(M)} ≤ C ‖u‖_{H^s(M)}`

with `C` independent of `r` and `u`.

## Main results

* `TauCeti.patchedExpansionRightNormalizedResolventParametrix_mem` and
  `TauCeti.patchedRightNormalizedResolventParametrix_mem`: the patched parametrices of `1 - r P` are
  weakly parametric pseudodifferential operators of frequency order `0`.
* `TauCeti.smul_patchedExpansionRightNormalizedResolventParametrix_mem`: multiplied by `r`, they
  have frequency order `-d`.
* `TauCeti.exists_mem_weakParameterPseudodifferentialOperators_sub_smul_sub_le_of_pos`: right
  parametrices of `1 - r P` in the class, gaining any number of orders uniformly on a sector.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Distributions SchwartzMap Topology ComplexOrder

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {d : ℝ}

section Patched

variable {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : Opens ℂ} {R' : ι → Opens ℂ}
  (hR : ∀ i, R ≤ R' i) {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R' i))

/-- **The patched parametrices of an expansion are weakly parametric.** On an open set of parameters
contained in all the `Rᵢ`, the patched parametrix `G(r)` of expansions
`1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)` with `pᵢ` parameter-elliptic on `Rᵢ`
(`TauCeti.patchedExpansionRightNormalizedResolventParametrix`) is a weakly parametric
pseudodifferential operator of frequency order `0` and anisotropy `d`. -/
theorem patchedExpansionRightNormalizedResolventParametrix_mem
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) :
    (fun r : R ↦ patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r
        fun i ↦ hR i r.property) ∈ weakParameterPseudodifferentialOperators R d 0 := by
  simp only [patchedExpansionRightNormalizedResolventParametrix_def]
  exact weakParameterPseudodifferentialOperators_mono le_rfl (by simp)
    (patchedSymbolQuantization_mem_weakParameterPseudodifferentialOperators he φ θ hR _)

/-- **The patched parametrices are weakly parametric.** On an open set of parameters contained in
all the `Rᵢ`, the patched parametrix of the `1 - r pᵢ`, with `pᵢ` parameter-elliptic on `Rᵢ`
(`TauCeti.patchedRightNormalizedResolventParametrix`), is a weakly parametric pseudodifferential
operator of frequency order `0` and anisotropy `d`. -/
theorem patchedRightNormalizedResolventParametrix_mem (N : ℕ) :
    (fun r : R ↦ patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N r
        fun i ↦ hR i r.property) ∈ weakParameterPseudodifferentialOperators R d 0 := by
  simpa only [patchedExpansionRightNormalizedResolventParametrix_zero_right] using
    patchedExpansionRightNormalizedResolventParametrix_mem he φ ψ₁ θ hR hp (fun _ _ ↦ 0) N

/-- **The patched parametrices of the resolvent have frequency order `-d`.** For the patched
parametrix `G(r)` of expansions `1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)`, the family `r G(r)` is a weakly
parametric pseudodifferential operator of frequency order `-d` and anisotropy `d`, since the
truncated parametrices decay in the parameter
(`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`). At
`r = 1 / λ`, `-r G(r)` is the corresponding parametrix of `(P - λ)⁻¹`. -/
theorem smul_patchedExpansionRightNormalizedResolventParametrix_mem
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ) :
    (fun r : R ↦ (r : ℂ) • patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N r
        fun i ↦ hR i r.property) ∈ weakParameterPseudodifferentialOperators R d (-d) := by
  -- `r ψ₁ᵢ Bₙ,ᵢ(r)` is a weakly parametric symbol `Bᵢ(r)` of frequency order `-d`.
  choose B _ hB using fun i ↦ exists_smul_complexCutoffPullback_eq_of_hasParameterDecay (he i)
    (φ i) (θ i) ((WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      (hp := hp i) (a := b i) N).comp_right (WeakParameterSymbol.ofSymbol (R := R' i) (d := d)
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))))
  have hG : (fun r : R ↦ (r : ℂ) • patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp
      b N r fun i ↦ hR i r.property) =
      fun r : R ↦ patchedSymbolQuantization he φ θ fun i ↦ (B i).toSymbol (hR i r.property) := by
    funext r
    refine LinearMap.ext fun u ↦ ?_
    rw [LinearMap.smul_apply, patchedExpansionRightNormalizedResolventParametrix_apply,
      patchedSymbolQuantization_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hB i ⟨r, hR i r.property⟩ u
  rw [hG]
  exact weakParameterPseudodifferentialOperators_mono le_rfl (by simp)
    (patchedSymbolQuantization_mem_weakParameterPseudodifferentialOperators he φ θ hR B)

end Patched

/-- **Weakly parametric right parametrices of `1 - r P`.** Let `P` be a classical pseudodifferential
operator of order `d` on `M` whose principal symbol is positive at every nonzero covector, and let
`φᵢ` be finitely many cutoffs in charts `eᵢ` whose readings `φᵢ ∘ eᵢ` on `M` add up to `1`, which
forces `M` to be compact. Let `R` be an open set of reciprocal spectral parameters in a sector
`Re r ≤ c ‖r‖` with `c < 1`, such as the open left half-plane. For every `K ≥ 1` there is a weakly
parametric pseudodifferential operator `G` on `R` of frequency order `0` and anisotropy `d`, with
`r G(r)` of frequency order `-d`, such that for every real `s` there is `C` with

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + K}(M)} ≤ C ‖u‖_{H^s(M)}`

for every smooth `u` and every `r ∈ R`, in the chart Sobolev norms defined by the `φᵢ`. -/
theorem exists_mem_weakParameterPseudodifferentialOperators_sub_smul_sub_le_of_pos
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) {K : ℕ} (hK : K ≠ 0) :
    ∃ G ∈ weakParameterPseudodifferentialOperators (n := n) (M := M) R d 0,
      (fun r : R ↦ (r : ℂ) • G r) ∈ weakParameterPseudodifferentialOperators R d (-d) ∧
      ∀ s : ℝ, ∃ C, ∀ (r : R) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
        ‖chartReading he φ (s + K) (G r u - (r : ℂ) • P (G r u) - u)‖ ≤
          C * ‖chartReading he φ s u‖ := by
  -- Nested cutoffs `ψᵢ`, `ψ₁ᵢ`, `θᵢ`, each equal to `1` near the support of the previous one.
  have hcut (f : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) :
      ∃ g : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ),
        ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (f i)), g i y = 1 := by
    choose g hg _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
      (Ω := ⟨(e i).target, (e i).open_target⟩) (f i).hasCompactSupport.isCompact
      (f i).tsupport_subset
    exact ⟨g, hg⟩
  obtain ⟨ψ, hφψ⟩ := hcut φ
  obtain ⟨ψ₁, hψψ₁⟩ := hcut ψ
  obtain ⟨θ, hψ₁θ⟩ := hcut ψ₁
  obtain ⟨p, hp, b, -, -, -, hG⟩ :=
    exists_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos hP hpos he hφ
      hφψ hψψ₁ (fun i ↦ (hψ₁θ i).self_of_nhdsSet) hc hR
  exact ⟨_,
    patchedExpansionRightNormalizedResolventParametrix_mem he φ ψ₁ θ (fun _ ↦ le_rfl) hp b K,
    smul_patchedExpansionRightNormalizedResolventParametrix_mem he φ ψ₁ θ (fun _ ↦ le_rfl) hp b K,
    fun s ↦ (hG K hK s).imp fun _ hC r u ↦ hC r r.property u⟩

end TauCeti
