/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ResolventParametrix.WeakParameter.Expansion
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WeakParameter.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.WeakParameter.ChartQuantization

/-!
# Resolvent parametrices on a bundle as weakly parametric pseudodifferential operators

Let `P` be a classical pseudodifferential operator of order `d` on the sections of a complex vector
bundle `E` over a compact manifold `M`, with symmetric and positive definite principal symbol. In
Seeley's construction, right parametrices `G(r)` of the operators `1 - r P = 1 - λ⁻¹ P`, for
reciprocal spectral parameters `r = 1 / λ` in a sector, are assembled from matrix-valued symbols in
finitely many charts and frames
(`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`). They depend on the charts, on
the frames, on cutoffs and on expansions of the chart symbols of `P`. This file shows that they
nevertheless belong to the class of weakly parametric pseudodifferential operators on `E`
(`TauCeti.sectionWeakParameterPseudodifferentialOperators`), which is defined without these choices:
`G(r)` has frequency order `0` and anisotropy `d`, and `r G(r)`, which is up to sign the parametrix
of the resolvent `(P - λ)⁻¹`, has frequency order `-d`.

So for every `K` the operators `1 - r P` have a right parametrix in the class, uniformly in `r`
(`exists_mem_sectionWeakParameterPseudodifferentialOperators_sub_smul_sub_le_of_pos` in the
namespace `TauCeti`): there is `G` of frequency order `0`, with `r G` of frequency order `-d`, such
that for every real `s`

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + K}(M; E)} ≤ C ‖u‖_{H^s(M; E)}`

with `C` independent of `r` and `u`. On a manifold of positive dimension the error
`G(r) - r P G(r) - 1` of every such `G` also belongs to the class, with frequency order `0`, since
the class is closed under composition
(`TauCeti.sub_smul_comp_sub_id_mem_sectionWeakParameterPseudodifferentialOperators`).

## Main results

* `TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix_mem`: the patched parametrices
  have frequency order `0`.
* `TauCeti.smul_sectionPatchedExpansionRightNormalizedResolventParametrix_mem`: after multiplication
  by `r` they have frequency order `-d`.
* `exists_mem_sectionWeakParameterPseudodifferentialOperators_sub_smul_sub_le_of_pos` (namespace
  `TauCeti`): weakly parametric right parametrices of `1 - r P` to every finite order.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold Distributions InnerProductSpace RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E]
  [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] {d : ℝ}
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  (hE : ∀ i, (e i).source ⊆ (t i).baseSet)

section Patched

variable (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : Opens ℂ}
  {R' : ι → Opens ℂ} (hR : ∀ i, R ≤ R' i) {p : ι → Symbol n V V d}
  (hp : ∀ i, (p i).IsParameterElliptic (R' i))
  (b : ι → (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ)

/-- **The patched parametrices of an expansion on a bundle are weakly parametric.** On an open set
of parameters contained in all the `Rᵢ`, the patched parametrix `G(r)` of expansions
`1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)` with `pᵢ` parameter-elliptic on `Rᵢ`
(`TauCeti.sectionPatchedExpansionRightNormalizedResolventParametrix`) is a weakly parametric
pseudodifferential operator of frequency order `0` and anisotropy `d` on the sections of `E`. -/
theorem sectionPatchedExpansionRightNormalizedResolventParametrix_mem :
    (fun r : R ↦ sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp b N r
        fun i ↦ hR i r.property) ∈ sectionWeakParameterPseudodifferentialOperators R d 0 := by
  simp only [sectionPatchedExpansionRightNormalizedResolventParametrix_def]
  exact sectionWeakParameterPseudodifferentialOperators_mono le_rfl (by simp)
    (sectionPatchedSymbolQuantization_mem_sectionWeakParameterPseudodifferentialOperators he hE φ θ
      hR _ fun i ↦ WeakParameterSymbol.hasCompactSpatialSupport_ofSymbol_ofSpatial_comp
        (ψ₁ i).contDiff (ψ₁ i).hasCompactSupport _)

/-- **The patched parametrices of the resolvent on a bundle have frequency order `-d`.** For the
patched parametrix `G(r)` of expansions `1 - r (pᵢ + bᵢ₀ + bᵢ₁ + ⋯)`, the family `r G(r)` is a
weakly parametric pseudodifferential operator of frequency order `-d` and anisotropy `d` on the
sections of `E`, since the truncated parametrices decay in the parameter
(`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`). At
`r = 1 / λ`, `-r G(r)` is the corresponding parametrix of `(P - λ)⁻¹`. -/
theorem smul_sectionPatchedExpansionRightNormalizedResolventParametrix_mem :
    (fun r : R ↦ (r : ℂ) • sectionPatchedExpansionRightNormalizedResolventParametrix he hE φ ψ₁ θ hp
        b N r fun i ↦ hR i r.property) ∈
      sectionWeakParameterPseudodifferentialOperators R d (-d) := by
  -- `r G(r)` is the patched quantization of symbols `Bᵢ(r)` of frequency order `-d`.
  obtain ⟨B, hBc, -, hB⟩ :=
    exists_smul_sectionPatchedExpansionRightNormalizedResolventParametrix_eq he hE φ ψ₁ θ hp b N
  simp only [hB]
  exact sectionWeakParameterPseudodifferentialOperators_mono le_rfl (by simp)
    (sectionPatchedSymbolQuantization_mem_sectionWeakParameterPseudodifferentialOperators he hE φ θ
      hR B hBc)

end Patched

include hE in
/-- **Weakly parametric right parametrices of `1 - r P` on a bundle.** Let the fibres of `E` carry
real inner products depending continuously on the base point and invariant under multiplication by
`i`, and let `P` be a classical pseudodifferential operator of order `d` on the sections of `E`
whose principal symbol is symmetric for the fibre metric and positive definite at every nonzero
covector. Let `φᵢ` be finitely many cutoffs in charts `eᵢ`, whose sources lie in the base sets of
trivializations `tᵢ` of `E`, such that the readings `φᵢ ∘ eᵢ` on `M` add up to `1`, which forces `M`
to be compact. Let `R` be an open set of reciprocal spectral parameters in a sector `Re r ≤ c ‖r‖`
with `c < 1`, such as the open left half-plane. For every `K` there is a weakly parametric
pseudodifferential operator `G` on `R` of frequency order `0` and anisotropy `d`, with `r G(r)` of
frequency order `-d`, such that for every real `s` there is `C` with

`‖G(r) u - r P (G(r) u) - u‖_{H^{s + K}(M; E)} ≤ C ‖u‖_{H^s(M; E)}`

for every smooth section `u` and every `r ∈ R`, in the Sobolev norms defined by the `φᵢ`, by the
frames `ρᵢ tᵢ⁻¹ bⱼ` with `ρᵢ = 1` on the support of `φᵢ`, and by the basis `(bⱼ)` of `V`. -/
theorem exists_mem_sectionWeakParameterPseudodifferentialOperators_sub_smul_sub_le_of_pos
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [∀ x, IsScalarTower ℝ ℂ (E x)]
    [IsContinuousRiemannianBundle V E]
    (hI : ∀ x (u w : E x), ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators d)
    (hsym : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      ((sectionClassicalPrincipalSymbol d P x ξ).restrictScalars ℝ).IsSymmetric)
    (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ v : E x, v ≠ 0 → 0 < ⟪sectionClassicalPrincipalSymbol d P x ξ v, v⟫_ℝ)
    {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρφ : ∀ i, ∀ y ∈ tsupport (φ i), ρ i ((e i).symm y) = 1) {ν : Type*} [Fintype ν]
    (b : Module.Basis ν ℂ V) {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖)
    (K : ℕ) :
    ∃ G ∈ sectionWeakParameterPseudodifferentialOperators (n := n) (V := V) (E := E) (W := V)
        (F := E) R d 0,
      (fun r : R ↦ (r : ℂ) • G r) ∈ sectionWeakParameterPseudodifferentialOperators R d (-d) ∧
      ∀ s : ℝ, ∃ C, ∀ (r : R) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        ‖sectionChartReading he φ t ρ hρ b (s + K) (G r u - (r : ℂ) • P (G r u) - u)‖ ≤
          C * ‖sectionChartReading he φ t ρ hρ b s u‖ := by
  -- Nested cutoffs `ψᵢ`, `ψ₁ᵢ`, `θᵢ`, each equal to `1` near the support of the previous one.
  obtain ⟨ψ, ψ₁, θ, hφψ, hψψ₁, hψ₁θ⟩ := TestFunction.exists_nested_cutoffs (n := ⊤) φ
  obtain ⟨p, hp, a, -, hG⟩ :=
    exists_sectionPatchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos hI hP
      hsym hpos he φ t ρ hρ b hφ hρφ he hE hφ hφψ hψψ₁ hψ₁θ hc hR
  -- The parametrix with a remainder gaining `K + 1` orders.
  exact ⟨_, sectionPatchedExpansionRightNormalizedResolventParametrix_mem he hE φ ψ₁ θ
      (fun _ ↦ le_rfl) hp a (K + 1),
    smul_sectionPatchedExpansionRightNormalizedResolventParametrix_mem he hE φ ψ₁ θ
      (fun _ ↦ le_rfl) hp a (K + 1),
    fun s ↦ (hG (K + 1) K.succ_ne_zero s).imp fun _ hC r u ↦
      (norm_sectionChartReading_le_of_le he φ t ρ hρ b (by push_cast; linarith) _).trans
        (hC r r.property u)⟩

end TauCeti
