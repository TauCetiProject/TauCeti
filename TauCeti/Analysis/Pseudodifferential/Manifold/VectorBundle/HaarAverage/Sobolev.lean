/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.Section.HaarAverage
public import TauCeti.Geometry.Manifold.VectorBundle.Section.IsometricAction

/-!
# Haar averages of operators between bundles on the Sobolev scale

Let `M` be a compact manifold modelled on `ℝⁿ`, and `E` and `F` smooth complex vector bundles of
finite rank over `M`, with the Sobolev spaces `H^s(M; E)` and `H^s(M; F)` of chart and frame data
(`TauCeti.sectionChartSobolevSpace`). Let a group `G` act on `M`, and on `E` and `F` by linear
isometries `Φ h y : E_{h⁻¹ y} → E_y` and `Ψ h y : F_{h⁻¹ y} → F_y` of the fibres
(`TauCeti.IsometricBundleAction`). When `y ↦ h⁻¹ • y` is a diffeomorphism of `M`, the linear
equivalences `A` and `B` moving smooth sections by `h`, `A u y = Φ h y (u (h⁻¹ • y))`, are
semilinear over the composition with it
(`TauCeti.IsometricBundleAction.map_smul_eq_compRightComplexAlgEquiv_smul`), so they act on the
Sobolev spaces by the isomorphisms `H^s(M; E) ≃L H^s(M; E)` extending them
(`LinearEquiv.sectionChartSobolevEquiv`).

This file shows that the extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of operators that
commute with the actions also commute with these isomorphisms, and that this holds for Haar
averages:

* `TauCeti.IsometricBundleAction.sectionChartSobolevExtension_comp_sectionChartSobolevEquiv`:
  **the extension of an equivariant classical operator is equivariant.** If a classical
  pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` commutes with the moves by `h`, then
  `P ∘ A = B ∘ P` on `H^s(M; E)`.
* `sectionChartSobolevExtension_comp_sectionChartSobolevEquiv_of_forall_apply_eq_integral` in the
  namespace `TauCeti.IsometricBundleAction`: **the extension of a Haar average is equivariant.**
  For a left-invariant measure `ν` on `G`, such as a Haar measure, a classical operator `Q` which is
  the average `∫ g ∘ P ∘ g⁻¹ dν(g)` of an operator `P` satisfies `Q ∘ A = B ∘ Q` on `H^s(M; E)`.

The Haar average of a classical operator of order `m` is such an operator `Q`, for the smooth
action of a compact Lie group
(`exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral_and_apply_eq`
in `TauCeti`). This is the bundle form of
`TauCeti.chartSobolevExtension_comp_chartSobolevCompEquiv_of_forall_apply_eq_integral` for
operators on functions.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact
  group.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

namespace TauCeti.IsometricBundleAction

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [Group G] [MulAction G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ι' → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis κ' ℂ W}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {h : G} {θ : M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M}
  (hθ : ∀ y, θ y = h⁻¹ • y)
  {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hA : ∀ u y, A u y = Φ h y (u (h⁻¹ • y)))
  {B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  (hB : ∀ u y, B u y = Ψ h y (u (h⁻¹ • y))) {m : ℝ}

/-- **The extension of an equivariant operator to the Sobolev scale is equivariant.** Let `A` and
`B` move the smooth sections of `E` and `F` by `h`, through isometric actions `Φ` and `Ψ`, where
`y ↦ h⁻¹ • y` is the diffeomorphism `θ` of `M`. If a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` commutes with these moves, that is `P v y = Ψ h y (P u (h⁻¹ • y))`
whenever `v y = Φ h y (u (h⁻¹ • y))`, then for `q ≤ s - m` its extension
`H^s(M; E) → H^q(M; F)` commutes with the actions of `A` on `H^s(M; E)` and of `B` on
`H^q(M; F)`. -/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevEquiv
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPh : ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ y, v y = Φ h y (u (h⁻¹ • y))) → ∀ y, P v y = Ψ h y (P u (h⁻¹ • y)))
    {s q : ℝ} (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q ∘L
        (A.sectionChartSobolevEquiv he ψ t ρ hρ b he ψ t ρ hρ b
          (Φ.map_smul_eq_compRightComplexAlgEquiv_smul hθ hA) hψ hρψ hψ hρψ s : _ →L[ℂ] _) =
      (B.sectionChartSobolevEquiv he' φ t' χ hχ b' he' φ t' χ hχ b'
          (Ψ.map_smul_eq_compRightComplexAlgEquiv_smul hθ hB) hφ hχφ hφ hχφ q : _ →L[ℂ] _) ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q :=
  LinearEquiv.sectionChartSobolevExtension_comp_sectionChartSobolevEquiv _ _ _ _ _ _ _ _ _ _ hP
    hP (LinearMap.ext fun u ↦ ContMDiffSection.ext fun y ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hB]
      exact hPh u (A u) (hA u) y) hq

/-- **The extension of a Haar average to the Sobolev scale is equivariant.** Let `ν` be a
left-invariant measure on `G`, such as a Haar measure, and let `Q` be a classical
pseudodifferential operator of order `m` which is the Haar average of an operator `P`:
`ℓ (Q s x) = ∫ ℓ (Ψ g x (P (σ g s) (g⁻¹ • x))) dν(g)` for every continuous linear functional `ℓ` on
`F_x`, where `σ g` moves sections of `E` by `g⁻¹`. Let `A` and `B` move the smooth sections of `E`
and `F` by `h`, where `y ↦ h⁻¹ • y` is the diffeomorphism `θ` of `M`. Then for `q ≤ s - m` the
extension `H^s(M; E) → H^q(M; F)` of `Q` commutes with the actions of `A` on `H^s(M; E)` and of
`B` on `H^q(M; F)`. -/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevEquiv_of_forall_apply_eq_integral
    [MeasurableSpace G] [MeasurableMul G] {ν : Measure G} [ν.IsMulLeftInvariant]
    {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQν : ∀ s x (ℓ : F x →L[ℂ] ℂ), ℓ (Q s x) = ∫ g, ℓ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν)
    {s q : ℝ} (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q s q ∘L
        (A.sectionChartSobolevEquiv he ψ t ρ hρ b he ψ t ρ hρ b
          (Φ.map_smul_eq_compRightComplexAlgEquiv_smul hθ hA) hψ hρψ hψ hρψ s : _ →L[ℂ] _) =
      (B.sectionChartSobolevEquiv he' φ t' χ hχ b' he' φ t' χ hχ b'
          (Ψ.map_smul_eq_compRightComplexAlgEquiv_smul hθ hB) hφ hχφ hφ hχφ q : _ →L[ℂ] _) ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q s q :=
  sectionChartSobolevExtension_comp_sectionChartSobolevEquiv hψ hρψ hφ hχφ hθ hA hB hQ
    (fun _ _ hv y ↦ apply_eq_apply_inv_smul_of_forall_apply_eq_integral (Q := ⇑Q) hσ hQν h hv y)
    hq

end TauCeti.IsometricBundleAction
