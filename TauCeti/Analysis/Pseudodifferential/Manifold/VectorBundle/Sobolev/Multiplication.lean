/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.DifferentialOperator

/-!
# Smooth families of bundle maps on the Sobolev scale of a vector bundle

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres `V` and `W`, with the Sobolev spaces `H^s(M; E)` of chart and frame
data (`TauCeti.sectionChartSobolevSpace`): chart cutoffs `ψᵢ` in charts `eᵢ` whose readings
`ψᵢ ∘ eᵢ` on `M` add up to `1`, and frame cutoffs `ρᵢ` equal to `1` on `eᵢ⁻¹(supp ψᵢ)`. An operator
`G : Γ(E) → Γ(F)` linear over the complex-valued smooth functions, such as the action on sections
of a smooth bundle map `E → F`, is a differential operator of order `0`. It extends to a bounded
operator `H^s(M; E) → H^q(M; F)` for `q ≤ s` (`TauCeti.sectionChartSobolevExtension`), from the
Sobolev spaces of such source data to those of any target data. This file shows that the extension
depends continuously on `G` in the operator norm, along families `G p` that are smooth in a
parameter `p` of a smooth manifold: for every smooth section `u`, the sections `G p u` are
jointly smooth in `p` and the point of `M`
(`TauCeti.continuous_sectionChartSobolevExtension_of_map_smul`). Multiplication by a family `g p`
of complex-valued functions jointly smooth in `p` and the point of `M` is the special case
`G p = g p • id` (`TauCeti.continuous_sectionChartSobolevExtension_smul_id`). This is the bundle
form of `TauCeti.continuous_chartSobolevExtension_mulLeft`.

Such operators arise when the reference structures of the `L²` pairing change. For a nowhere
vanishing `g`, multiplication by `g` is a unitary from `L²(E, |g|² μ)` to `L²(E, μ)`, and its
continuity on the Sobolev scale along a family `g p` is what transports statements for a fixed
density to a family of densities. Bundle automorphisms play the same role for the Hermitian
metrics of `E`.

## The argument

The operators linear over the smooth functions are the differential operators of order at most `0`
(`TauCeti.mem_differentialOperators_zero_iff`), so the continuity of their extensions is the case
`m = 0` of the theorem for smooth families of differential operators of order at most `m`
(`TauCeti.continuous_sectionChartSobolevExtension_of_mem_differentialOperators`).

## Main results

* `TauCeti.continuous_sectionChartSobolevExtension_of_map_smul`: for a smooth family `G p` of
  operators `Γ(E) → Γ(F)` linear over the smooth functions, the extensions
  `H^s(M; E) → H^q(M; F)`, `q ≤ s`, depend continuously on `p` in the operator norm.
* `TauCeti.continuous_sectionChartSobolevExtension_smul_id`: for a family `g p` of complex-valued
  smooth functions jointly smooth in `p` and the point of `M`, the extensions
  `H^s(M; E) → H^q(M; E)`, `q ≤ s`, of the multiplications by `g p` depend continuously on `p` in
  the operator norm.
* `TauCeti.sectionChartSobolevExtension_smul_comp_smul_id`: the extension of `s ↦ f P (g s)` is
  the extension of `P` between the extensions of the multiplications by `g` and `f`.
* `TauCeti.continuous_sectionChartSobolevExtension_smul`: for a classical pseudodifferential
  operator `Q` of order `m` and a family `g p` as above, the extensions
  `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of the operators `g p • Q` depend continuously on `p`.
-/

public section

noncomputable section

open Bundle Set OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {κ ι ν μ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}

/-! ### Operators linear over the smooth functions -/

section MapSMul

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {t' : ν → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis μ ℂ W}

/-- **Smooth families of bundle maps are continuous on the Sobolev scale.** Let `G p : Γ(E) → Γ(F)`
be operators between the smooth sections of complex vector bundles that are linear over the
complex-valued smooth functions, as the actions on sections of smooth bundle maps `E → F` are.
Suppose that they depend on a parameter `p` of a smooth manifold smoothly, in the sense that for
every smooth section `u` of `E` the sections `G p u` are jointly smooth in `p` and the point of
`M`. For source chart and frame data for `E` whose chart cutoffs `ψᵢ ∘ eᵢ` add up to `1` and whose
frame cutoffs `ρᵢ` equal `1` on `eᵢ⁻¹(supp ψᵢ)`, and for any target chart and frame data for `F`,
the extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s`, of the `G p` depend continuously on `p` in the
operator norm. -/
theorem continuous_sectionChartSobolevExtension_of_map_smul
    {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
    {G : P → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hG : ∀ p (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) u, G p (f • u) = f • G p u)
    (hGs : ∀ u, ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, W)) ∞ fun q : P × M ↦ TotalSpace.mk' W q.2 (G q.1 u q.2))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q ≤ s) :
    Continuous fun p ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (G p) s q :=
  continuous_sectionChartSobolevExtension_of_mem_differentialOperators (m := 0)
    (fun p ↦ mem_differentialOperators_zero_iff.2 (hG p)) hGs hψ hρψ
    (by rwa [Nat.cast_zero, sub_zero])

end MapSMul

/-! ### Multiplication by functions -/

section SMul

variable {t' : ν → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis μ ℂ V}

/-- **Multiplication by a smooth family of functions is continuous on the Sobolev scale of a
bundle.** Let `g p` be complex-valued smooth functions on `M`, depending on a parameter `p` of a
smooth manifold, jointly smooth in `p` and the point of `M`. For source chart and frame data for
`E` whose chart cutoffs `ψᵢ ∘ eᵢ` add up to `1` and whose frame cutoffs `ρᵢ` equal `1` on
`eᵢ⁻¹(supp ψᵢ)`, and for any target chart and frame data, the extensions
`H^s(M; E) → H^q(M; E)`, `q ≤ s`, of the multiplications of sections by `g p` depend continuously
on `p` in the operator norm. -/
theorem continuous_sectionChartSobolevExtension_smul_id
    {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
    {g : P → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ g q.1 q.2)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q ≤ s) :
    Continuous fun p ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
      (g p • LinearMap.id) s q :=
  continuous_sectionChartSobolevExtension_of_map_smul (fun p f u ↦ smul_comm (g p) f u)
    (fun u ↦ hg.smul_totalSpace (u.contMDiff.comp contMDiff_snd)) hψ hρψ hq

/-- **Multiplications on both sides of an operator on the Sobolev scale.** For a classical
pseudodifferential operator `P` of order `m` on sections of `E` and complex-valued smooth functions
`f` and `g`, the extension of `s ↦ f P (g s)` to `H^r(M; E) → H^{r - m}(M; E)` is the extension of
`P` between the extensions of the multiplications by `g` on `H^r(M; E)` and by `f` on
`H^{r - m}(M; E)`. Here both the source and the target chart and frame data have chart cutoffs
`ψᵢ ∘ eᵢ` adding up to `1` and frame cutoffs `ρᵢ` equal to `1` on `eᵢ⁻¹(supp ψᵢ)`. -/
theorem sectionChartSobolevExtension_smul_comp_smul_id
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (r : ℝ) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
        (f • (P ∘ₗ (g • LinearMap.id))) r (r - m) =
      sectionChartSobolevExtension he' φ t' χ hχ b' he' φ t' χ hχ b' (f • LinearMap.id)
          (r - m) (r - m) ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P r (r - m) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (g • LinearMap.id) r r := by
  have hid := id_mem_sectionClassicalPseudodifferentialOperators (V := V) (E := E) (n := n)
    (M := M)
  rw [sectionChartSobolevExtension_comp_of_mem
      (smul_mem_sectionClassicalPseudodifferentialOperators hid _) hP hψ hρψ hψ hρψ
      (by rw [sub_zero]) le_rfl,
    sectionChartSobolevExtension_comp_of_mem
      (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP _)
      (smul_mem_sectionClassicalPseudodifferentialOperators hid _) hψ hρψ hφ hχφ le_rfl
      (by rw [sub_zero]),
    LinearMap.smul_comp, LinearMap.id_comp]

end SMul

/-! ### Multiples of a fixed operator -/

section SMulComp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {t' : ν → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis μ ℂ W}

/-- **Smooth multiples of a fixed operator are continuous on the Sobolev scale.** Let
`Q : Γ(E) → Γ(F)` be a classical pseudodifferential operator of order `m` on a compact manifold and
`g p` complex-valued smooth functions jointly smooth in a parameter `p` of a smooth manifold and
the point of `M`. For source chart and frame data for `E` whose chart cutoffs `ψᵢ ∘ eᵢ` add up to
`1` and whose frame cutoffs `ρᵢ` equal `1` on `eᵢ⁻¹(supp ψᵢ)`, and for any target chart and frame
data for `F`, the extensions `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of the operators
`u ↦ g p • Q u` depend continuously on `p` in the operator norm. -/
theorem continuous_sectionChartSobolevExtension_smul
    {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    {g : P → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hg : ContMDiff (J.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞
      fun q : P × M ↦ g q.1 q.2)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) {s q : ℝ} (hq : q ≤ s - m) :
    Continuous fun p ↦
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (g p • Q) s q := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  -- Factor through `H^q(M; F)`, read in chart and frame data whose cutoffs add up to `1`.
  obtain ⟨N, c, ϑ, σ, hϑ, hσ, hσϑ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have hcomp (p : P) := sectionChartSobolevExtension_comp_of_mem (he'' := he') (ϑ := φ)
    (t'' := t') (hσ := hχ) (b'' := b') (t := t) (hρ := hρ) (b := b)
    (t' := fun j ↦ trivializationAt W F (c j)) (hχ := hσ) (b' := Module.finBasis ℂ W) hQ
    (smul_mem_sectionClassicalPseudodifferentialOperators
      id_mem_sectionClassicalPseudodifferentialOperators (g p)) hψ hρψ hϑ hσϑ hq (sub_zero q).ge
  simp only [LinearMap.smul_comp, LinearMap.id_comp] at hcomp
  simp_rw [← hcomp]
  exact (continuous_sectionChartSobolevExtension_smul_id hg hϑ hσϑ le_rfl).clm_comp continuous_const

end SMulComp

end TauCeti
