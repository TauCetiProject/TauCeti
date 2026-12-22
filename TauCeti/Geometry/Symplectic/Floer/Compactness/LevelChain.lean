/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Limits of Floer solutions and chains of levels

Gromov–Floer compactness describes the limit of a sequence of Floer solutions of bounded energy as
a configuration of pieces: on each domain, a Floer solution off finitely many bubbling points, and
along each cylindrical end or neck, a chain of Floer cylinders breaking off at heights drifting
apart. This file names the two kinds of pieces, in a manifold `M` whose points are measured through
a map `e : M → F` into a uniform space, such as a Whitney embedding into a normed space.

* **A limit on an open set** (`TauCeti.SmoothTwoForm.IsFloerLimitOn`). The maps `wₙ` converge on
  `U` to a `C¹` solution `v` of the Floer equation of the datum `K = K_s ds + K_t dt` and the
  structures `J(z)`, locally uniformly after applying `e` and pointwise in `M`, and the energy
  density of `v` is integrable over `U`.
* **A chain of levels** (`TauCeti.SmoothTwoForm.IsLevelChain`). Read along an end, at heights
  `σ i n`, the maps `wₙ` converge to Floer cylinders of a cylindrical datum `H(t) dt` and
  structures `J_t`, the levels, joined at loops `γ 0, …, γ m`. The heights drift apart and escape
  along the end, and the energy concentrates at every height.

The compactness theorem for plumbed four-punctured spheres at the long-neck end
(`exists_pos_forall_exists_strictMono_forall_levels_and_tendsto_plumbedPerturbation_longNeck`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.BrokenLimit`) states its limit
configuration through these two predicates. Both persist along every reindexing tending to
infinity, in particular along every subsequence
(`TauCeti.SmoothTwoForm.IsFloerLimitOn.comp_tendsto`,
`TauCeti.SmoothTwoForm.IsLevelChain.comp_tendsto`), which is how the pieces found along successive
subsequences are assembled into one limit configuration.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  [UniformSpace F]

/-- **A limit of Floer solutions on an open set.** The maps `wₙ` converge on `U` to `v`, a `C¹`
solution there of the Floer equation of the datum `K = K_s ds + K_t dt` and the structures
`J(z)`: locally uniformly after applying `e : M → F`, and pointwise in `M`. The energy density of
`v` is integrable over `U`. -/
structure IsFloerLimitOn (ω : SmoothTwoForm I M) (Ks Kt : ℝ × ℝ → M → ℝ)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (e : M → F)
    (w : ℕ → ℝ × ℝ → M) (U : Set (ℝ × ℝ)) (v : ℝ × ℝ → M) : Prop where
  /-- The limit is `C¹` on `U`. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U
  /-- The maps converge to the limit locally uniformly on `U` after applying `e`. -/
  tendstoLocallyUniformlyOn : TendstoLocallyUniformlyOn (fun n ↦ e ∘ w n) (e ∘ v) atTop U
  /-- The maps converge to the limit pointwise on `U`. -/
  tendsto : ∀ y ∈ U, Tendsto (fun n ↦ w n y) atTop (𝓝 (v y))
  /-- The limit solves the Floer equation on `U`. -/
  isComplexLinearMap : ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    (J y (v y)) (ω.perturbedMFDeriv Ks Kt v y).toLinearMap
  /-- The energy density of the limit is integrable over `U`. -/
  integrableOn : IntegrableOn (ω.floerEnergyDensity Ks Kt v) U

/-- A limit along a sequence is a limit along every reindexing `ψ` tending to infinity, such as a
subsequence. -/
theorem IsFloerLimitOn.comp_tendsto {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}
    {w : ℕ → ℝ × ℝ → M} {U : Set (ℝ × ℝ)} {v : ℝ × ℝ → M} (h : IsFloerLimitOn ω Ks Kt J e w U v)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) : IsFloerLimitOn ω Ks Kt J e (w ∘ ψ) U v where
  contMDiffOn := h.contMDiffOn
  tendstoLocallyUniformlyOn := h.tendstoLocallyUniformlyOn.comp_tendsto hψ
  tendsto y hy := (h.tendsto y hy).comp hψ
  isComplexLinearMap := h.isComplexLinearMap
  integrableOn := h.integrableOn

/-- **A chain of levels.** Let `wₙ` be maps of the cylinder `ℝ × ℝ`, such as the readings of an end
of Floer solutions in a positive end chart. They converge to a chain of levels of the cylindrical
datum `H(t) dt` and the structures `J_t` at the heights `σ i n`, `i < m`, joined at the loops
`γ 0, …, γ m`, with the energy threshold `δ` on windows of length `ℓ`, the energy bound `E₀`, and
the parameter `κ` bounding the number of exceptional points by `#(Z i) * κ ≤ E₀`, when:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and escape, `σ i n → ∞`;
* every window `(σ i n, σ i n + ℓ) × [0, 1]` carries energy at least `δ` for the datum `H(t) dt`;
* there are finite sets `Z i` of the strip `ℝ × [0, 1)`, with `#(Z i) * κ ≤ E₀`, and levels
  `v i` of period one in `t`, such that, writing `G i` for the complement of the translates
  `Z i + (0, n)`, the level `v i` is `C¹` on `G i` and solves there the Floer equation of
  `H(t) dt` and `J_t`, the readings `z ↦ wₙ(z + (σ i n, 0))` at the heights converge to `v i` on
  `G i`, locally uniformly after applying `e`, the energy density of `v i` is integrable over the
  strip with energy at most `E₀`, and the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞`
  and to `γ (i + 1)` as `s → ∞`, pointwise in `M` and uniformly after applying `e`.

A level may be stationary: nothing here requires a level to be a nonconstant cylinder. -/
structure IsLevelChain (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    (Jt : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (e : M → F) (δ ℓ κ E₀ : ℝ)
    (w : ℕ → ℝ × ℝ → M) {m : ℕ} (σ : Fin m → ℕ → ℝ) (γ : Fin (m + 1) → ℝ → M) : Prop where
  /-- The heights drift apart. -/
  tendsto_sub : ∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop
  /-- The heights escape along the end. -/
  tendsto : ∀ i, Tendsto (σ i) atTop atTop
  /-- The energy concentrates at every height. -/
  le_lintegral : ∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
    ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun p ↦ H p.2) (w n) z)
  /-- The readings at the heights converge to levels joined at the loops `γ`. -/
  exists_levels : ∃ (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M), ∀ i,
    (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
    (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ w n (z + (σ i n, 0))) (e ∘ v i) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
    (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jt y.2 (v i y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun p ↦ H p.2) (v i) y).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun p ↦ H p.2) (v i)) (univ ×ˢ Ico 0 1) ∧
    ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun p ↦ H p.2) (v i) y ≤ E₀ ∧
    TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
    (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
    TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
    ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))

/-- A chain of levels along a sequence is a chain of levels along every reindexing `ψ` tending to
infinity, such as a subsequence, at the heights read along it. -/
theorem IsLevelChain.comp_tendsto {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
    {Jt : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F} {δ ℓ κ E₀ : ℝ}
    {w : ℕ → ℝ × ℝ → M} {m : ℕ} {σ : Fin m → ℕ → ℝ} {γ : Fin (m + 1) → ℝ → M}
    (h : IsLevelChain ω H Jt e δ ℓ κ E₀ w σ γ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    IsLevelChain ω H Jt e δ ℓ κ E₀ (w ∘ ψ) (fun i ↦ σ i ∘ ψ) γ where
  tendsto_sub i j hij := (h.tendsto_sub i j hij).comp hψ
  tendsto i := (h.tendsto i).comp hψ
  le_lintegral i n := h.le_lintegral i (ψ n)
  exists_levels := by
    obtain ⟨Z, v, hv⟩ := h.exists_levels
    refine ⟨Z, v, fun i ↦ ?_⟩
    obtain ⟨hZ, hcard, hC1, hper, hloc, hrest⟩ := hv i
    exact ⟨hZ, hcard, hC1, hper, hloc.comp_tendsto hψ, hrest⟩

end TauCeti.SmoothTwoForm
