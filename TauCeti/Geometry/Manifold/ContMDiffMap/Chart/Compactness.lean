/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Montel
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CountableSeminorms
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Smooth subsequence extraction from eventual chart bounds

For maps on a boundaryless manifold, bounds on each coordinate derivative on compact
sets give a single smooth limit via the weak Whitney Montel theorem. The bounds can
hold on a tail depending on the compact set and the derivative order. For maps that are
only eventually smooth near each compact set, a compact exhaustion and smooth extension
give global representatives on a subsequence.
-/

public section

open Filter Function Manifold Set
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney Topology

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Boundaryless

variable [I.Boundaryless]

section Smooth

variable [IsManifold I ∞ M]

/-- Smooth maps to a finite-dimensional normed space have one smoothly converging subsequence
in the weak Whitney topology if their coordinate derivatives are eventually bounded on compact
subsets of every chart target. -/
theorem exists_strictMono_tendsto_manifoldWeakWhitney_of_eventually_norm_iteratedFDeriv_le
    [SigmaCompactSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : ℕ → C^∞⟮I, M; 𝓘(ℝ, F), F⟯)
    (hb : ∀ (x : M) (K : Set E), IsCompact K → K ⊆ (extChartAt I x).target →
      ∀ m : ℕ, ∃ R : ℝ, ∀ᶠ i : ℕ in atTop, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ m (f i ∘ (extChartAt I x).symm) y‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : C^∞⟮I, M; 𝓘(ℝ, F), F⟯,
      Tendsto (f ∘ φ) atTop (𝓝 g) := by
  have := metrizableSpace_manifoldWeakWhitney_of_sigmaCompact (I := I) (M := M) (F := F) (n := ∞)
  have h := isVonNBounded_range_of_eventually_norm_iteratedFDeriv_le f
    (fun x K hK hKT m _ ↦ hb x K hK hKT m)
  -- The weak Whitney Montel theorem makes the closure of the bounded range compact.
  have hc := MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℝ isClosed_closure h.closure
  obtain ⟨g, _, φ, hφ, hg⟩ := hc.tendsto_subseq (fun i ↦ subset_closure (mem_range_self i))
  exact ⟨φ, hφ, g, hg⟩

end Smooth

private theorem eventually_eqOn_chart_jets {a b : ℕ → M → F}
    (h : ∀ K : Set M, IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K, a i =ᶠ[𝓝 x] b i)
    (x : M) {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target) (m : ℕ) :
    ∀ᶠ i in atTop, EqOn (iteratedFDeriv ℝ m (a i ∘ (extChartAt I x).symm))
      (iteratedFDeriv ℝ m (b i ∘ (extChartAt I x).symm)) K := by
  have hc := (continuousOn_extChartAt_symm (I := I) x).mono hKT
  filter_upwards [h _ (hK.image_of_continuousOn hc)] with i hi y hy
  have het := hi _ (mem_image_of_mem _ hy)
  have hs := ((continuousOn_extChartAt_symm (I := I) x).continuousAt
    ((isOpen_extChartAt_target x).mem_nhds (hKT hy))).tendsto
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ (het.comp_tendsto hs) m).self_of_nhds

/-- Eventual smoothness on compact sets and eventual bounds for the derivatives in charts
give a smooth global limit of a single subsequence. The input maps can take arbitrary
values outside their current smooth domains. Each coordinate derivative of the subsequence
converges uniformly on compact subsets of the corresponding chart target. -/
theorem exists_strictMono_tendstoLocallyUniformlyOn_iteratedFDeriv_of_eventually_contMDiffAt
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ F]
    (f : ℕ → M → F)
    (hs : ∀ K : Set M, IsCompact K → ∀ᶠ i in atTop, ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ, F) ∞ (f i) x)
    (hb : ∀ (x : M) (K : Set E), IsCompact K → K ⊆ (extChartAt I x).target →
      ∀ m : ℕ, ∃ R : ℝ, ∀ᶠ i in atTop, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ m (f i ∘ (extChartAt I x).symm) y‖ ≤ R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : C^∞⟮I, M; 𝓘(ℝ, F), F⟯, ∀ (x : M) (m : ℕ),
      TendstoLocallyUniformlyOn (fun i ↦ iteratedFDeriv ℝ m (f (σ i) ∘ (extChartAt I x).symm))
        (iteratedFDeriv ℝ m (g ∘ (extChartAt I x).symm)) atTop (extChartAt I x).target := by
  -- Extend along a compact exhaustion before applying compactness to the global maps.
  obtain ⟨φ, hφ, a, ha⟩ := exists_strictMono_contMDiffMap_eventuallyEq_on_compacts f hs
  have he (x : M) {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target) (m : ℕ) :=
    eventually_eqOn_chart_jets ha x hK hKT m
  obtain ⟨ψ, hψ, g, hg⟩ :=
    exists_strictMono_tendsto_manifoldWeakWhitney_of_eventually_norm_iteratedFDeriv_le a
      (fun x K hK hKT m ↦ by
        obtain ⟨R, hR⟩ := hb x K hK hKT m
        refine ⟨R, ?_⟩
        filter_upwards [hφ.tendsto_atTop.eventually hR, he x hK hKT m] with i hi h y hy
        rw [h hy]
        exact hi y hy)
  refine ⟨φ ∘ ψ, hφ.comp hψ, g, fun x m ↦ ?_⟩
  have hl := tendstoLocallyUniformlyOn_iteratedFDeriv_of_tendsto_manifoldWeakWhitney hg x m
    (by simp)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_extChartAt_target x)] at hl ⊢
  exact fun K hKT hK ↦ (hl K hKT hK).congr (hψ.tendsto_atTop.eventually (he x hK hKT m))

end Boundaryless

end ContMDiffMap
