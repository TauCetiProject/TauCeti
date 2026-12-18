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

open Bornology Filter Function Manifold Set TopologicalSpace
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney Topology

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If every compact subset is eventually contained in the smooth locus of the sequence,
choose a subsequence admitting global smooth representatives whose germs agree on compacta. -/
private theorem exists_strictMono_contMDiffMap_eventuallyEq_on_compacts
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (f : ℕ → M → F)
    (h : ∀ K : Set M, IsCompact K → ∀ᶠ i : ℕ in atTop, ∀ x ∈ K,
      ContMDiffAt I 𝓘(ℝ, F) ∞ (f i) x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → C^∞⟮I, M; 𝓘(ℝ, F), F⟯,
      ∀ K : Set M, IsCompact K → ∀ᶠ i : ℕ in atTop, ∀ x ∈ K, (g i : M → F) =ᶠ[𝓝 x] f (φ i) := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  let L := CompactExhaustion.choice M
  obtain ⟨φ, hφ, hreg⟩ := extraction_forall_of_eventually
    (fun j ↦ h (L (j + 2)) (L.isCompact _))
  have hext (j : ℕ) : ∃ g : C^∞⟮I, M; 𝓘(ℝ, F), F⟯, EqOn g (f (φ j)) (L (j + 1)) := by
    obtain ⟨g, hg, -⟩ := (L.isCompact (j + 1)).isClosed.exists_contMDiffMap_eqOn
      (I := I) (n := ⊤) (g := f (φ j)) isOpen_univ (subset_univ _) (fun _ hx ↦
        ⟨interior (L (j + 2)), isOpen_interior.mem_nhds (L.subset_interior_succ _ hx),
          f (φ j), fun y hy ↦ (hreg j y (interior_subset hy)).contMDiffWithinAt, fun _ _ ↦ rfl⟩)
    exact ⟨g, hg⟩
  choose g hg using hext
  refine ⟨φ, hφ, g, fun K hK ↦ ?_⟩
  obtain ⟨j, hj⟩ := L.exists_superset_of_isCompact hK
  filter_upwards [eventually_ge_atTop j] with i hi x hx
  have hxL := L.subset_interior_succ i (L.subset hi (hj hx))
  exact eventually_of_mem (isOpen_interior.mem_nhds hxL) fun y hy ↦ hg i (interior_subset hy)

section Boundaryless

variable [I.Boundaryless]

section Smooth

variable [IsManifold I ∞ M]

/-- Eventual bounds for all ordinary coordinate derivatives on compact subsets of each chart
target imply that the sequence of smooth maps is bounded in the weak Whitney topology. -/
private theorem isVonNBounded_range_of_eventually_norm_iteratedFDeriv_le
    (f : ℕ → C^∞⟮I, M; 𝓘(ℝ, F), F⟯)
    (hb : ∀ (x : M) (K : Set E), IsCompact K → K ⊆ (extChartAt I x).target →
      ∀ m : ℕ, ∃ R : ℝ, ∀ᶠ i : ℕ in atTop, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ m (f i ∘ (extChartAt I x).symm) y‖ ≤ R) :
    IsVonNBounded ℝ (range f) := by
  rw [← image_univ, withSeminorms_manifoldWeakWhitney.image_isVonNBounded_iff_seminorm_bounded]
  rintro ⟨x, ⟨m, hm⟩, K⟩
  let T := (extChartAt I x).target
  obtain ⟨R, hR⟩ := hb x (Subtype.val '' (K : Set T)) (K.isCompact.image continuous_subtypeVal)
    (image_val_subset (γ := (K : Set T))) m
  have hp : IsBoundedUnder (· ≤ ·) atTop fun i ↦ chartDerivativeSeminorm x K m hm (f i) := by
    refine ⟨max 0 R, hR.mono fun i hi ↦ ?_⟩
    refine (chartDerivativeSeminorm_le_iff x K m hm (f i) (le_max_left ..)).2 fun y hy ↦ ?_
    rw [chartIteratedFDeriv_self_target_apply,
      iteratedFDerivWithin_of_isOpen m (isOpen_extChartAt_target x) y.property]
    exact (hi y ⟨y, hy, rfl⟩).trans (le_max_right ..)
  obtain ⟨B, hB⟩ := hp.bddAbove_range
  refine ⟨max 0 B + 1, by positivity, fun i _ ↦ ?_⟩
  rw [chartSeminormFamily_apply]
  exact ((hB (mem_range_self i)).trans (le_max_right ..)).trans_lt (lt_add_one _)

/-- Smooth maps to a finite-dimensional normed space have one smoothly converging subsequence
on the whole manifold if their coordinate derivatives are eventually bounded on compact sets.
Compactness comes from `ContMDiffMap.montelSpace_manifoldWeakWhitney`. -/
theorem exists_strictMono_tendsto_manifoldWeakWhitney_of_eventually_norm_iteratedFDeriv_le
    [SigmaCompactSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : ℕ → C^∞⟮I, M; 𝓘(ℝ, F), F⟯)
    (hb : ∀ (x : M) (K : Set E), IsCompact K → K ⊆ (extChartAt I x).target →
      ∀ m : ℕ, ∃ R : ℝ, ∀ᶠ i : ℕ in atTop, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ m (f i ∘ (extChartAt I x).symm) y‖ ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : C^∞⟮I, M; 𝓘(ℝ, F), F⟯,
      Tendsto (f ∘ φ) atTop (𝓝 g) := by
  have := metrizableSpace_manifoldWeakWhitney_of_sigmaCompact (I := I) (M := M) (F := F) (n := ∞)
  have h := isVonNBounded_range_of_eventually_norm_iteratedFDeriv_le f hb
  have hc := MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℝ isClosed_closure h.closure
  obtain ⟨g, _, φ, hφ, hg⟩ := hc.tendsto_subseq (fun i ↦ subset_closure (mem_range_self i))
  exact ⟨φ, hφ, g, hg⟩

end Smooth

/-- Convergence in the weak Whitney topology gives locally uniform convergence of ordinary
coordinate derivatives on the open target of every chart. -/
private theorem tendstoLocallyUniformlyOn_iteratedFDeriv_of_tendsto_manifoldWeakWhitney
    [FiniteDimensional ℝ E]
    {ι : Type*} {l : Filter ι} {k : WithTop ℕ∞} [IsManifold I k M]
    {f : ι → C^k⟮I, M; 𝓘(ℝ, F), F⟯}
    {g : C^k⟮I, M; 𝓘(ℝ, F), F⟯} (h : Tendsto f l (𝓝 g)) (x : M) (m : ℕ) (hm : m ≤ k) :
    TendstoLocallyUniformlyOn (fun i ↦ iteratedFDeriv ℝ m (f i ∘ (extChartAt I x).symm))
      (iteratedFDeriv ℝ m (g ∘ (extChartAt I x).symm)) l (extChartAt I x).target := by
  let T := (extChartAt I x).target
  have hT : IsOpen T := isOpen_extChartAt_target x
  have := hT.locallyCompactSpace
  have eq (a : C^k⟮I, M; 𝓘(ℝ, F), F⟯) :
      ⇑(chartIteratedFDeriv a x m hm) = iteratedFDeriv ℝ m (a ∘ (extChartAt I x).symm) ∘
        (Subtype.val : T → E) := by
    funext y
    exact (chartIteratedFDeriv_self_target_apply a x m hm y).trans
      (iteratedFDerivWithin_of_isOpen m hT y.property)
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  simpa only [eq, Function.comp_def] using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    (tendsto_manifoldWeakWhitney_iff_chartIteratedFDeriv.mp h x m hm)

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
values outside their current smooth domains. First extend along a compact exhaustion, then apply
`exists_strictMono_tendsto_manifoldWeakWhitney_of_eventually_norm_iteratedFDeriv_le`. -/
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
