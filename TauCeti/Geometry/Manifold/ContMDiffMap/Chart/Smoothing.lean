/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Smooth maps are dense in the `C^N` maps

Let `M` be a σ-compact Hausdorff manifold without boundary, modelled on a finite-dimensional real
space `E`, let `F` be a real Banach space and `N` a finite or infinite order of differentiability.
In the weak Whitney topology on the `C^N` maps `M → F`, the smooth (`C^∞`) maps form a dense set
(`ContMDiffMap.dense_setOf_contMDiff`): every `C^N` map is a limit of smooth maps, with all
coordinate derivatives of order at most `N` converging uniformly on compact subsets of chart
targets. For finite `N = k`, on a compact manifold this topology is that of the finite-atlas `C^k`
norm (`ContMDiffMap.withSeminorms_finiteAtlasSeminorm`), so the smooth maps are dense in the Banach
space of `C^k` maps. This is what lets genericity statements proved in that Banach space, such as
the density of functions with only nondegenerate critical points, be read for smooth maps.

The proof localizes and mollifies.

* **On the model space.** For `M = E` with its identity chart, the coordinate derivatives are the
  ordinary iterated derivatives (`ContMDiffMap.chartIteratedFDeriv_self_target_apply`). A basic weak
  Whitney neighbourhood controls finitely many of them on a compact set, and mollification
  approximates a `C^N` map in all derivatives of order at most `N`, uniformly on compact sets
  (`ContDiffOn.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv`).
* **In one chart.** Let `ψ` be a smooth function with compact support in the source of the chart
  at `x`, and `e` the extended chart. Choose a smooth cutoff `ρ` equal to one on the support of
  `ψ` and supported in the chart source, and let `κ = ρ • e : M → E`, a globally smooth map which is
  `e` on the support of `ψ`. The map `f ∘ e⁻¹` is `C^N` on the open chart target, so it agrees near
  the compact set `e (tsupport ψ)` with a `C^N` map `h₀ : E → F`. The operator
  `g ↦ ψ • (g ∘ κ)` from the `C^N` maps on `E` to those on `M` is continuous, by continuity of
  composition (`ContMDiffMap.continuous_comp_manifoldWeakWhitney`) and of multiplication by a fixed
  smooth function (`ContMDiffMap.continuous_clmApplyLinearMap`). It sends smooth maps to smooth
  maps and `h₀` to `ψ • f`, so `ψ • f` is a limit of smooth maps, as `h₀` is.
* **Compact supports.** For a smooth compactly supported `ψ`, a partition of unity on the support of
  `ψ` subordinate to the chart sources writes `ψ • f` as a finite sum of products of `f` with
  smooth functions compactly supported in chart sources. The closure of the smooth maps is closed
  under addition, so it contains `ψ • f` (`ContMDiffMap.smul_mem_closure_setOf_contMDiff`).
* **Density.** A basic weak Whitney neighbourhood of `f` only sees `f` near a compact set `K`. For a
  smooth compactly supported `ψ` equal to one near `K`, the map `ψ • f` has the same coordinate
  derivatives as `f` there, and it is a limit of smooth maps.

The model must be boundaryless: the argument uses that the chart targets are open, so that
`f ∘ e⁻¹` is `C^N` on an open set of `E`.

## Main results

* `ContMDiffMap.smul_mem_closure_setOf_contMDiff`: the product of a `C^N` map with a smooth
  compactly supported function is a limit of smooth maps.
* `ContMDiffMap.dense_setOf_contMDiff`: the smooth maps are dense in the `C^N` maps.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Springer, 1976, Chapter 2, Theorem 2.6 (smooth maps
  are dense in the `C^r` maps), proved there by the same convolution and partition of unity
  argument.
-/

public section

open Set Filter Topology Function
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {N : ℕ∞}

section ModelSpace

/-- On the model space, the smooth maps are dense in the `C^N` maps. This is the case `M = E` of
`ContMDiffMap.dense_setOf_contMDiff`. -/
private theorem dense_setOf_contMDiff_modelSpace :
    Dense {g : C^N⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g} := by
  -- A basic neighbourhood controls finitely many derivatives on a compact set, and mollification
  -- approximates them uniformly there.
  refine fun h ↦ (mem_closure_iff_nhds_basis withSeminorms_manifoldWeakWhitney.hasBasis_ball).2 ?_
  rintro ⟨s, r⟩ (hr : 0 < r)
  -- The finitely many seminorms of the neighbourhood see the derivatives on one compact set.
  let K : Set E := ⋃ i ∈ s, (Subtype.val '' (i.2.2 : Set (extChartAt 𝓘(ℝ, E) i.1).target))
  have hK : IsCompact K :=
    s.isCompact_biUnion fun i _ ↦ i.2.2.isCompact.image continuous_subtypeVal
  have hh : ContDiffOn ℝ N h univ := h.contMDiff.contDiff.contDiffOn
  obtain ⟨g, _, -, -, hg, hlim⟩ :=
    hh.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv isOpen_univ hK
      (subset_univ _)
  have hev : ∀ᶠ n in atTop, ∀ i ∈ s, ∀ y ∈ K,
      dist (iteratedFDeriv ℝ i.2.1.val h y) (iteratedFDeriv ℝ i.2.1.val (g n) y) < r / 2 :=
    s.eventually_all.2 fun i _ ↦ Metric.tendstoUniformlyOn_iff.1
      (hlim i.2.1.val (by exact_mod_cast i.2.1.property)) (r / 2) (half_pos hr)
  obtain ⟨n, hn⟩ := hev.exists
  let G : C^N⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ :=
    ⟨g n, (hg n).1.contMDiff.of_le (WithTop.coe_le_coe.2 le_top)⟩
  refine ⟨G, (hg n).1.contMDiff, ?_⟩
  rw [Seminorm.mem_ball]
  refine Seminorm.finset_sup_apply_lt hr ?_
  rintro ⟨x, ⟨m, hm⟩, L⟩ hi
  rw [chartSeminormFamily_apply, chartDerivativeSeminorm_lt_iff x L m hm _ hr]
  intro z hz
  have hzK : (z : E) ∈ K := mem_biUnion hi (mem_image_of_mem _ hz)
  -- In the identity chart the coordinate derivatives are the ordinary ones.
  have hder (u : C^N⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) : chartIteratedFDeriv u x m hm z =
      iteratedFDeriv ℝ m u z := by
    rw [chartIteratedFDeriv_self_target_apply]
    simp [iteratedFDerivWithin_univ]
  rw [chartIteratedFDeriv_sub, ContinuousMap.sub_apply, hder, hder, ← dist_eq_norm, dist_comm]
  exact (hn _ hi _ hzK).trans (half_lt_self hr)

end ModelSpace

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Smoothing in one chart.** The product `ψ • f` of a `C^N` map `f` with a smooth function `ψ`
compactly supported in the source of a chart is a limit of smooth maps. -/
private theorem smul_mem_closure_setOf_contMDiff_of_subset_chart [SigmaCompactSpace M]
    (f : C^N⟮I, M; 𝓘(ℝ, F), F⟯) {ψ : C^N⟮I, M; 𝓘(ℝ), ℝ⟯} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hψc : HasCompactSupport ψ) {x : M}
    (hψx : tsupport ψ ⊆ (chartAt H x).source) :
    ψ • f ∈ closure {g : C^N⟮I, M; 𝓘(ℝ, F), F⟯ | ContMDiff I 𝓘(ℝ, F) ∞ g} := by
  -- A globally smooth map `κ : M → E` which is the extended chart at `x` on the support of `ψ`.
  obtain ⟨ρ, hρ, -, hρs, hρ1⟩ := (isClosed_tsupport ψ).exists_contMDiff_tsupport_subset_eq_one_iff
    (I := I) (chartAt H x).open_source hψx
  have hκ : ContMDiff I 𝓘(ℝ, E) ∞ fun y ↦ ρ y • extChartAt I x y :=
    (contMDiffOn_extChartAt (x := x)).contMDiff_smul_of_tsupport_subset (chartAt H x).open_source
      hρ.contMDiffOn hρs
  let κ : C^N⟮I, M; 𝓘(ℝ, E), E⟯ := ⟨_, hκ.of_le (WithTop.coe_le_coe.2 le_top)⟩
  have hκψ (y : M) (hy : y ∈ tsupport ψ) : κ y = extChartAt I x y := by
    simp [κ, (hρ1 y).1 hy]
  -- A `C^N` map `h₀ : E → F` which is `f` read in the chart near the image of the support of `ψ`.
  have hsrc : tsupport ψ ⊆ (extChartAt I x).source := by rwa [extChartAt_source]
  have hL : IsCompact (extChartAt I x '' tsupport ψ) :=
    hψc.isCompact.image_of_continuousOn ((continuousOn_extChartAt x).mono hsrc)
  have hLT : extChartAt I x '' tsupport ψ ⊆ (extChartAt I x).target :=
    image_subset_iff.2 fun y hy ↦ (extChartAt I x).map_source (hsrc hy)
  have hfT : ContDiffOn ℝ N (f ∘ (extChartAt I x).symm) (extChartAt I x).target :=
    (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
  obtain ⟨h₀, hh₀, -, -, -, hh₀eq⟩ :=
    hfT.exists_contDiff_eventuallyEq_on_isCompact hL (isOpen_extChartAt_target x) hLT
  let H₀ : C^N⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ := ⟨h₀, hh₀.contMDiff⟩
  -- The continuous operator `g ↦ ψ • (g ∘ κ)`, which sends `h₀` to `ψ • f`.
  let A : C^N⟮I, M; 𝓘(ℝ, F →L[ℝ] F), F →L[ℝ] F⟯ :=
    ⟨fun y ↦ ψ y • ContinuousLinearMap.id ℝ F, ψ.contMDiff.smul contMDiff_const⟩
  let Λ : C^N⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯ → C^N⟮I, M; 𝓘(ℝ, F), F⟯ :=
    fun g ↦ clmApplyLinearMap A (g.comp κ)
  have hΛ : Continuous Λ :=
    (continuous_clmApplyLinearMap A).comp
      (continuous_comp_manifoldWeakWhitney.comp (continuous_id.prodMk continuous_const))
  have hΛ_apply (g : C^N⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) : ⇑(Λ g) = fun y ↦ ψ y • g (κ y) := by
    ext y
    rw [clmApplyLinearMap_apply, comp_apply]
    simp only [A, coeFn_mk, _root_.smul_apply, ContinuousLinearMap.id_apply]
  have hΛH₀ : Λ H₀ = ψ • f := by
    ext y
    simp only [hΛ_apply, coe_smul', Pi.smul_apply']
    by_cases hy : y ∈ tsupport ψ
    · simp only [H₀, coeFn_mk]
      rw [hκψ y hy, (hh₀eq _ (mem_image_of_mem _ hy)).eq_of_nhds, Function.comp_apply,
        (extChartAt I x).left_inv (hsrc hy)]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [← hΛH₀]
  refine map_mem_closure hΛ (dense_setOf_contMDiff_modelSpace H₀) fun g hg ↦ ?_
  simp only [mem_ofPred_eq, hΛ_apply] at hg ⊢
  exact hψ.smul (hg.comp hκ)

/-- **Smoothing a compactly supported localization.** The product `ψ • f` of a `C^N` map `f` with
a smooth compactly supported function `ψ` is a limit of smooth maps, in the weak Whitney
topology. -/
theorem smul_mem_closure_setOf_contMDiff [SigmaCompactSpace M] (f : C^N⟮I, M; 𝓘(ℝ, F), F⟯)
    {ψ : C^N⟮I, M; 𝓘(ℝ), ℝ⟯} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    ψ • f ∈ closure {g : C^N⟮I, M; 𝓘(ℝ, F), F⟯ | ContMDiff I 𝓘(ℝ, F) ∞ g} := by
  let S : AddSubmonoid C^N⟮I, M; 𝓘(ℝ, F), F⟯ :=
    { carrier := {g | ContMDiff I 𝓘(ℝ, F) ∞ g}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := contMDiff_const }
  -- A partition of unity on the support of `ψ`, subordinate to the chart sources, of which only
  -- finitely many members meet that compact support.
  obtain ⟨ρ, hρ⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed (I := I)
      (isClosed_tsupport ψ)
  have hfin : {j | (support (ρ j) ∩ tsupport ψ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hψc
  let φ (j : tsupport ψ) : C^N⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun y ↦ ρ j y * ψ y, ((ρ j).contMDiff.mul hψ).of_le (WithTop.coe_le_coe.2 le_top)⟩
  have hφ (j : tsupport ψ) (y : M) : (φ j • f) y = (ρ j y * ψ y) • f y := by
    rw [coe_smul', Pi.smul_apply']
    simp only [φ, coeFn_mk]
  have hf : ψ • f = ∑ j ∈ hfin.toFinset, φ j • f := by
    ext y
    rw [coe_sum, Finset.sum_apply, coe_smul', Pi.smul_apply']
    by_cases hy : y ∈ tsupport ψ
    · have hsupp : (support fun j ↦ ρ j y) ⊆ hfin.toFinset := fun j hj ↦
        hfin.mem_toFinset.2 ⟨y, hj, hy⟩
      calc ψ y • f y = (∑ᶠ j, ρ j y) • (ψ y • f y) := by rw [ρ.sum_eq_one hy, one_smul]
        _ = ∑ j ∈ hfin.toFinset, ρ j y • (ψ y • f y) := by
          rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_smul]
        _ = ∑ j ∈ hfin.toFinset, (φ j • f) y :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hφ, mul_smul]
    · simp [hφ, image_eq_zero_of_notMem_tsupport hy]
  have hmem : ψ • f ∈ S.topologicalClosure := by
    rw [hf]
    refine AddSubmonoid.sum_mem _ fun j _ ↦
      smul_mem_closure_setOf_contMDiff_of_subset_chart f ((ρ j).contMDiff.mul hψ)
        hψc.mul_left ((tsupport_mul_subset_left).trans (hρ j))
  rw [← SetLike.mem_coe, AddSubmonoid.coe_topologicalClosure] at hmem
  exact hmem

/-- **Smooth maps are dense in the `C^N` maps** on a σ-compact boundaryless manifold modelled on a
finite-dimensional real space, for the weak Whitney topology: every `C^N` map into a real Banach
space is a limit of smooth maps. For finite `N = k`, on a compact manifold this is the topology of
the finite-atlas `C^k` norm (`ContMDiffMap.withSeminorms_finiteAtlasSeminorm`). -/
theorem dense_setOf_contMDiff [SigmaCompactSpace M] :
    Dense {g : C^N⟮I, M; 𝓘(ℝ, F), F⟯ | ContMDiff I 𝓘(ℝ, F) ∞ g} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  refine fun f ↦ (mem_closure_iff_nhds_basis withSeminorms_manifoldWeakWhitney.hasBasis_ball).2 ?_
  rintro ⟨s, r⟩ (hr : 0 < r)
  -- The finitely many seminorms of the neighbourhood only see `f` near one compact set `K`.
  let K : Set M := ⋃ i ∈ s,
    (extChartAt I i.1).symm '' (Subtype.val '' (i.2.2 : Set (extChartAt I i.1).target))
  have hK : IsCompact K := s.isCompact_biUnion fun i _ ↦
    (i.2.2.isCompact.image continuous_subtypeVal).image_of_continuousOn
      ((continuousOn_extChartAt_symm i.1).mono (image_subset_iff.2 fun z _ ↦ z.property))
  -- A smooth compactly supported cutoff `ψ` equal to one near `K`.
  obtain ⟨L, hL, hKL, -⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  obtain ⟨L', hL', hLL', -⟩ := exists_compact_between hL isOpen_univ (subset_univ _)
  obtain ⟨ψ, hψ, -, hψs, hψ1⟩ :=
    hL.isClosed.exists_contMDiff_tsupport_subset_eq_one_iff (I := I) isOpen_interior hLL'
  let ψ' : C^N⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨ψ, hψ.of_le (WithTop.coe_le_coe.2 le_top)⟩
  have hψc : HasCompactSupport ψ :=
    hL'.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans interior_subset)
  -- The seminorms of the neighbourhood do not see the difference between `ψ • f` and `f`.
  have h0 : s.sup chartSeminormFamily (ψ' • f - f) = 0 := by
    refine le_antisymm (Seminorm.finset_sup_apply_le le_rfl ?_) (apply_nonneg _ _)
    rintro ⟨x, ⟨m, hm⟩, Kx⟩ hi
    rw [chartSeminormFamily_apply]
    refine (chartDerivativeSeminorm_le_iff x Kx m hm _ le_rfl).2 fun z hz ↦ ?_
    have hzK : (extChartAt I x).symm z ∈ interior L :=
      hKL (mem_biUnion hi (mem_image_of_mem _ (mem_image_of_mem _ hz)))
    refine (norm_eq_zero.2 (chartIteratedFDeriv_eq_zero_of_eventuallyEq_zero x m hm z ?_)).le
    filter_upwards [isOpen_interior.mem_nhds hzK] with y hy
    rw [Pi.zero_apply, coe_sub, Pi.sub_apply, coe_smul', Pi.smul_apply', sub_eq_zero]
    exact (congrArg (· • f y) ((hψ1 y).1 (interior_subset hy))).trans (one_smul ℝ (f y))
  obtain ⟨g, hg, hgf⟩ :=
    (mem_closure_iff_nhds_basis withSeminorms_manifoldWeakWhitney.hasBasis_ball).1
      (smul_mem_closure_setOf_contMDiff f (ψ := ψ') hψ hψc) (s, r) hr
  refine ⟨g, hg, ?_⟩
  rw [Seminorm.mem_ball] at hgf ⊢
  calc s.sup chartSeminormFamily (g - f)
      = s.sup chartSeminormFamily ((g - ψ' • f) + (ψ' • f - f)) := by rw [sub_add_sub_cancel]
    _ ≤ s.sup chartSeminormFamily (g - ψ' • f) + s.sup chartSeminormFamily (ψ' • f - f) :=
      map_add_le_add _ _ _
    _ < r := by rwa [h0, add_zero]

end ContMDiffMap
