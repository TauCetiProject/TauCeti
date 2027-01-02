/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Topology.CompactOpen
import Mathlib.Geometry.Manifold.Algebra.Monoid
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Perturbing a map of manifolds in a pair of charts

Let `f : M → M'` be a map of manifolds and let `φ` and `ψ` be the extended charts of `M` at `c` and
of `M'` at `y`. A map `h` between the model spaces which vanishes outside a compact subset of the
target of `φ` gives a perturbation of `f`: the map equal to `ψ⁻¹ (ψ (f x) + h (φ x))` near the
support of `h` and to `f` elsewhere (`TauCeti.Manifold.chartPerturbation`). Read in the two charts,
`f` is changed by adding `h`. This is how a local construction in coordinates, multiplied by a
cutoff function, is transplanted to a manifold.

If `f` maps the support of `h` into the source of `ψ`, and the perturbed values stay in the target
of `ψ`, the perturbation is as smooth as `f`, `h` and the manifolds
(`TauCeti.Manifold.contMDiff_chartPerturbation`). If `h` tends to zero uniformly, with supports in a
fixed compact set, then the perturbed values stay in the target of `ψ` eventually
(`TauCeti.Manifold.eventually_forall_add_mem_extChartAt_target`) and the perturbed maps tend to `f`
in the compact-open topology (`TauCeti.Manifold.tendsto_chartPerturbation`).

Perturbations supported in finitely many disjoint closed sets can be made at the same time
(`TauCeti.Manifold.exists_contMDiffMap_eventuallyEq`), and if each of them tends to `f`, so does the
result (`TauCeti.Manifold.exists_tendsto_contMDiffMap_eventuallyEq`).

For curves `f : ℝ → M'` moved in the direction of one fixed vector, see
`TauCeti.Manifold.chartVariation`.

## Main definitions

* `TauCeti.Manifold.chartPerturbation`: the map `f` with `h` added in the charts at `c` and `y`.

## Main results

* `TauCeti.Manifold.chartPerturbation_eventuallyEq`: away from the support of `h` nothing changes.
* `TauCeti.Manifold.chartPerturbation_eventuallyEq_comp`: in the charts, `h` is added to `f`.
* `TauCeti.Manifold.contMDiff_chartPerturbation`: regularity.
* `TauCeti.Manifold.tendsto_chartPerturbation`: convergence to `f` in the compact-open topology.
* `TauCeti.Manifold.exists_tendsto_contMDiffMap_eventuallyEq`: perturbations with disjoint supports
  can be made at the same time.
-/

public section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti.Manifold

variable {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {f : M → M'} {c : M} {y : M'} {h : E → E'} {x : M}

open scoped Classical in
variable (I I') in
/-- **A perturbation in charts.** The map `x ↦ ψ⁻¹ (ψ (f x) + h (φ x))`, for the extended charts `φ`
at `c` and `ψ` at `y`, at the points of the source of `φ` where `h (φ x) ≠ 0`, and `f` elsewhere. -/
noncomputable def chartPerturbation (f : M → M') (c : M) (y : M') (h : E → E') (x : M) : M' :=
  if x ∈ (extChartAt I c).source ∧ h (extChartAt I c x) ≠ 0 then
    (extChartAt I' y).symm (extChartAt I' y (f x) + h (extChartAt I c x)) else f x

/-- At a point of the source of `φ` mapped by `f` into the source of `ψ`, the perturbation is given
by the formula in the charts. -/
theorem chartPerturbation_of_mem (hx : x ∈ (extChartAt I c).source)
    (hfx : f x ∈ (extChartAt I' y).source) :
    chartPerturbation I I' f c y h x =
      (extChartAt I' y).symm (extChartAt I' y (f x) + h (extChartAt I c x)) := by
  by_cases h0 : h (extChartAt I c x) = 0
  · rw [h0, add_zero, (extChartAt I' y).left_inv hfx]
    exact ite_eq_right fun h' ↦ h'.2 h0
  · exact ite_eq_left ⟨hx, h0⟩

/-- Outside the image under `φ⁻¹` of the support of `h` the map is not changed. -/
theorem chartPerturbation_of_notMem (hx : x ∉ (extChartAt I c).symm '' tsupport h) :
    chartPerturbation I I' f c y h x = f x := by
  exact ite_eq_right fun hx' ↦ hx ⟨_, subset_tsupport h hx'.2, (extChartAt I c).left_inv hx'.1⟩

section Boundaryless

/-- Near a point outside the image under `φ⁻¹` of the support of `h` the map is not changed. -/
theorem chartPerturbation_eventuallyEq [T2Space M] (hh : HasCompactSupport h)
    (hht : tsupport h ⊆ (extChartAt I c).target) (hx : x ∉ (extChartAt I c).symm '' tsupport h) :
    chartPerturbation I I' f c y h =ᶠ[𝓝 x] f := by
  have hK := hh.isCompact.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hht)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with z hz
    using chartPerturbation_of_notMem hz

/-- Near a point of the source of `φ` mapped by `f` into the source of `ψ`, the perturbation is the
map with coordinate expression `ψ ∘ f ∘ φ⁻¹ + h`. -/
theorem chartPerturbation_eventuallyEq_comp (hx : x ∈ (extChartAt I c).source)
    (hf : ContinuousAt f x) (hfx : f x ∈ (extChartAt I' y).source) :
    chartPerturbation I I' f c y h =ᶠ[𝓝 x]
      ((extChartAt I' y).symm ∘ (extChartAt I' y ∘ f ∘ (extChartAt I c).symm + h)) ∘
        extChartAt I c := by
  filter_upwards [(isOpen_extChartAt_source c).mem_nhds hx,
    hf.eventually_mem ((isOpen_extChartAt_source y).mem_nhds hfx)] with z hz hfz
  rw [chartPerturbation_of_mem hz hfz]
  simp only [comp_apply, Pi.add_apply, (extChartAt I c).left_inv hz]

variable [I'.Boundaryless]

/-- **Regularity of a perturbation in charts.** If `f` and `h` are of class `C^n`, `f` maps the
support of `h`, read in the chart, into the source of `ψ`, and the perturbed values stay in the
target of `ψ`, then the perturbation is of class `C^n`. -/
theorem contMDiff_chartPerturbation [T2Space M] {n : WithTop ℕ∞} [IsManifold I n M]
    [IsManifold I' n M'] (hf : ContMDiff I I' n f) (hh : ContDiff ℝ n h) (hhc : HasCompactSupport h)
    (hht : tsupport h ⊆ (extChartAt I c).target)
    (hfh : ∀ z ∈ tsupport h, f ((extChartAt I c).symm z) ∈ (extChartAt I' y).source)
    (hadd : ∀ z ∈ tsupport h,
      extChartAt I' y (f ((extChartAt I c).symm z)) + h z ∈ (extChartAt I' y).target) :
    ContMDiff I I' n (chartPerturbation I I' f c y h) := fun x ↦ by
  by_cases hx : x ∈ (extChartAt I c).symm '' tsupport h
  · obtain ⟨z, hz, rfl⟩ := hx
    have hxs := (extChartAt I c).map_target (hht hz)
    have hφ : ContMDiffAt I 𝓘(ℝ, E) n (extChartAt I c) ((extChartAt I c).symm z) :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])
    have hψ : ContMDiffAt I' 𝓘(ℝ, E') n (extChartAt I' y) (f ((extChartAt I c).symm z)) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source I']; exact hfh z hz)
    have hadd' : ContMDiffAt I 𝓘(ℝ, E') n
        (fun x ↦ extChartAt I' y (f x) + h (extChartAt I c x)) ((extChartAt I c).symm z) :=
      (hψ.comp _ (hf _)).add (hh.contMDiff.contMDiffAt.comp _ hφ)
    have hsymm : ContMDiffAt 𝓘(ℝ, E') I' n (extChartAt I' y).symm
        (extChartAt I' y (f ((extChartAt I c).symm z)) +
          h (extChartAt I c ((extChartAt I c).symm z))) := by
      rw [(extChartAt I c).right_inv (hht hz)]
      exact (contMDiffOn_extChartAt_symm y).contMDiffAt
        ((isOpen_extChartAt_target y).mem_nhds (hadd z hz))
    refine (ContMDiffAt.comp (f := fun x ↦ extChartAt I' y (f x) + h (extChartAt I c x)) _ hsymm
      hadd').congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source c).mem_nhds hxs,
      hf.continuous.continuousAt.eventually_mem
        ((isOpen_extChartAt_source y).mem_nhds (hfh z hz))] with w hw hfw
    exact chartPerturbation_of_mem hw hfw
  · exact (hf x).congr_of_eventuallyEq (chartPerturbation_eventuallyEq hhc hht hx)

/-! ### Small perturbations -/

variable {ι : Type*} {l : Filter ι} {k : ι → E → E'} {K : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ E'] in
/-- Adding maps which tend uniformly to zero, composed with any map, gives uniform convergence. -/
private theorem tendstoUniformlyOn_add_comp {X : Type*} (F : X → E') (e : X → E) (s : Set X)
    (hk : TendstoUniformly k 0 l) : TendstoUniformlyOn (fun i x ↦ F x + k i (e x)) F l s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.1 hk ε hε] with i hi x _
  simpa [dist_eq_norm] using hi (e x)

/-- If `f` maps a compact set `K`, read in the chart at `c`, into the source of `ψ`, then the values
of `f` on `K` perturbed by maps tending uniformly to zero stay in the target of `ψ` eventually. -/
theorem eventually_forall_add_mem_extChartAt_target (hf : Continuous f) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I c).target)
    (hfK : ∀ z ∈ K, f ((extChartAt I c).symm z) ∈ (extChartAt I' y).source)
    (hk : TendstoUniformly k 0 l) :
    ∀ᶠ i in l, ∀ z ∈ K,
      extChartAt I' y (f ((extChartAt I c).symm z)) + k i z ∈ (extChartAt I' y).target := by
  exact (tendstoUniformlyOn_add_comp (fun z ↦ extChartAt I' y (f ((extChartAt I c).symm z))) id K
    hk).eventually_mapsTo_of_isOpen hK ((continuousOn_extChartAt y).comp
      (hf.comp_continuousOn ((continuousOn_extChartAt_symm c).mono hKt)) hfK)
    (isOpen_extChartAt_target y) fun z hz ↦ (extChartAt I' y).map_source (hfK z hz)

/-- **Small perturbations in charts are close in the compact-open topology.** If the maps `k i` tend
uniformly to zero and have supports in a fixed compact subset `K` of the target of `φ`, which `f`
maps into the source of `ψ`, then the perturbations of `f` by `k i` tend to `f` in `C(M, M')`. -/
theorem tendsto_chartPerturbation [T2Space M] {f : C(M, M')} {g : ι → C(M, M')} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I c).target)
    (hfK : ∀ z ∈ K, f ((extChartAt I c).symm z) ∈ (extChartAt I' y).source)
    (hkK : ∀ i, tsupport (k i) ⊆ K) (hk : TendstoUniformly k 0 l)
    (hg : ∀ i, ⇑(g i) = chartPerturbation I I' f c y (k i)) : Tendsto g l (𝓝 f) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun A hA U hU hfA ↦ ?_
  have hKc := hK.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) c).mono hKt)
  set L := A ∩ (extChartAt I c).symm '' K
  have hfL : MapsTo f L (extChartAt I' y).source := by
    rintro _ ⟨-, z, hz, rfl⟩
    exact hfK z hz
  filter_upwards [(tendstoUniformlyOn_add_comp (fun x ↦ extChartAt I' y (f x)) (extChartAt I c) L
    hk).eventually_mapsTo_of_isOpen (hA.inter_right hKc.isClosed)
      ((continuousOn_extChartAt y).comp f.continuous.continuousOn hfL)
      ((continuousOn_extChartAt_symm y).isOpen_inter_preimage (isOpen_extChartAt_target y) hU)
      fun x hx ↦ ⟨(extChartAt I' y).map_source (hfL hx), by
        rw [mem_preimage, (extChartAt I' y).left_inv (hfL hx)]
        exact hfA hx.1⟩] with i hi x hx
  rw [hg]
  by_cases hxK : x ∈ (extChartAt I c).symm '' K
  · have hxs : x ∈ (extChartAt I c).source := by
      obtain ⟨z, hz, rfl⟩ := hxK
      exact (extChartAt I c).map_target (hKt hz)
    rw [chartPerturbation_of_mem hxs (hfL ⟨hx, hxK⟩)]
    exact (hi ⟨hx, hxK⟩).2
  · rw [chartPerturbation_of_notMem fun h ↦ hxK (image_mono (hkK i) h)]
    exact hfA hx

end Boundaryless

/-! ### Perturbations with disjoint supports -/

section Glue

variable {n : WithTop ℕ∞} {C : Set M} {D : M → Set M} {f : C^n⟮I, M; I', M'⟯}

/-- **Perturbations with disjoint supports can be made at the same time.** Let `D c`, for `c` in a
finite set `C`, be pairwise disjoint closed sets, and let `p c` be a `C^n` map equal to `f` outside
`D c`. Then there is a `C^n` map which agrees with `p c` near `D c` for every `c ∈ C` and with `f`
near every point outside these sets. -/
theorem exists_contMDiffMap_eventuallyEq (hC : C.Finite) (hD : ∀ c ∈ C, IsClosed (D c))
    (hdisj : C.PairwiseDisjoint D) (p : M → C^n⟮I, M; I', M'⟯)
    (hp : ∀ c ∈ C, ∀ x ∉ D c, p c x = f x) :
    ∃ g : C^n⟮I, M; I', M'⟯, (∀ c ∈ C, ∀ x ∈ D c, g =ᶠ[𝓝 x] p c) ∧
      ∀ x ∉ ⋃ c ∈ C, D c, g =ᶠ[𝓝 x] f := by
  classical
  let g : M → M' := fun x ↦ if h : ∃ c ∈ C, x ∈ D c then p h.choose x else f x
  have hg₁ {c x} (hc : c ∈ C) (hx : x ∈ D c) : g x = p c x := by
    have h : ∃ c ∈ C, x ∈ D c := ⟨c, hc, hx⟩
    have hcc : h.choose = c := hdisj.elim_set h.choose_spec.1 hc x h.choose_spec.2 hx
    simp only [g, dite_eq_left h, hcc]
  have hg₂ {x} (hx : x ∉ ⋃ c ∈ C, D c) : g x = f x := dite_eq_right (by simpa using hx)
  have h₁ : ∀ c ∈ C, ∀ x ∈ D c, g =ᶠ[𝓝 x] p c := fun c hc x hx ↦ by
    have hcl : IsClosed (⋃ c' ∈ C \ {c}, D c') :=
      hC.sdiff.isClosed_biUnion fun c' hc' ↦ hD c' hc'.1
    have hxn : x ∉ ⋃ c' ∈ C \ {c}, D c' := by
      simp only [mem_iUnion₂, not_exists]
      exact fun c' hc' hx' ↦ hc'.2 (hdisj.elim_set hc'.1 hc x hx' hx)
    filter_upwards [hcl.isOpen_compl.mem_nhds hxn] with z hz
    by_cases hzc : z ∈ D c
    · exact hg₁ hc hzc
    · rw [hp c hc z hzc]
      refine hg₂ fun hz' ↦ hz ?_
      obtain ⟨c', hc', hzc'⟩ := mem_iUnion₂.1 hz'
      exact mem_iUnion₂.2 ⟨c', ⟨hc', fun h ↦ hzc (h ▸ hzc')⟩, hzc'⟩
  have h₂ : ∀ x ∉ ⋃ c ∈ C, D c, g =ᶠ[𝓝 x] f := fun x hx ↦ by
    filter_upwards [(hC.isClosed_biUnion hD).isOpen_compl.mem_nhds hx] with z hz using hg₂ hz
  refine ⟨⟨g, fun x ↦ ?_⟩, h₁, h₂⟩
  by_cases hx : x ∈ ⋃ c ∈ C, D c
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact (p c).contMDiff.contMDiffAt.congr_of_eventuallyEq (h₁ c hc x hxc)
  · exact f.contMDiff.contMDiffAt.congr_of_eventuallyEq (h₂ x hx)

/-- **Small perturbations with disjoint supports can be made at the same time.** Let `D c`, for `c`
in a finite set `C`, be pairwise disjoint closed sets, and for every `c ∈ C` let `p c i` be `C^n`
maps equal to `f` outside `D c` which tend to `f` in the compact-open topology. Then there are `C^n`
maps `g i` tending to `f` which agree with `p c i` near `D c` for every `c ∈ C` and with `f` near
every point outside these sets. -/
theorem exists_tendsto_contMDiffMap_eventuallyEq {ι : Type*} {l : Filter ι} (hC : C.Finite)
    (hD : ∀ c ∈ C, IsClosed (D c)) (hdisj : C.PairwiseDisjoint D)
    (p : M → ι → C^n⟮I, M; I', M'⟯) (hp : ∀ c ∈ C, ∀ i, ∀ x ∉ D c, p c i x = f x)
    (hpf : ∀ c ∈ C, Tendsto (fun i ↦ (p c i).toContinuousMap) l (𝓝 f.toContinuousMap)) :
    ∃ g : ι → C^n⟮I, M; I', M'⟯,
      Tendsto (fun i ↦ (g i).toContinuousMap) l (𝓝 f.toContinuousMap) ∧
      (∀ i, ∀ c ∈ C, ∀ x ∈ D c, g i =ᶠ[𝓝 x] p c i) ∧
      ∀ i, ∀ x ∉ ⋃ c ∈ C, D c, g i =ᶠ[𝓝 x] f := by
  choose g hg₁ hg₂ using fun i ↦ exists_contMDiffMap_eventuallyEq hC hD hdisj (fun c ↦ p c i)
    fun c hc ↦ hp c hc i
  refine ⟨g, ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK O hO hKO ↦ ?_, hg₁, hg₂⟩
  filter_upwards [hC.eventually_all.2 fun c hc ↦
    (ContinuousMap.tendsto_nhds_compactOpen.1 (hpf c hc)) K hK O hO hKO] with i hi x hx
  by_cases hxD : x ∈ ⋃ c ∈ C, D c
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxD
    have h : g i x ∈ O := (hg₁ i c hc x hxc).self_of_nhds ▸ hi c hc hx
    exact h
  · have h : g i x ∈ O := (hg₂ i x hxD).self_of_nhds ▸ hKO hx
    exact h

end Glue

end TauCeti.Manifold
