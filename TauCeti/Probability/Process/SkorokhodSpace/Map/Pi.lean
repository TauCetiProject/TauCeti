/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Càdlàg paths in a product and their finite projections

Let the topology of `E` be induced by a family of maps `f i : E → F i`, `i : ι`, that is, by the map
`e ↦ (f i e)ᵢ` into the product. The main example is a countable product `E = ∀ i, F i`, such as the
sequence space `ℕ → ℝ`, with a distance inducing the product topology. A finite set `J` of indices
sends a càdlàg path `x` in `E` to the path `t ↦ (f i (x t))_{i ∈ J}` in the finite product
`∀ i : J, F i`. These finite projections determine the J1 topology on the paths in `E`:

* `Topology.IsInducing.tendsto_cadlag_iff_forall_finset_map`: paths converge if and only if all
  their finite projections do.

If moreover the image of `E` in the product is closed, finite projections also detect the existence
of limits, compactness and tightness:

* `Topology.IsInducing.exists_tendsto_cadlag_of_forall_finset_map`: if all finite projections of a
  family of paths converge, then so does the family.
* `Topology.IsInducing.isCompact_closure_cadlag_iff_forall_finset_map`: a set of paths is relatively
  compact if and only if all its finite projections are.
* `Topology.IsInducing.isTightMeasureSet_cadlag_iff_forall_finset_map`: for countable `ι`, a set of
  laws of paths is tight if and only if its images under all finite projections are.

The projections on single indices are not enough. The time changes that align the paths have to be
the same for all coordinates, and two coordinates may converge to limits that jump at the same time
while their own jump times differ. For infinite `ι`, no time changes have to be given for all
coordinates at once: those of a large finite set of indices suffice, since on a compact subset of
`E` finitely many of the `f i` control the distance up to a small error.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Problem 23, p. 153, for countable products.
-/

public section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped NNReal

namespace Topology.IsInducing

variable {α E ι : Type*} {F : ι → Type*} [PseudoEMetricSpace E] [∀ i, PseudoEMetricSpace (F i)]
  {f : ∀ i, E → F i} {l : Filter α} {x : α → Cadlag E}

/-- **Convergence of càdlàg paths through finite projections.** If the maps `f i` induce the
topology of `E`, paths in `E` converge in the J1 topology if and only if, for every finite set `J`
of indices, the paths `t ↦ (f i (x t))_{i ∈ J}` do. -/
theorem tendsto_cadlag_iff_forall_finset_map (hf : IsInducing fun e i ↦ f i e) {y : Cadlag E} :
    Tendsto x l (𝓝 y) ↔ ∀ J : Finset ι,
      Tendsto (fun a ↦ Cadlag.map (fun e (i : J) ↦ f i e) (x a)) l
        (𝓝 (Cadlag.map (fun e (i : J) ↦ f i e) y)) := by
  have hfJ (J : Finset ι) : Continuous fun e (i : J) ↦ f i e :=
    (Pi.continuous_precomp' ((↑) : J → ι)).comp hf.continuous
  refine ⟨fun h J ↦ ((hfJ J).cadlagMap.tendsto y).comp h, fun h ↦ ?_⟩
  choose r hr hx using fun J ↦
    Cadlag.tendsto_iff_exists_orderIso_tendstoLocallyUniformly.1 (h J)
  -- Let first the index of the family and then `J` tend to infinity, with the time changes of `J`.
  suffices Tendsto (fun p : Finset ι × α ↦ x p.2) (atTop.curry l) (𝓝 y) from
    tendsto_def.2 fun U hU ↦ (eventually_curry_iff.1 (this hU)).exists.choose_spec
  refine Cadlag.tendsto_iff_exists_orderIso_tendstoLocallyUniformly.2
    ⟨fun p ↦ r p.1 p.2, fun t ↦ Tendsto.curry (.of_forall fun J ↦ hr J t), ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  refine (hf.tendstoUniformlyOn_comp_iff (y.isCadlag.isCompact_closure_image hK)
    fun _ ht ↦ subset_closure (mem_image_of_mem _ ht)).1 ?_
  rw [tendstoUniformlyOn_iff_tendstoUniformlyOnFilter]
  refine tendstoUniformlyOnFilter_pi_iff.2 fun i ↦ ?_
  rw [← tendstoUniformlyOn_iff_tendstoUniformlyOnFilter]
  intro u hu
  rw [eventually_curry_iff]
  filter_upwards [eventually_ge_atTop {i}] with J hJ
  have hi := (Pi.uniformContinuous_proj (fun j : J ↦ F j) ⟨i, hJ (by simp)⟩).comp_tendstoUniformlyOn
    (tendstoLocallyUniformly_iff_forall_isCompact.1 (hx J) K hK)
  simpa only [Cadlag.coe_map _ (hfJ J), comp_def] using hi u hu

/-- **Existence of a J1 limit through finite projections.** Suppose that the maps `f i` induce the
topology of `E` and that the image of `E` in the product is closed. If for every finite set `J` of
indices the paths `t ↦ (f i (x t))_{i ∈ J}` converge, then the paths `x` converge. The limits for
different `J` are not assumed to be compatible. -/
theorem exists_tendsto_cadlag_of_forall_finset_map [l.NeBot] (hf : IsInducing fun e i ↦ f i e)
    (hc : IsClosed (range fun e i ↦ f i e)) {w : ∀ J : Finset ι, Cadlag (∀ i : J, F i)}
    (hw : ∀ J : Finset ι,
      Tendsto (fun a ↦ Cadlag.map (fun e (i : J) ↦ f i e) (x a)) l (𝓝 (w J))) :
    ∃ y, Tendsto x l (𝓝 y) := by
  have hfJ (J : Finset ι) : Continuous fun e (i : J) ↦ f i e :=
    (Pi.continuous_precomp' ((↑) : J → ι)).comp hf.continuous
  -- Up to inseparability, the coordinate `i` of the limit does not depend on `J`.
  let p : ℝ≥0 → ∀ i, F i := fun t i ↦ w {i} t ⟨i, Finset.mem_singleton_self i⟩
  have hp (J : Finset ι) (i : J) (t : ℝ≥0) : Inseparable (w J t i) (p t i) := by
    have hlim (J : Finset ι) (i : J) :
        Tendsto (fun a ↦ Cadlag.map (f i) (x a)) l (𝓝 (Cadlag.map (fun v ↦ v i) (w J))) := by
      simpa only [comp_def, Cadlag.map_map _ _ (hfJ J)] using
        ((continuous_apply i).cadlagMap.tendsto (w J)).comp (hw J)
    simpa only [Cadlag.map_apply _ (continuous_apply _)] using Cadlag.inseparable_iff.1
      (tendsto_nhds_unique_inseparable (hlim J i) (hlim {i.val} ⟨i, Finset.mem_singleton_self _⟩)) t
  -- The point `p t` is a limit of images of points of `E`, along the time changes of large `J`.
  have hpr (t : ℝ≥0) : ∃ e, (fun i ↦ f i e) = p t := by
    choose r _ hx using fun J ↦
      Cadlag.tendsto_iff_exists_orderIso_tendstoLocallyUniformly.1 (hw J)
    have hlim : Tendsto (fun q : Finset ι × α ↦ fun i ↦ f i (x q.2 (r q.1 q.2 t)))
        (atTop.curry l) (𝓝 (p t)) := by
      refine tendsto_pi_nhds.2 fun i ↦ Tendsto.curry (f := fun J a ↦ f i (x a (r J a t))) ?_
      filter_upwards [eventually_ge_atTop {i}] with J hJ
      have hi : i ∈ J := hJ (by simp)
      rw [← (hp J ⟨i, hi⟩ t).nhds_eq]
      simpa only [Cadlag.map_apply _ (hfJ J)] using tendsto_pi_nhds.1
        ((hx J).tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)) ⟨i, hi⟩
    exact hc.mem_of_frequently_of_tendsto ((frequently_curry_iff _).2 <|
      .of_forall fun _ ↦ .of_forall fun _ ↦ mem_range_self _) hlim
  choose y hy using hpr
  have hyc : IsCadlag y := (hf.isCadlag_comp_iff hc).1 <|
    (funext hy : (fun e i ↦ f i e) ∘ y = p) ▸ isCadlag_pi_iff.2 fun i ↦
      (w {i}).isCadlag.continuous_comp (continuous_apply _)
  refine ⟨⟨y, hyc⟩, hf.tendsto_cadlag_iff_forall_finset_map.2 fun J ↦ ?_⟩
  have hyw : Inseparable (Cadlag.map (fun e (i : J) ↦ f i e) ⟨y, hyc⟩) (w J) :=
    Cadlag.inseparable_iff.2 fun t ↦ inseparable_pi.2 fun i ↦ by
      simpa only [Cadlag.map_apply _ (hfJ J), Cadlag.coe_mk, ← hy t] using
        (hp J i t).symm
  exact hyw.nhds_eq ▸ hw J

/-- **Relative compactness of sets of càdlàg paths through finite projections.** Suppose that the
maps `f i` induce the topology of `E` and that the image of `E` in the product is closed. A set of
paths in `E` is relatively compact for the J1 topology if and only if, for every finite set `J` of
indices, the set of the paths `t ↦ (f i (x t))_{i ∈ J}` is. -/
theorem isCompact_closure_cadlag_iff_forall_finset_map (hf : IsInducing fun e i ↦ f i e)
    (hc : IsClosed (range fun e i ↦ f i e)) {A : Set (Cadlag E)} :
    IsCompact (closure A) ↔ ∀ J : Finset ι,
      IsCompact (closure (Cadlag.map (fun e (i : J) ↦ f i e) '' A)) := by
  have hfJ (J : Finset ι) : Continuous fun e (i : J) ↦ f i e :=
    (Pi.continuous_precomp' ((↑) : J → ι)).comp hf.continuous
  refine ⟨fun h J ↦ (h.image (hfJ J).cadlagMap).closure_of_subset
    (image_mono subset_closure), fun h ↦ isCompact_iff_ultrafilter_le_nhds'.2 fun U hU ↦ ?_⟩
  have hUJ (J : Finset ι) := mem_of_superset hU <|
    closure_subset_preimage_closure_image (hfJ J).cadlagMap
  choose w _ hw using fun J ↦ (h J).ultrafilter_le_nhds' (U.map _) (hUJ J)
  obtain ⟨y, hy⟩ := hf.exists_tendsto_cadlag_of_forall_finset_map hc (x := id) hw
  exact ⟨y, isClosed_closure.mem_of_tendsto hy hU, hy⟩

/-- **Tightness of laws of càdlàg paths through finite projections** (Ethier–Kurtz, Chapter 3,
Problem 23). Suppose that countably many maps `f i` induce the topology of `E` and that the image
of `E` in the product is closed, for instance that `E` is the product of the `F i`. A set of
measures on the càdlàg paths in `E` is tight for the J1 topology if and only if, for every finite
set `J` of indices, the set of its images under `x ↦ (t ↦ (f i (x t))_{i ∈ J})` is. -/
theorem isTightMeasureSet_cadlag_iff_forall_finset_map [Countable ι]
    (hf : IsInducing fun e i ↦ f i e) (hc : IsClosed (range fun e i ↦ f i e))
    {S : Set (Measure (Cadlag E))} :
    IsTightMeasureSet S ↔ ∀ J : Finset ι,
      IsTightMeasureSet (Measure.map (Cadlag.map fun e (i : J) ↦ f i e) '' S) := by
  have hfJ (J : Finset ι) : Continuous (Cadlag.map fun e (i : J) ↦ f i e) :=
    ((Pi.continuous_precomp' ((↑) : J → ι)).comp hf.continuous).cadlagMap
  refine ⟨fun h J ↦ h.map_of_r1Space (hfJ J), fun h ↦
    isTightMeasureSet_of_forall_exists_isCompact_closure (ι := Finset ι) fun ε hε ↦ ?_⟩
  choose K hK hKS using fun J ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (h J) (ε J) (hε J)
  refine ⟨fun J ↦ Cadlag.map (fun e (i : J) ↦ f i e) ⁻¹' (K J)ᶜ, fun P hP J ↦
    (Measure.le_map_apply (hfJ J).aemeasurable _).trans (hKS J _ (mem_image_of_mem _ hP)),
    (hf.isCompact_closure_cadlag_iff_forall_finset_map hc).2 fun J ↦
      (hK J).closure_of_subset (image_subset_iff.2 fun x hx ↦ ?_)⟩
  by_contra hxJ
  exact hx (mem_iUnion.2 ⟨J, hxJ⟩)

end Topology.IsInducing
