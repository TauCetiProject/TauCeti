/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional.Basic
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Topology.Instances.Real.IcoScale
import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.Closure
import TauCeti.Topology.Homeomorph.IsEmbedding

/-!
# Compact spaces locally modelled on the half-line

Compactified spaces of trajectories in Morse theory are not given with an atlas but with local
models: each broken trajectory has a neighbourhood homeomorphic to `[0, ε)`, and each unbroken
trajectory a neighbourhood homeomorphic to an open subset of a line. This file assembles such local
models into an atlas modelled on the half-line `EuclideanHalfSpace 1`
(`TauCeti.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq`), and transfers to these spaces
the counts of boundary points of compact one-dimensional manifolds from
`TauCeti.Geometry.Manifold.Boundary.OneDimensional.Basic`:

* the points with a half-open model are finitely many
  (`TauCeti.finite_of_forall_exists_homeomorph_Ico`) and, in a Hausdorff space, even in number
  (`TauCeti.even_ncard_of_forall_exists_homeomorph_Ico`) and collared
  (`TauCeti.isCollared_of_forall_exists_homeomorph_Ico`);
* if the remaining points are oriented by charts to `ℝ` with increasing transition maps, the
  points with a half-open model along which the orientation points outward are as many as those
  along which it points inward (`TauCeti.ncard_eq_ncard_of_forall_exists_homeomorph_Ico`).

The second statement is the signed count of the endpoints of a compact oriented one-manifold,
which makes the signed counts of broken trajectories cancel in the proof that the integral Morse
boundary squares to zero, as the first makes them cancel modulo two.

A half-open local model also transports between two ways of recording the points of a
compactified space: along maps `ι` and `π` identifying a set `R` near a point `a` with the closure
of a set `P` near `ι a`, a half-open model of `R` at `a` gives one of the closure of `P` at `ι a`
(`TauCeti.exists_homeomorph_Ico_closure_of_homeomorph_Ico`), through the lemmas on continuous maps
on `[0, δ)` of `TauCeti.Topology.Instances.Real.IcoScale`. Likewise a half-open model of `R` at `a`
gives one of a set `S` at `π a`, when `π` sends `R` into `S` and a map continuous on `S` inverts it
near `π a` (`TauCeti.exists_homeomorph_Ico_image_of_homeomorph_Ico`), as when a component of the
records which the others determine is forgotten. A half-open model restricts to any neighbourhood
of its endpoint (`TauCeti.exists_homeomorph_Ico_inter`), and transports along maps that are only
local inverses near the endpoints, continuous away from them and tending to them
(`TauCeti.exists_homeomorph_Ico_closure_of_tendsto`), as when two ways of recording the points of
a compactified space agree only on the unbroken points.

When the points of a set `Q` are recorded along a map `ρ` with a continuous left inverse, and the
closure of the records adds finitely many points, a half-open model of `Q` at a point gives one of
the closure of the records at its record
(`TauCeti.exists_homeomorph_Ico_closure_image_of_homeomorph_Ico`), and likewise a half-open model of
a set of pairs `(w, y)` whose second components are points of `Q`
(`TauCeti.exists_homeomorph_Ico_closure_image_of_homeomorph_Ico_prod`). A set of pairs which near a
point is the graph of a continuous function over a half-open interval has a half-open model there
(`TauCeti.exists_homeomorph_Ico_of_graph`); in particular, if the points of a set `S ⊆ ℝ × Y` of
large first coordinate are glued, near finitely many configurations, as such graphs, then for all
large `T` the points of first coordinate `T` are endpoints of `S ∩ {y | |y.1| ≤ T}`
(`TauCeti.eventually_forall_exists_homeomorph_Ico_inter_abs_fst_le`, whose gluing data may be given
with arbitrary neighbourhoods by `TauCeti.exists_isOpen_eventually_eq_of_eventually_eq_singleton`),
and reflecting the first coordinate gives the same at `-T`
(`TauCeti.exists_homeomorph_Ico_inter_abs_fst_le_neg`).

When a set `P` is open in a larger set `B`, for instance its closure, a neighbourhood of a point
of `P` in `P` homeomorphic to an open subset of `ℝ` gives one in `B`
(`TauCeti.exists_nhds_homeomorph_of_isOpen_preimage_val_of_mem_nhdsWithin`). Such local models are
given by the charts of a one-dimensional charted space
(`TauCeti.exists_mem_nhdsWithin_homeomorph_of_chartedSpace`), so `B` is locally homeomorphic to
open subsets of `ℝ` at the points of `P` when `P` is a copy of a one-dimensional manifold
(`TauCeti.exists_nhds_homeomorph_of_isOpen_preimage_val`). They also transport along a map with a
left inverse continuous on its records
(`TauCeti.exists_nhds_homeomorph_of_leftInvOn_of_mem_nhdsWithin`), in particular when `P` records
the points of such a manifold
(`TauCeti.exists_nhds_homeomorph_of_leftInvOn`).

A half-open local model can also be read off a chart `q : Y → F` into a normed space: if near `z`
the points of `P` are read by `q` on a line `q z + t • w`, exactly for `t ≥ 0`, then `z` has a
neighbourhood in `P` homeomorphic to `[0, ε)` (`TauCeti.exists_homeomorph_Ico_of_line`).

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  Appendix (the classification of one-manifolds).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2 (compactified trajectory spaces as compact oriented
  one-manifolds with boundary).
-/

public section

noncomputable section

open Filter Function Set Topology

open scoped Manifold

open TauCeti.EuclideanHalfSpace

namespace TauCeti

section LocalModels

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B : Set X}

/-- A point with a neighbourhood homeomorphic to `[0, ε)`, by a homeomorphism sending `0` to it,
lies in a chart of the half-line model reading it with coordinate `0`. -/
private theorem exists_openPartialHomeomorph_coord_eq_zero {x : X} {N : Set X} (hN : N ∈ 𝓝 x)
    {ε : ℝ} (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N) (hex : (e ⟨0, left_mem_Ico.2 hε⟩ : X) = x) :
    ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace 1), x ∈ c.source ∧ (c x).val 0 = 0 := by
  have hx : x ∈ interior N := mem_interior_iff_mem_nhds.2 hN
  let g : interior N → EuclideanHalfSpace 1 := fun y ↦
    ((homeomorphNormalIio ε).symm (e.symm (inclusion interior_subset y)) : EuclideanHalfSpace 1)
  have hg : IsOpenEmbedding g :=
    (isOpen_normalIio ε).isOpenEmbedding_subtypeVal.comp
      ((homeomorphNormalIio ε).symm.isOpenEmbedding.comp
        (e.symm.isOpenEmbedding.comp
          (IsOpenEmbedding.inclusion interior_subset
            (isOpen_interior.preimage continuous_subtypeVal))))
  obtain ⟨c, hcs, hcg⟩ :=
    OpenPartialHomeomorph.exists_source_eq_of_isOpenEmbedding isOpen_interior hg ⟨x, hx⟩
  have hxc : x ∈ c.source := hcs ▸ hx
  have hcx : c x = g ⟨x, hx⟩ := hcg ⟨x, hx⟩
  refine ⟨c, hxc, ?_⟩
  have he : e.symm (inclusion interior_subset ⟨x, hx⟩) = ⟨0, left_mem_Ico.2 hε⟩ :=
    e.symm_apply_eq.2 (Subtype.ext hex.symm)
  rw [hcx, ← coe_homeomorphNormalIio, Homeomorph.apply_symm_apply, he]

/-- A point with a neighbourhood homeomorphic to an open subset of a one-dimensional real normed
space lies in a chart of the half-line model reading it with positive coordinate. -/
private theorem exists_openPartialHomeomorph_coord_pos (hF : Module.finrank ℝ F = 1) {x : X}
    {N : Set X} (hN : N ∈ 𝓝 x) {V : Set F} (hV : IsOpen V) (e : V ≃ₜ N) :
    ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace 1), x ∈ c.source ∧ 0 < (c x).val 0 := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  have hx : x ∈ interior N := mem_interior_iff_mem_nhds.2 hN
  let L : F ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hF, finrank_euclideanSpace_fin])
  let g : interior N → EuclideanHalfSpace 1 := fun y ↦
    interiorEmbedding 0 (L (e.symm (inclusion interior_subset y)))
  have hg : IsOpenEmbedding g :=
    (isOpenEmbedding_interiorEmbedding 0).comp (L.toHomeomorph.isOpenEmbedding.comp
      (hV.isOpenEmbedding_subtypeVal.comp (e.symm.isOpenEmbedding.comp
        (IsOpenEmbedding.inclusion interior_subset
          (isOpen_interior.preimage continuous_subtypeVal)))))
  obtain ⟨c, hcs, hcg⟩ :=
    OpenPartialHomeomorph.exists_source_eq_of_isOpenEmbedding isOpen_interior hg ⟨x, hx⟩
  have hxc : x ∈ c.source := hcs ▸ hx
  have hcx : c x = g ⟨x, hx⟩ := hcg ⟨x, hx⟩
  refine ⟨c, hxc, ?_⟩
  rw [hcx]
  exact (range_interiorEmbedding 0).subset (mem_range_self _)

/-- **Local models assemble into a one-dimensional manifold with boundary.** If each point of `B`
has a neighbourhood `N` with a homeomorphism `[0, ε) ≃ₜ N` sending `0` to it, and each other point
has a neighbourhood homeomorphic to an open subset of a one-dimensional real normed space `F`, then
`X` carries an atlas modelled on the half-line `EuclideanHalfSpace 1` whose boundary is exactly
`B`. The atlas is topological: no compatibility of its charts is claimed. -/
theorem exists_chartedSpace_euclideanHalfSpace_one_boundary_eq (hF : Module.finrank ℝ F = 1)
    (hB : ∀ x ∈ B, ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : X) = x)
    (hX : ∀ x ∉ B, ∃ N ∈ 𝓝 x, ∃ V : Set F, IsOpen V ∧ Nonempty (V ≃ₜ N)) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 1) X, (𝓡∂ 1).boundary X = B := by
  have hc (x : X) : ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace 1),
      x ∈ c.source ∧ ((c x).val 0 = 0 ↔ x ∈ B) := by
    by_cases hxB : x ∈ B
    · obtain ⟨N, hN, ε, hε, e, hex⟩ := hB x hxB
      obtain ⟨c, hxc, hcx⟩ := exists_openPartialHomeomorph_coord_eq_zero hN hε e hex
      exact ⟨c, hxc, iff_of_true hcx hxB⟩
    · obtain ⟨N, hN, V, hV, ⟨e⟩⟩ := hX x hxB
      obtain ⟨c, hxc, hcx⟩ := exists_openPartialHomeomorph_coord_pos hF hN hV e
      exact ⟨c, hxc, iff_of_false hcx.ne' hxB⟩
  choose c hxc hcB using hc
  let C : ChartedSpace (EuclideanHalfSpace 1) X :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hxc
      chart_mem_atlas := mem_range_self }
  refine ⟨C, Set.ext fun x ↦ ?_⟩
  rw [ModelWithCorners.mem_boundary_euclideanHalfSpace_one_iff (hxc x)]
  exact hcB x

/-- A homeomorphism `[0, ε) ≃ₜ N` sending `0` to `x` gives an injective path from `x` on
`[0, ε / 2]`. At each positive time `s` it is the homeomorphism, so a function strictly monotone
along the homeomorphism near the parameter `s` is strictly monotone along the path near `s`. -/
private theorem exists_path_of_homeomorph_Ico {x : X} {N : Set X} {ε : ℝ} (hε : 0 < ε)
    (e : Ico (0 : ℝ) ε ≃ₜ N) (hex : (e ⟨0, left_mem_Ico.2 hε⟩ : X) = x) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ContinuousOn γ (Icc 0 (ε / 2)) ∧ InjOn γ (Icc 0 (ε / 2)) ∧
      ∀ s ∈ Ioo 0 (ε / 2), ∃ t : Ico (0 : ℝ) ε, 0 < (t : ℝ) ∧ γ s = e t ∧
        ∀ {β : Type} [Preorder β] (f : X → β),
          StrictMonoAt (fun r ↦ f (e r)) t → StrictMonoAt (f ∘ γ) s := by
  classical
  set γ : ℝ → X := fun r ↦ if h : r ∈ Ico 0 ε then (e ⟨r, h⟩ : X) else x
  have hγ : ∀ r (h : r ∈ Ico 0 ε), γ r = e ⟨r, h⟩ := fun r h ↦ by simp only [γ, h, ↓reduceDIte]
  have hsub : Icc 0 (ε / 2) ⊆ Ico 0 ε := fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩
  refine ⟨γ, by rw [hγ 0 (left_mem_Ico.2 hε)]; exact hex, ?_, fun r hr r' hr' h ↦ ?_,
    fun s hs ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc 0 (ε / 2)).domRestrict γ =
        fun r : Icc (0 : ℝ) (ε / 2) ↦ (e ⟨r, hsub r.property⟩ : X) :=
      funext fun r ↦ hγ r (hsub r.property)
    rw [this]
    exact continuous_subtypeVal.comp (e.continuous.comp (continuous_subtypeVal.subtype_mk _))
  · rw [hγ r (hsub hr), hγ r' (hsub hr')] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · have hsI : s ∈ Ico 0 ε := ⟨hs.1.le, by linarith [hs.2]⟩
    refine ⟨⟨s, hsI⟩, hs.1, hγ s hsI, fun f hf ↦ ?_⟩
    obtain ⟨U, hU, hmono⟩ := strictMonoAt_iff.1 hf
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
    refine StrictMonoOn.strictMonoAt (s := V ∩ Ioo 0 ε) (fun r hr r' hr' hrr' ↦ ?_)
      (Filter.inter_mem hV (Ioo_mem_nhds hs.1 (by linarith [hs.2])))
    have hrI : r ∈ Ico 0 ε := Ioo_subset_Ico_self hr.2
    have hr'I : r' ∈ Ico 0 ε := Ioo_subset_Ico_self hr'.2
    simp only [comp_apply, hγ r hrI, hγ r' hr'I]
    exact hmono (hVU (mem_preimage.2 hr.1)) (hVU (mem_preimage.2 hr'.1)) (Subtype.mk_lt_mk.2 hrr')

/-- **A one-dimensional manifold is locally an open subset of `ℝ`.** If a set `S` carries the
structure of a charted space modelled on a one-dimensional real normed space `L`, every point of
`S` has a neighbourhood in `S` homeomorphic to an open subset of `ℝ`. -/
theorem exists_mem_nhdsWithin_homeomorph_of_chartedSpace {Y L : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (hL : Module.finrank ℝ L = 1) {S : Set Y}
    [ChartedSpace L S] {y : Y} (hy : y ∈ S) :
    ∃ A ∈ 𝓝[S] y, A ⊆ S ∧ ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ A) := by
  have := Module.finite_of_finrank_eq_succ hL
  let c := chartAt L (⟨y, hy⟩ : S)
  have hsrc : c.source ∈ 𝓝 (⟨y, hy⟩ : S) := c.open_source.mem_nhds (mem_chart_source L _)
  let φ : L ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by rw [hL, Module.finrank_self])
  refine ⟨Subtype.val '' c.source, ?_, ?_, φ '' c.target, φ.toHomeomorph.isOpenMap _ c.open_target,
    ⟨((φ.toHomeomorph.image c.target).symm.trans c.toHomeomorphSourceTarget.symm).trans
      (IsEmbedding.subtypeVal.homeomorphImage c.source)⟩⟩
  · have h := image_mem_map (m := (Subtype.val : S → Y)) hsrc
    rwa [map_nhds_subtypeVal] at h
  · rintro _ ⟨z, -, rfl⟩
    exact z.property

/-- **A set open in a larger set, from a local model.** If `P` is open in a set `B ⊇ P`, for
instance its closure, and a point `w` of `P` has a neighbourhood `A ⊆ P` in `P` homeomorphic to an
open subset of `ℝ`, then `w` has a neighbourhood in `B` homeomorphic to an open subset of `ℝ`. -/
theorem exists_nhds_homeomorph_of_isOpen_preimage_val_of_mem_nhdsWithin {P B : Set X}
    (hPB : P ⊆ B) (hP : IsOpen ((↑) ⁻¹' P : Set B)) {w : X} (hw : w ∈ P) {A : Set X}
    (hA : A ∈ 𝓝[P] w) (hAP : A ⊆ P) {V : Set ℝ} (hV : IsOpen V) (e : V ≃ₜ A) :
    ∃ N ∈ 𝓝 (⟨w, hPB hw⟩ : B), ∃ V' : Set ℝ, IsOpen V' ∧ Nonempty (V' ≃ₜ N) := by
  obtain ⟨O, hO, hwO, hOA⟩ := mem_nhdsWithin.1 hA
  obtain ⟨V', hV', ⟨e'⟩⟩ := exists_homeomorph_inter_of_isOpen hO hV e
  -- Near `w`, the points of `B` are those of `A ∩ O = O ∩ P`.
  set N : Set B := (↑) ⁻¹' O ∩ (↑) ⁻¹' P
  have hN : ((↑) '' N : Set X) = A ∩ O := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨x, hPB (hAP hx.1)⟩, ⟨hx.2, hAP hx.1⟩, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨hOA hx, hx.1⟩
  exact ⟨N, ((hO.preimage continuous_subtypeVal).inter hP).mem_nhds ⟨hwO, hw⟩, V', hV',
    ⟨e'.trans ((Homeomorph.setCongr hN.symm).trans
      (IsEmbedding.subtypeVal.homeomorphImage N).symm)⟩⟩

/-- **A one-dimensional set open in a larger set.** If `P` is open in a set `B ⊇ P`, for instance
its closure, and homeomorphic to a space charted on a one-dimensional space `F`, every point of `P`
has a neighbourhood in `B` homeomorphic to an open subset of `ℝ`. This is
`TauCeti.exists_nhds_homeomorph_of_isOpen_preimage_val_of_mem_nhdsWithin` with the charts of `P`
read through the homeomorphism as local models. -/
theorem exists_nhds_homeomorph_of_isOpen_preimage_val {P B : Set X} (hPB : P ⊆ B)
    (hP : IsOpen ((↑) ⁻¹' P : Set B)) (hF : Module.finrank ℝ F = 1) {S : Type*}
    [TopologicalSpace S] [ChartedSpace F S] (Φ : P ≃ₜ S) {w : X} (hw : w ∈ B)
    (hwP : w ∈ P) : ∃ N ∈ 𝓝 (⟨w, hw⟩ : B), ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  let : ChartedSpace S P := Φ.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let : ChartedSpace F P := ChartedSpace.comp F S P
  obtain ⟨A, hA, hAP, V, hV, ⟨e⟩⟩ := exists_mem_nhdsWithin_homeomorph_of_chartedSpace hF hwP
  exact exists_nhds_homeomorph_of_isOpen_preimage_val_of_mem_nhdsWithin hPB hP hwP hA hAP hV e

/-- **A one-dimensional set recorded in another space, from local models.** Let `ρ` record the
points of `S ∩ G`, for a set `S` and an open set `G`, continuously, with a left inverse `κ`
continuous on the records, and let the records be open in a set `B` containing them. If a point `y`
of `S ∩ G` has a neighbourhood `A ⊆ S` in `S` homeomorphic to an open subset of `ℝ`, then its
record has a neighbourhood in `B` homeomorphic to an open subset of `ℝ`: `ρ` carries `A ∩ G` to a
local model of the records at `ρ y`, to which
`TauCeti.exists_nhds_homeomorph_of_isOpen_preimage_val_of_mem_nhdsWithin` applies. When `S` carries
an atlas, this gives `TauCeti.exists_nhds_homeomorph_of_leftInvOn`. -/
theorem exists_nhds_homeomorph_of_leftInvOn_of_mem_nhdsWithin {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {S G : Set Y} (hG : IsOpen G) {ρ : Y → Z} {κ : Z → Y}
    (hκ : ContinuousOn κ (ρ '' (S ∩ G))) (hκρ : LeftInvOn κ ρ (S ∩ G))
    (hρ : ContinuousOn ρ (S ∩ G)) {B : Set Z} (hB : ρ '' (S ∩ G) ⊆ B)
    (hP : IsOpen ((↑) ⁻¹' (ρ '' (S ∩ G)) : Set B)) {y : Y} (hy : y ∈ S ∩ G) {A : Set Y}
    (hA : A ∈ 𝓝[S] y) (hAS : A ⊆ S) {V : Set ℝ} (hV : IsOpen V) (e : V ≃ₜ A) :
    ∃ N ∈ 𝓝 (⟨ρ y, hB ⟨y, hy, rfl⟩⟩ : B), ∃ V' : Set ℝ, IsOpen V' ∧ Nonempty (V' ≃ₜ N) := by
  have hyP : ρ y ∈ ρ '' (S ∩ G) := ⟨y, hy, rfl⟩
  have hAG : A ∩ G ⊆ S ∩ G := inter_subset_inter_left G hAS
  -- The records of `A ∩ G` form a neighbourhood of `ρ y` in the records, since `κ` is continuous.
  have hκy : Tendsto κ (𝓝[ρ '' (S ∩ G)] (ρ y)) (𝓝[S ∩ G] y) := by
    simpa only [hκρ hy] using (hκ _ hyP).tendsto_nhdsWithin (t := S ∩ G) (by
      rintro _ ⟨z, hz, rfl⟩
      rwa [hκρ hz])
  have hmem : ρ '' (A ∩ G) ∈ 𝓝[ρ '' (S ∩ G)] (ρ y) := by
    filter_upwards [hκy (inter_mem (nhdsWithin_mono _ inter_subset_left hA)
      (mem_nhdsWithin_of_mem_nhds (hG.mem_nhds hy.2))), self_mem_nhdsWithin]
    rintro _ hz ⟨z, hzSG, rfl⟩
    rw [mem_preimage, hκρ hzSG] at hz
    exact mem_image_of_mem ρ hz
  obtain ⟨V', hV', ⟨e'⟩⟩ := exists_homeomorph_inter_of_isOpen hG hV e
  refine exists_nhds_homeomorph_of_isOpen_preimage_val_of_mem_nhdsWithin hB hP hyP hmem
    (image_mono hAG) hV' (e'.trans ?_)
  -- `ρ` restricts to a homeomorphism from `A ∩ G` onto its records, with inverse `κ`.
  have hκA (z : ρ '' (A ∩ G)) : κ z ∈ A ∩ G := by
    obtain ⟨x, hx, hxz⟩ := z.property
    rw [← hxz, hκρ (hAG hx)]
    exact hx
  exact
    { toFun x := ⟨ρ x, mem_image_of_mem ρ x.property⟩
      invFun z := ⟨κ z, hκA z⟩
      left_inv x := Subtype.ext (hκρ (hAG x.property))
      right_inv := by
        rintro ⟨_, x, hx, rfl⟩
        exact Subtype.ext (congrArg ρ (hκρ (hAG hx)))
      continuous_toFun :=
        ((hρ.mono hAG).comp_continuous continuous_subtypeVal fun x ↦ x.property).subtype_mk _
      continuous_invFun := ((hκ.mono (image_mono hAG)).comp_continuous continuous_subtypeVal
        fun z ↦ z.property).subtype_mk hκA }

/-- **A one-dimensional set recorded in another space.** Let `S` be a set in a space `Y`, charted
on a one-dimensional space `F`, and record its points by a map `ρ : Y → X` continuous on `S`, with a
left inverse `π` on `S` that is continuous on the records `ρ '' S`. If the records are open in a set
`B` containing them, for instance their closure, every record has a neighbourhood in `B`
homeomorphic to an open subset of `ℝ`. This is
`TauCeti.exists_nhds_homeomorph_of_leftInvOn_of_mem_nhdsWithin` for `G = univ`, with the charts of
`S` as local models. -/
theorem exists_nhds_homeomorph_of_leftInvOn {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    [ChartedSpace F S] (hF : Module.finrank ℝ F = 1) {ρ : Y → X} {π : X → Y}
    (hρ : ContinuousOn ρ S) (hπ : ContinuousOn π (ρ '' S)) (hπρ : LeftInvOn π ρ S) {B : Set X}
    (hB : ρ '' S ⊆ B) (hP : IsOpen ((↑) ⁻¹' (ρ '' S) : Set B)) {w : X} (hw : w ∈ B)
    (hwP : w ∈ ρ '' S) :
    ∃ N ∈ 𝓝 (⟨w, hw⟩ : B), ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  obtain ⟨y, hy, rfl⟩ := hwP
  obtain ⟨A, hA, hAS, V, hV, ⟨e⟩⟩ := exists_mem_nhdsWithin_homeomorph_of_chartedSpace hF hy
  rw [← inter_univ S] at hρ hπ hπρ hB hP hy
  exact exists_nhds_homeomorph_of_leftInvOn_of_mem_nhdsWithin isOpen_univ hπ hπρ hρ hB hP hy hA hAS
    hV e

variable [CompactSpace X]

/-- **A compact space locally modelled on the half-line has finitely many endpoints.** Let `X` be
compact, and let `B` be a set of points of `X` such that

* each `x ∈ B` has a neighbourhood `N` with a homeomorphism `[0, ε) ≃ₜ N` sending `0` to `x`, and
* each `x ∉ B` has a neighbourhood homeomorphic to an open subset of a one-dimensional real
  normed space `F`.

Then `B` is finite. -/
theorem finite_of_forall_exists_homeomorph_Ico (hF : Module.finrank ℝ F = 1)
    (hB : ∀ x ∈ B, ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : X) = x)
    (hX : ∀ x ∉ B, ∃ N ∈ 𝓝 x, ∃ V : Set F, IsOpen V ∧ Nonempty (V ≃ₜ N)) :
    B.Finite := by
  obtain ⟨C, hC⟩ := exists_chartedSpace_euclideanHalfSpace_one_boundary_eq hF hB hX
  exact hC ▸ ModelWithCorners.finite_boundary_euclideanHalfSpace_one

/-- **A compact Hausdorff space locally modelled on the half-line has an even number of
endpoints.** Let `X` be compact and Hausdorff, and let `B` be a set of points of `X` such that

* each `x ∈ B` has a neighbourhood `N` with a homeomorphism `[0, ε) ≃ₜ N` sending `0` to `x`, and
* each `x ∉ B` has a neighbourhood homeomorphic to an open subset of a one-dimensional real
  normed space `F`.

Then `B` has an even number of elements; it is finite by
`TauCeti.finite_of_forall_exists_homeomorph_Ico`. This is
`TauCeti.ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one` for a space described by
local homeomorphisms rather than by an atlas. Local gluing describes a neighbourhood of a broken
trajectory in this way (compare `TauCeti.exists_homeomorph_closure_splitGluingPairs`), so for a
compactified space of index-two trajectories `B` is the set of broken trajectories. -/
theorem even_ncard_of_forall_exists_homeomorph_Ico [T2Space X] (hF : Module.finrank ℝ F = 1)
    (hB : ∀ x ∈ B, ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : X) = x)
    (hX : ∀ x ∉ B, ∃ N ∈ 𝓝 x, ∃ V : Set F, IsOpen V ∧ Nonempty (V ≃ₜ N)) :
    Even B.ncard := by
  obtain ⟨C, hC⟩ := exists_chartedSpace_euclideanHalfSpace_one_boundary_eq hF hB hX
  exact hC ▸ ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one

/-- **The endpoints of a compact Hausdorff space locally modelled on the half-line are collared.**
Let `X` be compact and Hausdorff, and let `B` be a set of points of `X` such that

* each `x ∈ B` has a neighbourhood `N` with a homeomorphism `[0, ε) ≃ₜ N` sending `0` to `x`, and
* each `x ∉ B` has a neighbourhood homeomorphic to an open subset of a one-dimensional real
  normed space `F`.

Then the inclusion of `B` has a collar: an open embedding `B × [0, 1) → X` which is the inclusion
at depth `0`. The local models make `X` a compact space modelled on the half-line whose boundary is
`B` (`TauCeti.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq`), and the boundary of a
compact manifold is collared (`TauCeti.isCollared_subtypeVal_boundary_of_compactSpace`). -/
theorem isCollared_of_forall_exists_homeomorph_Ico [T2Space X] (hF : Module.finrank ℝ F = 1)
    (hB : ∀ x ∈ B, ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : X) = x)
    (hX : ∀ x ∉ B, ∃ N ∈ 𝓝 x, ∃ V : Set F, IsOpen V ∧ Nonempty (V ≃ₜ N)) :
    IsCollared ((↑) : B → X) := by
  obtain ⟨C, hC⟩ := exists_chartedSpace_euclideanHalfSpace_one_boundary_eq hF hB hX
  -- Install the charted structure `C`, so that the boundary `(𝓡∂ 1).boundary` below elaborates.
  let _ := C
  have hcol : IsCollared ((↑) : (𝓡∂ 1).boundary X → X) :=
    isCollared_subtypeVal_boundary_of_compactSpace (n := 0)
  exact hC ▸ hcol

/-- **A compact oriented space locally modelled on the half-line has as many outward as inward
endpoints.** Let `X` be compact and Hausdorff, oriented away from two sets `Bₒ` and `Bᵢ` by a set
`𝒪` of charts to `ℝ`: they cover the points outside `Bₒ ∪ Bᵢ`, and any two of them have a
transition map increasing near every common point. Suppose that

* each `x ∈ Bₒ` has a neighbourhood `N` with a homeomorphism `e : [0, ε) ≃ₜ N` sending `0` to
  `x`, along which the charts of `𝒪` decrease: the orientation points outward at `x`;
* each `x ∈ Bᵢ` has such a neighbourhood and homeomorphism, along which the charts of `𝒪`
  increase: the orientation points inward at `x`.

Then `Bₒ` and `Bᵢ` have the same number of elements; they are finite by
`TauCeti.finite_of_forall_exists_homeomorph_Ico`. With the outward-first convention this says
that the signed count of the endpoints vanishes. It is
`TauCeti.ModelWithCorners.ncard_eq_ncard_boundary_euclideanHalfSpace_one` for a space described
by local homeomorphisms rather than by an atlas, and refines
`TauCeti.even_ncard_of_forall_exists_homeomorph_Ico`. -/
theorem ncard_eq_ncard_of_forall_exists_homeomorph_Ico [T2Space X]
    {𝒪 : Set (OpenPartialHomeomorph X ℝ)} {Bₒ Bᵢ : Set X}
    (hcover : ∀ x, x ∉ Bₒ → x ∉ Bᵢ → ∃ c ∈ 𝒪, x ∈ c.source)
    (hcompat : ∀ c ∈ 𝒪, ∀ c' ∈ 𝒪, ∀ x ∈ c.source ∩ c'.source, StrictMonoAt (c' ∘ c.symm) (c x))
    (hBₒ : ∀ x ∈ Bₒ, ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : X) = x ∧ ∀ t : Ico (0 : ℝ) ε, 0 < (t : ℝ) → ∀ c ∈ 𝒪,
        (e t : X) ∈ c.source → StrictAntiAt (fun s ↦ c (e s)) t)
    (hBᵢ : ∀ x ∈ Bᵢ, ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : X) = x ∧ ∀ t : Ico (0 : ℝ) ε, 0 < (t : ℝ) → ∀ c ∈ 𝒪,
        (e t : X) ∈ c.source → StrictMonoAt (fun s ↦ c (e s)) t) :
    Bₒ.ncard = Bᵢ.ncard := by
  have hmodel : ∀ x ∈ Bₒ ∪ Bᵢ, ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : X) = x := by
    rintro x (hx | hx)
    · obtain ⟨N, hN, ε, hε, e, hex, -⟩ := hBₒ x hx
      exact ⟨N, hN, ε, hε, e, hex⟩
    · obtain ⟨N, hN, ε, hε, e, hex, -⟩ := hBᵢ x hx
      exact ⟨N, hN, ε, hε, e, hex⟩
  obtain ⟨C, hC⟩ := exists_chartedSpace_euclideanHalfSpace_one_boundary_eq (F := ℝ)
    (Module.finrank_self ℝ) hmodel fun x hx ↦ by
      obtain ⟨c, -, hxc⟩ := hcover x (fun h ↦ hx (Or.inl h)) fun h ↦ hx (Or.inr h)
      exact ⟨c.source, c.open_source.mem_nhds hxc, c.target, c.open_target,
        ⟨c.toHomeomorphSourceTarget.symm⟩⟩
  refine ModelWithCorners.ncard_eq_ncard_boundary_euclideanHalfSpace_one (fun x hx ↦ ?_) hcompat
    hC (fun b hb ↦ ?_) fun b hb ↦ ?_
  · rw [hC] at hx
    exact hcover x (fun h ↦ hx (Or.inl h)) fun h ↦ hx (Or.inr h)
  · obtain ⟨N, -, ε, hε, e, hex, he⟩ := hBₒ b hb
    obtain ⟨γ, hγ0, hγc, hγi, hγe⟩ := exists_path_of_homeomorph_Ico hε e hex
    refine ⟨γ, ε / 2, half_pos hε, hγ0, hγc, hγi, fun s hs c hc hsc ↦ ?_⟩
    obtain ⟨t, ht0, hγt, hcomp⟩ := hγe s hs
    exact strictMonoAt_toDual_comp_iff.1 <| hcomp (OrderDual.toDual ∘ c)
      (strictMonoAt_toDual_comp_iff.2 (he t ht0 c hc (hγt ▸ hsc)))
  · obtain ⟨N, -, ε, hε, e, hex, he⟩ := hBᵢ b hb
    obtain ⟨γ, hγ0, hγc, hγi, hγe⟩ := exists_path_of_homeomorph_Ico hε e hex
    refine ⟨γ, ε / 2, half_pos hε, hγ0, hγc, hγi, fun s hs c hc hsc ↦ ?_⟩
    obtain ⟨t, ht0, hγt, hcomp⟩ := hγe s hs
    exact hcomp c (he t ht0 c hc (hγt ▸ hsc))

/-- **Restricting a half-open local model to a neighbourhood.** A half-open chart at `a` among the
points of `R` restricts to one among the points of `R ∩ U`, for any neighbourhood `U` of `a`. -/
theorem exists_homeomorph_Ico_inter {Y : Type*} [TopologicalSpace Y] {R N U : Set Y}
    {a : Y} {δ : ℝ} (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N)
    (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = a) (hNR : N ⊆ R) (hN : N ∈ 𝓝[R] a) (hU : U ∈ 𝓝 a) :
    ∃ (N' : Set Y) (δ' : ℝ) (hδ' : 0 < δ') (e' : Ico (0 : ℝ) δ' ≃ₜ N'),
      (e' ⟨0, left_mem_Ico.2 hδ'⟩ : Y) = a ∧ N' ⊆ R ∩ U ∧ N' ∈ 𝓝[R ∩ U] a := by
  set g : Ico (0 : ℝ) δ → Y := fun s ↦ e s
  have hg : Continuous g := continuous_subtypeVal.comp e.continuous
  -- On a shorter interval `[0, δ')`, the arc stays in `U`.
  obtain ⟨ε, hε, hεU⟩ := exists_pos_forall_lt_mem hδ hg (he.symm ▸ hU)
  set δ' := min ε δ
  have hδ' : 0 < δ' := lt_min hε hδ
  let incl : Ico (0 : ℝ) δ' → Ico (0 : ℝ) δ := inclusion (Ico_subset_Ico_right (min_le_right _ _))
  have hF : IsEmbedding (g ∘ incl) :=
    (IsEmbedding.subtypeVal.comp e.isEmbedding).comp (IsEmbedding.inclusion _)
  -- The image of `[0, δ')` is open in `N`, so it is a neighbourhood of `a` in `R`.
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
    (e.isOpenMap {s | (s : ℝ) < δ'} (isOpen_lt continuous_subtypeVal continuous_const))
  have haO : a ∈ O := by
    have : e ⟨0, left_mem_Ico.2 hδ⟩ ∈ e '' {s | (s : ℝ) < δ'} := mem_image_of_mem _ hδ'
    rw [← hOe, mem_preimage, he] at this
    exact this
  refine ⟨range (g ∘ incl), δ', hδ', hF.toHomeomorph, he, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨hNR (e _).property, hεU _ (s.property.2.trans_le (min_le_left _ _))⟩
  · refine mem_of_superset (nhdsWithin_mono _ inter_subset_left
      (inter_mem hN (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds haO)))) ?_
    rintro v ⟨hvN, hvO⟩
    have hv : (⟨v, hvN⟩ : N) ∈ e '' {s | (s : ℝ) < δ'} := by
      rw [← hOe]
      exact hvO
    obtain ⟨s, hs, hsv⟩ := hv
    exact ⟨⟨s, s.property.1, hs⟩, congrArg Subtype.val hsv⟩

/-- **Transporting a half-open local model into a closure.** Let `P` be a set in a space `Z`, and
`a` a point of a set `R` in a space `Y` with a neighbourhood `N` in `R` homeomorphic to `[0, δ)`,
by a homeomorphism sending `0` to `a`. Suppose that maps `ι : Y → Z` and `π : Z → Y`, with `ι`
continuous on `R` and `π` continuous, identify `R` near `a` with the closure of `P` near
`b = ι a`:

* `π ∘ ι` is the identity on `R`;
* `ι` sends the points of `R` near `a`, other than `a`, into `P`;
* near `b`, every point `q` of the closure of `P` is `ι (π q)` with `π q ∈ R`.

Then `b` lies in the closure of `P`, and has a neighbourhood there homeomorphic to `[0, δ')`, by a
homeomorphism sending `0` to `b`. This transports the half-open charts of compactified moduli
spaces between two ways of recording their points. -/
theorem exists_homeomorph_Ico_closure_of_homeomorph_Ico {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {P : Set Z} {R N : Set Y} {a : Y} {b : Z} (π : Z → Y) (ι : Y → Z)
    (hπ : Continuous π) (hι : ContinuousOn ι R) (hπι : ∀ v ∈ R, π (ι v) = v) (hιa : ι a = b)
    (hP : ∀ᶠ v in 𝓝[R \ {a}] a, ι v ∈ P)
    (hcov : ∀ᶠ q in 𝓝[closure P] b, π q ∈ R ∧ ι (π q) = q)
    {δ : ℝ} (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N) (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = a)
    (hNR : N ⊆ R) (hN : N ∈ 𝓝[R] a) :
    ∃ hb : b ∈ closure P, ∃ N' ∈ 𝓝 (⟨b, hb⟩ : closure P), ∃ (δ' : ℝ) (hδ' : 0 < δ')
      (e' : Ico (0 : ℝ) δ' ≃ₜ N'), (e' ⟨0, left_mem_Ico.2 hδ'⟩ : closure P) = ⟨b, hb⟩ := by
  obtain ⟨U, hU, hUP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hP
  have haR : a ∈ R := he ▸ hNR (e _).property
  -- Restrict the chart to `U`, so that `ι` sends it into `P` but at `0`.
  obtain ⟨N₁, δ₁, hδ₁, e₁, he₁, hN₁R, hN₁⟩ := exists_homeomorph_Ico_inter hδ e he hNR hN hU
  set g : Ico (0 : ℝ) δ₁ → Y := fun s ↦ e₁ s
  have hg : Continuous g := continuous_subtypeVal.comp e₁.continuous
  have hgR (s : Ico (0 : ℝ) δ₁) : g s ∈ R := (hN₁R (e₁ s).property).1
  have hP' (s : Ico (0 : ℝ) δ₁) (hs : (s : ℝ) ≠ 0) : ι (g s) ∈ P :=
    hUP ⟨(hN₁R (e₁ s).property).2, hgR s, fun h ↦
      hs (congrArg Subtype.val (e₁.injective (Subtype.ext (h.trans he₁.symm))))⟩
  have hG₀ : Continuous fun s ↦ ι (g s) := hι.comp_continuous hg hgR
  have h0 : ι (g ⟨0, left_mem_Ico.2 hδ₁⟩) = b := (congrArg ι he₁).trans hιa
  have hb : b ∈ closure P := h0 ▸ mem_closure_of_forall_ne_zero hδ₁ hG₀ hP'
  have hmem (s : Ico (0 : ℝ) δ₁) : ι (g s) ∈ closure P := by
    by_cases hs : (s : ℝ) = 0
    · rw [show s = ⟨0, left_mem_Ico.2 hδ₁⟩ from Subtype.ext hs, h0]
      exact hb
    · exact subset_closure (hP' s hs)
  let G : Ico (0 : ℝ) δ₁ → closure P := fun s ↦ ⟨ι (g s), hmem s⟩
  have hG : IsEmbedding G := by
    refine IsEmbedding.of_comp (hG₀.subtype_mk _) (hπ.comp continuous_subtypeVal) ?_
    have : (π ∘ Subtype.val) ∘ G = g := funext fun s ↦ hπι _ (hgR _)
    rw [this]
    exact IsEmbedding.subtypeVal.comp e₁.isEmbedding
  -- Near `b`, the closure of `P` is the image under `ι` of `N₁`, a neighbourhood of `a` in `R ∩ U`.
  have hπb : Tendsto π (𝓝[closure P] b) (𝓝 a) :=
    (hιa ▸ hπι a haR) ▸ (hπ.tendsto b).mono_left nhdsWithin_le_nhds
  have hπt : Tendsto π (𝓝[closure P] b) (𝓝[R ∩ U] a) := tendsto_nhdsWithin_iff.2
    ⟨hπb, (hcov.and (hπb hU)).mono fun _ hq ↦ ⟨hq.1.1, hq.2⟩⟩
  have hrange : range G ∈ 𝓝 (⟨b, hb⟩ : closure P) := by
    rw [mem_nhds_subtype_iff_nhdsWithin]
    filter_upwards [hπt hN₁, hcov] with q hq hq'
    obtain ⟨s, hs⟩ := e₁.surjective ⟨π q, hq⟩
    refine ⟨G s, mem_range_self _, ?_⟩
    simp only [G, g]
    rw [hs, hq'.2]
  -- The homeomorphism onto the range is `G` itself, which sends `0` to `ι a = b`.
  exact ⟨hb, range G, hrange, δ₁, hδ₁, hG.toHomeomorph, Subtype.ext h0⟩

/-- **Transporting a half-open local model along a projection.** Let `a` be a point of a set `R`
in a space `Y` with a neighbourhood `N` in `R` homeomorphic to `[0, δ)`, by a homeomorphism sending
`0` to `a`. Suppose that a map `π : Y → W`, continuous on `R`, sends `R` into a set `S`, that a map
`ι : W → Y`, continuous on `S`, undoes `π` on `R` and is undone by `π` on `S`, and that `ι` sends
the points of `S` near `π a` into `R`. Then `π a` has a neighbourhood in `S` homeomorphic to
`[0, δ)`, by a homeomorphism sending `0` to `π a`. This forgets a component of the records of a
compactified space which the other components determine. -/
theorem exists_homeomorph_Ico_image_of_homeomorph_Ico {Y W : Type*} [TopologicalSpace Y]
    [TopologicalSpace W] {R N : Set Y} {S : Set W} {a : Y} (π : Y → W) (ι : W → Y)
    (hπ : ContinuousOn π R) (hι : ContinuousOn ι S) (hR : ∀ w ∈ R, π w ∈ S ∧ ι (π w) = w)
    (hπι : ∀ v ∈ S, π (ι v) = v) (hS : ∀ᶠ v in 𝓝[S] π a, ι v ∈ R) {δ : ℝ} (hδ : 0 < δ)
    (e : Ico (0 : ℝ) δ ≃ₜ N) (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = a) (hNR : N ⊆ R)
    (hN : N ∈ 𝓝[R] a) :
    ∃ (N' : Set W) (e' : Ico (0 : ℝ) δ ≃ₜ N'), (e' ⟨0, left_mem_Ico.2 hδ⟩ : W) = π a ∧
      N' ⊆ S ∧ N' ∈ 𝓝[S] (π a) := by
  have ha : a ∈ R := he ▸ hNR (e _).property
  have hNS : π '' N ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hR w (hNR hw)).1
  -- On `N`, `π` is a homeomorphism onto its image, with inverse `ι`.
  have hιN (v : π '' N) : ι v ∈ N := by
    obtain ⟨w, hw, hwv⟩ := v.property
    rw [← hwv, (hR w (hNR hw)).2]
    exact hw
  let g : N ≃ₜ π '' N :=
    { toFun w := ⟨π w, mem_image_of_mem π w.property⟩
      invFun v := ⟨ι v, hιN v⟩
      left_inv w := Subtype.ext (hR w (hNR w.property)).2
      right_inv v := Subtype.ext (hπι v (hNS v.property))
      continuous_toFun := (hπ.comp_continuous continuous_subtypeVal
        fun w ↦ hNR w.property).subtype_mk fun w ↦ mem_image_of_mem π w.property
      continuous_invFun := (hι.comp_continuous continuous_subtypeVal
        fun v ↦ hNS v.property).subtype_mk hιN }
  refine ⟨π '' N, e.trans g, congrArg π he, hNS, ?_⟩
  -- A point `v` of `S` near `π a` is `π` of the point `ι v` of `R` near `a`, which lies in `N`.
  obtain ⟨U, hU, haU, hUN⟩ := mem_nhdsWithin.1 hN
  have hιU : ι ⁻¹' U ∈ 𝓝[S] (π a) :=
    (hι _ (hR a ha).1).preimage_mem_nhdsWithin (by rw [(hR a ha).2]; exact hU.mem_nhds haU)
  filter_upwards [hS, hιU, self_mem_nhdsWithin] with v hvR hvU hvS
  exact ⟨ι v, hUN ⟨hvU, hvR⟩, hπι v hvS⟩

/-- **Transporting a half-open chart along local inverses.** Let `a ∉ T` be a point of `Y` with a
half-open chart among the points of `insert a T`, and `b ∉ P` a point of `Z`. Let `κ : Y → Z` and
`ρ : Z → Y` be continuous on `T` and on `P`, with `κ` sending `T` into `P`, and inverse to each
other near `a` and `b`: `ρ ∘ κ` is the identity on `T` near `a`, and the points of `P` near `b` are
`κ (ρ q)` with `ρ q ∈ T`. If `κ` tends to `b` at `a` and `ρ` tends to `a` at `b`, and near `b` the
closure of `P` adds no point other than `b` to `P`, then `b` lies in the closure of `P` and has a
half-open chart there. -/
theorem exists_homeomorph_Ico_closure_of_tendsto {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T1Space Y] [T1Space Z] {T : Set Y} {P : Set Z} {a : Y} {b : Z}
    (κ : Y → Z) (ρ : Z → Y) {U : Set Y} (hU : U ∈ 𝓝 a) (haT : a ∉ T) (hbP : b ∉ P)
    (hκ : ContinuousOn κ T) (hκT : MapsTo κ T P) (hκa : Tendsto κ (𝓝[T] a) (𝓝 b))
    (hρ : ContinuousOn ρ P) (hρa : Tendsto ρ (𝓝[P] b) (𝓝 a))
    (hρκ : ∀ v ∈ T ∩ U, ρ (κ v) = v) (hcov : ∀ᶠ q in 𝓝[P] b, ρ q ∈ T ∧ κ (ρ q) = q)
    (hcl : ∀ᶠ q in 𝓝[closure P] b, q = b ∨ q ∈ P) {N : Set Y} {δ : ℝ} (hδ : 0 < δ)
    (e : Ico (0 : ℝ) δ ≃ₜ N) (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = a) (hNR : N ⊆ insert a T)
    (hN : N ∈ 𝓝[insert a T] a) :
    ∃ hb : b ∈ closure P, ∃ N' ∈ 𝓝 (⟨b, hb⟩ : closure P), ∃ (δ' : ℝ) (hδ' : 0 < δ')
      (e' : Ico (0 : ℝ) δ' ≃ₜ N'), (e' ⟨0, left_mem_Ico.2 hδ'⟩ : closure P) = ⟨b, hb⟩ := by
  classical
  -- Extend `κ` by `b` at `a`, and `ρ` by `a` at `b`.
  set κ' := update κ a b
  set ρ' := update ρ b a
  have hκ'T {v : Y} (hv : v ∈ T) : κ' v = κ v := update_of_ne (ne_of_mem_of_not_mem hv haT) _ _
  have hρ'P {q : Z} (hq : q ∈ P) : ρ' q = ρ q := update_of_ne (ne_of_mem_of_not_mem hq hbP) _ _
  have hκ'a : κ' a = b := update_self _ _ _
  have hρ'κ' (v : Y) (hv : v ∈ insert a T ∩ U) : ρ' (κ' v) = v := by
    obtain ⟨rfl | hv, hvU⟩ := hv
    · rw [hκ'a]
      exact update_self _ _ _
    · rw [hκ'T hv, hρ'P (hκT hv), hρκ v ⟨hv, hvU⟩]
  have hκ'R : κ' '' (insert a T ∩ U) ⊆ insert b P := by
    rintro _ ⟨v, ⟨rfl | hv, -⟩, rfl⟩
    exacts [Or.inl hκ'a, Or.inr ((hκ'T hv).symm ▸ hκT hv)]
  -- Both extensions are continuous where needed.
  have hκ' : ContinuousOn κ' (insert a T ∩ U) :=
    (continuousOn_update_iff.2 ⟨by rwa [insert_sdiff_self_of_notMem haT],
      fun _ ↦ by rwa [insert_sdiff_self_of_notMem haT]⟩).mono inter_subset_left
  have hρ' : ContinuousOn ρ' (κ' '' (insert a T ∩ U)) :=
    (continuousOn_update_iff.2 ⟨by rwa [insert_sdiff_self_of_notMem hbP],
      fun _ ↦ by rwa [insert_sdiff_self_of_notMem hbP]⟩).mono hκ'R
  -- Restrict the chart to `U`, carry it to the images under `κ'`, and these to the closure.
  obtain ⟨N₁, δ₁, hδ₁, e₁, he₁, hN₁R, hN₁⟩ := exists_homeomorph_Ico_inter hδ e he hNR hN hU
  obtain ⟨N₂, e₂, he₂, hN₂R, hN₂⟩ := exists_homeomorph_Ico_image_of_homeomorph_Ico κ' ρ' hκ' hρ'
    (fun v hv ↦ ⟨mem_image_of_mem _ hv, hρ'κ' v hv⟩)
    (by rintro _ ⟨v, hv, rfl⟩; rw [hρ'κ' v hv])
    (eventually_nhdsWithin_of_forall (by rintro _ ⟨v, hv, rfl⟩; rwa [hρ'κ' v hv]))
    hδ₁ e₁ he₁ hN₁R hN₁
  rw [hκ'a] at he₂ hN₂
  refine exists_homeomorph_Ico_closure_of_homeomorph_Ico id id continuous_id continuousOn_id
    (fun _ _ ↦ rfl) rfl (eventually_nhdsWithin_of_forall fun q hq ↦ ?_) ?_ hδ₁ e₂ he₂ hN₂R hN₂
  · rcases hκ'R hq.1 with h | h
    exacts [(hq.2 h).elim, h]
  · -- Near `b`, the closure of `P` adds no point other than `b`, and the points of `P` are the
    -- images of points of `T` near `a`.
    have hev : ∀ᶠ q in 𝓝[insert b P] b, q ∈ κ' '' (insert a T ∩ U) := by
      rw [nhdsWithin_insert, eventually_sup, eventually_pure]
      refine ⟨⟨a, ⟨mem_insert _ _, mem_of_mem_nhds hU⟩, hκ'a⟩, ?_⟩
      filter_upwards [hcov, hρa hU] with q hq hqU
      exact ⟨ρ q, ⟨Or.inr hq.1, hqU⟩, (hκ'T hq.1).trans hq.2⟩
    filter_upwards [nhdsWithin_le_of_mem hcl hev] with q hq
    exact ⟨hq, rfl⟩

/-- **A half-open chart from a line in a chart.** Let `q` be a chart around `z` and `φ` a linear
form with `φ w = 1`. If for `|t| < ε` the line `q z + t • w` stays in the target of `q`, with its
preimage in `P` exactly for `t ≥ 0`, and `q` reads the points of `P` in its source on this line,
then `z` has a neighbourhood in `P` homeomorphic to `[0, ε)`, with `z` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_line {Y : Type*} [TopologicalSpace Y] {P : Set Y} {z : Y}
    {q : OpenPartialHomeomorph Y F} (hzq : z ∈ q.source) {w : F} {φ : F →L[ℝ] ℝ} (hφ : φ w = 1)
    {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ t ∈ Ioo (-ε) ε, q z + t • w ∈ q.target ∧ (q.symm (q z + t • w) ∈ P ↔ 0 ≤ t))
    (hP : ∀ y ∈ P, y ∈ q.source → ∃ t : ℝ, q y = q z + t • w) :
    ∃ (N : Set Y) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = z ∧ N ⊆ P ∧ N ∈ 𝓝[P] z := by
  have hw : w ≠ 0 := fun h0 ↦ by simp [h0] at hφ
  have hIJ (t : ℝ) (ht : t ∈ Ico 0 ε) : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], ht.2⟩
  set c : ℝ → Y := fun t ↦ q.symm (q z + t • w)
  have hφc (t : ℝ) (ht' : t ∈ Ioo (-ε) ε) : φ (q (c t) - q z) = t := by
    simp [c, q.right_inv (ht t ht').1, hφ]
  have hinv (y : c '' Ico 0 ε) : φ (q y - q z) ∈ Ico 0 ε := by
    obtain ⟨s, hs, hsy⟩ := y.property
    rw [← hsy, hφc s (hIJ s hs)]
    exact hs
  have hcs (y : c '' Ico 0 ε) : (y : Y) ∈ q.source := by
    obtain ⟨s, hs, hsy⟩ := y.property
    rw [← hsy]
    exact q.map_target (ht s (hIJ s hs)).1
  let e : Ico (0 : ℝ) ε ≃ₜ c '' Ico 0 ε :=
    { toFun s := ⟨c s, mem_image_of_mem c s.property⟩
      invFun y := ⟨φ (q y - q z), hinv y⟩
      left_inv s := Subtype.ext (hφc s (hIJ s s.property))
      right_inv y := Subtype.ext (by
        obtain ⟨s, hs, hsy⟩ := y.property
        simp only [← hsy, hφc s (hIJ s hs)])
      continuous_toFun := (q.continuousOn_symm.comp_continuous (by fun_prop)
        fun s : Ico (0 : ℝ) ε ↦ (ht s (hIJ s s.property)).1).subtype_mk
          fun s : Ico (0 : ℝ) ε ↦ mem_image_of_mem c s.property
      continuous_invFun := (φ.continuous.comp ((q.continuousOn.comp_continuous
        continuous_subtypeVal hcs).sub continuous_const)).subtype_mk hinv }
  refine ⟨c '' Ico 0 ε, ε, hε, e, by simp [e, c, q.left_inv hzq], ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact (ht s (hIJ s hs)).2.2 hs.1
  -- Near `z`, a point of `P` is read by `q` on the line, at a parameter in `[0, ε)`.
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨q.source ∩ q ⁻¹' Metric.ball (q z) (ε * ‖w‖),
    Filter.inter_mem (q.open_source.mem_nhds hzq) (q.continuousAt hzq
      (Metric.ball_mem_nhds _ (mul_pos hε (norm_pos_iff.2 hw)))), ?_⟩
  rintro y ⟨⟨hys, hyb⟩, hyP⟩
  obtain ⟨t, hqy⟩ := hP y hyP hys
  have htε : t ∈ Ioo (-ε) ε := by
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm, hqy, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs] at hyb
    exact abs_lt.1 ((mul_lt_mul_iff_left₀ (norm_pos_iff.2 hw)).1 hyb)
  have hyc : c t = y := by simp only [c, ← hqy, q.left_inv hys]
  refine ⟨t, ⟨(ht t htε).2.1 ?_, htε.2⟩, hyc⟩
  rw [← hyc] at hyP
  simpa only [c] using hyP

/-- **A half-open local model of a set, in the closure of its records.** Let `ρ : Y → Z` record
the points of a set `Q`, continuously on `Q`, with a continuous map `κ` left inverse to it on `Q`,
and suppose that the closure of the records adds only finitely many points to them. If a point
`y₀` has a neighbourhood `N` in `Q` homeomorphic to `[0, δ)`, by a homeomorphism sending `0` to
`y₀`, then its record has a neighbourhood in the closure of the records homeomorphic to some
`[0, δ')`, by a homeomorphism sending `0` to it. This is
`TauCeti.exists_homeomorph_Ico_closure_of_homeomorph_Ico` for `ι = ρ` and `R = Q`. -/
theorem exists_homeomorph_Ico_closure_image_of_homeomorph_Ico {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T1Space Z] {Q N : Set Y} {ρ : Y → Z} {κ : Z → Y} (hκ : Continuous κ)
    (hκρ : LeftInvOn κ ρ Q) (hρ : ContinuousOn ρ Q)
    (hfin : (closure (ρ '' Q) \ ρ '' Q).Finite) {y₀ : Y} {δ : ℝ} (hδ : 0 < δ)
    (e : Ico (0 : ℝ) δ ≃ₜ N) (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = y₀) (hNQ : N ⊆ Q)
    (hN : N ∈ 𝓝[Q] y₀) :
    ∃ hb : ρ y₀ ∈ closure (ρ '' Q), ∃ N' ∈ 𝓝 (⟨ρ y₀, hb⟩ : closure (ρ '' Q)),
      ∃ (δ' : ℝ) (hδ' : 0 < δ') (e' : Ico (0 : ℝ) δ' ≃ₜ N'),
        (e' ⟨0, left_mem_Ico.2 hδ'⟩ : closure (ρ '' Q)) = ⟨ρ y₀, hb⟩ := by
  have hy₀ : y₀ ∈ Q := he ▸ hNQ (e _).property
  refine exists_homeomorph_Ico_closure_of_homeomorph_Ico κ ρ hκ hρ (fun _ hv ↦ hκρ hv) rfl
    (eventually_nhdsWithin_of_forall fun v hv ↦ mem_image_of_mem ρ hv.1) ?_ hδ e he hNQ hN
  -- Near `ρ y₀`, the closure adds no point other than `ρ y₀`, which lies among the records.
  filter_upwards [nhdsWithin_closure_le_nhdsWithin_insert hfin (ρ y₀) self_mem_nhdsWithin] with
    u hu
  rcases hu with rfl | ⟨y, hy, rfl⟩
  · exact ⟨by rw [hκρ hy₀]; exact hy₀, by rw [hκρ hy₀]⟩
  · exact ⟨by rw [hκρ hy]; exact hy, by rw [hκρ hy]⟩

/-- **A half-open local model of pairs, in the closure of records.** Let `ρ : Y → Z` record the
points of a set `Q`, adding finitely many limits, and let `a` be a point of a set `R` of pairs
`(w, y)` with a neighbourhood `N` in `R` homeomorphic to `[0, δ)`, by a homeomorphism sending `0`
to `a`. Suppose that `ι`, continuous on `R`, and `π`, continuous, are inverse on `R`, with
`(π (ρ y)).2 = y` for `y ∈ Q`, that near `a` the other points `v` of `R` have `v.2 ∈ Q` and
`ι v = ρ v.2`, and that near `a.2` the records of the points of `Q` are those of points of `R`.
Then `ι a` has a neighbourhood in the closure of the records homeomorphic to some `[0, δ')`, by a
homeomorphism sending `0` to it. This is `TauCeti.exists_homeomorph_Ico_closure_of_homeomorph_Ico`
with the covering condition read on the second components. -/
theorem exists_homeomorph_Ico_closure_image_of_homeomorph_Ico_prod {W Y Z : Type*}
    [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Z] [T1Space Z] {Q : Set Y}
    {ρ : Y → Z} (hfin : (closure (ρ '' Q) \ ρ '' Q).Finite) {R N : Set (W × Y)} {a : W × Y}
    (ι : W × Y → Z) (π : Z → W × Y) (hπ : Continuous π) (hπρ : ∀ y ∈ Q, (π (ρ y)).2 = y)
    (hι : ContinuousOn ι R) (hπι : ∀ v ∈ R, π (ι v) = v)
    (hP : ∀ᶠ v in 𝓝 a, v ∈ R → v ≠ a → v.2 ∈ Q ∧ ι v = ρ v.2)
    (hcov : ∀ᶠ y in 𝓝 a.2, y ∈ Q → π (ρ y) ∈ R ∧ ι (π (ρ y)) = ρ y) {δ : ℝ} (hδ : 0 < δ)
    (e : Ico (0 : ℝ) δ ≃ₜ N) (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : W × Y) = a) (hNR : N ⊆ R)
    (hN : N ∈ 𝓝[R] a) :
    ∃ hb : ι a ∈ closure (ρ '' Q), ∃ N' ∈ 𝓝 (⟨ι a, hb⟩ : closure (ρ '' Q)),
      ∃ (δ' : ℝ) (hδ' : 0 < δ') (e' : Ico (0 : ℝ) δ' ≃ₜ N'),
        (e' ⟨0, left_mem_Ico.2 hδ'⟩ : closure (ρ '' Q)) = ⟨ι a, hb⟩ := by
  have haR : a ∈ R := he ▸ hNR (e _).property
  refine exists_homeomorph_Ico_closure_of_homeomorph_Ico π ι hπ hι hπι rfl ?_ ?_ hδ e he hNR hN
  · filter_upwards [nhdsWithin_le_nhds hP, self_mem_nhdsWithin] with v hv hvR
    obtain ⟨hvQ, hvι⟩ := hv hvR.1 hvR.2
    exact ⟨v.2, hvQ, hvι.symm⟩
  · -- Near `ι a`, the closure adds no point other than `ι a`, and the records near `ι a` come from
    -- `R`.
    have hlim : Tendsto (fun u ↦ (π u).2) (𝓝[closure (ρ '' Q)] (ι a)) (𝓝 a.2) := by
      have := ((continuous_snd.comp hπ).tendsto (ι a)).mono_left
        (nhdsWithin_le_nhds (s := closure (ρ '' Q)))
      rwa [comp_apply, hπι a haR] at this
    filter_upwards [nhdsWithin_closure_le_nhdsWithin_insert hfin (ι a) self_mem_nhdsWithin,
      hlim hcov] with u hu hcu
    rcases hu with rfl | ⟨y, hy, rfl⟩
    · rw [hπι a haR]
      exact ⟨haR, rfl⟩
    · have hcu' : (π (ρ y)).2 ∈ Q → π (ρ (π (ρ y)).2) ∈ R ∧
          ι (π (ρ (π (ρ y)).2)) = ρ (π (ρ y)).2 := hcu
      rw [hπρ y hy] at hcu'
      exact hcu' hy

/-- **A graph over a half-open interval has a half-open local model.** If near `(T, u T)` a set
`R` of pairs is the graph of a function `u` over `(T₁, T]`, continuous there, then `(T, u T)` has a
neighbourhood in `R` homeomorphic to some `[0, δ)`, by a homeomorphism sending `0` to it. -/
theorem exists_homeomorph_Ico_of_graph {Y : Type*} [TopologicalSpace Y] {R O : Set (ℝ × Y)}
    {T₁ T : ℝ} (hT : T₁ < T) {u : ℝ → Y} (hO : O ∈ 𝓝 (T, u T))
    (hu : ContinuousOn u (Ioc T₁ T)) (hgraph : ∀ t ∈ Ioc T₁ T, (t, u t) ∈ R)
    (hR : ∀ y ∈ O ∩ R, y.1 ∈ Ioc T₁ T ∧ y.2 = u y.1) :
    ∃ (N : Set (ℝ × Y)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : ℝ × Y) = (T, u T) ∧ N ⊆ R ∧ N ∈ 𝓝[R] (T, u T) := by
  have hδ : 0 < T - T₁ := sub_pos.2 hT
  have hmem (s : Ico (0 : ℝ) (T - T₁)) : T - s ∈ Ioc T₁ T :=
    ⟨by linarith [s.property.2], by linarith [s.property.1]⟩
  -- The arc `s ↦ (T - s, u (T - s))`, read back by its first coordinate.
  let G : Ico (0 : ℝ) (T - T₁) → ℝ × Y := fun s ↦ (T - s, u (T - s))
  have hG : Continuous G := (continuous_const.sub continuous_subtypeVal).prodMk
    (hu.comp_continuous (continuous_const.sub continuous_subtypeVal) hmem)
  have hfst : Prod.fst ∘ G = Homeomorph.subLeft T ∘ Subtype.val := by
    funext s
    simp [G]
  have hGe : IsEmbedding G := IsEmbedding.of_comp hG continuous_fst
    (by rw [hfst]; exact (Homeomorph.subLeft T).isEmbedding.comp IsEmbedding.subtypeVal)
  refine ⟨range G, T - T₁, hδ, hGe.toHomeomorph, by simp [G], ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact hgraph _ (hmem s)
  · refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨O, hO, fun y hy ↦ ?_⟩
    obtain ⟨⟨h₁, h₂⟩, hy₂⟩ := hR y hy
    refine ⟨⟨T - y.1, by linarith, by linarith⟩, ?_⟩
    simp only [G, sub_sub_cancel]
    rw [← hy₂]

/-- **Half-open local models at a large truncation.** Let `S` be a set of pairs `(t, v)`,
`Φ : ℝ → Y → Z` a jointly continuous map, `B` a finite set, and `pt b` a point of `Y × Z` for each
`b ∈ B`. Suppose that each `b` glues: there are open sets `Ov ∋ (pt b).1` and `Ow ∋ (pt b).2` and
points `u t`, continuous in `t`, such that for all large `t` the points `v` with `(t, v) ∈ S`,
`v ∈ Ov` and `Φ t v ∈ Ow` are exactly `u t`; and that for all large `T` every point `(T, v)` of `S`
has `(v, Φ T v)` near some `pt b`. Then for all large `T`, every point `(T, v)` of `S` has a
neighbourhood in `S ∩ {y | |y.1| ≤ T}` homeomorphic to some `[0, δ)`, by a homeomorphism sending
`0` to it. -/
theorem eventually_forall_exists_homeomorph_Ico_inter_abs_fst_le {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] {S : Set (ℝ × Y)} {ι : Type*} {B : Set ι}
    (hB : B.Finite) {Φ : ℝ → Y → Z} (hΦ : Continuous (uncurry Φ)) (pt : ι → Y × Z)
    (hglue : ∀ b ∈ B, ∃ (u : ℝ → Y) (Ov : Set Y) (Ow : Set Z), IsOpen Ov ∧ IsOpen Ow ∧
      pt b ∈ Ov ×ˢ Ow ∧
      ∀ᶠ t in atTop, ContinuousAt u t ∧ (t, u t) ∈ S ∧ u t ∈ Ov ∧ Φ t (u t) ∈ Ow ∧
        ∀ v, (t, v) ∈ S → v ∈ Ov → Φ t v ∈ Ow → v = u t)
    (hcover : ∀ W : ι → Set (Y × Z), (∀ b ∈ B, W b ∈ 𝓝 (pt b)) →
      ∀ᶠ T in atTop, ∀ v, (T, v) ∈ S → ∃ b ∈ B, (v, Φ T v) ∈ W b) :
    ∀ᶠ T in atTop, ∀ v, (T, v) ∈ S → ∃ (N : Set (ℝ × Y)) (δ : ℝ) (hδ : 0 < δ)
      (e : Ico (0 : ℝ) δ ≃ₜ N), (e ⟨0, left_mem_Ico.2 hδ⟩ : ℝ × Y) = (T, v) ∧
        N ⊆ S ∩ {y | |y.1| ≤ T} ∧ N ∈ 𝓝[S ∩ {y | |y.1| ≤ T}] (T, v) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact .of_forall fun _ v ↦ isEmptyElim v
  choose! u Ov Ow hOv hOw hpt hgood using hglue
  choose! a ha using fun b hb ↦ eventually_atTop.1 (hgood b hb)
  filter_upwards [hcover (fun b ↦ Ov b ×ˢ Ow b)
      (fun b hb ↦ ((hOv b hb).prod (hOw b hb)).mem_nhds (hpt b hb)),
    hB.eventually_all.2 fun b _ ↦ eventually_ge_atTop (a b + 1), eventually_ge_atTop 1] with
    T hcov ha' hT₁ v hv
  obtain ⟨b, hb, hvb⟩ := hcov v hv
  have hgood' (t : ℝ) (ht : T - 1 < t) := ha b hb t (by linarith [ha' b hb])
  obtain rfl : v = u b T := (hgood' T (by linarith)).2.2.2.2 v hv hvb.1 hvb.2
  -- Near `(T, u b T)` the points of lengths in `(T - 1, T]` form the graph of `u b`.
  have hopen : IsOpen {y : ℝ × Y | T - 1 < y.1 ∧ y.2 ∈ Ov b ∧ Φ y.1 y.2 ∈ Ow b} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (((hOv b hb).preimage continuous_snd).inter ((hOw b hb).preimage hΦ))
  refine exists_homeomorph_Ico_of_graph (T₁ := T - 1) (by linarith)
    (hopen.mem_nhds ⟨by linarith, (hgood' T (by linarith)).2.2.1,
      (hgood' T (by linarith)).2.2.2.1⟩) (fun t ht ↦ (hgood' t ht.1).1.continuousWithinAt)
    (fun t ht ↦ ⟨(hgood' t ht.1).2.1, abs_le.2 ⟨by linarith [ht.1], ht.2⟩⟩) ?_
  rintro y ⟨⟨hy₁, hyv, hyw⟩, hyS, hyT⟩
  exact ⟨⟨hy₁, (le_abs_self _).trans hyT⟩, (hgood' y.1 hy₁).2.2.2.2 y.2 hyS hyv hyw⟩

/-- **Half-open local models of a reflected truncation.** If `(T, v)` has a neighbourhood in
`{y | (-y.1, y.2) ∈ S} ∩ {y | |y.1| ≤ T}` homeomorphic to `[0, δ)`, by a homeomorphism sending `0`
to it, then `(-T, v)` has such a neighbourhood in `S ∩ {y | |y.1| ≤ T}`: reflect the first
coordinate. With `TauCeti.eventually_forall_exists_homeomorph_Ico_inter_abs_fst_le` this gives the
half-open local models at the points of very negative first coordinate. -/
theorem exists_homeomorph_Ico_inter_abs_fst_le_neg {Y : Type*} [TopologicalSpace Y]
    {S : Set (ℝ × Y)} {T : ℝ} {v : Y}
    (h : ∃ (N : Set (ℝ × Y)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : ℝ × Y) = (T, v) ∧
        N ⊆ {y | (-y.1, y.2) ∈ S} ∩ {y | |y.1| ≤ T} ∧
        N ∈ 𝓝[{y | (-y.1, y.2) ∈ S} ∩ {y | |y.1| ≤ T}] (T, v)) :
    ∃ (N : Set (ℝ × Y)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : ℝ × Y) = (-T, v) ∧ N ⊆ S ∩ {y | |y.1| ≤ T} ∧
        N ∈ 𝓝[S ∩ {y | |y.1| ≤ T}] (-T, v) := by
  obtain ⟨N, δ, hδ, e, he, hN, hNw⟩ := h
  let κ : ℝ × Y ≃ₜ ℝ × Y := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl Y)
  have hκ (y : ℝ × Y) : κ y = (-y.1, y.2) := by simp [κ, Homeomorph.coe_prodCongr, Prod.map]
  -- The chart sends `0` to `(T, v)`, so `(T, v)` lies in the reflected truncation, and `(-T, v)`
  -- in the truncation.
  have hc : (T, v) ∈ {y : ℝ × Y | (-y.1, y.2) ∈ S} ∩ {y | |y.1| ≤ T} := he ▸ hN (e _).property
  have hc' : (-T, v) ∈ S ∩ {y | |y.1| ≤ T} :=
    ⟨hc.1, by rw [mem_ofPred_eq, abs_neg]; exact hc.2⟩
  obtain ⟨N', δ', hδ', e', he', hN', hNw'⟩ := κ.exists_homeomorph_Ico_of_subset_preimage
    (A := {y | (-y.1, y.2) ∈ S} ∩ {y | |y.1| ≤ T}) (A' := {y | (-y.1, y.2) ∈ S} ∩ {y | |y.1| ≤ T})
    (B := S ∩ {y | |y.1| ≤ T}) (B' := S ∩ {y | |y.1| ≤ T}) (c := (T, v)) (c' := (-T, v)) (hκ _)
    (fun y hy ↦ by
      rw [mem_preimage, hκ]
      exact ⟨hy.1, by rw [mem_ofPred_eq, abs_neg]; exact hy.2⟩)
    (fun y hy ↦ by
      rw [mem_preimage, hκ] at hy
      exact ⟨hy.1, by simpa only [mem_ofPred_eq, abs_neg] using hy.2⟩)
    ⟨N, δ, hδ, e, he, hN.trans (subset_insert _ _), by rwa [insert_eq_of_mem hc]⟩
  rw [insert_eq_of_mem hc'] at hN' hNw'
  exact ⟨N', δ', hδ', e', he', hN', hNw'⟩

end LocalModels

end TauCeti
