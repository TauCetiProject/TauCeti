/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Topology.Closure
import TauCeti.Topology.Instances.Real.IcoScale
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Compact spaces locally modelled on the half-line

Compactified spaces of trajectories in Morse theory are not given with an atlas but with local
models: each broken trajectory has a neighbourhood homeomorphic to `[0, ε)`, and each unbroken
trajectory a neighbourhood homeomorphic to an open subset of a line. This file assembles such local
models into an atlas modelled on the half-line `EuclideanHalfSpace 1`
(`TauCeti.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq`), and transfers to these spaces
the counts of boundary points of compact one-dimensional manifolds from
`TauCeti.Geometry.Manifold.Boundary.OneDimensional`:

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

When a set `P` is open in a larger set `B`, for instance its closure, and is a copy of a
one-dimensional manifold, `B` is locally homeomorphic to open subsets of `ℝ` at the points of `P`
(`TauCeti.exists_nhds_homeomorph_of_isOpen_preimage_val`), in particular when `P` records the
points of such a manifold along a map with a left inverse continuous on the records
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

/-- **A one-dimensional set open in a larger set.** If `P` is open in a set `B ⊇ P`, for instance
its closure, and homeomorphic to a space charted on a one-dimensional space `F`, every point of `P`
has a neighbourhood in `B` homeomorphic to an open subset of `ℝ`. -/
theorem exists_nhds_homeomorph_of_isOpen_preimage_val {P B : Set X} (hPB : P ⊆ B)
    (hP : IsOpen ((↑) ⁻¹' P : Set B)) (hF : Module.finrank ℝ F = 1) {S : Type*}
    [TopologicalSpace S] [ChartedSpace F S] (Φ : P ≃ₜ S) {w : X} (hw : w ∈ B)
    (hwP : w ∈ P) : ∃ N ∈ 𝓝 (⟨w, hw⟩ : B), ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  have := Module.finite_of_finrank_eq_succ hF
  have hF1 : Module.finrank ℝ F = Module.finrank ℝ ℝ := by rw [Module.finrank_self, hF]
  let ι : P → B := fun x ↦ ⟨x.val, hPB x.property⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 IsEmbedding.subtypeVal, ?_⟩
    convert hP
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have : Nonempty P := ⟨⟨w, hwP⟩⟩
  -- Read `P` near `w` in a chart of `S`, and the chart in `ℝ`.
  let G := ((hι.toOpenPartialHomeomorph ι).symm.trans Φ.toOpenPartialHomeomorph).trans
    ((chartAt F (Φ ⟨w, hwP⟩)).trans
      (ContinuousLinearEquiv.ofFinrankEq hF1).toHomeomorph.toOpenPartialHomeomorph)
  refine ⟨G.source, G.open_source.mem_nhds ?_, G.target, G.open_target,
    ⟨G.toHomeomorphSourceTarget.symm⟩⟩
  have hιw : ι ⟨w, hwP⟩ = ⟨w, hw⟩ := rfl
  simp [G, ← hιw, hι.toOpenPartialHomeomorph_left_inv]

/-- **A one-dimensional set recorded in another space.** Let `S` be a set in a space `Y`, charted
on a one-dimensional space `F`, and record its points by a map `ρ : Y → X` continuous on `S`, with a
left inverse `π` on `S` that is continuous on the records `ρ '' S`. If the records are open in a set
`B` containing them, for instance their closure, every record has a neighbourhood in `B`
homeomorphic to an open subset of `ℝ`. This is
`TauCeti.exists_nhds_homeomorph_of_isOpen_preimage_val` for the copy `ρ '' S` of `S`. -/
theorem exists_nhds_homeomorph_of_leftInvOn {Y : Type*} [TopologicalSpace Y] {S : Set Y}
    [ChartedSpace F S] (hF : Module.finrank ℝ F = 1) {ρ : Y → X} {π : X → Y}
    (hρ : ContinuousOn ρ S) (hπ : ContinuousOn π (ρ '' S)) (hπρ : LeftInvOn π ρ S) {B : Set X}
    (hB : ρ '' S ⊆ B) (hP : IsOpen ((↑) ⁻¹' (ρ '' S) : Set B)) {w : X} (hw : w ∈ B)
    (hwP : w ∈ ρ '' S) :
    ∃ N ∈ 𝓝 (⟨w, hw⟩ : B), ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  have hmem (v : ρ '' S) : π v ∈ S := by
    obtain ⟨_, y, hy, rfl⟩ := v
    rwa [hπρ hy]
  exact exists_nhds_homeomorph_of_isOpen_preimage_val (S := S) hB hP hF
    { toFun v := ⟨π v, hmem v⟩
      invFun y := ⟨ρ y, mem_image_of_mem ρ y.property⟩
      left_inv := by rintro ⟨_, y, hy, rfl⟩; exact Subtype.ext (congrArg ρ (hπρ hy))
      right_inv y := Subtype.ext (hπρ y.property)
      continuous_toFun :=
        (hπ.comp_continuous continuous_subtypeVal fun v ↦ v.property).subtype_mk hmem
      continuous_invFun :=
        (hρ.comp_continuous continuous_subtypeVal fun y ↦ y.property).subtype_mk _ } hw hwP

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
  set g : Ico (0 : ℝ) δ → Y := fun s ↦ e s
  have hg : Continuous g := continuous_subtypeVal.comp e.continuous
  have haR : a ∈ R := he ▸ hNR (e _).property
  have hgR (s : Ico (0 : ℝ) δ) : g s ∈ R := hNR (e s).property
  -- On a shorter interval `[0, δ')`, the arc stays in `U`, so `ι` sends it into `P` but at `0`.
  obtain ⟨ε, hε, hεU⟩ := exists_pos_forall_lt_mem hδ hg (he.symm ▸ hU)
  set δ' := min ε δ
  have hδ' : 0 < δ' := lt_min hε hδ
  let incl : Ico (0 : ℝ) δ' → Ico (0 : ℝ) δ := inclusion (Ico_subset_Ico_right (min_le_right _ _))
  have hP' (s : Ico (0 : ℝ) δ') (hs : (s : ℝ) ≠ 0) : ι (g (incl s)) ∈ P :=
    hUP ⟨hεU _ (s.property.2.trans_le (min_le_left _ _)), hgR _, fun h ↦
      hs (congrArg Subtype.val (e.injective (Subtype.ext (h.trans he.symm))))⟩
  have hG₀ : Continuous fun s ↦ ι (g (incl s)) :=
    hι.comp_continuous (hg.comp (continuous_inclusion _)) fun _ ↦ hgR _
  have h0 : ι (g (incl ⟨0, left_mem_Ico.2 hδ'⟩)) = b := (congrArg ι he).trans hιa
  have hb : b ∈ closure P := h0 ▸ mem_closure_of_forall_ne_zero hδ' hG₀ hP'
  have hmem (s : Ico (0 : ℝ) δ') : ι (g (incl s)) ∈ closure P := by
    by_cases hs : (s : ℝ) = 0
    · rw [show s = ⟨0, left_mem_Ico.2 hδ'⟩ from Subtype.ext hs, h0]
      exact hb
    · exact subset_closure (hP' s hs)
  let G : Ico (0 : ℝ) δ' → closure P := fun s ↦ ⟨ι (g (incl s)), hmem s⟩
  have hG : IsEmbedding G := by
    refine IsEmbedding.of_comp (hG₀.subtype_mk _) (hπ.comp continuous_subtypeVal) ?_
    have : (π ∘ Subtype.val) ∘ G = g ∘ incl := funext fun s ↦ hπι _ (hgR _)
    rw [this]
    exact (IsEmbedding.subtypeVal.comp e.isEmbedding).comp (IsEmbedding.inclusion _)
  -- The image of `[0, δ')` is open in `N`, so it is a neighbourhood of `a` in `R`, and near `b`
  -- the closure of `P` is its image under `ι`.
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
    (e.isOpenMap {s | (s : ℝ) < δ'} (isOpen_lt continuous_subtypeVal continuous_const))
  have haO : a ∈ O := by
    have : e ⟨0, left_mem_Ico.2 hδ⟩ ∈ e '' {s | (s : ℝ) < δ'} := mem_image_of_mem _ hδ'
    rw [← hOe, mem_preimage, he] at this
    exact this
  have hπt : Filter.Tendsto π (𝓝[closure P] b) (𝓝[R] a) := tendsto_nhdsWithin_iff.2
    ⟨(hιa ▸ hπι a haR) ▸ (hπ.tendsto b).mono_left nhdsWithin_le_nhds, hcov.mono fun _ hq ↦ hq.1⟩
  have hrange : range G ∈ 𝓝 (⟨b, hb⟩ : closure P) := by
    rw [mem_nhds_subtype_iff_nhdsWithin]
    filter_upwards [hπt (Filter.inter_mem hN (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds haO))), hcov]
      with q hq hq'
    have hqO : (⟨π q, hq.1⟩ : N) ∈ Subtype.val ⁻¹' O := mem_preimage.2 hq.2
    rw [hOe] at hqO
    obtain ⟨s, hs, hsq⟩ := hqO
    refine ⟨G ⟨s, s.property.1, hs⟩, mem_range_self _, ?_⟩
    simp only [G, g, incl]
    rw [hsq, hq'.2]
  -- The homeomorphism onto the range is `G` itself, which sends `0` to `ι a = b`.
  exact ⟨hb, range G, hrange, δ', hδ', hG.toHomeomorph, Subtype.ext h0⟩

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

/-- **Transporting a half-open chart along local inverses.** Let `a ∉ T` be a point of `Y` with a
half-open chart among the points of `insert a T`, and `b ∉ P` a point of `Z`. Let `κ : Y → Z` and
`ρ : Z → Y` be continuous on `T` and on `P`, with `κ` sending `T` into `P`, and inverse to each
other near `a` and `b`: `ρ ∘ κ` is the identity on `T` near `a`, and the points of `P` near `b` are
`κ (ρ q)` with `ρ q ∈ T`. If `κ` tends to `b` at `a` and `ρ` tends to `a` at `b`, and the closure of
`P` adds finitely many points to `P`, then `b` lies in the closure of `P` and has a half-open chart
there. -/
theorem exists_homeomorph_Ico_closure_of_tendsto {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T1Space Y] [T1Space Z] {T : Set Y} {P : Set Z} {a : Y} {b : Z}
    (κ : Y → Z) (ρ : Z → Y) {U : Set Y} (hU : U ∈ 𝓝 a) (haT : a ∉ T) (hbP : b ∉ P)
    (hκ : ContinuousOn κ T) (hκT : MapsTo κ T P) (hκa : Tendsto κ (𝓝[T] a) (𝓝 b))
    (hρ : ContinuousOn ρ P) (hρa : Tendsto ρ (𝓝[P] b) (𝓝 a))
    (hρκ : ∀ v ∈ T ∩ U, ρ (κ v) = v) (hcov : ∀ᶠ q in 𝓝[P] b, ρ q ∈ T ∧ κ (ρ q) = q)
    (hcl : (closure P \ P).Finite) {N : Set Y} {δ : ℝ} (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N)
    (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : Y) = a) (hNR : N ⊆ insert a T)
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
    filter_upwards [nhdsWithin_closure_le_nhdsWithin_insert hcl b hev] with q hq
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

end LocalModels

end TauCeti
