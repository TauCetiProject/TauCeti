/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Commutativity
public import TauCeti.Topology.EuclideanNeighborhoodRetract
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ContinuousOn.Extension

/-!
# The fixed-point index of self-maps of Euclidean neighbourhood retracts

The fixed-point index `ContinuousMap.fixedPointIndex` is defined for continuous maps `f : U → E`
of open subsets of a finite-dimensional real vector space `E`. Following Dold, this file extends
it to continuous maps `f : U → X` of open subsets of a *Euclidean neighbourhood retract* `X`: a
space that embeds in some `ℝⁿ` as a retract of an open neighbourhood of its image. Such spaces
include the open subsets of `ℝⁿ` and every space homeomorphic to one. The index needs no
differentiability of `f` and no orientation, and it is invariant under homeomorphisms, so it does
not depend on the coordinates in which `X` is presented.

**Neighbourhood retractions.** A neighbourhood retraction `ρ` of `X` into `E`
(`TauCeti.NeighborhoodRetraction`, in `TauCeti.Topology.EuclideanNeighborhoodRetract`) is an open
set `W ⊆ E` with continuous maps `i : X → W` and `r : W → X` such that `r ∘ i = id`. A map
`f : U → X` is read in `E` as the map `z ↦ i (f (r z))` of the open set `r⁻¹(U)`
(`TauCeti.NeighborhoodRetraction.transfer`). Its fixed points are the images under `i` of the
fixed points of `f` (`TauCeti.NeighborhoodRetraction.transfer_apply_eq_iff`), so it has a compact
fixed set exactly when `f` does.

**Independence of the neighbourhood retraction.** For two neighbourhood retractions `ρ` of `X`
into `E₁` and `σ` of `Y` into `E₂`, and maps `F : X → Y`, `G : Y → X`, the composites `G ∘ F` and
`F ∘ G` read through `ρ` and `σ` are the two composites of the maps `z ↦ σ.incl (F (ρ.retract z))`
and `w ↦ ρ.incl (G (σ.retract w))` between `E₁` and `E₂`. The commutativity of the Euclidean index
(`ContinuousMap.fixedPointIndex_comp_comm`) therefore gives
`TauCeti.NeighborhoodRetraction.fixedPointIndex_transfer_comp_comm`. Taking `Y = X`, `F = id` and
`G = f`, the index of `f` read through `ρ` is the index read through `σ`
(`TauCeti.NeighborhoodRetraction.fixedPointIndex_transfer_eq`).

**The index.** A space is a Euclidean neighbourhood retract
(`TauCeti.IsEuclideanNeighborhoodRetract`) when it has a neighbourhood retraction into some
`ℝⁿ`. The fixed-point index of `f : U → X` (`ContinuousMap.retractFixedPointIndex`) is then the
index of `f` read through any neighbourhood retraction of `X` into a finite-dimensional real vector
space (`ContinuousMap.retractFixedPointIndex_eq_fixedPointIndex_transfer`). On an open subset of
`E` it is `ContinuousMap.fixedPointIndex`
(`ContinuousMap.retractFixedPointIndex_eq_fixedPointIndex`). It has the properties of the
classical index, each transferred from the Euclidean one:

* **Normalization**: a constant map with value in `U` has index `1`
  (`ContinuousMap.retractFixedPointIndex_const`).
* **Vanishing**: the index is `0` when the fixed set is not compact or empty
  (`ContinuousMap.retractFixedPointIndex_of_not_isCompact`,
  `ContinuousMap.retractFixedPointIndex_eq_zero_of_forall_ne`).
* **Excision and additivity** over open subsets of `U` separating the fixed set
  (`ContinuousMap.retractFixedPointIndex_comp_inclusion`,
  `ContinuousMap.retractFixedPointIndex_eq_add`), and over finitely many of them
  (`ContinuousMap.retractFixedPointIndex_eq_sum`). In particular the index of the restriction of
  a self-map to an open set depends only on the fixed points the open set contains
  (`ContinuousMap.retractFixedPointIndex_comp_subtypeVal_eq_of_forall_mem_iff`).
* **Homotopy invariance** for homotopies with compact fixed set
  (`ContinuousMap.retractFixedPointIndex_eq_of_homotopy`).
* **Commutativity**: for maps `F : X → Y` and `G : Y → X` continuous on open sets `U ⊆ X` and
  `V ⊆ Y`, the composites `G ∘ F` on `U ∩ F⁻¹(V)` and `F ∘ G` on `V ∩ G⁻¹(U)` have the same
  index (`ContinuousMap.retractFixedPointIndex_comp_comm`), whether or not either composite maps
  its domain into itself. In particular the index is invariant under conjugation by a
  homeomorphism (`ContinuousMap.retractFixedPointIndex_eq_of_homeomorph`), and by a homeomorphism
  between open sets containing the fixed points, such as a chart of a manifold
  (`ContinuousMap.retractFixedPointIndex_eq_of_openPartialHomeomorph`). It also gives the index of
  a map sending a neighbourhood of its fixed points into a subspace `A` that is itself a Euclidean
  neighbourhood retract: it is the index of the restriction to `A`
  (`ContinuousMap.retractFixedPointIndex_eq_of_mapsTo`), the composites being those of the
  inclusion of `A` and the map with its values read in `A`.

**Self-maps.** The fixed-point index of a self-map `f : X → X` is its index on the open set `X`
(`ContinuousMap.globalFixedPointIndex`). When `X` is Hausdorff and `f` has no fixed point on the
frontier of an open set `U` with compact closure, the fixed points of `f` in `U` form a compact set
(`ContinuousMap.isCompact_setOf_comp_subtypeVal_apply_eq`), the fixed set of the restriction of `f`
to `U`. On a compact Hausdorff space every homotopy of self-maps
has a compact fixed set, so homotopic self-maps have the same index
(`ContinuousMap.globalFixedPointIndex_eq_of_homotopic`). For maps `f : X → Y` and `g : Y → X`
between Euclidean neighbourhood retracts, the self-maps `g ∘ f` and `f ∘ g` have the same index
(`ContinuousMap.globalFixedPointIndex_comp_comm`); so a self-map `φ` of a retract `X` of `Y`, by
`i : X → Y` and `r : Y → X` with `r ∘ i = id`, has the index of the self-map `i ∘ φ ∘ r` of `Y`.
Conjugating a self-map by a homeomorphism does not change its index
(`ContinuousMap.globalFixedPointIndex_homeomorph_conj`).

## Main definitions

* `TauCeti.NeighborhoodRetraction.transfer`: a map `U → X` read in `E` through a neighbourhood
  retraction.
* `ContinuousMap.retractFixedPointIndex`: the fixed-point index of a map `U → X` of an open subset
  of a Euclidean neighbourhood retract.
* `ContinuousMap.globalFixedPointIndex`: the fixed-point index of a self-map `X → X`.

## Main results

* `TauCeti.NeighborhoodRetraction.fixedPointIndex_transfer_eq`: the index read through a
  neighbourhood retraction does not depend on it.
* `ContinuousMap.retractFixedPointIndex_eq_fixedPointIndex_transfer`: the index is the index read
  through any neighbourhood retraction.
* `ContinuousMap.retractFixedPointIndex_comp_comm`: the commutativity of the index for maps
  between two Euclidean neighbourhood retracts, on their natural partial domains.
* `ContinuousMap.retractFixedPointIndex_eq_of_mapsTo`: the index of a map sending a neighbourhood
  of its fixed points into a subspace is the index of its restriction to the subspace.
* `ContinuousMap.globalFixedPointIndex_eq_of_homotopic`: homotopy invariance of the index of
  self-maps of a compact Hausdorff space.
* `ContinuousMap.globalFixedPointIndex_comp_comm`: `i(g ∘ f) = i(f ∘ g)` for maps `f : X → Y` and
  `g : Y → X` between Euclidean neighbourhood retracts.

## References

* A. Dold, *Fixed point index and fixed point theorem for Euclidean neighborhood retracts*,
  Topology 4 (1965), 1–8.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5 (the fixed-point
  index of maps of Euclidean neighbourhood retracts).
-/

public section

noncomputable section

open Function Module Set Topology TopologicalSpace

namespace TauCeti

namespace NeighborhoodRetraction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E : Type*} [TopologicalSpace E]

/-- A map `f : U → X` of an open set `U ⊆ X`, read in `E` through a neighbourhood retraction: the
map `z ↦ i (f (r z))` on the open set `r⁻¹(U)` of `E`. -/
def transfer (ρ : NeighborhoodRetraction X E) {U : Opens X} (f : C(U, X)) :
    C(ρ.preimage U, E) where
  toFun z := ρ.incl (f (ρ.retractRestrict U z))
  continuous_toFun := by fun_prop

@[simp]
theorem transfer_apply (ρ : NeighborhoodRetraction X E) {U : Opens X} (f : C(U, X))
    (z : ρ.preimage U) : ρ.transfer f z = ρ.incl (f (ρ.retractRestrict U z)) :=
  (rfl)

/-- A point `z` with `i (g (r z)) = z`, for any function `g : U → X`, is the image of a fixed point
of `g`, and conversely. -/
private theorem incl_apply_retractRestrict_eq_iff (ρ : NeighborhoodRetraction X E) {U : Opens X}
    (g : U → X) (z : ρ.preimage U) :
    (ρ.incl (g (ρ.retractRestrict U z)) : E) = z ↔ ∃ x : U, g x = x ∧ (z : E) = ρ.incl x := by
  constructor
  · intro h
    -- Applying the retraction to `i (g (r z)) = z` gives `g (r z) = r z`.
    have hx : g (ρ.retractRestrict U z) = ρ.retractRestrict U z := by
      have h' : ρ.incl (g (ρ.retractRestrict U z)) = ⟨z, ρ.preimage_le_nhd U z.property⟩ :=
        Subtype.ext h
      rw [coe_retractRestrict_apply, ← h', retract_incl]
    refine ⟨_, hx, ?_⟩
    rw [← hx, h]
  · rintro ⟨x, hx, hz⟩
    have hr : ρ.retractRestrict U z = x :=
      Subtype.ext (by rw [coe_retractRestrict_apply]; simp_rw [hz]; simp)
    rw [hr, hx, hz]

/-- The fixed points of a map `f : U → X` read through `ρ` are the images of the fixed points of
`f`. -/
theorem transfer_apply_eq_iff (ρ : NeighborhoodRetraction X E) {U : Opens X} (f : C(U, X))
    (z : ρ.preimage U) : ρ.transfer f z = z ↔ ∃ x : U, f x = x ∧ (z : E) = ρ.incl x := by
  rw [transfer_apply]
  exact ρ.incl_apply_retractRestrict_eq_iff f z

/-- The fixed set of a map `f : U → X` read through `ρ` is the image of the fixed set of `f` under
the inclusion. -/
theorem image_val_setOf_transfer_apply_eq (ρ : NeighborhoodRetraction X E) {U : Opens X}
    (f : C(U, X)) :
    Subtype.val '' {z | ρ.transfer f z = z} = (fun x : U ↦ (ρ.incl x : E)) '' {x | f x = x} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hzx⟩ := (ρ.transfer_apply_eq_iff f z).1 hz
    exact ⟨x, hx, hzx.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨_, incl_mem_preimage.2 x.property⟩, (ρ.transfer_apply_eq_iff f _).2 ⟨x, hx, rfl⟩, rfl⟩

/-- A map `f : U → X` read through `ρ` has a compact fixed set exactly when `f` does. -/
theorem isCompact_setOf_transfer_apply_eq_iff (ρ : NeighborhoodRetraction X E) {U : Opens X}
    (f : C(U, X)) : IsCompact {z | ρ.transfer f z = z} ↔ IsCompact {x | f x = x} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff, image_val_setOf_transfer_apply_eq]
  exact (ρ.isEmbedding_incl.comp IsEmbedding.subtypeVal).isCompact_iff.symm

/-- **Fixed points on an isolating open set form a compact set.** If a continuous self-map `F` of a
Hausdorff space has no fixed point on the frontier of an open set `U` with compact closure, then its
fixed points in `U` are those in the closure of `U`, and they form a compact set. -/
theorem _root_.ContinuousMap.isCompact_setOf_comp_subtypeVal_apply_eq [T2Space X] {F : C(X, X)}
    {U : TopologicalSpace.Opens X} (hU : IsCompact (closure (U : Set X)))
    (hF : ∀ x ∈ frontier (U : Set X), F x ≠ x) :
    IsCompact {x : U | F.comp U.subtypeVal x = x} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  convert hU.inter_right (isClosed_eq F.continuous continuous_id) using 1
  ext x
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨subset_closure y.property, hy⟩, fun ⟨hx, hFx⟩ ↦ ?_⟩
  exact ⟨⟨x, Function.IsFixedPt.mem_of_mem_closure hFx U.isOpen hx hF⟩, hFx, rfl⟩

/-- Reading a map through `ρ` commutes with restricting it to an open subset. -/
theorem transfer_comp_inclusion (ρ : NeighborhoodRetraction X E) {U V : Opens X} (hVU : V ≤ U)
    (f : C(U, X)) :
    ρ.transfer (f.comp (ContinuousMap.inclusion hVU)) =
      (ρ.transfer f).comp (ContinuousMap.inclusion (ρ.preimage_mono hVU)) := by
  ext z
  simp only [transfer_apply, ContinuousMap.comp_apply]
  rw [retractRestrict_inclusion]

/-- A constant map read through `ρ` is constant. -/
@[simp]
theorem transfer_const (ρ : NeighborhoodRetraction X E) {U : Opens X} (c : X) :
    ρ.transfer (ContinuousMap.const U c) = ContinuousMap.const _ (ρ.incl c : E) :=
  (rfl)

/-- A homotopy of maps `U → X` read through `ρ`: a homotopy between the maps read through `ρ`. -/
private def transferHomotopy (ρ : NeighborhoodRetraction X E) {U : Opens X} {f₀ f₁ : C(U, X)}
    (H : f₀.Homotopy f₁) : (ρ.transfer f₀).Homotopy (ρ.transfer f₁) where
  toFun p := ρ.incl (H (p.1, ρ.retractRestrict U p.2))
  continuous_toFun := by fun_prop
  map_zero_left z := by simp [transfer_apply]
  map_one_left z := by simp [transfer_apply]

@[simp]
private theorem transferHomotopy_apply (ρ : NeighborhoodRetraction X E) {U : Opens X}
    {f₀ f₁ : C(U, X)} (H : f₀.Homotopy f₁) (p : unitInterval × ρ.preimage U) :
    ρ.transferHomotopy H p = ρ.incl (H (p.1, ρ.retractRestrict U p.2)) :=
  (rfl)

/-- A homotopy of maps `U → X` with compact fixed set gives, read through `ρ`, a homotopy with
compact fixed set. -/
private theorem isCompact_setOf_transferHomotopy_apply_eq (ρ : NeighborhoodRetraction X E)
    {U : Opens X} {f₀ f₁ : C(U, X)} (H : f₀.Homotopy f₁)
    (hH : IsCompact {p : unitInterval × U | H p = p.2}) :
    IsCompact {p : unitInterval × ρ.preimage U | ρ.transferHomotopy H p = p.2} := by
  -- The fixed set is the image of that of `H` under `(t, x) ↦ (t, i x)`.
  let g : unitInterval × U → unitInterval × ρ.preimage U :=
    fun p ↦ (p.1, ⟨ρ.incl p.2, incl_mem_preimage.2 p.2.property⟩)
  have hg : Continuous g := by fun_prop
  convert hH.image hg using 1
  ext ⟨t, z⟩
  have h : ρ.transferHomotopy H (t, z) = (z : E) ↔ ∃ x : U, H (t, x) = x ∧ (z : E) = ρ.incl x := by
    rw [transferHomotopy_apply]
    exact ρ.incl_apply_retractRestrict_eq_iff (fun x ↦ H (t, x)) z
  constructor
  · intro hp
    obtain ⟨x, hx, hz⟩ := h.1 hp
    exact ⟨(t, x), hx, Prod.ext rfl (Subtype.ext hz.symm)⟩
  · rintro ⟨⟨t', x⟩, hx, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h.2 ⟨x, hx, rfl⟩

/-- A map `f : U → E` read through the identity neighbourhood retraction is `f` itself. -/
theorem transfer_refl {E : Type*} [TopologicalSpace E] {U : Opens E} (f : C(U, E)) :
    (refl E).transfer f = f.comp (ContinuousMap.inclusion (refl_preimage E U).le) := by
  ext z
  simp only [transfer_apply, refl_retractRestrict, coe_refl_incl_apply, ContinuousMap.comp_apply]

section Ambient

variable {E₁ E₂ E₃ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] [Zero E₂]
  [TopologicalSpace E₃] [Zero E₃]

open scoped Classical in
/-- A map `F : X → Y` read between the ambient spaces of neighbourhood retractions `ρ` of `X` and
`σ` of `Y`: the map `z ↦ σ.incl (F (ρ.retract z))` on the neighbourhood of `ρ`, extended by `0`. -/
private def ambientMap (ρ : NeighborhoodRetraction X E₁) (σ : NeighborhoodRetraction Y E₂)
    (F : X → Y) (z : E₁) : E₂ :=
  if h : z ∈ ρ.nhd then σ.incl (F (ρ.retract ⟨z, h⟩)) else 0

private theorem ambientMap_of_mem (ρ : NeighborhoodRetraction X E₁)
    (σ : NeighborhoodRetraction Y E₂) (F : X → Y) {z : E₁} (h : z ∈ ρ.nhd) :
    ambientMap ρ σ F z = σ.incl (F (ρ.retract ⟨z, h⟩)) := by
  simp [ambientMap, h]

private theorem ambientMap_mem_preimage_iff (ρ : NeighborhoodRetraction X E₁)
    (σ : NeighborhoodRetraction Y E₂) (F : X → Y) {V : Opens Y} {z : E₁} (h : z ∈ ρ.nhd) :
    ambientMap ρ σ F z ∈ σ.preimage V ↔ F (ρ.retract ⟨z, h⟩) ∈ V := by
  rw [ambientMap_of_mem ρ σ F h, incl_mem_preimage]

private theorem continuousOn_ambientMap (ρ : NeighborhoodRetraction X E₁)
    (σ : NeighborhoodRetraction Y E₂) {F : X → Y} {U : Opens X} (hF : ContinuousOn F U) :
    ContinuousOn (ambientMap ρ σ F) (ρ.preimage U) := by
  rw [continuousOn_iff_continuous_domRestrict] at hF ⊢
  have h : (ρ.preimage U : Set E₁).domRestrict (ambientMap ρ σ F) =
      fun z ↦ (σ.incl ((U : Set X).domRestrict F (ρ.retractRestrict U z)) : E₂) := by
    ext z
    rw [Set.domRestrict_apply, Set.domRestrict_apply,
      ambientMap_of_mem ρ σ F (ρ.preimage_le_nhd U z.property), coe_retractRestrict_apply]
  rw [h]
  fun_prop

private theorem ambientMap_ambientMap (ρ : NeighborhoodRetraction X E₁)
    (σ : NeighborhoodRetraction Y E₂) (τ : NeighborhoodRetraction X E₃) (F : X → Y)
    (G : Y → X) {z : E₁} (h : z ∈ ρ.nhd) :
    ambientMap σ τ G (ambientMap ρ σ F z) = τ.incl (G (F (ρ.retract ⟨z, h⟩))) := by
  rw [ambientMap_of_mem ρ σ F h, ambientMap_of_mem σ τ G (σ.incl _).property]
  simp

/-- The points of `E₁` retracting into the domain `U ∩ F⁻¹(V)` of a composite are those of the
domain of the composite of the ambient maps. -/
private theorem coe_preimage_eq_inter (ρ : NeighborhoodRetraction X E₁)
    (σ : NeighborhoodRetraction Y E₂) {F : X → Y} {U U' : Opens X} {V : Opens Y}
    (hU' : (U' : Set X) = (U : Set X) ∩ F ⁻¹' V) :
    (ρ.preimage U' : Set E₁) = (ρ.preimage U : Set E₁) ∩ ambientMap ρ σ F ⁻¹' σ.preimage V := by
  ext z
  simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · intro hz
    obtain ⟨h, hz⟩ := mem_preimage.1 hz
    rw [← SetLike.mem_coe, hU'] at hz
    exact ⟨mem_preimage.2 ⟨h, hz.1⟩, (ambientMap_mem_preimage_iff ρ σ F h).2 hz.2⟩
  · rintro ⟨hz, hV⟩
    obtain ⟨h, hz⟩ := mem_preimage.1 hz
    rw [ambientMap_mem_preimage_iff ρ σ F h] at hV
    exact mem_preimage.2 ⟨h, by rw [← SetLike.mem_coe, hU']; exact ⟨hz, hV⟩⟩

end Ambient

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- **Commutativity of the fixed-point index through neighbourhood retractions.** Let `ρ` and `σ`
be neighbourhood retractions of `X` and `Y` into finite-dimensional real vector spaces, and let
`F : X → Y` and `G : Y → X` be continuous on open sets `U ⊆ X` and `V ⊆ Y`. The composite `G ∘ F`
restricts to a map `k : U' → X` on `U' = U ∩ F⁻¹(V)` and `F ∘ G` to a map `l : V' → Y` on
`V' = V ∩ G⁻¹(U)`, and the fixed-point indices of `k` read through `ρ` and of `l` read through `σ`
agree. -/
theorem fixedPointIndex_transfer_comp_comm (ρ : NeighborhoodRetraction X E₁)
    (σ : NeighborhoodRetraction Y E₂) {F : X → Y} {G : Y → X} {U U' : Opens X} {V V' : Opens Y}
    (hF : ContinuousOn F U) (hG : ContinuousOn G V) (hU' : (U' : Set X) = (U : Set X) ∩ F ⁻¹' V)
    (hV' : (V' : Set Y) = (V : Set Y) ∩ G ⁻¹' U) (k : C(U', X)) (hk : ∀ x : U', k x = G (F x))
    (l : C(V', Y)) (hl : ∀ y : V', l y = F (G y)) :
    (ρ.transfer k).fixedPointIndex = (σ.transfer l).fixedPointIndex :=
  ContinuousMap.fixedPointIndex_comp_comm (continuousOn_ambientMap ρ σ hF)
    (continuousOn_ambientMap σ ρ hG) (coe_preimage_eq_inter ρ σ hU')
    (coe_preimage_eq_inter σ ρ hV') _
    (fun z ↦ by
      rw [transfer_apply, ambientMap_ambientMap ρ σ ρ F G (ρ.preimage_le_nhd _ z.property), hk,
        coe_retractRestrict_apply]) _
    (fun z ↦ by
      rw [transfer_apply, ambientMap_ambientMap σ ρ σ G F (σ.preimage_le_nhd _ z.property), hl,
        coe_retractRestrict_apply])

/-- **The fixed-point index does not depend on the neighbourhood retraction**: a map `f : U → X`
of an open subset of `X` has the same fixed-point index read through any two neighbourhood
retractions of `X` into finite-dimensional real vector spaces. -/
theorem fixedPointIndex_transfer_eq (ρ : NeighborhoodRetraction X E₁)
    (σ : NeighborhoodRetraction X E₂) {U : Opens X} (f : C(U, X)) :
    (ρ.transfer f).fixedPointIndex = (σ.transfer f).fixedPointIndex :=
  -- `f` is `G ∘ F` on `U` and `F ∘ G` on `U` for `F = id` on `X` and `G` extending `f`.
  fixedPointIndex_transfer_comp_comm ρ σ (U := ⊤) (V := U) continuousOn_id
    (f.continuous.continuousOn_extend_subtypeVal id) (by simp) (by simp) f
    (fun x ↦ (Subtype.val_injective.extend_apply _ _ x).symm) f
    (fun x ↦ (Subtype.val_injective.extend_apply _ _ x).symm)

end NeighborhoodRetraction


end TauCeti

namespace ContinuousMap

open TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Opens X}

open scoped Classical in
/-- The **fixed-point index** of a continuous map `f : U → X` of an open subset `U` of a Euclidean
neighbourhood retract `X`: the fixed-point index of the map `z ↦ i (f (r z))` of the open subset
`r⁻¹(U)` of `ℝⁿ`, for a neighbourhood retraction `(i, r)` of `X` into `ℝⁿ`. It does not depend on
the neighbourhood retraction
(`ContinuousMap.retractFixedPointIndex_eq_fixedPointIndex_transfer`). It is `0` when the fixed
set `{x | f x = x}` is not compact, and when `X` is not a Euclidean neighbourhood retract. -/
def retractFixedPointIndex (f : C(U, X)) : ℤ :=
  if h : IsEuclideanNeighborhoodRetract X then
    (h.exists_neighborhoodRetraction.choose_spec.some.transfer f).fixedPointIndex
  else 0

/-- **The fixed-point index through any neighbourhood retraction**: for every neighbourhood
retraction `ρ` of `X` into a finite-dimensional real vector space, the fixed-point index of
`f : U → X` is that of `f` read through `ρ`. -/
theorem retractFixedPointIndex_eq_fixedPointIndex_transfer (ρ : NeighborhoodRetraction X E)
    (f : C(U, X)) : f.retractFixedPointIndex = (ρ.transfer f).fixedPointIndex := by
  rw [retractFixedPointIndex, dite_eq_left ρ.isEuclideanNeighborhoodRetract]
  exact NeighborhoodRetraction.fixedPointIndex_transfer_eq _ _ f

/-- The fixed-point index vanishes on a space that is not a Euclidean neighbourhood retract. -/
theorem retractFixedPointIndex_of_not_isEuclideanNeighborhoodRetract
    (h : ¬IsEuclideanNeighborhoodRetract X) (f : C(U, X)) : f.retractFixedPointIndex = 0 :=
  dite_eq_right h

/-- On an open subset of a finite-dimensional real vector space, the fixed-point index of a
Euclidean neighbourhood retract is the fixed-point index `ContinuousMap.fixedPointIndex`. -/
@[simp]
theorem retractFixedPointIndex_eq_fixedPointIndex {U : Opens E} (f : C(U, E)) :
    f.retractFixedPointIndex = f.fixedPointIndex := by
  rw [retractFixedPointIndex_eq_fixedPointIndex_transfer (NeighborhoodRetraction.refl E),
    NeighborhoodRetraction.transfer_refl]
  exact f.fixedPointIndex_comp_inclusion _ fun z _ ↦ by simp

/-- The fixed-point index vanishes when the fixed set is not compact. -/
theorem retractFixedPointIndex_of_not_isCompact (f : C(U, X)) (h : ¬IsCompact {x | f x = x}) :
    f.retractFixedPointIndex = 0 := by
  by_cases hX : IsEuclideanNeighborhoodRetract X
  · obtain ⟨_, ⟨ρ⟩⟩ := hX.exists_neighborhoodRetraction
    rw [retractFixedPointIndex_eq_fixedPointIndex_transfer ρ]
    exact fixedPointIndex_of_not_isCompact _ (mt (ρ.isCompact_setOf_transfer_apply_eq_iff f).1 h)
  · exact retractFixedPointIndex_of_not_isEuclideanNeighborhoodRetract hX f

/-- A map without fixed points has fixed-point index zero. -/
theorem retractFixedPointIndex_eq_zero_of_forall_ne (f : C(U, X)) (h : ∀ x, f x ≠ x) :
    f.retractFixedPointIndex = 0 := by
  by_cases hX : IsEuclideanNeighborhoodRetract X
  · obtain ⟨_, ⟨ρ⟩⟩ := hX.exists_neighborhoodRetraction
    rw [retractFixedPointIndex_eq_fixedPointIndex_transfer ρ]
    refine fixedPointIndex_eq_zero_of_forall_ne _ fun z hz ↦ ?_
    obtain ⟨x, hx, -⟩ := (ρ.transfer_apply_eq_iff f z).1 hz
    exact h x hx
  · exact retractFixedPointIndex_of_not_isEuclideanNeighborhoodRetract hX f

/-- **Excision for the fixed-point index**: restricting `f : U → X` to an open subset `V ⊆ U`
containing every fixed point of `f` does not change the fixed-point index. -/
theorem retractFixedPointIndex_comp_inclusion {V : Opens X} (hVU : V ≤ U) (f : C(U, X))
    (hV : ∀ x, f x = x → (x : X) ∈ V) :
    (f.comp (inclusion hVU)).retractFixedPointIndex = f.retractFixedPointIndex := by
  by_cases hX : IsEuclideanNeighborhoodRetract X
  · obtain ⟨_, ⟨ρ⟩⟩ := hX.exists_neighborhoodRetraction
    rw [retractFixedPointIndex_eq_fixedPointIndex_transfer ρ,
      retractFixedPointIndex_eq_fixedPointIndex_transfer ρ, ρ.transfer_comp_inclusion]
    refine (ρ.transfer f).fixedPointIndex_comp_inclusion _ fun z hz ↦ ?_
    obtain ⟨x, hx, hzx⟩ := (ρ.transfer_apply_eq_iff f z).1 hz
    rw [hzx]
    exact NeighborhoodRetraction.incl_mem_preimage.2 (hV x hx)
  · simp only [retractFixedPointIndex_of_not_isEuclideanNeighborhoodRetract hX]

/-- **The index of a restriction depends only on the fixed points it sees.** If the open sets `U`
and `W` contain the same fixed points of the self-map `f`, the restrictions of `f` to `U` and to
`W` have the same fixed-point index. -/
theorem retractFixedPointIndex_comp_subtypeVal_eq_of_forall_mem_iff (f : C(X, X))
    {U W : Opens X} (h : ∀ x, f x = x → (x ∈ U ↔ x ∈ W)) :
    (f.comp U.subtypeVal).retractFixedPointIndex =
      (f.comp W.subtypeVal).retractFixedPointIndex := by
  rw [← retractFixedPointIndex_comp_inclusion (inf_le_left : U ⊓ W ≤ U) _
      fun x hx ↦ ⟨x.property, (h x hx).1 x.property⟩,
    ← retractFixedPointIndex_comp_inclusion (inf_le_right : U ⊓ W ≤ W) _
      fun x hx ↦ ⟨(h x hx).2 x.property, x.property⟩]
  -- Both sides are `f` restricted to `U ⊓ W`, through the inclusions into `U` and into `W`.
  rfl

/-- **Additivity of the fixed-point index**: if the fixed set of `f : U → X` is compact and
covered by open subsets `V` and `W` of `U` with no fixed point in both, the fixed-point index of
`f` is the sum of the fixed-point indices of its restrictions to `V` and to `W`. -/
theorem retractFixedPointIndex_eq_add {V W : Opens X} (hVU : V ≤ U) (hWU : W ≤ U) (f : C(U, X))
    (hc : IsCompact {x | f x = x}) (hfix : ∀ x, f x = x → (x : X) ∈ V ∨ (x : X) ∈ W)
    (hVW : ∀ x, f x = x → (x : X) ∈ V → (x : X) ∉ W) :
    f.retractFixedPointIndex = (f.comp (inclusion hVU)).retractFixedPointIndex +
      (f.comp (inclusion hWU)).retractFixedPointIndex := by
  by_cases hX : IsEuclideanNeighborhoodRetract X
  · obtain ⟨_, ⟨ρ⟩⟩ := hX.exists_neighborhoodRetraction
    simp only [retractFixedPointIndex_eq_fixedPointIndex_transfer ρ, ρ.transfer_comp_inclusion]
    refine (ρ.transfer f).fixedPointIndex_eq_add _ _
      ((ρ.isCompact_setOf_transfer_apply_eq_iff f).2 hc) (fun z hz ↦ ?_) fun z hz hzV ↦ ?_
    · obtain ⟨x, hx, hzx⟩ := (ρ.transfer_apply_eq_iff f z).1 hz
      simpa only [hzx, NeighborhoodRetraction.incl_mem_preimage] using hfix x hx
    · obtain ⟨x, hx, hzx⟩ := (ρ.transfer_apply_eq_iff f z).1 hz
      rw [hzx, NeighborhoodRetraction.incl_mem_preimage] at hzV ⊢
      exact hVW x hx hzV
  · simp only [retractFixedPointIndex_of_not_isEuclideanNeighborhoodRetract hX, add_zero]

/-- Among the fixed points of `f : U → X`, let those in an open set `V ⊆ U` be exactly those in a
closed set `C`. If the fixed set of `f` is compact, so is the fixed set of its restriction to
`V`. -/
theorem isCompact_setOf_comp_inclusion_apply_eq {V : Opens X} (hVU : V ≤ U) (f : C(U, X))
    (hc : IsCompact {x | f x = x}) {C : Set X} (hC : IsClosed C)
    (hVC : ∀ x, f x = x → ((x : X) ∈ V ↔ (x : X) ∈ C)) :
    IsCompact {x | f.comp (inclusion hVU) x = x} := by
  rw [(IsEmbedding.inclusion hVU).isCompact_iff]
  convert hc.inter_right (hC.preimage continuous_subtypeVal) using 1
  ext x
  refine ⟨?_, fun ⟨hx, hxC⟩ ↦ ⟨⟨x, (hVC x hx).2 hxC⟩, hx, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨hy, (hVC _ hy).1 y.property⟩

/-- **Additivity of the fixed-point index over finitely many open sets**: if the fixed set of
`f : U → X` is compact and covered by open subsets `W i ⊆ U`, `i ∈ s`, no fixed point lying in two
of them, the fixed-point index of `f` is the sum of the fixed-point indices of its restrictions to
the `W i`. -/
theorem retractFixedPointIndex_eq_sum {ι : Type*} (s : Finset ι) {W : ι → Opens X}
    (hWU : ∀ i, W i ≤ U) (f : C(U, X)) (hc : IsCompact {x | f x = x})
    (hfix : ∀ x, f x = x → ∃ i ∈ s, (x : X) ∈ W i)
    (hW : ∀ x, f x = x → ∀ i ∈ s, ∀ j ∈ s, (x : X) ∈ W i → (x : X) ∈ W j → i = j) :
    f.retractFixedPointIndex = ∑ i ∈ s, (f.comp (inclusion (hWU i))).retractFixedPointIndex := by
  classical
  induction s using Finset.induction_on generalizing U W with
  | empty =>
    simp only [Finset.sum_empty]
    exact retractFixedPointIndex_eq_zero_of_forall_ne f fun x hx ↦ by simpa using hfix x hx
  | insert a s ha ih =>
    -- Split the fixed points between `W a` and the union `V` of the other `W i`, then apply the
    -- induction hypothesis to the restriction of `f` to `V`, cut down to the `W i ∩ V`.
    let V : Opens X := ⨆ i ∈ s, W i
    have hVU : V ≤ U := iSup₂_le fun i _ ↦ hWU i
    have hmemV (y : X) : y ∈ V ↔ ∃ i ∈ s, y ∈ W i := by simp [V]
    have hVa (x : U) (hx : f x = x) : (x : X) ∈ V ↔ (x : X) ∉ W a := by
      rw [hmemV]
      refine ⟨fun ⟨i, hi, hxi⟩ hxa ↦ ha ?_, fun hxa ↦ ?_⟩
      · exact hW x hx a (s.mem_insert_self a) i (s.mem_insert_of_mem hi) hxa hxi ▸ hi
      · obtain ⟨i, hi, hxi⟩ := hfix x hx
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact absurd hxi hxa
        · exact ⟨i, hi, hxi⟩
    have hWV (i : ι) : W i ⊓ V ≤ V := inf_le_right
    have hWVW (i : ι) : W i ⊓ V ≤ W i := inf_le_left
    rw [retractFixedPointIndex_eq_add (hWU a) hVU f hc
        (fun x hx ↦ (em ((x : X) ∈ W a)).imp id ((hVa x hx).2))
        (fun x hx hxa hxV ↦ (hVa x hx).1 hxV hxa),
      Finset.sum_insert ha, ih (W := fun i ↦ W i ⊓ V) hWV _
        (isCompact_setOf_comp_inclusion_apply_eq hVU f hc (W a).isOpen.isClosed_compl
          fun x hx ↦ hVa x hx)
        (fun x hx ↦ ?_) (fun x hx i hi j hj hxi hxj ↦ ?_)]
    · -- On `W i`, `i ∈ s`, every fixed point lies in `V`, so restricting to `W i ∩ V` does not
      -- change the index.
      refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
      rw [← (f.comp (inclusion (hWU i))).retractFixedPointIndex_comp_inclusion (hWVW i)
        fun x _ ↦ Opens.mem_inf.mpr ⟨x.property, (hmemV _).2 ⟨i, hi, x.property⟩⟩]
      -- Both restrictions to `W i ⊓ V` send a point `x` to `f x`.
      exact congrArg _ (ContinuousMap.ext fun _ ↦ rfl)
    · obtain ⟨i, hi, hxi⟩ := hfix _ hx
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact absurd hxi ((hVa _ hx).1 x.property)
      · exact ⟨i, hi, hxi, x.property⟩
    · exact hW _ hx i (s.mem_insert_of_mem hi) j (s.mem_insert_of_mem hj) hxi.1 hxj.1

/-- **Homotopy invariance of the fixed-point index**: maps `f₀, f₁ : U → X` joined by a homotopy
`H` whose fixed set `{(t, x) | H (t, x) = x}` is compact have the same fixed-point index. -/
theorem retractFixedPointIndex_eq_of_homotopy {f₀ f₁ : C(U, X)} (H : f₀.Homotopy f₁)
    (hH : IsCompact {p : unitInterval × U | H p = p.2}) :
    f₀.retractFixedPointIndex = f₁.retractFixedPointIndex := by
  by_cases hX : IsEuclideanNeighborhoodRetract X
  · obtain ⟨_, ⟨ρ⟩⟩ := hX.exists_neighborhoodRetraction
    simp only [retractFixedPointIndex_eq_fixedPointIndex_transfer ρ]
    exact fixedPointIndex_eq_of_homotopy _ (ρ.isCompact_setOf_transferHomotopy_apply_eq H hH)
  · simp only [retractFixedPointIndex_of_not_isEuclideanNeighborhoodRetract hX]

/-- **Normalization**: on a Euclidean neighbourhood retract, a constant map with value in `U` has
fixed-point index `1`. -/
@[simp]
theorem retractFixedPointIndex_const [h : IsEuclideanNeighborhoodRetract X] {c : X} (hc : c ∈ U) :
    (const U c).retractFixedPointIndex = 1 := by
  obtain ⟨_, ⟨ρ⟩⟩ := h.exists_neighborhoodRetraction
  rw [retractFixedPointIndex_eq_fixedPointIndex_transfer ρ, ρ.transfer_const]
  exact fixedPointIndex_const (NeighborhoodRetraction.incl_mem_preimage.2 hc)

/-- A constant map with value outside `U` has no fixed point, so it has fixed-point index zero. -/
@[simp]
theorem retractFixedPointIndex_const_of_notMem {c : X} (hc : c ∉ U) :
    (const U c).retractFixedPointIndex = 0 :=
  retractFixedPointIndex_eq_zero_of_forall_ne _ fun x hx ↦ by
    rw [const_apply] at hx
    exact hc (hx ▸ x.property)

/-- **Commutativity of the fixed-point index.** Let `X` and `Y` be Euclidean neighbourhood
retracts, and `F : X → Y` and `G : Y → X` maps continuous on open sets `U ⊆ X` and `V ⊆ Y`. The
composite `G ∘ F` restricts to a map `k : U' → X` on `U' = U ∩ F⁻¹(V)` and `F ∘ G` to a map
`l : V' → Y` on `V' = V ∩ G⁻¹(U)` (neither need map its domain into itself), and they have the
same fixed-point index: `i(G ∘ F) = i(F ∘ G)`. -/
theorem retractFixedPointIndex_comp_comm [hX : IsEuclideanNeighborhoodRetract X]
    [hY : IsEuclideanNeighborhoodRetract Y] {F : X → Y} {G : Y → X} {U' : Opens X}
    {V V' : Opens Y} (hF : ContinuousOn F U) (hG : ContinuousOn G V)
    (hU' : (U' : Set X) = (U : Set X) ∩ F ⁻¹' V) (hV' : (V' : Set Y) = (V : Set Y) ∩ G ⁻¹' U)
    (k : C(U', X)) (hk : ∀ x : U', k x = G (F x)) (l : C(V', Y)) (hl : ∀ y : V', l y = F (G y)) :
    k.retractFixedPointIndex = l.retractFixedPointIndex := by
  obtain ⟨_, ⟨ρ⟩⟩ := hX.exists_neighborhoodRetraction
  obtain ⟨_, ⟨σ⟩⟩ := hY.exists_neighborhoodRetraction
  rw [retractFixedPointIndex_eq_fixedPointIndex_transfer ρ,
    retractFixedPointIndex_eq_fixedPointIndex_transfer σ]
  exact ρ.fixedPointIndex_transfer_comp_comm σ hF hG hU' hV' k hk l hl

/-- **The fixed-point index is invariant under homeomorphisms.** Let `e : X ≃ₜ Y` be a
homeomorphism and `f : U → X` a continuous map of an open set `U ⊆ X`, the restriction of
`F : X → X`. The conjugate `e ∘ F ∘ e⁻¹` restricts to a map `g` of the open set `V = e(U)`, and `g`
has the fixed-point index of `f`. -/
theorem retractFixedPointIndex_eq_of_homeomorph {f : C(U, X)} {F : X → X}
    (hf : ∀ x : U, f x = F x) (e : X ≃ₜ Y) {V : Opens Y} (hV : (V : Set Y) = e.symm ⁻¹' U)
    {g : C(V, Y)} (hg : ∀ y : V, g y = e (F (e.symm y))) :
    g.retractFixedPointIndex = f.retractFixedPointIndex := by
  by_cases hX : IsEuclideanNeighborhoodRetract X
  · have hY := hX.of_homeomorph e
    have hF : ContinuousOn F U :=
      continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr hf)
    -- `f` is `e⁻¹ ∘ (e ∘ F)` on `U`, and `g` is `(e ∘ F) ∘ e⁻¹` on `V`.
    refine (retractFixedPointIndex_comp_comm (F := fun x ↦ e (F x)) (G := e.symm) (V := ⊤)
      (e.continuous.comp_continuousOn hF) e.symm.continuous.continuousOn (by simp)
      (by simp [hV]) f (fun x ↦ by simp [hf]) g hg).symm
  · have hY : ¬IsEuclideanNeighborhoodRetract Y := fun hY ↦ hX (hY.of_homeomorph e.symm)
    simp only [retractFixedPointIndex_of_not_isEuclideanNeighborhoodRetract hX,
      retractFixedPointIndex_of_not_isEuclideanNeighborhoodRetract hY]

/-- **The fixed-point index is invariant under homeomorphisms of open sets.** Let `X` and `Y` be
Euclidean neighbourhood retracts, `e` a homeomorphism from an open set `e.source ⊆ X` onto an open
set `e.target ⊆ Y`, and `f : U → X` a continuous map of an open set `U ⊆ X`, the restriction of
`F : X → X`, all of whose fixed points lie in `e.source`. The conjugate `e ∘ F ∘ e⁻¹` is defined on
the open set `V = e.target ∩ e⁻¹(U ∩ F⁻¹(e.source))`, and its restriction `g` to `V` has the
fixed-point index of `f`. For `Y` a finite-dimensional real vector space, such as the target of a
chart of a manifold, the index of `g` is `ContinuousMap.fixedPointIndex`
(`ContinuousMap.retractFixedPointIndex_eq_fixedPointIndex`). -/
theorem retractFixedPointIndex_eq_of_openPartialHomeomorph [IsEuclideanNeighborhoodRetract X]
    [IsEuclideanNeighborhoodRetract Y] {f : C(U, X)} {F : X → X} (hf : ∀ x : U, f x = F x)
    {e : OpenPartialHomeomorph X Y} (hfix : ∀ x : U, f x = x → (x : X) ∈ e.source) {V : Opens Y}
    (hV : (V : Set Y) = e.target ∩ e.symm ⁻¹' ((U : Set X) ∩ F ⁻¹' e.source)) {g : C(V, Y)}
    (hg : ∀ y : V, g y = e (F (e.symm y))) :
    g.retractFixedPointIndex = f.retractFixedPointIndex := by
  have hF : ContinuousOn F U := continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr hf)
  -- `f` restricted to `U₁ = U ∩ F⁻¹(e.source)` is `e⁻¹ ∘ (e ∘ F)`, and `g` is `(e ∘ F) ∘ e⁻¹`.
  obtain ⟨U₁, hU₁⟩ : ∃ W : Opens X, (W : Set X) = (U : Set X) ∩ F ⁻¹' e.source :=
    ⟨⟨_, hF.isOpen_inter_preimage U.isOpen e.open_source⟩, rfl⟩
  have hU₁U : U₁ ≤ U := fun x hx ↦ (hU₁.subset hx).1
  have hU₁' : (U₁ : Set X) = (U₁ : Set X) ∩ (fun x ↦ e (F x)) ⁻¹' e.target :=
    (inter_eq_left.2 fun x hx ↦ e.map_source (hU₁.subset hx).2).symm
  rw [← f.retractFixedPointIndex_comp_inclusion hU₁U fun x hx ↦ hU₁.superset
    ⟨x.property, by rw [mem_preimage, ← hf, hx]; exact hfix x hx⟩]
  refine (retractFixedPointIndex_comp_comm (F := fun x ↦ e (F x)) (V := ⟨e.target, e.open_target⟩)
    (e.continuousOn.comp (hF.mono hU₁U) fun x hx ↦ (hU₁.subset hx).2) e.continuousOn_symm hU₁'
    (hV.trans (by simp [hU₁])) _ (fun x ↦ ?_) g hg).symm
  -- The inclusion `U₁ → U` does not move points of `X`.
  rw [comp_apply, hf]
  exact (e.left_inv (hU₁.subset x.property).2).symm

/-- **The fixed-point index of a map into a subspace.** Let `A ⊆ X` be a subspace, both `X` and `A`
Euclidean neighbourhood retracts, and let `f : U → X`, the restriction of `F : X → X`, map an open
set `V ⊆ U` containing all its fixed points into `A`. Then `F` restricts to a map `g` of the open
subset `W = A ∩ V` of `A` into `A`, and `g` has the fixed-point index of `f`. -/
theorem retractFixedPointIndex_eq_of_mapsTo [IsEuclideanNeighborhoodRetract X] {A : Set X}
    [IsEuclideanNeighborhoodRetract A] {f : C(U, X)} {F : X → X} (hf : ∀ x : U, f x = F x)
    {V : Opens X} (hVU : V ≤ U) (hfix : ∀ x : U, f x = x → (x : X) ∈ V) (hVA : MapsTo F V A)
    {W : Opens A} (hW : (W : Set A) = Subtype.val ⁻¹' V) {g : C(W, A)}
    (hg : ∀ a : W, (g a : X) = F a) :
    g.retractFixedPointIndex = f.retractFixedPointIndex := by
  classical
  rw [← f.retractFixedPointIndex_comp_inclusion hVU hfix]
  have hF : ContinuousOn F U := continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr hf)
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · -- If `A` is empty, so is `V`, and neither map has a fixed point.
    have : IsEmpty V := ⟨fun y ↦ hA.false ⟨_, hVA y.property⟩⟩
    rw [retractFixedPointIndex_eq_zero_of_forall_ne g fun a ↦ hA.elim a.val,
      retractFixedPointIndex_eq_zero_of_forall_ne _ fun y ↦ isEmptyElim y]
  -- `f` on `V` is `ι ∘ G` and `g` is `G ∘ ι`, for the inclusion `ι : A → X` and the corestriction
  -- `G : X → A` of `F` on `V`.
  let G : X → A := fun y ↦ if hy : y ∈ V then ⟨F y, hVA hy⟩ else a₀
  have hGV (y : X) (hy : y ∈ V) : G y = ⟨F y, hVA hy⟩ := by simp [G, hy]
  have hG : ContinuousOn G V := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hc : Continuous fun y : V ↦ (⟨F y, hVA y.property⟩ : A) :=
      ((hF.mono hVU).domRestrict).subtype_mk _
    exact hc.congr fun y ↦ (hGV y y.property).symm
  refine retractFixedPointIndex_comp_comm (U := ⊤) (F := Subtype.val) (G := G)
    continuous_subtypeVal.continuousOn hG (by simp [hW]) (by simp) g (fun a ↦ ?_) _ fun y ↦ ?_
  · have ha : (a : A) ∈ (W : Set A) := a.property
    rw [hW] at ha
    exact Subtype.ext ((hg a).trans (congrArg Subtype.val (hGV _ ha)).symm)
  · rw [hGV _ y.property]
    exact hf _

/-! ### The fixed-point index of a self-map -/

/-- The **fixed-point index** of a continuous self-map `f` of a space `X`: the fixed-point index
`ContinuousMap.retractFixedPointIndex` of `f` on the open set `X` itself. When `X` is a compact
Euclidean neighbourhood retract, such as a compact manifold, its fixed set is compact, and the
index is a homotopy invariant of `f` (`ContinuousMap.globalFixedPointIndex_eq_of_homotopic`). It is
`0` when the fixed set `{x | f x = x}` is not compact, and when `X` is not a Euclidean
neighbourhood retract, so only under these two hypotheses is it Dold's index of `f`. -/
def globalFixedPointIndex (f : C(X, X)) : ℤ :=
  (f.comp ⟨((↑) : (⊤ : Opens X) → X), continuous_subtypeVal⟩).retractFixedPointIndex

/-- The fixed-point index of `f : X → X` is that of its restriction to the open set `X`. -/
theorem globalFixedPointIndex_def (f : C(X, X)) :
    f.globalFixedPointIndex =
      (f.comp ⟨((↑) : (⊤ : Opens X) → X), continuous_subtypeVal⟩).retractFixedPointIndex :=
  (rfl)

/-- A self-map without fixed points has fixed-point index zero. -/
theorem globalFixedPointIndex_eq_zero_of_forall_ne (f : C(X, X)) (h : ∀ x, f x ≠ x) :
    f.globalFixedPointIndex = 0 :=
  retractFixedPointIndex_eq_zero_of_forall_ne _ fun x ↦ h x

/-- **Homotopy invariance of the fixed-point index** of self-maps of a compact Hausdorff space:
homotopic maps have the same fixed-point index. -/
theorem globalFixedPointIndex_eq_of_homotopic [CompactSpace X] [T2Space X] {f g : C(X, X)}
    (h : f.Homotopic g) : f.globalFixedPointIndex = g.globalFixedPointIndex := by
  obtain ⟨H⟩ := h
  have : CompactSpace (⊤ : Opens X) := isCompact_iff_compactSpace.1 (by simpa using isCompact_univ)
  -- The fixed set of the restricted homotopy is closed in the compact space `[0, 1] × X`.
  exact retractFixedPointIndex_eq_of_homotopy (H.compContinuousMap _)
    (isClosed_eq (map_continuous _) (continuous_subtypeVal.comp continuous_snd)).isCompact

/-- **Commutativity of the fixed-point index of self-maps.** For maps `f : X → Y` and `g : Y → X`
between Euclidean neighbourhood retracts, the self-maps `g ∘ f` of `X` and `f ∘ g` of `Y` have the
same fixed-point index. In particular, if `X` is a retract of `Y` by maps `i : X → Y` and
`r : Y → X` with `r ∘ i = id`, every self-map `φ` of `X` has the index of the self-map
`i ∘ φ ∘ r` of `Y`. Both spaces must be Euclidean neighbourhood retracts: for `X` a point and `Y`
a space that is not one, `g ∘ f` is the identity of the point, with index `1`, while the index of
`f ∘ g` is `0` by convention. -/
theorem globalFixedPointIndex_comp_comm [IsEuclideanNeighborhoodRetract X]
    [IsEuclideanNeighborhoodRetract Y] (f : C(X, Y)) (g : C(Y, X)) :
    (g.comp f).globalFixedPointIndex = (f.comp g).globalFixedPointIndex := by
  rw [globalFixedPointIndex_def, globalFixedPointIndex_def]
  exact retractFixedPointIndex_comp_comm (U := ⊤) (V := ⊤) f.continuous.continuousOn
    g.continuous.continuousOn (by simp) (by simp) _ (fun _ ↦ rfl) _ fun _ ↦ rfl

/-- **Invariance of the fixed-point index of self-maps under conjugation.** For a homeomorphism
`e : X ≃ₜ Y` and a self-map `f` of `X`, the self-map `e ∘ f ∘ e⁻¹` of `Y` has the fixed-point
index of `f`. Unlike `ContinuousMap.globalFixedPointIndex_comp_comm`, this needs neither space to
be a Euclidean neighbourhood retract, since `X` is one exactly when `Y` is. -/
theorem globalFixedPointIndex_homeomorph_conj (e : X ≃ₜ Y) (f : C(X, X)) :
    (e.toContinuousMap.comp (f.comp e.symm.toContinuousMap)).globalFixedPointIndex =
      f.globalFixedPointIndex := by
  rw [globalFixedPointIndex_def, globalFixedPointIndex_def]
  exact retractFixedPointIndex_eq_of_homeomorph (F := f) (fun _ ↦ rfl) e (V := ⊤) (by simp)
    fun _ ↦ rfl

end ContinuousMap
