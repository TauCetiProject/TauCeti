/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Commutativity
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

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
(`TauCeti.NeighborhoodRetraction`) is an open set `W ⊆ E` with continuous maps `i : X → W` and
`r : W → X` such that `r ∘ i = id`. A map `f : U → X` is read in `E` as the map
`z ↦ i (f (r z))` of the open set `r⁻¹(U)` (`TauCeti.NeighborhoodRetraction.transfer`). Its fixed
points are the images under `i` of the fixed points of `f`
(`TauCeti.NeighborhoodRetraction.transfer_apply_eq_iff`), so it has a compact fixed set exactly
when `f` does.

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
  `ContinuousMap.retractFixedPointIndex_eq_add`).
* **Homotopy invariance** for homotopies with compact fixed set
  (`ContinuousMap.retractFixedPointIndex_eq_of_homotopy`).
* **Commutativity**: for maps `F : X → Y` and `G : Y → X` continuous on open sets `U ⊆ X` and
  `V ⊆ Y`, the composites `G ∘ F` on `U ∩ F⁻¹(V)` and `F ∘ G` on `V ∩ G⁻¹(U)` have the same
  index (`ContinuousMap.retractFixedPointIndex_comp_comm`), whether or not either composite maps
  its domain into itself. In particular the index is invariant under conjugation by a
  homeomorphism (`ContinuousMap.retractFixedPointIndex_eq_of_homeomorph`).

Open subsets of Euclidean neighbourhood retracts and spaces homeomorphic to them are again
Euclidean neighbourhood retracts (`TauCeti.NeighborhoodRetraction.restrict`,
`TauCeti.IsEuclideanNeighborhoodRetract.of_homeomorph`).

## Main definitions

* `TauCeti.NeighborhoodRetraction`: a retraction of an open subset of `E` onto a copy of `X`.
* `TauCeti.NeighborhoodRetraction.transfer`: a map `U → X` read in `E` through a neighbourhood
  retraction.
* `TauCeti.IsEuclideanNeighborhoodRetract`: the spaces with a neighbourhood retraction into some
  `ℝⁿ`.
* `ContinuousMap.retractFixedPointIndex`: the fixed-point index of a map `U → X` of an open subset
  of a Euclidean neighbourhood retract.

## Main results

* `TauCeti.NeighborhoodRetraction.fixedPointIndex_transfer_eq`: the index read through a
  neighbourhood retraction does not depend on it.
* `ContinuousMap.retractFixedPointIndex_eq_fixedPointIndex_transfer`: the index is the index read
  through any neighbourhood retraction.
* `ContinuousMap.retractFixedPointIndex_comp_comm`: the commutativity of the index for maps
  between two Euclidean neighbourhood retracts, on their natural partial domains.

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

/-- A **neighbourhood retraction** of a space `X` into a space `E`: an open set `W ⊆ E`, a
continuous map `i : X → W` and a continuous retraction `r : W → X` with `r ∘ i = id`. Then `i` is
an embedding and `X` is a retract of the open neighbourhood `W` of its image. When `E` is a
finite-dimensional real vector space, `X` is a Euclidean neighbourhood retract. -/
structure NeighborhoodRetraction (X : Type*) [TopologicalSpace X] (E : Type*)
    [TopologicalSpace E] where
  /-- The open neighbourhood of the image of `X`. -/
  nhd : Opens E
  /-- The inclusion of `X` into the neighbourhood. -/
  incl : C(X, nhd)
  /-- The retraction of the neighbourhood onto `X`. -/
  retract : C(nhd, X)
  retract_incl (x : X) : retract (incl x) = x

namespace NeighborhoodRetraction

attribute [simp] retract_incl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E E' : Type*}
  [TopologicalSpace E] [TopologicalSpace E']

/-- The inclusion of a neighbourhood retraction is an embedding. -/
theorem isEmbedding_incl (ρ : NeighborhoodRetraction X E) :
    IsEmbedding fun x ↦ (ρ.incl x : E) :=
  IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding (f := ρ.retract) ρ.retract_incl
    ρ.retract.continuous ρ.incl.continuous)

/-- The inclusion of a neighbourhood retraction is injective. -/
theorem incl_injective (ρ : NeighborhoodRetraction X E) : Injective fun x ↦ (ρ.incl x : E) :=
  ρ.isEmbedding_incl.injective

/-- The open set of points of the neighbourhood that the retraction sends into `U`. -/
def preimage (ρ : NeighborhoodRetraction X E) (U : Opens X) : Opens E :=
  ⟨Subtype.val '' (ρ.retract ⁻¹' U),
    ρ.nhd.isOpenEmbedding'.isOpenMap _ (U.isOpen.preimage ρ.retract.continuous)⟩

/-- A point of `E` lies in `ρ.preimage U` when it lies in the neighbourhood and retracts into
`U`. -/
theorem mem_preimage {ρ : NeighborhoodRetraction X E} {U : Opens X} {z : E} :
    z ∈ ρ.preimage U ↔ ∃ h : z ∈ ρ.nhd, ρ.retract ⟨z, h⟩ ∈ U := by
  simp [preimage]

/-- The image of `x` under the inclusion lies in `ρ.preimage U` exactly when `x ∈ U`. -/
@[simp]
theorem incl_mem_preimage {ρ : NeighborhoodRetraction X E} {U : Opens X} {x : X} :
    (ρ.incl x : E) ∈ ρ.preimage U ↔ x ∈ U := by
  simp [mem_preimage]

theorem preimage_le_nhd (ρ : NeighborhoodRetraction X E) (U : Opens X) : ρ.preimage U ≤ ρ.nhd :=
  fun _ hz ↦ (mem_preimage.1 hz).1

theorem preimage_mono (ρ : NeighborhoodRetraction X E) {U V : Opens X} (h : U ≤ V) :
    ρ.preimage U ≤ ρ.preimage V :=
  fun _ hz ↦ have ⟨hz, hU⟩ := mem_preimage.1 hz; mem_preimage.2 ⟨hz, h hU⟩

/-- The retraction, restricted to the points it sends into `U`. -/
def retractRestrict (ρ : NeighborhoodRetraction X E) (U : Opens X) : C(ρ.preimage U, U) where
  toFun z := ⟨ρ.retract ⟨z, ρ.preimage_le_nhd U z.property⟩, (mem_preimage.1 z.property).2⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_retractRestrict_apply (ρ : NeighborhoodRetraction X E) (U : Opens X)
    (z : ρ.preimage U) :
    (ρ.retractRestrict U z : X) = ρ.retract ⟨z, ρ.preimage_le_nhd U z.property⟩ :=
  (rfl)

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
    (z : ρ.preimage U) : ρ.transfer f z = z ↔ ∃ x : U, f x = x ∧ (z : E) = ρ.incl x :=
  ρ.incl_apply_retractRestrict_eq_iff f z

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

/-- Reading a map through `ρ` commutes with restricting it to an open subset. -/
theorem transfer_comp_inclusion (ρ : NeighborhoodRetraction X E) {U V : Opens X} (hVU : V ≤ U)
    (f : C(U, X)) :
    ρ.transfer (f.comp (ContinuousMap.inclusion hVU)) =
      (ρ.transfer f).comp (ContinuousMap.inclusion (ρ.preimage_mono hVU)) :=
  (rfl)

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
  have h : ρ.transferHomotopy H (t, z) = (z : E) ↔ ∃ x : U, H (t, x) = x ∧ (z : E) = ρ.incl x :=
    ρ.incl_apply_retractRestrict_eq_iff (fun x ↦ H (t, x)) z
  constructor
  · intro hp
    obtain ⟨x, hx, hz⟩ := h.1 hp
    exact ⟨(t, x), hx, Prod.ext rfl (Subtype.ext hz.symm)⟩
  · rintro ⟨⟨t', x⟩, hx, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h.2 ⟨x, hx, rfl⟩

/-! ### Constructions -/

/-- The identity neighbourhood retraction of a space onto itself, with neighbourhood the whole
space. -/
@[expose] def refl (E : Type*) [TopologicalSpace E] : NeighborhoodRetraction E E where
  nhd := ⊤
  incl := ⟨fun z ↦ ⟨z, trivial⟩, by fun_prop⟩
  retract := ⟨Subtype.val, continuous_subtypeVal⟩
  retract_incl _ := rfl

@[simp]
theorem refl_nhd (E : Type*) [TopologicalSpace E] : (refl E).nhd = ⊤ :=
  (rfl)

@[simp]
theorem coe_refl_incl_apply (E : Type*) [TopologicalSpace E] (z : E) :
    ((refl E).incl z : E) = z :=
  (rfl)

@[simp]
theorem refl_retract_apply (E : Type*) [TopologicalSpace E] (z : (refl E).nhd) :
    (refl E).retract z = z :=
  (rfl)

/-- Every point of an open set `U ⊆ E` retracts into `U` under the identity neighbourhood
retraction. -/
@[simp]
theorem refl_preimage (E : Type*) [TopologicalSpace E] (U : Opens E) : (refl E).preimage U = U :=
  Opens.ext (by ext z; simp [mem_preimage])

/-- A map `f : U → E` read through the identity neighbourhood retraction is `f` itself. -/
theorem transfer_refl {E : Type*} [TopologicalSpace E] {U : Opens E} (f : C(U, E)) :
    (refl E).transfer f = f.comp (ContinuousMap.inclusion (refl_preimage E U).le) :=
  (rfl)

/-- A neighbourhood retraction moved along a homeomorphism `e : E ≃ₜ E'` of the ambient spaces,
with neighbourhood the image of that of `ρ`. -/
@[expose] def transHomeomorph (ρ : NeighborhoodRetraction X E) (e : E ≃ₜ E') :
    NeighborhoodRetraction X E' where
  nhd := ⟨e.symm ⁻¹' ρ.nhd, ρ.nhd.isOpen.preimage e.symm.continuous⟩
  incl := ⟨fun x ↦ ⟨e (ρ.incl x), by simp⟩, by fun_prop⟩
  retract := ⟨fun w ↦ ρ.retract ⟨e.symm w, w.property⟩, by fun_prop⟩
  retract_incl x := by simp

@[simp]
theorem coe_transHomeomorph_nhd (ρ : NeighborhoodRetraction X E) (e : E ≃ₜ E') :
    ((ρ.transHomeomorph e).nhd : Set E') = e.symm ⁻¹' ρ.nhd :=
  (rfl)

@[simp]
theorem coe_transHomeomorph_incl_apply (ρ : NeighborhoodRetraction X E) (e : E ≃ₜ E') (x : X) :
    ((ρ.transHomeomorph e).incl x : E') = e (ρ.incl x) :=
  (rfl)

@[simp]
theorem transHomeomorph_retract_apply (ρ : NeighborhoodRetraction X E) (e : E ≃ₜ E')
    (w : (ρ.transHomeomorph e).nhd) :
    (ρ.transHomeomorph e).retract w = ρ.retract ⟨e.symm w, w.property⟩ :=
  (rfl)

/-- A neighbourhood retraction of `X` pulled back along a homeomorphism `e : Y ≃ₜ X`, with the same
neighbourhood. -/
@[expose] def homeomorphTrans (e : Y ≃ₜ X) (ρ : NeighborhoodRetraction X E) :
    NeighborhoodRetraction Y E where
  nhd := ρ.nhd
  incl := ρ.incl.comp e.toContinuousMap
  retract := e.symm.toContinuousMap.comp ρ.retract
  retract_incl y := by simp

@[simp]
theorem homeomorphTrans_nhd (e : Y ≃ₜ X) (ρ : NeighborhoodRetraction X E) :
    (homeomorphTrans e ρ).nhd = ρ.nhd :=
  (rfl)

@[simp]
theorem homeomorphTrans_incl_apply (e : Y ≃ₜ X) (ρ : NeighborhoodRetraction X E) (y : Y) :
    (homeomorphTrans e ρ).incl y = ρ.incl (e y) :=
  (rfl)

@[simp]
theorem homeomorphTrans_retract_apply (e : Y ≃ₜ X) (ρ : NeighborhoodRetraction X E)
    (w : (homeomorphTrans e ρ).nhd) : (homeomorphTrans e ρ).retract w = e.symm (ρ.retract w) :=
  (rfl)

/-- The restriction of a neighbourhood retraction of `X` to an open subset `V ⊆ X`, with the
neighbourhood `ρ.preimage V`. -/
@[expose] def restrict (ρ : NeighborhoodRetraction X E) (V : Opens X) :
    NeighborhoodRetraction V E where
  nhd := ρ.preimage V
  incl := ⟨fun x ↦ ⟨ρ.incl x, incl_mem_preimage.2 x.property⟩, by fun_prop⟩
  retract := ρ.retractRestrict V
  retract_incl x := Subtype.ext (by simp)

@[simp]
theorem restrict_nhd (ρ : NeighborhoodRetraction X E) (V : Opens X) :
    (ρ.restrict V).nhd = ρ.preimage V :=
  (rfl)

@[simp]
theorem coe_restrict_incl_apply (ρ : NeighborhoodRetraction X E) (V : Opens X) (x : V) :
    ((ρ.restrict V).incl x : E) = ρ.incl x :=
  (rfl)

@[simp]
theorem restrict_retract_apply (ρ : NeighborhoodRetraction X E) (V : Opens X)
    (w : (ρ.restrict V).nhd) : (ρ.restrict V).retract w = ρ.retractRestrict V w :=
  (rfl)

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
    exact ambientMap_of_mem ρ σ F _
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
    (fun z ↦ by rw [transfer_apply, ambientMap_ambientMap ρ σ ρ F G, hk]; rfl) _
    (fun z ↦ by rw [transfer_apply, ambientMap_ambientMap σ ρ σ G F, hl]; rfl)

/-- A map `f : U → X` extended by the identity outside `U` is continuous on `U`. -/
private theorem continuousOn_extend_val {U : Opens X} (f : C(U, X)) :
    ContinuousOn (Function.extend Subtype.val f id) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  ext x
  exact Subtype.val_injective.extend_apply _ _ x

/-- **The fixed-point index does not depend on the neighbourhood retraction**: a map `f : U → X`
of an open subset of `X` has the same fixed-point index read through any two neighbourhood
retractions of `X` into finite-dimensional real vector spaces. -/
theorem fixedPointIndex_transfer_eq (ρ : NeighborhoodRetraction X E₁)
    (σ : NeighborhoodRetraction X E₂) {U : Opens X} (f : C(U, X)) :
    (ρ.transfer f).fixedPointIndex = (σ.transfer f).fixedPointIndex :=
  -- `f` is `G ∘ F` on `U` and `F ∘ G` on `U` for `F = id` on `X` and `G` extending `f`.
  fixedPointIndex_transfer_comp_comm ρ σ (U := ⊤) (V := U) continuousOn_id
    (continuousOn_extend_val f) (by simp) (by simp) f
    (fun x ↦ (Subtype.val_injective.extend_apply _ _ x).symm) f
    (fun x ↦ (Subtype.val_injective.extend_apply _ _ x).symm)

end NeighborhoodRetraction

/-- A space `X` is a **Euclidean neighbourhood retract** when it admits a neighbourhood retraction
into some `ℝⁿ`: it is homeomorphic to a retract of an open subset of `ℝⁿ`. -/
class IsEuclideanNeighborhoodRetract (X : Type*) [TopologicalSpace X] : Prop where
  exists_neighborhoodRetraction :
    ∃ n : ℕ, Nonempty (NeighborhoodRetraction X (EuclideanSpace ℝ (Fin n)))

namespace NeighborhoodRetraction

variable {X : Type*} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A space with a neighbourhood retraction into a finite-dimensional real vector space is a
Euclidean neighbourhood retract. -/
theorem isEuclideanNeighborhoodRetract (ρ : NeighborhoodRetraction X E) :
    IsEuclideanNeighborhoodRetract X :=
  ⟨⟨_, ⟨ρ.transHomeomorph toEuclidean.toHomeomorph⟩⟩⟩

end NeighborhoodRetraction

namespace IsEuclideanNeighborhoodRetract

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A finite-dimensional real vector space is a Euclidean neighbourhood retract. -/
instance (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsEuclideanNeighborhoodRetract E :=
  (NeighborhoodRetraction.refl E).isEuclideanNeighborhoodRetract

/-- An open subset of a Euclidean neighbourhood retract is a Euclidean neighbourhood retract. -/
instance [h : IsEuclideanNeighborhoodRetract X] (V : Opens X) :
    IsEuclideanNeighborhoodRetract V :=
  have ⟨_, ⟨ρ⟩⟩ := h.exists_neighborhoodRetraction
  (ρ.restrict V).isEuclideanNeighborhoodRetract

/-- Being a Euclidean neighbourhood retract is invariant under homeomorphisms. -/
theorem of_homeomorph [h : IsEuclideanNeighborhoodRetract X] (e : X ≃ₜ Y) :
    IsEuclideanNeighborhoodRetract Y :=
  have ⟨_, ⟨ρ⟩⟩ := h.exists_neighborhoodRetraction
  (NeighborhoodRetraction.homeomorphTrans e.symm ρ).isEuclideanNeighborhoodRetract

end IsEuclideanNeighborhoodRetract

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
  retractFixedPointIndex_eq_zero_of_forall_ne _ fun x (hx : c = x) ↦ hc (hx ▸ x.property)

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

end ContinuousMap
