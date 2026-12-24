/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Chain.Deformation
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Chain deformation retractions along finite collapse strings

A finite collapse string `K ↘ P` of a complex `K` may delete vertices at every step, so the
intermediate precomplexes need not contain every singleton and carry no ordered chains as they
stand. Each precomplex `P` is an abstract simplicial complex on its own vertex set
`vertexSet P = {v | {v} ∈ P}` (`toVertexComplex`), whose faces are sent back to those of `P` by
`Subtype.val` (`map_val_toVertexComplex`).

An elementary collapse of `P` through a free pair `(σ, τ)` becomes, after transporting the free
pair along `Subtype.val` (`IsFreePair.map_iff_of_injective`), an elementary collapse of
`toVertexComplex P` onto a complex identified with `toVertexComplex (deletion P σ)` along the
inclusion of vertex sets; this gives a chain deformation
(`OrderedChainDeformation.ofIsFreePairVertex`) whether or not a vertex is deleted. Composing
along the string gives
`OrderedChainDeformation.nonempty_of_collapsesTo`: **every finite collapse string `K ↘ P`
yields a chain deformation retraction of the ordered chains of `K` onto those of
`toVertexComplex P`**, along `Subtype.val`, in every dimension and over every ring; its retraction
preserves the augmentation (`OrderedChainDeformation.augmentation_comp_retraction`).
-/

public section

noncomputable section

open Finsupp _root_.AbstractSimplicialComplex

universe u v

namespace TauCeti

open OrderedSimplicialChain _root_.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex (SimplicialMap)

variable {ι : Type u} [LinearOrder ι]

/- The ordered chains use the decidable equality of the order, also on vertex subtypes. -/
attribute [local instance 2000] LinearOrder.toDecidableEq

/-- The vertices of a precomplex: the points spanning a singleton face. -/
def vertexSet (P : _root_.PreAbstractSimplicialComplex ι) : Set ι := {v | {v} ∈ P}

omit [LinearOrder ι] in
@[simp]
theorem mem_vertexSet {P : _root_.PreAbstractSimplicialComplex ι} {v : ι} :
    v ∈ vertexSet P ↔ {v} ∈ P :=
  Iff.rfl

omit [LinearOrder ι] in
theorem vertexSet_mono {P Q : _root_.PreAbstractSimplicialComplex ι} (hQP : Q ≤ P) :
    vertexSet Q ⊆ vertexSet P := fun _ hv => hQP hv

omit [LinearOrder ι] in
/-- Every face of a precomplex consists of its vertices. -/
theorem coe_subset_vertexSet {P : _root_.PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ ∈ P) : (σ : Set ι) ⊆ vertexSet P := fun v hv =>
  (P.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

/-- A precomplex as an abstract simplicial complex on its own vertices. -/
@[expose] def toVertexComplex (P : _root_.PreAbstractSimplicialComplex ι) :
    _root_.AbstractSimplicialComplex (vertexSet P) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex (vertexSet P)
    (P.restrict (vertexSet P)) fun v => by
      rw [PreAbstractSimplicialComplex.mem_faces, PreAbstractSimplicialComplex.mem_restrict_iff,
        Finset.image_singleton]
      exact v.property

theorem toPreAbstractSimplicialComplex_toVertexComplex
    (P : _root_.PreAbstractSimplicialComplex ι) :
    (toVertexComplex P).toPreAbstractSimplicialComplex = P.restrict (vertexSet P) :=
  rfl

/-- Relabeling `toVertexComplex P` by `Subtype.val` gives back `P`. -/
theorem map_val_toVertexComplex (P : _root_.PreAbstractSimplicialComplex ι) :
    (toVertexComplex P).toPreAbstractSimplicialComplex.map Subtype.val = P :=
  SetLike.ext fun ω => by
    rw [toPreAbstractSimplicialComplex_toVertexComplex,
      PreAbstractSimplicialComplex.mem_map_restrict_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, coe_subset_vertexSet h⟩⟩

/-- The simplicial map `Subtype.val` from `toVertexComplex P` to a complex containing `P`. -/
@[expose] def vertexVal {K : _root_.PreAbstractSimplicialComplex ι}
    {P : _root_.PreAbstractSimplicialComplex ι} (hPK : P ≤ K) :
    SimplicialMap (toVertexComplex P).toPreAbstractSimplicialComplex K where
  toFun := Subtype.val
  map_face' σ hσ := hPK ((map_val_toVertexComplex P).le (mem_map_iff.mpr ⟨σ, hσ, rfl⟩))

@[simp]
theorem coe_vertexVal {K P : _root_.PreAbstractSimplicialComplex ι} (hPK : P ≤ K) :
    ⇑(vertexVal hPK) = Subtype.val :=
  rfl

/-- The inclusion of vertex sets as a simplicial map `toVertexComplex Q → toVertexComplex P`. -/
@[expose] def vertexInclusion {P Q : _root_.PreAbstractSimplicialComplex ι} (hQP : Q ≤ P) :
    SimplicialMap (toVertexComplex Q).toPreAbstractSimplicialComplex
      (toVertexComplex P).toPreAbstractSimplicialComplex where
  toFun := Set.inclusion (vertexSet_mono hQP)
  map_face' σ hσ := by
    rw [toPreAbstractSimplicialComplex_toVertexComplex,
      PreAbstractSimplicialComplex.mem_restrict_iff, Finset.image_image]
    rw [toPreAbstractSimplicialComplex_toVertexComplex,
      PreAbstractSimplicialComplex.mem_restrict_iff] at hσ
    exact hQP hσ

@[simp]
theorem coe_vertexInclusion {P Q : _root_.PreAbstractSimplicialComplex ι} (hQP : Q ≤ P) :
    ⇑(vertexInclusion hQP) = Set.inclusion (vertexSet_mono hQP) :=
  rfl

/-- The vertex inclusion followed by `Subtype.val` is `Subtype.val`. -/
theorem vertexVal_comp_vertexInclusion {K P Q : _root_.PreAbstractSimplicialComplex ι}
    (hPK : P ≤ K) (hQP : Q ≤ P) :
    (vertexVal hPK).comp (vertexInclusion hQP) = vertexVal (hQP.trans hPK) :=
  DFunLike.coe_injective (by
    rw [SimplicialMap.coe_comp, coe_vertexVal, coe_vertexInclusion, coe_vertexVal]
    rfl)

omit [LinearOrder ι] in
/-- A finite set of vertices of `P`, pulled back to the vertex type of `toVertexComplex P`. -/
private theorem image_val_preimage {s : Set ι} {σ : Finset ι} (hσ : (σ : Set ι) ⊆ s)
    [DecidableEq ι] :
    (σ.preimage Subtype.val Subtype.val_injective.injOn).image (Subtype.val : s → ι) = σ := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_preimage,
    Set.image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]

namespace OrderedChainDeformation

variable {κ : Type u} [LinearOrder κ] {K : _root_.AbstractSimplicialComplex ι}
  {L : _root_.AbstractSimplicialComplex κ} (R : Type v) [Ring R]

section MapEq

variable {f : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
  (hf : StrictMono f)
  (hL : L.toPreAbstractSimplicialComplex.map f = K.toPreAbstractSimplicialComplex)

include hL

private theorem map_lcomapDomain_of_map_eq {n : ℕ} (x : OrderedSimplicialChain K R n) :
    map R f n (lcomapDomain (M := R) (R := R) (cellEmbedding f hf)
      (cellEmbedding_injective f hf) x) = x := by
  rw [map_eq_lmapDomain_cellEmbedding R f hf]
  exact mapDomain_comapDomain _ (cellEmbedding_injective f hf) _ fun d _ =>
    mem_range_cellEmbedding f hf d (by rw [hL]; exact d.val.property)

variable {R} in
/-- **Relabeling.** If an increasing simplicial embedding `f : L → K` identifies `L` with `K`,
the chains of `K` deform onto those of `L` with zero homotopy. -/
def ofMapEq : OrderedChainDeformation R K L f where
  retraction _ := lcomapDomain (cellEmbedding f hf) (cellEmbedding_injective f hf)
  homotopy _ := 0
  retraction_comp_inclusion n := LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, map_eq_lmapDomain_cellEmbedding R f hf, LinearMap.id_apply]
    exact comapDomain_mapDomain _ (cellEmbedding_injective f hf) c
  boundary_comp_retraction n := LinearMap.ext fun c => by
    apply map_injective_of_strictMono R f hf n
    have hi := LinearMap.congr_fun (boundary_comp_map (R := R) f n)
      (lcomapDomain (M := R) (R := R) (cellEmbedding f hf) (cellEmbedding_injective f hf) c)
    simp only [LinearMap.comp_apply] at hi ⊢
    rw [← hi, map_lcomapDomain_of_map_eq R hf hL, map_lcomapDomain_of_map_eq R hf hL]
  inclusion_comp_retraction_zero := LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, map_lcomapDomain_of_map_eq R hf hL]
    simp
  inclusion_comp_retraction_succ _ := LinearMap.ext fun c => by
    rw [LinearMap.comp_apply, map_lcomapDomain_of_map_eq R hf hL]
    simp

end MapEq

variable {R}

variable (R) in
/-- **The chain deformation of an elementary collapse on canonical vertex sets.** For a free pair
`(σ, τ)` of a precomplex `P`, the chains of `toVertexComplex P` deform onto those of
`toVertexComplex (deletion P σ)` along the inclusion of vertex sets. The free pair is transported
to `toVertexComplex P` along `Subtype.val`; the collapse may delete a vertex. -/
def ofIsFreePairVertex {P : _root_.PreAbstractSimplicialComplex ι} {σ τ : Finset ι}
    (h : IsFreePair P σ τ) :
    OrderedChainDeformation R (toVertexComplex P) (toVertexComplex (deletion P σ))
      (vertexInclusion deletion_le) :=
  have hσ := image_val_preimage (coe_subset_vertexSet h.lower_mem)
  have hτ := image_val_preimage (coe_subset_vertexSet h.upper_mem)
  ofIsFreePair ((IsFreePair.map_iff_of_injective (σ := σ.preimage Subtype.val
      Subtype.val_injective.injOn) (τ := τ.preimage Subtype.val Subtype.val_injective.injOn)
      Subtype.val Subtype.val_injective).mp (by rw [map_val_toVertexComplex, hσ, hτ]; exact h))
    (fun _ _ hab => hab)
    (map_injective Subtype.val_injective (by
      simp only
      rw [map_map, coe_vertexInclusion, Set.val_comp_inclusion, map_val_toVertexComplex,
        map_deletion _ Subtype.val_injective, map_val_toVertexComplex, hσ]))

/-- **Every finite collapse string gives a chain deformation retraction.** If `K` collapses to
the precomplex `P` through finitely many elementary collapses, which may delete vertices, the
ordered chains of `K` deform onto those of `P` as an abstract complex on its own vertex set,
along `Subtype.val`. -/
theorem nonempty_of_collapsesTo {P : _root_.PreAbstractSimplicialComplex ι}
    (h : CollapsesTo K.toPreAbstractSimplicialComplex P) :
    Nonempty (OrderedChainDeformation R K (toVertexComplex P) (vertexVal h.le)) := by
  refine h.property_of_elementaryCollapsesTo
    (p := fun Q => ∃ hQ : Q ≤ K.toPreAbstractSimplicialComplex,
      Nonempty (OrderedChainDeformation R K (toVertexComplex Q) (vertexVal hQ)))
    (fun A B hAB hA => ?_) ⟨le_rfl, ⟨ofMapEq (fun _ _ hab => hab)
      (by rw [coe_vertexVal, map_val_toVertexComplex])⟩⟩ |>.elim fun _ hD => hD
  obtain ⟨σ, τ, hfree, -, hmem⟩ := hAB.exists_pair
  have hBA : B = deletion A σ := SetLike.ext fun ω => by
    rw [hmem, mem_deletion]
    exact (mem_deletion_of_isFreePair _ hfree).symm
  subst hBA
  obtain ⟨hA, ⟨D⟩⟩ := hA
  exact ⟨deletion_le.trans hA, ⟨(D.trans (ofIsFreePairVertex R hfree)).congr
    (vertexVal_comp_vertexInclusion _ _)⟩⟩

end OrderedChainDeformation

end TauCeti
