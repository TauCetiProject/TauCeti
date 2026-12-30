/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Monotone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell

import Mathlib.Tactic.TypeStar

/-!
# Maps of abstract simplicial complexes

A simplicial map is a map of ambient vertex types which sends every face to a face. The file
supplies the identity, composition, restriction to subcomplexes, and extension to a larger
complex, together with the connection to Mathlib's image complex
`PreAbstractSimplicialComplex.map`. A simplicial map that is increasing on the vertices of
a cell carries its increasing enumeration and deleted-vertex faces to those of the image cell.

Mutually inverse simplicial maps induce equivalences of ambient vertex types, cells of each
dimension, and the vertices of corresponding cells. The cell equivalences respect identity,
composition, and inversion.

A simplicial map is non-degenerate (`PreAbstractSimplicialComplex.SimplicialMap.IsNondegenerate`)
when it is injective on the vertices of every simplex, so that it collapses no simplex. This is
weaker than injectivity on the vertices of the complex: distinct simplices may have the same image,
as for a fold. Non-degenerate maps are closed under composition and contain the identities.

These maps are basic infrastructure for subdivision and geometric realization. We work with
`PreAbstractSimplicialComplex`, since constructions such as links and elementary collapses
naturally change the set of vertices represented by singleton faces.

## Main declarations

* `PreAbstractSimplicialComplex.SimplicialMap` is the bundled type of simplicial maps.
* `TauCeti.PreAbstractSimplicialComplex.SimplicialMap.vertexEquiv` gives the equivalence of
  ambient vertex types induced by inverse simplicial maps. The lemmas `vertexEquiv_apply` and
  `vertexEquiv_symm_apply` evaluate the forward and inverse maps.
* `AbstractSimplicialComplex.RealizationCell.map` sends a cell to an image cell of the same
  dimension when the map is injective on its vertices.
* `TauCeti.PreAbstractSimplicialComplex.SimplicialMap.cellEquiv` gives the equivalence of
  cells in a fixed dimension. The lemmas `cellEquiv_apply` and `cellEquiv_symm_apply`
  evaluate the forward and inverse maps. The lemmas `mem_cellEquiv_face` and
  `mem_cellEquiv_symm_face` characterize membership in the corresponding cells.
* `TauCeti.PreAbstractSimplicialComplex.SimplicialMap.cellVertexEquiv` gives the equivalence
  of the vertex subtypes of corresponding cells.
-/

public section

namespace PreAbstractSimplicialComplex

variable {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ]
variable {K K' : PreAbstractSimplicialComplex α}
variable {L L' : PreAbstractSimplicialComplex β}
variable {P : PreAbstractSimplicialComplex γ}
variable {P' : PreAbstractSimplicialComplex δ}

/-- A simplicial map between pre-abstract simplicial complexes is a map of their ambient vertex
types which sends faces to faces. -/
@[ext]
structure SimplicialMap (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) where
  /-- The map on the ambient vertex types. -/
  toFun : α → β
  /-- The image of every face is a face. -/
  map_face' : ∀ ⦃σ : Finset α⦄, σ ∈ K → σ.image toFun ∈ L

namespace SimplicialMap

instance : FunLike (SimplicialMap K L) α β where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    simp_all

@[simp]
theorem coe_mk (f : α → β) (hf) : ⇑(SimplicialMap.mk f hf : SimplicialMap K L) = f :=
  (rfl)

/-- A simplicial map sends a face to a face. -/
@[grind =>]
theorem map_face (f : SimplicialMap K L) {σ : Finset α} (hσ : σ ∈ K) :
    σ.image f ∈ L :=
  f.map_face' hσ

/-- A simplicial map sends a vertex tuple spanning a face to a vertex tuple spanning a face. -/
theorem image_comp_mem [DecidableEq α] {m : Type*} [Fintype m] (f : SimplicialMap K L)
    {g : m → α} (hg : Finset.univ.image g ∈ K) : Finset.univ.image (f ∘ g) ∈ L := by
  rw [← Finset.image_image]
  exact f.map_face hg

/-- A vertex map is simplicial exactly when its image complex is a subcomplex of the codomain. -/
theorem map_le_iff (f : α → β) :
    K.map f ≤ L ↔ ∀ ⦃σ : Finset α⦄, σ ∈ K → σ.image f ∈ L :=
  Set.image_subset_iff

/-- Construct a simplicial map from containment of the image complex in the codomain. -/
def ofMapLE (f : α → β) (h : K.map f ≤ L) : SimplicialMap K L where
  toFun := f
  map_face' := map_le_iff f |>.mp h

@[simp]
theorem coe_ofMapLE (f : α → β) (h : K.map f ≤ L) : ⇑(ofMapLE f h) = f :=
  (rfl)

/-- The image complex of a simplicial map is contained in its codomain. -/
theorem map_le (f : SimplicialMap K L) : K.map f ≤ L :=
  map_le_iff f |>.mpr fun _ hσ ↦ f.map_face hσ

/-- The identity simplicial map. -/
def id [DecidableEq α] (K : PreAbstractSimplicialComplex α) : SimplicialMap K K where
  toFun := _root_.id
  map_face' := by simp

@[simp]
theorem coe_id [DecidableEq α] : ⇑(id K) = _root_.id :=
  (rfl)

@[simp]
theorem id_apply [DecidableEq α] (x : α) : id K x = x :=
  (rfl)

/-- Composition of simplicial maps. -/
def comp (g : SimplicialMap L P) (f : SimplicialMap K L) : SimplicialMap K P where
  toFun := g ∘ f
  map_face' := by
    intro σ hσ
    rw [Finset.image_comp]
    exact g.map_face (f.map_face hσ)

@[simp]
theorem coe_comp (g : SimplicialMap L P) (f : SimplicialMap K L) :
    ⇑(g.comp f) = g ∘ f :=
  (rfl)

@[simp]
theorem comp_apply (g : SimplicialMap L P) (f : SimplicialMap K L) (x : α) :
    g.comp f x = g (f x) :=
  (rfl)

/-- Composing a simplicial map on the right with the identity leaves it unchanged. -/
@[simp]
theorem comp_id [DecidableEq α] (f : SimplicialMap K L) : f.comp (id K) = f := by
  apply DFunLike.coe_injective
  rw [coe_comp, coe_id, Function.comp_id]

/-- Composing a simplicial map on the left with the identity leaves it unchanged. -/
@[simp]
theorem id_comp (f : SimplicialMap K L) : (id L).comp f = f := by
  apply DFunLike.coe_injective
  rw [coe_comp, coe_id, Function.id_comp]

/-- Composition of simplicial maps is associative. -/
@[simp]
theorem comp_assoc [DecidableEq δ] (h : SimplicialMap P P') (g : SimplicialMap L P)
    (f : SimplicialMap K L) : (h.comp g).comp f = h.comp (g.comp f) := by
  apply DFunLike.coe_injective
  simp only [coe_comp, Function.comp_def]

/-- A simplicial map with a simplicial right inverse maps its source complex onto its target:
the target is the image complex of the source. -/
theorem map_eq_of_comp_eq_id [DecidableEq α] (f : SimplicialMap K L) (g : SimplicialMap L K)
    (hfg : f.comp g = id L) : K.map f = L := by
  refine le_antisymm f.map_le fun τ hτ => mem_map_iff.mpr ⟨τ.image g, g.map_face hτ, ?_⟩
  rw [Finset.image_image, ← coe_comp, hfg, coe_id, Finset.image_id]

/-- Restrict the domain of a simplicial map to a subcomplex. -/
def domainRestrict (f : SimplicialMap K L) (h : K' ≤ K) : SimplicialMap K' L where
  toFun := f
  map_face' := fun _ hσ ↦ f.map_face (h hσ)

@[simp]
theorem coe_domainRestrict (f : SimplicialMap K L) (h : K' ≤ K) :
    ⇑(f.domainRestrict h) = f :=
  (rfl)

/-- Regard a simplicial map as landing in a larger complex. -/
def codomainExtend (f : SimplicialMap K L) (h : L ≤ L') : SimplicialMap K L' where
  toFun := f
  map_face' := fun _ hσ ↦ h (f.map_face hσ)

@[simp]
theorem coe_codomainExtend (f : SimplicialMap K L) (h : L ≤ L') :
    ⇑(f.codomainExtend h) = f :=
  (rfl)

/-- Every vertex map is simplicial into its image complex. -/
def toImage (K : PreAbstractSimplicialComplex α) (f : α → β) : SimplicialMap K (K.map f) :=
  ofMapLE f le_rfl

@[simp]
theorem coe_toImage (K : PreAbstractSimplicialComplex α) (f : α → β) : ⇑(toImage K f) = f :=
  (rfl)

/-- The inclusion of a subcomplex, acting as the identity on the ambient vertex type. -/
def inclusion [DecidableEq α] (h : K ≤ K') : SimplicialMap K K' :=
  (id K).codomainExtend h

@[simp]
theorem coe_inclusion [DecidableEq α] (h : K ≤ K') : ⇑(inclusion h) = _root_.id :=
  (rfl)

@[simp]
theorem inclusion_apply [DecidableEq α] (h : K ≤ K') (x : α) : inclusion h x = x :=
  (rfl)

/-- The inclusion of a subcomplex is injective. -/
theorem inclusion_injective [DecidableEq α] (h : K ≤ K') : Function.Injective (inclusion h) := by
  rw [coe_inclusion]
  exact Function.injective_id

/-! ### Non-degenerate simplicial maps -/

/-- A simplicial map is **non-degenerate** when it is injective on the vertices of every simplex of
its source. -/
def IsNondegenerate (f : SimplicialMap K L) : Prop :=
  ∀ σ ∈ K, Set.InjOn f (σ : Set α)

/-- Unfold `PreAbstractSimplicialComplex.SimplicialMap.IsNondegenerate`. -/
theorem isNondegenerate_iff {f : SimplicialMap K L} :
    f.IsNondegenerate ↔ ∀ σ ∈ K, Set.InjOn f (σ : Set α) :=
  Iff.rfl

/-- A simplicial map is non-degenerate exactly when it preserves the dimension of every simplex. -/
theorem isNondegenerate_iff_card_image {f : SimplicialMap K L} :
    f.IsNondegenerate ↔ ∀ σ ∈ K, (σ.image f).card = σ.card :=
  forall₂_congr fun _ _ => Finset.card_image_iff.symm

/-- A non-degenerate simplicial map preserves the number of vertices of a simplex. -/
theorem IsNondegenerate.card_image {f : SimplicialMap K L} (hf : f.IsNondegenerate) {σ : Finset α}
    (hσ : σ ∈ K) : (σ.image f).card = σ.card :=
  isNondegenerate_iff_card_image.1 hf σ hσ

/-- A simplicial map which is injective on vertices is non-degenerate. -/
theorem isNondegenerate_of_injective {f : SimplicialMap K L} (hf : Function.Injective f) :
    f.IsNondegenerate :=
  fun _ _ => hf.injOn

/-- The identity simplicial map is non-degenerate. -/
theorem isNondegenerate_id [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    (id K).IsNondegenerate :=
  isNondegenerate_of_injective <| by simpa using Function.injective_id

/-- A composite of non-degenerate simplicial maps is non-degenerate. -/
theorem IsNondegenerate.comp {g : SimplicialMap L P} {f : SimplicialMap K L}
    (hg : g.IsNondegenerate) (hf : f.IsNondegenerate) : (g.comp f).IsNondegenerate := by
  intro σ hσ
  rw [coe_comp]
  exact (hg _ (f.map_face hσ)).comp (hf σ hσ) fun a ha =>
    Finset.mem_coe.2 (Finset.mem_image_of_mem f ha)

end SimplicialMap

end PreAbstractSimplicialComplex

namespace TauCeti.PreAbstractSimplicialComplex.SimplicialMap

variable {α β γ : Type*}

section Vertices

variable [DecidableEq α] [DecidableEq β]

variable {K : _root_.PreAbstractSimplicialComplex α} {L : _root_.PreAbstractSimplicialComplex β}
  (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K L)
  (g : _root_.PreAbstractSimplicialComplex.SimplicialMap L K)
  (hgf : g.comp f = _root_.PreAbstractSimplicialComplex.SimplicialMap.id K)
  (hfg : f.comp g = _root_.PreAbstractSimplicialComplex.SimplicialMap.id L)

/-- Mutually inverse simplicial maps give an equivalence of the ambient vertex types. -/
def vertexEquiv : α ≃ β where
  toFun := f
  invFun := g
  left_inv x := by simpa using DFunLike.congr_fun hgf x
  right_inv x := by simpa using DFunLike.congr_fun hfg x

/-- The forward vertex equivalence evaluates to the forward simplicial map. -/
@[simp]
theorem vertexEquiv_apply (x : α) : vertexEquiv f g hgf hfg x = f x :=
  (rfl)

/-- The inverse vertex equivalence evaluates to the inverse simplicial map. -/
@[simp]
theorem vertexEquiv_symm_apply (x : β) : (vertexEquiv f g hgf hfg).symm x = g x :=
  (rfl)

end Vertices

section Faces

variable {K : _root_.PreAbstractSimplicialComplex α}
variable {L : _root_.PreAbstractSimplicialComplex β}
variable {M : _root_.PreAbstractSimplicialComplex γ}

/-- A simplicial map with a left inverse is injective on vertices. -/
theorem injective_of_comp_eq_id [DecidableEq α] [DecidableEq β]
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K L)
    (g : _root_.PreAbstractSimplicialComplex.SimplicialMap L K)
    (hgf : g.comp f = _root_.PreAbstractSimplicialComplex.SimplicialMap.id K) :
    Function.Injective f :=
  Function.LeftInverse.injective (g := g)
    (fun x => by simpa using congrArg (fun k => k x) hgf)

/-- A simplicial map induces a monotone map between face posets by taking the image of every face.
-/
def faceOrderHom [DecidableEq β]
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K L) :
    SetLike.Face K →o SetLike.Face L where
  toFun σ := ⟨σ.val.image f, f.map_face σ.property⟩
  monotone' _ _ h := Finset.image_mono f h

@[simp]
theorem coe_faceOrderHom_apply [DecidableEq β]
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K L)
    (σ : SetLike.Face K) :
    (faceOrderHom f σ : Finset β) = σ.val.image f :=
  (rfl)

private theorem faceOrderHom_comp_apply [DecidableEq β] [DecidableEq γ]
    (g : _root_.PreAbstractSimplicialComplex.SimplicialMap L M)
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K L)
    (σ : SetLike.Face K) :
    faceOrderHom (g.comp f) σ = faceOrderHom g (faceOrderHom f σ) := by
  apply Subtype.ext
  rw [coe_faceOrderHom_apply, coe_faceOrderHom_apply, coe_faceOrderHom_apply]
  rw [← Finset.image_comp]
  exact congrArg (fun h : α → γ => σ.val.image h)
    (_root_.PreAbstractSimplicialComplex.SimplicialMap.coe_comp g f)

/-- Mapping face posets along the identity is the identity order homomorphism. -/
@[simp]
theorem faceOrderHom_id [DecidableEq α] :
    faceOrderHom (_root_.PreAbstractSimplicialComplex.SimplicialMap.id K) = OrderHom.id := by
  apply OrderHom.ext
  funext σ
  apply Subtype.ext
  rw [coe_faceOrderHom_apply]
  simp

/-- Mapping face posets along a composite is composition of the face-poset maps. -/
@[simp]
theorem faceOrderHom_comp [DecidableEq β] [DecidableEq γ]
    (g : _root_.PreAbstractSimplicialComplex.SimplicialMap L M)
    (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K L) :
    faceOrderHom (g.comp f) = (faceOrderHom g).comp (faceOrderHom f) := by
  apply OrderHom.ext
  funext σ
  exact faceOrderHom_comp_apply g f σ

end Faces

end TauCeti.PreAbstractSimplicialComplex.SimplicialMap

namespace AbstractSimplicialComplex.RealizationCell

variable {α β : Type*}
  {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} {n : ℕ}

section Map

variable [DecidableEq β]

/-- The image cell of a simplicial cell under a map injective on that cell's vertices. -/
def map (c : RealizationCell K n)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Set.InjOn f (↑c.val.val : Set α)) : RealizationCell L n :=
  ⟨TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f c.val, by
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
      Finset.card_image_of_injOn hf, c.property]⟩

/-- The face underlying the image cell is the image of the original face. -/
@[simp]
theorem map_face (c : RealizationCell K n)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Set.InjOn f (↑c.val.val : Set α)) :
    (c.map f hf).val =
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f c.val :=
  (rfl)

/-- The vertices of the image cell form the image of the original vertex set. -/
theorem coe_map_face (c : RealizationCell K n)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Set.InjOn f (↑c.val.val : Set α)) :
    (↑(c.map f hf).val.val : Set β) = f '' (↑c.val.val : Set α) := by
  simp [map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]

/-- The identity simplicial map fixes each cell. -/
@[simp]
theorem map_id [DecidableEq α] (c : RealizationCell K n) :
    c.map (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (by simp) = c := by
  apply Subtype.ext
  simp

/-- The inclusion of a subcomplex keeps the vertices of each cell. This is not a `simp` lemma:
`simp` proves it from `map_face`, `coe_faceOrderHom_apply` and `coe_inclusion`. -/
theorem val_val_map_inclusion [DecidableEq α] (c : RealizationCell K n)
    {K' : AbstractSimplicialComplex α}
    (h : K.toPreAbstractSimplicialComplex ≤ K'.toPreAbstractSimplicialComplex) :
    (c.map (PreAbstractSimplicialComplex.SimplicialMap.inclusion h)
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion_injective h).injOn).val.val =
        c.val.val := by
  refine Finset.coe_injective ?_
  rw [coe_map_face, PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion, Set.image_id]

/-- Mapping a cell successively agrees with mapping it along the composite simplicial map. -/
theorem map_map {γ : Type*} [DecidableEq γ] {P : AbstractSimplicialComplex γ}
    (c : RealizationCell K n)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Set.InjOn f (↑c.val.val : Set α))
    (g : PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex)
    (hg : Set.InjOn g (↑(c.val.val.image f) : Set β)) :
    (c.map f hf).map g (by simpa using hg) =
      c.map (g.comp f) (by
        simpa using hg.comp hf (fun _ ha => Finset.mem_image_of_mem f ha)) := by
  apply Subtype.ext
  simp [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom_comp]

end Map

variable [LinearOrder α] [LinearOrder β]

/-- A vertex map increasing on a cell carries its increasing enumeration to the increasing
enumeration of the image cell. -/
theorem vertexEmbedding_map (c : RealizationCell K n)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : StrictMonoOn f (↑c.val.val : Set α)) :
    ⇑(c.map f hf.injOn).vertexEmbedding = f ∘ c.vertexEmbedding := by
  have hmono : StrictMono (f ∘ c.vertexEmbedding) := fun i j hij =>
    hf (c.vertexEmbedding_mem i) (c.vertexEmbedding_mem j) (c.strictMono_vertexEmbedding hij)
  symm
  apply (hmono.range_inj_of_wellFoundedLT
    (c.map f hf.injOn).strictMono_vertexEmbedding).mp
  have himage : Finset.univ.image (f ∘ c.vertexEmbedding) =
      Finset.univ.image (c.map f hf.injOn).vertexEmbedding := by
    simp [← Finset.image_image]
  simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
    congrArg (fun s : Finset β => (s : Set β)) himage

/-- A vertex map increasing on a cell carries its `j`-th deleted-vertex face to the `j`-th
deleted-vertex face of the image cell. -/
theorem face_map (c : RealizationCell K (n + 1))
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : StrictMonoOn f (↑c.val.val : Set α)) (j : Fin (n + 2)) :
    (c.face j).map f (hf.mono (by simp)).injOn = (c.map f hf.injOn).face j := by
  have hj : StrictMonoOn f (↑(c.face j).val.val : Set α) := hf.mono (by simp)
  have h : ⇑((c.face j).map f hj.injOn).vertexEmbedding =
      ⇑((c.map f hf.injOn).face j).vertexEmbedding := by
    rw [vertexEmbedding_map _ f hj, vertexEmbedding_face, vertexEmbedding_face,
      vertexEmbedding_map _ f hf]
    rfl
  apply Subtype.ext
  apply Subtype.ext
  rw [← image_vertexEmbedding ((c.face j).map f hj.injOn), h, image_vertexEmbedding]

end AbstractSimplicialComplex.RealizationCell

namespace TauCeti.PreAbstractSimplicialComplex.SimplicialMap

variable {α β γ : Type*}

section Cells

open _root_.AbstractSimplicialComplex
open _root_.PreAbstractSimplicialComplex
open _root_.PreAbstractSimplicialComplex.SimplicialMap

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

variable {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
  {M : AbstractSimplicialComplex γ}
  (f : _root_.PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
  (g : _root_.PreAbstractSimplicialComplex.SimplicialMap
    L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
  (hgf : g.comp f = SimplicialMap.id K.toPreAbstractSimplicialComplex)
  (hfg : f.comp g = SimplicialMap.id L.toPreAbstractSimplicialComplex)

/-- Inverse simplicial maps give a dimension-preserving equivalence of cells.
The equivalence sends each cell to the image of its underlying face. -/
def cellEquiv (n : ℕ) : RealizationCell K n ≃ RealizationCell L n := by
  have hf := injective_of_comp_eq_id f g hgf
  have hg := injective_of_comp_eq_id g f hfg
  exact
    { toFun := fun c => c.map f hf.injOn
      invFun := fun c => c.map g hg.injOn
      left_inv := fun c => (c.map_map f hf.injOn g hg.injOn).trans (by
        simp only [hgf, RealizationCell.map_id])
      right_inv := fun c => (c.map_map g hg.injOn f hf.injOn).trans (by
        simp only [hfg, RealizationCell.map_id]) }

/-- The forward cell equivalence evaluates to the image cell under the simplicial map. -/
theorem cellEquiv_apply {n : ℕ} (c : RealizationCell K n) :
    cellEquiv f g hgf hfg n c = c.map f (injective_of_comp_eq_id f g hgf).injOn := by
  unfold cellEquiv
  rfl

/-- The face of the image cell is the image of its vertices. -/
@[simp]
theorem cellEquiv_face {n : ℕ} (c : RealizationCell K n) :
    (cellEquiv f g hgf hfg n c).val.val = c.val.val.image f := by
  rw [cellEquiv_apply, RealizationCell.map_face, coe_faceOrderHom_apply]

/-- An image vertex belongs to the image cell exactly when its preimage belongs to the cell. -/
@[simp↓]
theorem mem_cellEquiv_face {n : ℕ} (c : RealizationCell K n) (x : α) :
    f x ∈ (cellEquiv f g hgf hfg n c).val.val ↔ x ∈ c.val.val := by
  rw [cellEquiv_face, (injective_of_comp_eq_id f g hgf).mem_finset_image]

/-- The ambient vertex equivalence restricts to the vertices of a cell and its image. -/
def cellVertexEquiv {n : ℕ} (c : RealizationCell K n) :
    ↥c.val.val ≃ ↥(cellEquiv f g hgf hfg n c).val.val :=
  (vertexEquiv f g hgf hfg).subtypeEquiv fun x ↦ by
    rw [vertexEquiv_apply, mem_cellEquiv_face]

/-- Evaluation of the cell vertex equivalence on a vertex of the original cell. -/
theorem cellVertexEquiv_apply {n : ℕ} (c : RealizationCell K n) (x : ↥c.val.val) :
    cellVertexEquiv f g hgf hfg c x = ⟨f x, (mem_cellEquiv_face f g hgf hfg c x).2 x.property⟩ :=
  Subtype.ext (vertexEquiv_apply f g hgf hfg x)

/-- The underlying value of an image cell vertex is its image under the simplicial map. -/
@[simp]
theorem cellVertexEquiv_apply_val {n : ℕ} (c : RealizationCell K n) (x : ↥c.val.val) :
    (cellVertexEquiv f g hgf hfg c x).val = f x :=
  vertexEquiv_apply f g hgf hfg x

/-- The underlying value of an inverse image cell vertex is its image under the inverse map. -/
@[simp]
theorem cellVertexEquiv_symm_apply_val {n : ℕ} (c : RealizationCell K n)
    (x : ↥(cellEquiv f g hgf hfg n c).val.val) :
    ((cellVertexEquiv f g hgf hfg c).symm x).val = g x :=
  vertexEquiv_symm_apply f g hgf hfg x

/-- The inverse cell equivalence is obtained by exchanging the two simplicial maps. -/
theorem cellEquiv_symm (n : ℕ) :
    (cellEquiv f g hgf hfg n).symm = cellEquiv g f hfg hgf n :=
  -- The two cell maps swap when exchanging the simplicial maps. Proof irrelevance
  -- identifies the remaining proof fields.
  (rfl)

/-- The inverse cell equivalence evaluates to the image cell under the inverse simplicial map. -/
theorem cellEquiv_symm_apply {n : ℕ} (c : RealizationCell L n) :
    (cellEquiv f g hgf hfg n).symm c = c.map g (injective_of_comp_eq_id g f hfg).injOn := by
  rw [cellEquiv_symm, cellEquiv_apply]

/-- The face of an inverse image cell is the image under the inverse vertex map. -/
@[simp]
theorem cellEquiv_symm_face {n : ℕ} (c : RealizationCell L n) :
    ((cellEquiv f g hgf hfg n).symm c).val.val = c.val.val.image g := by
  rw [cellEquiv_symm, cellEquiv_face]

/-- The preimage of a vertex belongs to the inverse image cell exactly when the vertex belongs to
the target cell. -/
@[simp↓]
theorem mem_cellEquiv_symm_face {n : ℕ} (c : RealizationCell L n) (x : β) :
    g x ∈ ((cellEquiv f g hgf hfg n).symm c).val.val ↔ x ∈ c.val.val := by
  rw [cellEquiv_symm, mem_cellEquiv_face]

/-- The identity simplicial map fixes every cell. -/
@[simp]
theorem cellEquiv_id (n : ℕ) :
    cellEquiv (SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (id_comp _) (id_comp _) n = Equiv.refl (RealizationCell K n) :=
  Equiv.ext fun c => by
    rw [cellEquiv_apply, Equiv.refl_apply, RealizationCell.map_id]

/-- Cell equivalences compose in the same order as the simplicial maps. -/
theorem cellEquiv_comp
    (f' : _root_.PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (g' : _root_.PreAbstractSimplicialComplex.SimplicialMap
      M.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hgf' : g'.comp f' = SimplicialMap.id L.toPreAbstractSimplicialComplex)
    (hfg' : f'.comp g' = SimplicialMap.id M.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    cellEquiv (f'.comp f) (g.comp g')
      (by rw [comp_assoc, ← comp_assoc g' f' f, hgf', id_comp, hgf])
      (by rw [comp_assoc, ← comp_assoc f g g', hfg, id_comp, hfg']) n =
      (cellEquiv f g hgf hfg n).trans (cellEquiv f' g' hgf' hfg' n) :=
  Equiv.ext fun c => by
    simp only [Equiv.trans_apply, cellEquiv_apply]
    exact (c.map_map f (injective_of_comp_eq_id f g hgf).injOn f'
      (injective_of_comp_eq_id f' g' hgf').injOn).symm

end Cells

end TauCeti.PreAbstractSimplicialComplex.SimplicialMap
