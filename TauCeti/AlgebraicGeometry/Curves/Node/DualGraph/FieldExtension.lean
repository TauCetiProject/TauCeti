/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Iso
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Scheme.ConstantOnClosed

/-!
# Dual graphs under field extension

`CategoryTheory.IsPullback.dualGraphIso` identifies the unmarked dual graphs of a prestable curve
over an algebraically closed field `K` and its scalar extension to a separably closed field `L`,
using `IdealSheafData.isPullback_blowupMapOfEq_of_flat` for the node blowup and flat base change
for `H¹`. `CategoryTheory.IsPullback.dualGraphIsoOfMarking` is the same isomorphism between the
dual graphs with markings, when `g` carries the marked points of `Y` to those of `X`.
The componentwise invariance in `Scheme.isRationalTail_iff_of_isPullback` and
`Scheme.isRationalBridge_iff_of_isPullback` uses `DualGraph.Iso.isRationalTail_vertexEquiv_iff`
and `DualGraph.Iso.isRationalBridge_vertexEquiv_iff`.
-/

public section
noncomputable section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

local notation "scalarMap" K:arg L:arg => Spec.map (CommRingCat.ofHom (algebraMap K L))

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of L))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
    (scalarMap K L))

variable [PrestableFamily (X ↘ Spec (.of K))] [PrestableFamily (Y ↘ Spec (.of L))]
  [IsSepClosed L]

section

variable [IsAlgClosed K]

include H in
private def nodeEquivOfIsPullback :
    (Y.dualGraph (K := L) (ι := Empty) Empty.elim).Edge ≃
      (X.dualGraph (K := K) (ι := Empty) Empty.elim).Edge := by
  classical
  have hs : (((Y ↘ Spec (.of L)).smoothLocus : Set Y)ᶜ) =
      g ⁻¹' (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) := by
    rw [← Y.support_singularLocus_eq_compl_smoothLocus,
      ← X.support_singularLocus_eq_compl_smoothLocus,
      singularLocus_eq_comap_of_isPullback H, IdealSheafData.support_comap]
    rw [TopologicalSpace.Closeds.coe_preimage]
  have hc {x : X} (hx : x ∈ ((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) :=
    X.isClosed_singleton_of_mem_compl_smoothLocus
      PrestableFamily.atWorstNodalOfRelativeDimensionOne hx
  have hm (y : ↥(((Y ↘ Spec (.of L)).smoothLocus : Set Y)ᶜ)) :
      g y ∈ (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) :=
    Set.mem_preimage.mp (hs ▸ y.property)
  refine (Y.dualGraphEdgeEquiv (K := L) Empty.elim).trans
    (Equiv.trans ?_ (X.dualGraphEdgeEquiv (K := K) Empty.elim).symm)
  refine Equiv.ofBijective (fun y ↦ ⟨g y, hm y⟩) ⟨?_, ?_⟩
  · intro y z hyz
    obtain ⟨t, _, ht⟩ := H.existsUnique_preimage_of_isClosed_singleton (hc (hm z))
    exact Subtype.ext ((ht y (congrArg Subtype.val hyz)).trans (ht z rfl).symm)
  · intro x
    obtain ⟨y, hy, _⟩ := H.existsUnique_preimage_of_isClosed_singleton (hc x.property)
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    rw [hs, Set.mem_preimage, hy]
    exact x.property

@[simp]
private theorem nodeEquivOfIsPullback_apply (y : (Y.dualGraph (K := L) Empty.elim).Edge) :
    (X.dualGraphEdgeEquiv Empty.elim (nodeEquivOfIsPullback H y) : X) =
      g (Y.dualGraphEdgeEquiv Empty.elim y) := by
  rw [nodeEquivOfIsPullback, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val (congrFun (Equiv.coe_ofBijective _ _) _)

end

variable {b : (Y.singularLocus L).blowup ⟶ (X.singularLocus K).blowup}

omit [IsSepClosed L] in
private theorem genus_blowupComponent_eq_of_isPullback
    (hB : IsPullback b
      ((Y.singularLocus L).blowupToBase ≫ (Y ↘ Spec (.of L)))
      ((X.singularLocus K).blowupToBase ≫ (X ↘ Spec (.of K)))
      (scalarMap K L))
    (v : irreducibleComponents (X.singularLocus K).blowup)
    (w : irreducibleComponents (Y.singularLocus L).blowup)
    (hw : (w : Set _) = b ⁻¹' (v : Set _)) :
    (Y.blowupComponent w).toScheme.genus L = (X.blowupComponent v).toScheme.genus K := by
  have he : Y.blowupComponent w = b ⁻¹ᵁ X.blowupComponent v := by
    ext1
    simpa only [Hom.coe_preimage, coe_blowupComponent] using hw
  have h := IsOpenImmersion.isPullback
    (b.resLE (X.blowupComponent v) (Y.blowupComponent w) he.le) _ _ _
    (Hom.resLE_comp_ι b he.le).symm (by simpa only [Opens.opensRange_ι] using he.symm)
  apply genus_eq_of_isPullback_of_isProper
  simpa only [blowupComponent_over] using h.paste_vert hB

section

variable [IsSepClosed K]

omit [Algebra K L] in
private theorem ends_eq_of_isPullback
    (hB : IsPullback (Y.singularLocus L).blowupToBase b g
      (X.singularLocus K).blowupToBase)
    (v : (Y.dualGraph (K := L) (ι := Empty) Empty.elim).Vertex →
      (X.dualGraph (K := K) (ι := Empty) Empty.elim).Vertex)
    (hv : ∀ w, (Y.dualGraphVertexEquiv (K := L) Empty.elim w : Set _) =
      b ⁻¹' (X.dualGraphVertexEquiv (K := K) Empty.elim (v w) : Set _))
    (y : (Y.dualGraph (K := L) (ι := Empty) Empty.elim).Edge)
    (x : (X.dualGraph (K := K) (ι := Empty) Empty.elim).Edge)
    (hx : g (Y.dualGraphEdgeEquiv (K := L) Empty.elim y) =
      X.dualGraphEdgeEquiv (K := K) Empty.elim x) :
    (X.dualGraph (K := K) (ι := Empty) Empty.elim).ends x =
      ((Y.dualGraph (K := L) (ι := Empty) Empty.elim).ends y).map v := by
  let y' := Y.dualGraphEdgeEquiv (K := L) Empty.elim y
  let x' := X.dualGraphEdgeEquiv (K := K) Empty.elim x
  have hb (i : Fin 2) :
      (X.singularLocus K).blowupToBase (b (Y.branchPointEquiv y' i)) = x'.val := by
    rw [← Hom.comp_apply, ← hB.w, Hom.comp_apply, blowupToBase_branchPointEquiv, hx]
  let j (i : Fin 2) := (X.branchPointEquiv x').symm ⟨b (Y.branchPointEquiv y' i), hb i⟩
  have hj (i : Fin 2) : (X.branchPointEquiv x' (j i)).val = b (Y.branchPointEquiv y' i) :=
    congrArg Subtype.val ((X.branchPointEquiv x').apply_symm_apply _)
  have hsurj : Function.Surjective j := by
    intro k
    obtain ⟨z, hz, hzk⟩ := Scheme.exists_preimage_of_isPullback hB y'.val
      (X.branchPointEquiv x' k).val (by rw [blowupToBase_branchPointEquiv]; exact hx)
    let i := (Y.branchPointEquiv y').symm ⟨z, hz⟩
    have hi : (Y.branchPointEquiv y' i).val = z :=
      congrArg Subtype.val ((Y.branchPointEquiv y').apply_symm_apply _)
    exact ⟨i, (X.branchPointEquiv x').injective (Subtype.ext ((hj i).trans (hi ▸ hzk)))⟩
  have hne : j 0 ≠ j 1 :=
    ((Fintype.bijective_iff_surjective_and_card j).2 ⟨hsurj, rfl⟩).1.ne zero_ne_one
  apply Y.ends_eq_map_of_branchPointEquiv Empty.elim (e := y) (d := x) (v := v) hne
  intro i
  rw [hj]
  have hm := Y.branchPointEquiv_mem_dualGraph_endpoint Empty.elim y i
  rw [hv] at hm
  exact hm

private def vertexEquivOfIsPullback
    (hb : IsPullback (Y.singularLocus L).blowupToBase b g (X.singularLocus K).blowupToBase) :
    (Y.dualGraph (K := L) Empty.elim).Vertex ≃ (X.dualGraph (K := K) Empty.elim).Vertex :=
  let h := bijOn_preimage_irreducibleComponents_of_isSepClosed (hb.flip.paste_vert H)
  (Y.dualGraphVertexEquiv Empty.elim).trans
    ((Equiv.ofBijective _ h.bijective).symm.trans (X.dualGraphVertexEquiv Empty.elim).symm)

private theorem vertexEquivOfIsPullback_eq_iff
    (hb : IsPullback (Y.singularLocus L).blowupToBase b g (X.singularLocus K).blowupToBase)
    {w : (Y.dualGraph (K := L) Empty.elim).Vertex} {v : (X.dualGraph (K := K) Empty.elim).Vertex} :
    vertexEquivOfIsPullback H hb w = v ↔
      (Y.dualGraphVertexEquiv Empty.elim w : Set _) =
        b ⁻¹' (X.dualGraphVertexEquiv Empty.elim v : Set _) := by
  rw [vertexEquivOfIsPullback]
  simp only [Equiv.trans_apply, Equiv.symm_apply_eq, Subtype.ext_iff, Equiv.coe_ofBijective,
    Set.MapsTo.val_restrict_apply]

end

include H in
omit [IsSepClosed L] in
private theorem isPullback_blowupMap_singularLocus :
    IsPullback (Y.singularLocus L).blowupToBase
      ((X.singularLocus K).blowupMapOfEq (singularLocus_eq_comap_of_isPullback H))
      g (X.singularLocus K).blowupToBase := by
  have : Flat (scalarMap K L) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have : Flat g := MorphismProperty.of_isPullback H.flip ‹_›
  exact (X.singularLocus K).isPullback_blowupMapOfEq_of_flat
    (singularLocus_eq_comap_of_isPullback H)

variable [IsAlgClosed K]

/-- From an algebraically closed field `K` to a separably closed extension `L`, a scalar-extension
pullback of prestable curves identifies their unmarked dual graphs. The canonical map of blowups
identifies vertices by preimage, and `g` identifies nodes by image. -/
def _root_.CategoryTheory.IsPullback.dualGraphIso :
    (Y.dualGraph (K := L) Empty.elim).Iso (X.dualGraph (K := K) Empty.elim) where
  vertexEquiv := vertexEquivOfIsPullback H (isPullback_blowupMap_singularLocus H)
  edgeEquiv := nodeEquivOfIsPullback H
  ends_edgeEquiv y := ends_eq_of_isPullback (isPullback_blowupMap_singularLocus H) _
    (fun _ ↦ (vertexEquivOfIsPullback_eq_iff H (isPullback_blowupMap_singularLocus H)).1 rfl) y _
    (nodeEquivOfIsPullback_apply H y).symm
  genus_vertexEquiv w :=
    let hb := isPullback_blowupMap_singularLocus H
    (X.dualGraph_genus Empty.elim (vertexEquivOfIsPullback H hb w)).trans <|
      (genus_blowupComponent_eq_of_isPullback (hb.flip.paste_vert H) _ _
        ((vertexEquivOfIsPullback_eq_iff H hb).1 rfl)).symm.trans
          (Y.dualGraph_genus Empty.elim w).symm
  vertexEquiv_marking i := i.elim

/-- The edge map of `dualGraphIso` sends a node to its image under `g`. -/
@[simp]
theorem _root_.CategoryTheory.IsPullback.dualGraphIso_edgeEquiv_apply
    (y : (Y.dualGraph (K := L) Empty.elim).Edge) :
    (X.dualGraphEdgeEquiv Empty.elim (H.dualGraphIso.edgeEquiv y) : X) =
      g (Y.dualGraphEdgeEquiv Empty.elim y) :=
  nodeEquivOfIsPullback_apply H y

/-- The vertex map of `dualGraphIso` identifies components of the blowups by
preimage under the induced map of blowups. -/
@[simp]
theorem _root_.CategoryTheory.IsPullback.dualGraphIso_vertexEquiv_coe
    (w : (Y.dualGraph (K := L) Empty.elim).Vertex) :
    ((X.singularLocus K).blowupMapOfEq (singularLocus_eq_comap_of_isPullback H)) ⁻¹'
      (X.dualGraphVertexEquiv Empty.elim (H.dualGraphIso.vertexEquiv w) : Set _) =
        (Y.dualGraphVertexEquiv Empty.elim w : Set _) :=
  ((vertexEquivOfIsPullback_eq_iff H (isPullback_blowupMap_singularLocus H)).1 rfl).symm

section Marking

variable {ι : Type*} (pY : ι → (Y ↘ Spec (.of L)).smoothLocus)
  (pX : ι → (X ↘ Spec (.of K)).smoothLocus)

/-- The vertex map of `dualGraphIso`, between the dual graphs with markings `pY` and `pX`. -/
private def markedVertexEquiv : (Y.dualGraph pY).Vertex ≃ (X.dualGraph pX).Vertex :=
  (Y.dualGraphVertexEquiv pY).trans <| (Y.dualGraphVertexEquiv (K := L) Empty.elim).symm.trans <|
    H.dualGraphIso.vertexEquiv.trans <|
      (X.dualGraphVertexEquiv (K := K) Empty.elim).trans (X.dualGraphVertexEquiv pX).symm

/-- The edge map of `dualGraphIso`, between the dual graphs with markings `pY` and `pX`. -/
private def markedEdgeEquiv : (Y.dualGraph pY).Edge ≃ (X.dualGraph pX).Edge :=
  (Y.dualGraphEdgeEquiv pY).trans <| (Y.dualGraphEdgeEquiv (K := L) Empty.elim).symm.trans <|
    H.dualGraphIso.edgeEquiv.trans <|
      (X.dualGraphEdgeEquiv (K := K) Empty.elim).trans (X.dualGraphEdgeEquiv pX).symm

omit [IsAlgClosed K] in
/-- The dual graphs of a curve with two choices of markings have the same components and nodes,
so they have the same ends of corresponding edges. -/
private theorem map_ends_dualGraph_eq {ι' : Type*} {Z : Scheme.{u}}
    {M : Type u} [Field M] [IsSepClosed M] [Z.Over (Spec (.of M))]
    [PrestableFamily (Z ↘ Spec (.of M))] (p : ι → (Z ↘ Spec (.of M)).smoothLocus)
    (p' : ι' → (Z ↘ Spec (.of M)).smoothLocus) (e : (Z.dualGraph p).Edge) :
    ((Z.dualGraph p).ends e).map (Z.dualGraphVertexEquiv p) =
      ((Z.dualGraph p').ends ((Z.dualGraphEdgeEquiv p').symm (Z.dualGraphEdgeEquiv p e))).map
        (Z.dualGraphVertexEquiv p') := by
  simp only [DualGraph.ends_def, Sym2.map_mk, dualGraphVertexEquiv_endpoint]
  rw [Equiv.apply_symm_apply]

/-- The edge map `markedEdgeEquiv` carries the ends of an edge to the ends of its image under
`markedVertexEquiv`, after mapping the vertices of `X` to the components of its blowup. -/
private theorem map_ends_markedEdgeEquiv (e : (Y.dualGraph pY).Edge) :
    ((X.dualGraph pX).ends (markedEdgeEquiv H pY pX e)).map (X.dualGraphVertexEquiv pX) =
      ((Y.dualGraph pY).ends e).map
        (fun w ↦ X.dualGraphVertexEquiv pX (markedVertexEquiv H pY pX w)) := by
  let e' := (Y.dualGraphEdgeEquiv (K := L) Empty.elim).symm (Y.dualGraphEdgeEquiv pY e)
  have hX := map_ends_dualGraph_eq pX (ι' := Empty) Empty.elim (markedEdgeEquiv H pY pX e)
  have hY := map_ends_dualGraph_eq pY (ι' := Empty) Empty.elim e
  have hf := congrArg (Sym2.map (X.dualGraphVertexEquiv (K := K) Empty.elim))
    (H.dualGraphIso.ends_edgeEquiv e')
  have he : (X.dualGraphEdgeEquiv (K := K) Empty.elim).symm
      (X.dualGraphEdgeEquiv pX (markedEdgeEquiv H pY pX e)) = H.dualGraphIso.edgeEquiv e' := by
    simp only [markedEdgeEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply, e']
  rw [hX, he, hf, Sym2.map_map]
  have hp' : (fun w ↦ X.dualGraphVertexEquiv pX (markedVertexEquiv H pY pX w)) =
      ((X.dualGraphVertexEquiv (K := K) Empty.elim) ∘ H.dualGraphIso.vertexEquiv ∘
        (Y.dualGraphVertexEquiv (K := L) Empty.elim).symm) ∘ Y.dualGraphVertexEquiv pY := by
    funext w
    simp only [markedVertexEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
      Function.comp_apply]
  rw [hp']
  conv_rhs => rw [← Sym2.map_map, hY]
  simp only [Sym2.map_map]
  congr 1
  funext v
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- The vertex map `markedVertexEquiv` preserves genera. -/
private theorem genus_markedVertexEquiv (w : (Y.dualGraph pY).Vertex) :
    (X.dualGraph pX).genus (markedVertexEquiv H pY pX w) = (Y.dualGraph pY).genus w := by
  have h := H.dualGraphIso.genus_vertexEquiv
    ((Y.dualGraphVertexEquiv (K := L) Empty.elim).symm (Y.dualGraphVertexEquiv pY w))
  have hv : X.dualGraphVertexEquiv pX (markedVertexEquiv H pY pX w) =
      X.dualGraphVertexEquiv (K := K) Empty.elim (H.dualGraphIso.vertexEquiv
        ((Y.dualGraphVertexEquiv (K := L) Empty.elim).symm (Y.dualGraphVertexEquiv pY w))) := by
    simp only [markedVertexEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  simp only [dualGraph_genus] at h ⊢
  -- The genus of a component depends on it through instances, so the components are
  -- replaced by `congrArg` rather than `rw`.
  exact (congrArg (fun a ↦ (X.blowupComponent a).toScheme.genus K) hv).trans <| h.trans <|
    congrArg (fun a ↦ (Y.blowupComponent a).toScheme.genus L) (Equiv.apply_symm_apply _ _)

/-- When `g` carries the marked points of `Y` to those of `X`, the vertex map `markedVertexEquiv`
carries the markings of `Y` to those of `X`. -/
private theorem markedVertexEquiv_marking (hp : ∀ i, g (pY i) = pX i) (i : ι) :
    X.dualGraphVertexEquiv pX ((X.dualGraph pX).marking i) =
      X.dualGraphVertexEquiv pX (markedVertexEquiv H pY pX ((Y.dualGraph pY).marking i)) := by
  obtain ⟨c, hc⟩ := (Y.surjective_blowupToBase_singularLocus (K := L)
    PrestableFamily.atWorstNodalOfRelativeDimensionOne).surj (pY i).val
  have hcw : c ∈ ((Y.dualGraphVertexEquiv (K := L) Empty.elim
      ((Y.dualGraphVertexEquiv (K := L) Empty.elim).symm
        (Y.dualGraphVertexEquiv pY ((Y.dualGraph pY).marking i))) :
          irreducibleComponents (Y.singularLocus L).blowup) : Set (Y.singularLocus L).blowup) := by
    rw [Equiv.apply_symm_apply]
    exact Y.mem_dualGraph_marking pY i hc
  rw [← H.dualGraphIso_vertexEquiv_coe] at hcw
  have hb : (X.singularLocus K).blowupToBase
      ((X.singularLocus K).blowupMapOfEq (singularLocus_eq_comap_of_isPullback H) c) = pX i := by
    rw [← Hom.comp_apply, IdealSheafData.blowupMapOfEq_blowupToBase, Hom.comp_apply, hc, hp]
  simp only [markedVertexEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (X.dualGraphVertexEquiv_marking_eq_iff pX i hb _).2 hcw

/-- The isomorphism `dualGraphIso` with markings: when `g` carries the marked points `pY i` of `Y`
to the marked points `pX i` of `X`, it carries the component through the point over `pY i` to the
component through the point over `pX i`, so it is an isomorphism of marked dual graphs. -/
def _root_.CategoryTheory.IsPullback.dualGraphIsoOfMarking (hp : ∀ i, g (pY i) = pX i) :
    (Y.dualGraph pY).Iso (X.dualGraph pX) :=
  DualGraph.Iso.ofInjective
    (fun w ↦ X.dualGraphVertexEquiv pX (markedVertexEquiv H pY pX w)) (X.dualGraphVertexEquiv pX)
    (X.dualGraphVertexEquiv pX).injective (markedVertexEquiv H pY pX) (fun _ ↦ rfl)
    (markedEdgeEquiv H pY pX) (map_ends_markedEdgeEquiv H pY pX)
    (genus_markedVertexEquiv H pY pX) (markedVertexEquiv_marking H pY pX hp)

/-- The vertex map of `dualGraphIsoOfMarking` identifies components of the blowups by preimage
under the induced map of blowups. -/
@[simp]
theorem _root_.CategoryTheory.IsPullback.dualGraphIsoOfMarking_vertexEquiv_coe
    (hp : ∀ i, g (pY i) = pX i) (w : (Y.dualGraph pY).Vertex) :
    ((X.singularLocus K).blowupMapOfEq (singularLocus_eq_comap_of_isPullback H)) ⁻¹'
      (X.dualGraphVertexEquiv pX ((H.dualGraphIsoOfMarking pY pX hp).vertexEquiv w) : Set _) =
        (Y.dualGraphVertexEquiv pY w : Set _) := by
  have h := H.dualGraphIso_vertexEquiv_coe
    ((Y.dualGraphVertexEquiv (K := L) Empty.elim).symm (Y.dualGraphVertexEquiv pY w))
  simp only [Equiv.apply_symm_apply] at h
  simpa only [IsPullback.dualGraphIsoOfMarking, DualGraph.Iso.ofInjective_vertexEquiv,
    markedVertexEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] using h

/-- The edge map of `dualGraphIsoOfMarking` sends a node to its image under `g`. -/
@[simp]
theorem _root_.CategoryTheory.IsPullback.dualGraphIsoOfMarking_edgeEquiv_apply
    (hp : ∀ i, g (pY i) = pX i) (y : (Y.dualGraph pY).Edge) :
    (X.dualGraphEdgeEquiv pX ((H.dualGraphIsoOfMarking pY pX hp).edgeEquiv y) : X) =
      g (Y.dualGraphEdgeEquiv pY y) := by
  have h := H.dualGraphIso_edgeEquiv_apply
    ((Y.dualGraphEdgeEquiv (K := L) Empty.elim).symm (Y.dualGraphEdgeEquiv pY y))
  simp only [Equiv.apply_symm_apply] at h
  simpa only [IsPullback.dualGraphIsoOfMarking, DualGraph.Iso.ofInjective_edgeEquiv,
    markedEdgeEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] using h

end Marking

variable {w : (Y.dualGraph (K := L) Empty.elim).Vertex}
  {v : (X.dualGraph (K := K) Empty.elim).Vertex}

/-- The component given by preimage under the induced map of blowups is a rational tail
exactly when the original is. -/
theorem isRationalTail_iff_of_isPullback
    (hw : (Y.dualGraphVertexEquiv Empty.elim w : Set _) =
      ((X.singularLocus K).blowupMapOfEq (singularLocus_eq_comap_of_isPullback H)) ⁻¹'
        (X.dualGraphVertexEquiv Empty.elim v : Set _)) :
    (Y.dualGraph (K := L) Empty.elim).IsRationalTail w ↔
      (X.dualGraph (K := K) Empty.elim).IsRationalTail v := by
  rw [← (vertexEquivOfIsPullback_eq_iff H (isPullback_blowupMap_singularLocus H)).2 hw]
  exact H.dualGraphIso.isRationalTail_vertexEquiv_iff.symm

/-- The component given by preimage under the induced map of blowups is a rational bridge
exactly when the original is. -/
theorem isRationalBridge_iff_of_isPullback
    (hw : (Y.dualGraphVertexEquiv Empty.elim w : Set _) =
      ((X.singularLocus K).blowupMapOfEq (singularLocus_eq_comap_of_isPullback H)) ⁻¹'
        (X.dualGraphVertexEquiv Empty.elim v : Set _)) :
    (Y.dualGraph (K := L) Empty.elim).IsRationalBridge w ↔
      (X.dualGraph (K := K) Empty.elim).IsRationalBridge v := by
  rw [← (vertexEquivOfIsPullback_eq_iff H (isPullback_blowupMap_singularLocus H)).2 hw]
  exact H.dualGraphIso.isRationalBridge_vertexEquiv_iff.symm

end AlgebraicGeometry.Scheme
