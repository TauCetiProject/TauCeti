/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Iso
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.ConstantOnClosed

/-!
# Dual graphs under field extension

`CategoryTheory.IsPullback.dualGraphIsoOfIsPullback` identifies the unmarked dual graphs of a
prestable curve and its scalar extension, using the node blowup and flat base change for `H¹`.
The componentwise invariance in `Scheme.isRationalTail_iff_of_isPullback` and
`Scheme.isRationalBridge_iff_of_isPullback` uses `DualGraph.Iso.isRationalTail_vertexEquiv_iff`
and `DualGraph.Iso.isRationalBridge_vertexEquiv_iff`.
-/

public section
noncomputable section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of L))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K L))))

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
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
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
    (v : (Y.dualGraph (K := L) (ι := Empty) Empty.elim).Vertex ≃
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
  simp only [vertexEquivOfIsPullback, Equiv.trans_apply, Equiv.symm_apply_eq, Subtype.ext_iff,
    Equiv.coe_ofBijective, Set.MapsTo.val_restrict_apply]

end

variable [IsAlgClosed K]

variable (hb : IsPullback (Y.singularLocus L).blowupToBase b g (X.singularLocus K).blowupToBase)

/-- From an algebraically closed field `K` to a separably closed extension `L`, a scalar-extension
pullback of prestable curves identifies their unmarked dual graphs. The blowup pullback `hb`
identifies vertices by preimage, and `g` identifies nodes by image. -/
def _root_.CategoryTheory.IsPullback.dualGraphIsoOfIsPullback :
    (Y.dualGraph (K := L) Empty.elim).Iso (X.dualGraph (K := K) Empty.elim) where
  vertexEquiv := vertexEquivOfIsPullback H hb
  edgeEquiv := nodeEquivOfIsPullback H
  ends_edgeEquiv y := ends_eq_of_isPullback hb _
    (fun _ ↦ (vertexEquivOfIsPullback_eq_iff H hb).1 rfl) y _
    (nodeEquivOfIsPullback_apply H y).symm
  genus_vertexEquiv w := by
    simpa only [dualGraph_genus] using (genus_blowupComponent_eq_of_isPullback
      (hb.flip.paste_vert H) _ _ ((vertexEquivOfIsPullback_eq_iff H hb).1 (Eq.refl _))).symm
  vertexEquiv_marking i := i.elim

/-- The edge map of `dualGraphIsoOfIsPullback` sends a node to its image under `g`. -/
@[simp]
theorem _root_.CategoryTheory.IsPullback.dualGraphIsoOfIsPullback_edgeEquiv_apply
    (y : (Y.dualGraph (K := L) Empty.elim).Edge) :
    (X.dualGraphEdgeEquiv Empty.elim ((H.dualGraphIsoOfIsPullback hb).edgeEquiv y) : X) =
      g (Y.dualGraphEdgeEquiv Empty.elim y) :=
  nodeEquivOfIsPullback_apply H y

/-- The vertex map of `dualGraphIsoOfIsPullback` identifies components of the blowups by
preimage under `b`. -/
@[simp]
theorem _root_.CategoryTheory.IsPullback.dualGraphIsoOfIsPullback_vertexEquiv_coe
    (w : (Y.dualGraph (K := L) Empty.elim).Vertex) :
    b ⁻¹' (X.dualGraphVertexEquiv Empty.elim
      ((H.dualGraphIsoOfIsPullback hb).vertexEquiv w) : Set _) =
        (Y.dualGraphVertexEquiv Empty.elim w : Set _) :=
  ((vertexEquivOfIsPullback_eq_iff H hb).1 rfl).symm

include H hb

variable {w : (Y.dualGraph (K := L) Empty.elim).Vertex}
  {v : (X.dualGraph (K := K) Empty.elim).Vertex}

/-- The component given by preimage under `b` is a rational tail exactly when the original is. -/
theorem isRationalTail_iff_of_isPullback
    (hw : (Y.dualGraphVertexEquiv Empty.elim w : Set _) =
      b ⁻¹' (X.dualGraphVertexEquiv Empty.elim v : Set _)) :
    (Y.dualGraph (K := L) Empty.elim).IsRationalTail w ↔
      (X.dualGraph (K := K) Empty.elim).IsRationalTail v := by
  rw [← (vertexEquivOfIsPullback_eq_iff H hb).2 hw]
  exact (H.dualGraphIsoOfIsPullback hb).isRationalTail_vertexEquiv_iff.symm

/-- The component given by preimage under `b` is a rational bridge exactly when the original is. -/
theorem isRationalBridge_iff_of_isPullback
    (hw : (Y.dualGraphVertexEquiv Empty.elim w : Set _) =
      b ⁻¹' (X.dualGraphVertexEquiv Empty.elim v : Set _)) :
    (Y.dualGraph (K := L) Empty.elim).IsRationalBridge w ↔
      (X.dualGraph (K := K) Empty.elim).IsRationalBridge v := by
  rw [← (vertexEquivOfIsPullback_eq_iff H hb).2 hw]
  exact (H.dualGraphIsoOfIsPullback hb).isRationalBridge_vertexEquiv_iff.symm

end AlgebraicGeometry.Scheme
