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
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Dual graphs under field extension

`Scheme.dualGraphIsoOfIsPullback` identifies the unmarked dual graphs of a prestable curve
and its scalar extension, using the node blowup and flat base change for `H¹`.
In particular, `DualGraph.IsRationalTail` and `DualGraph.IsRationalBridge` are invariant.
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

include H in
private theorem existsUnique_preimage_of_isClosed_singleton [IsAlgClosed K]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] {x : X} (hx : IsClosed ({x} : Set X)) :
    ∃! y, g y = x := by
  let p := pointOfClosedPoint (X ↘ Spec (.of K)) x hx
  let a := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hp : p ≫ (X ↘ Spec (.of K)) = 𝟙 _ := pointOfClosedPoint_comp ..
  let q := H.lift (a ≫ p) (𝟙 _) (by rw [Category.assoc, hp, Category.comp_id, Category.id_comp])
  have hq : q ≫ g = a ≫ p := H.lift_fst ..
  have h : IsPullback q a g p := by
    apply IsPullback.flip
    apply IsPullback.of_bot _ hq.symm H
    simpa only [q, H.lift_snd, hp] using IsPullback.id_vert a
  have hr : Set.range q = g ⁻¹' {x} := by
    rw [Pullback.range_fst_of_isPullback h, Set.range_unique, pointOfClosedPoint_apply]
  refine ⟨q default, ?_, fun y hy ↦ ?_⟩
  · exact Set.mem_preimage.mp (hr ▸ Set.mem_range_self default)
  · have hy' : y ∈ g ⁻¹' {x} := hy
    have hm : y ∈ Set.range q := hr.symm ▸ hy'
    obtain ⟨t, rfl⟩ := hm
    exact congrArg (fun t ↦ q t) (Subsingleton.elim t default)

variable [PrestableFamily (X ↘ Spec (.of K))] [PrestableFamily (Y ↘ Spec (.of L))]
  [IsAlgClosed K] [IsSepClosed L]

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
    rfl
  have hc (x : ↥(((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ)) :
      IsClosed ({x.val} : Set X) := by
    have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of K))
    let S := closure ({x.val} : Set X)
    have hS : S.Finite := (X.finite_compl_smoothLocus
      PrestableFamily.atWorstNodalOfRelativeDimensionOne).subset
        (closure_minimal (Set.singleton_subset_iff.2 x.property)
          (X ↘ Spec (.of K)).smoothLocus.isOpen.isClosed_compl)
    have hsub : S.Subsingleton := by
      simpa [S] using subsingleton_image_closure_of_finite_of_isPreirreducible
        (f := id) (S := S) isClosed_closure.isLocallyClosed
        isIrreducible_singleton.closure.isPreirreducible continuous_id
        (Homeomorph.refl X).isClosedMap (by simpa)
    exact hsub.eq_singleton_of_mem (subset_closure (Set.mem_singleton x.val)) ▸ isClosed_closure
  have hm (y : ↥(((Y ↘ Spec (.of L)).smoothLocus : Set Y)ᶜ)) :
      g y ∈ (((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) :=
    Set.mem_preimage.mp (hs ▸ y.property)
  refine (Y.dualGraphEdgeEquiv (K := L) Empty.elim).trans
    (Equiv.trans ?_ (X.dualGraphEdgeEquiv (K := K) Empty.elim).symm)
  refine Equiv.ofBijective (fun y ↦ ⟨g y, hm y⟩) ⟨?_, ?_⟩
  · intro y z hyz
    obtain ⟨t, _, ht⟩ := existsUnique_preimage_of_isClosed_singleton H (hc ⟨g z, hm z⟩)
    exact Subtype.ext ((ht y (congrArg Subtype.val hyz)).trans (ht z rfl).symm)
  · intro x
    obtain ⟨y, hy, _⟩ := existsUnique_preimage_of_isClosed_singleton H (hc x)
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    rw [hs, Set.mem_preimage, hy]
    exact x.property

variable {b : (Y.singularLocus L).blowup ⟶ (X.singularLocus K).blowup}

omit [IsAlgClosed K] [IsSepClosed L] in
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
  have he (i : Fin 2) : (X.dualGraph (K := K) Empty.elim).endpoint x (j i) =
      v ((Y.dualGraph (K := L) Empty.elim).endpoint y i) := by
    apply (X.dualGraphVertexEquiv (K := K) Empty.elim).injective
    apply (X.dualGraphVertexEquiv_endpoint_eq_iff Empty.elim x (j i) _).2
    rw [hj]
    have hm := Y.branchPointEquiv_mem_dualGraph_endpoint Empty.elim y i
    rwa [hv] at hm
  have hh : s((0 : Fin 2), 1) = s(j 0, j 1) :=
    (Sym2.mem_and_mem_iff hne).1
      ⟨by generalize j 0 = k; fin_cases k <;> simp, by generalize j 1 = k; fin_cases k <;> simp⟩
  simpa only [DualGraph.ends_def, Sym2.map_mk, he] using
    congrArg (Sym2.map ((X.dualGraph (K := K) Empty.elim).endpoint x)) hh

include H in
/-- A scalar-extension pullback of prestable curves over algebraically closed fields identifies
the unmarked dual graphs, with vertices corresponding by preimage in the node blowup. -/
def dualGraphIsoOfIsPullback :
    (Y.dualGraph (K := L) (ι := Empty) Empty.elim).Iso
      (X.dualGraph (K := K) (ι := Empty) Empty.elim) := by
  have : Flat g := MorphismProperty.of_isPullback H.flip
    (Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance))
  have hex : ∃ b : (Y.singularLocus L).blowup ⟶ (X.singularLocus K).blowup,
      IsPullback (Y.singularLocus L).blowupToBase b g (X.singularLocus K).blowupToBase := by
    rw [singularLocus_eq_comap_of_isPullback H]
    exact ⟨_, (X.singularLocus K).isPullback_blowupMap_of_flat g⟩
  let b := hex.choose
  have hb := hex.choose_spec
  have hB := hb.flip.paste_vert H
  let c := Equiv.ofBijective _ (bijOn_preimage_irreducibleComponents_of_isSepClosed hB).bijective
  let v := (Y.dualGraphVertexEquiv (K := L) Empty.elim).trans
    (c.symm.trans (X.dualGraphVertexEquiv (K := K) Empty.elim).symm)
  have hv (w) : (Y.dualGraphVertexEquiv (K := L) Empty.elim w : Set _) =
      b ⁻¹' (X.dualGraphVertexEquiv (K := K) Empty.elim (v w) : Set _) := by
    simp only [v, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact (congrArg Subtype.val
      (c.apply_symm_apply (Y.dualGraphVertexEquiv (K := L) Empty.elim w))).symm
  refine ⟨v, nodeEquivOfIsPullback H, ?_, ?_, fun i ↦ i.elim⟩
  · intro y
    refine ends_eq_of_isPullback hb v hv y _ ?_
    simp only [nodeEquivOfIsPullback, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  · intro w
    simpa only [dualGraph_genus] using (genus_blowupComponent_eq_of_isPullback hB _ _ (hv w)).symm

end AlgebraicGeometry.Scheme
