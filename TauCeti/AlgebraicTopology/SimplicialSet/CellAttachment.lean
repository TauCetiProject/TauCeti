/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import TauCeti.CategoryTheory.Subfunctor.Pushout

/-!
# Attaching a single simplex

A maximal nondegenerate simplex can be removed from a simplicial set, together with
its degeneracies. The original simplicial set is recovered by attaching the standard simplex
to the resulting subcomplex along its boundary. This is the single-cell decomposition used in
Lurie's *Higher Topos Theory*, Corollary 4.4.2.4. The proof uses Mathlib's
`SSet.relativeCellComplexOfMono.Cell.preimage_map` and Tau Ceti's
`CategoryTheory.Subfunctor.isPushout_preimage`.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SSet

variable {K : SSet.{u}} {n : ℕ}

private def eraseSimplex (x : K.nonDegenerate n) : K.Subcomplex :=
  ⨆ y : {y : K.N // y ≠ N.mk x.val x.property}, y.val.subcomplex

private lemma skeleton_le_eraseSimplex (x : K.nonDegenerate n) :
    K.skeleton n ≤ eraseSimplex x := by
  refine iSup_le fun i ↦ iSup_le fun y ↦ ?_
  have hne : N.mk y.val y.property ≠ N.mk x.val x.property := by
    intro h
    exact i.isLt.ne (congrArg (fun s : K.N ↦ s.dim) h)
  exact le_iSup_of_le ⟨N.mk y.val y.property, hne⟩ le_rfl

private lemma notMem_eraseSimplex (x : K.nonDegenerate n) (hx : IsMax (N.mk x.val x.property)) :
    x.val ∉ (eraseSimplex x).obj _ := by
  simp only [eraseSimplex, Subfunctor.iSup_obj, Set.mem_iUnion]
  rintro ⟨⟨y, hy⟩, hm⟩
  have hle : N.mk x.val x.property ≤ y := (Subcomplex.ofSimplex_le_iff _ _).2 hm
  exact hy (le_antisymm (hx hle) hle)

private lemma preimage_eraseSimplex (x : K.nonDegenerate n) (hx : IsMax (N.mk x.val x.property)) :
    (eraseSimplex x).preimage (yonedaEquiv.symm x.val) = boundary n := by
  let c : relativeCellComplexOfMono.Cell (eraseSimplex x).ι n :=
    ⟨x.val, x.property, by
      simpa [← Subfunctor.range_obj, Subfunctor.range_ι] using notMem_eraseSimplex x hx⟩
  have hs : skeletonOfMono (eraseSimplex x).ι n = eraseSimplex x :=
    le_antisymm (sup_le (Subfunctor.range_ι _).le (skeleton_le_eraseSimplex x))
      ((Subfunctor.range_ι _).symm.le.trans le_sup_left)
  rw [← hs]
  exact c.preimage_map

private lemma range_sup_eraseSimplex (x : K.nonDegenerate n) :
    Subcomplex.range (yonedaEquiv.symm x.val) ⊔ eraseSimplex x = ⊤ := by
  rw [← N.iSup_subcomplex_eq_top K,
    iSup_split_single (fun y : K.N ↦ y.subcomplex) (N.mk x.val x.property),
    eraseSimplex, iSup_subtype, Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
  simp only [N.mk, S.subcomplex]

private lemma objEquiv_symm_notMem_boundary_iff {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    stdSimplex.objEquiv.symm f ∉ (boundary.{u} n).obj (op ⦋m⦌) ↔ Epi f := by
  simp only [boundary, Set.mem_ofPred, not_not, SimplexCategory.epi_iff_surjective]
  rw [stdSimplex.coe_asOrderHom_objEquiv_symm]
  -- The concrete structure of `SimplexCategory` is given by `SimplexCategory.Hom.toOrderHom`.
  exact Iff.rfl

/-- The map from the standard simplex classifying a nondegenerate simplex is injective on the
simplices outside the boundary. -/
theorem injOn_yonedaEquiv_symm_app_compl_boundary (x : K.nonDegenerate n)
    (d : SimplexCategoryᵒᵖ) :
    Set.InjOn ((yonedaEquiv.symm x.val).app d) ((boundary n).obj d)ᶜ := by
  obtain ⟨⟨m⟩⟩ := d
  intro a ha a' _ he
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective a
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective a'
  have hf : Epi f := (objEquiv_symm_notMem_boundary_iff f).1 ha
  have he' : K.map f.op x.val = K.map g.op x.val :=
    (yonedaEquiv_symm_app_objEquiv_symm x.val (m := op ⦋m⦌) f).symm.trans
      (he.trans (yonedaEquiv_symm_app_objEquiv_symm x.val (m := op ⦋m⦌) g))
  exact congrArg stdSimplex.objEquiv.symm (K.unique_nonDegenerate_map _ f x rfl g x he')

private lemma isPushout_eraseSimplex (x : K.nonDegenerate n) (hx : IsMax (N.mk x.val x.property)) :
    ∃ t : (∂Δ[n] : SSet.{u}) ⟶ eraseSimplex x,
      IsPushout t ∂Δ[n].ι (eraseSimplex x).ι (yonedaEquiv.symm x.val) := by
  let f := Subcomplex.eqToIso (preimage_eraseSimplex x hx).symm
  let e := Subcomplex.eqToIso (range_sup_eraseSimplex x) ≪≫ Subcomplex.topIso K
  have he : e.hom = (Subcomplex.range (yonedaEquiv.symm x.val) ⊔ eraseSimplex x).ι := by
    simp [e, Subcomplex.eqToIso_hom]
  have hb (d : SimplexCategoryᵒᵖ) : Set.InjOn ((yonedaEquiv.symm x.val).app d)
      (((eraseSimplex x).preimage (yonedaEquiv.symm x.val)).obj d)ᶜ := by
    rw [preimage_eraseSimplex x hx]
    exact injOn_yonedaEquiv_symm_app_compl_boundary x d
  refine ⟨f.hom ≫ Subfunctor.fromPreimage (eraseSimplex x) (yonedaEquiv.symm x.val),
    (Subfunctor.isPushout_preimage _ _ hb).flip.of_iso' f (Iso.refl _) (Iso.refl _) e.symm
      ?_ ?_ ?_ ?_⟩
  · exact (Category.comp_id _).symm
  · rw [Iso.refl_hom, Category.comp_id, Subcomplex.eqToIso_hom]
    exact Subcomplex.homOfLE_ι _
  · apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom,
      Category.id_comp]
    rw [he, Subfunctor.homOfLe_ι]
  · apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom,
      Category.id_comp]
    rw [he, Subfunctor.lift_ι]

/-- A maximal nondegenerate simplex gives a pushout presentation of a simplicial set by
attaching the simplex to a subcomplex along its boundary. -/
theorem exists_isPushout_boundary_of_isMax (x : K.nonDegenerate n)
    (hx : IsMax (N.mk x.val x.property)) :
    ∃ (A : K.Subcomplex) (t : (∂Δ[n] : SSet.{u}) ⟶ A),
      IsPushout t ∂Δ[n].ι A.ι (yonedaEquiv.symm x.val) :=
  let ⟨t, ht⟩ := isPushout_eraseSimplex x hx
  ⟨eraseSimplex x, t, ht⟩

/-- If there are finitely many nondegenerate `n`-simplices, one can attach a maximal
nondegenerate `n`-simplex along its boundary to a subcomplex with strictly fewer
nondegenerate `n`-simplices. -/
theorem exists_isPushout_boundary_of_isMax_card_lt [Finite (K.nonDegenerate n)]
    (x : K.nonDegenerate n) (hx : IsMax (N.mk x.val x.property)) :
    ∃ (A : K.Subcomplex) (t : (∂Δ[n] : SSet.{u}) ⟶ A),
      IsPushout t ∂Δ[n].ι A.ι (yonedaEquiv.symm x.val) ∧
        Nat.card ((A : SSet.{u}).nonDegenerate n) < Nat.card (K.nonDegenerate n) := by
  classical
  obtain ⟨t, ht⟩ := isPushout_eraseSimplex x hx
  let A := eraseSimplex x
  let f : (A : SSet.{u}).nonDegenerate n → K.nonDegenerate n :=
    fun y ↦ ⟨y.val.val, (Subcomplex.mem_nonDegenerate_iff _ _).1 y.property⟩
  have hf : Function.Injective f := fun y z h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : K.nonDegenerate n ↦ z.val) h))
  let : Fintype (K.nonDegenerate n) := Fintype.ofFinite _
  let : Finite ((A : SSet.{u}).nonDegenerate n) := Finite.of_injective f hf
  let : Fintype ((A : SSet.{u}).nonDegenerate n) := Fintype.ofFinite _
  refine ⟨A, t, ht, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem (b := x) f hf ?_
  rintro ⟨y, hy⟩
  exact notMem_eraseSimplex x hx (congrArg (fun z : K.nonDegenerate n ↦ z.val) hy ▸ y.val.property)

end SSet
