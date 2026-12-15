/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Attaching a single simplex

A maximal nondegenerate simplex can be removed from a simplicial set, together with
its degeneracies. The original simplicial set is recovered by attaching the standard simplex
to the resulting subcomplex along its boundary. This is the single-cell decomposition used in
Lurie's *Higher Topos Theory*, Corollary 4.4.2.4. The proof uses the pointwise pushout criterion
also used by Mathlib's `SSet.relativeCellComplexOfMono.isPushout`.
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
  ext ⟨⟨m⟩⟩ a
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective a
  rw [Subcomplex.preimage_obj, Set.mem_preimage, yonedaEquiv_symm_app_objEquiv_symm]
  have hb : stdSimplex.objEquiv.symm f ∈ (boundary n).obj (op ⦋m⦌) ↔ ¬ Epi f := by
    rw [SimplexCategory.epi_iff_surjective]
    rfl
  rw [hb]
  constructor
  · intro h hf
    exact notMem_eraseSimplex x hx ((Subcomplex.ofSimplex_le_iff _ _).1
      (by simpa only [Subcomplex.ofSimplex_map_of_epi] using
        (Subcomplex.ofSimplex_le_iff _ _).2 h))
  · intro hf
    cases n with
    | zero =>
      exact (hf (SimplexCategory.epi_iff_surjective.2
        fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩)).elim
    | succ n =>
      obtain ⟨i, g, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective f
        (fun h ↦ hf (SimplexCategory.epi_iff_surjective.2 h))
      rw [op_comp, Functor.map_comp_apply]
      exact (eraseSimplex x).map g.op (skeleton_le_eraseSimplex x _
        (K.mem_skeleton (K.map (SimplexCategory.δ i).op x.val) (Nat.lt_succ_self _)))

private lemma sup_range_eraseSimplex (x : K.nonDegenerate n) :
    eraseSimplex x ⊔ Subcomplex.range (yonedaEquiv.symm x.val) = ⊤ := by
  rw [← top_le_iff, ← N.iSup_subcomplex_eq_top K, Subcomplex.range_eq_ofSimplex,
    Equiv.apply_symm_apply]
  refine iSup_le fun y ↦ ?_
  by_cases hy : y = N.mk x.val x.property
  · subst y
    exact le_sup_right
  · exact (le_iSup_of_le (f := fun z : {z : K.N // z ≠ N.mk x.val x.property} ↦
      z.val.subcomplex) (i := ⟨y, hy⟩) le_rfl).trans le_sup_left

private lemma isPushout_eraseSimplex (x : K.nonDegenerate n) (hx : IsMax (N.mk x.val x.property)) :
    ∃ t : (∂Δ[n] : SSet.{u}) ⟶ eraseSimplex x,
      IsPushout t ∂Δ[n].ι (eraseSimplex x).ι (yonedaEquiv.symm x.val) := by
  let A := eraseSimplex x
  let b : Δ[n] ⟶ K := yonedaEquiv.symm x.val
  let t : (∂Δ[n] : SSet.{u}) ⟶ (A : SSet.{u}) :=
    (Subcomplex.eqToIso (preimage_eraseSimplex x hx).symm).hom ≫ A.fromPreimage b
  have hw : t ≫ A.ι = ∂Δ[n].ι ≫ b := by
    dsimp only [t]
    rw [Category.assoc, Subcomplex.fromPreimage_ι, ← Category.assoc,
      Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  have hp := NatTrans.isPullback_of_preimage_range t ∂Δ[n].ι A.ι b hw (by
    rw [Subfunctor.range_ι, Subfunctor.range_ι]
    exact preimage_eraseSimplex x hx)
  refine ⟨t, ⟨⟨hw⟩, ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨m⟩⟩ ↦
    (isColimitMapCoconePushoutCoconeEquiv _ _).invFun (IsPushout.isColimit ?_))⟩⟩⟩
  refine Types.isPushout_of_isPullback_of_mono' (hp.map ((evaluation _ _).obj (op ⦋m⦌))) ?_ ?_
  · have hs := congrArg (fun B : K.Subcomplex ↦ B.obj (op ⦋m⦌)) (sup_range_eraseSimplex x)
    simpa only [evaluation_obj_map, ← Subfunctor.range_obj, Subfunctor.range_ι,
      Subfunctor.top_obj, Subfunctor.max_obj] using hs
  · intro a a' ha _ he
    -- Outside the boundary, each simplex is indexed by a surjection onto the top simplex.
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective a
    obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective a'
    -- The range of the boundary inclusion is its set of simplices in this degree.
    have hfa : stdSimplex.objEquiv.symm f ∉ (boundary n).obj (op ⦋m⦌) :=
      fun h ↦ ha ⟨⟨_, h⟩, rfl⟩
    have hf : Epi f := SimplexCategory.epi_iff_surjective.2 (not_not.mp hfa)
    have he' : K.map f.op x.val = K.map g.op x.val := he
    exact congrArg stdSimplex.objEquiv.symm (K.unique_nonDegenerate_map _ f x rfl g x he')

/-- A maximal nondegenerate `n`-simplex gives a presentation
of the set as a pushout attaching that simplex along its boundary. When there are finitely many
nondegenerate `n`-simplices, the subcomplex in this presentation has strictly fewer of them. -/
theorem exists_isPushout_boundary_of_isMax [Finite (K.nonDegenerate n)]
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
