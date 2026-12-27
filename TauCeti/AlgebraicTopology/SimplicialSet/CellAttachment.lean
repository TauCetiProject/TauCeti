/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Adhesive.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
import TauCeti.CategoryTheory.Subfunctor.Pushout

/-!
# Attaching a single simplex

A maximal nondegenerate simplex can be removed from a simplicial set, together with
its degeneracies. The original simplicial set is recovered by attaching the standard simplex
to the resulting subcomplex along its boundary. This is the single-cell decomposition used in
Lurie's *Higher Topos Theory*, Corollary 4.4.2.4. The proof uses Mathlib's
`SSet.relativeCellComplexOfMono.Cell.preimage_map` and Tau Ceti's
`CategoryTheory.Subfunctor.isPushout_preimage`.

For a finite simplicial set, removing simplices of top dimension one at a time gives an induction
principle, `SSet.induction_of_finite`: a property which holds for empty simplicial sets and is
preserved by attaching a simplex along its boundary holds for all finite simplicial sets.

To prove a property of a map `q : Y ⟶ K` by this induction one also needs that `Y` is built from the
base changes of `q` to the parts of `K`. This is `SSet.exists_isPushout_of_isPullback`: simplicial
sets form an adhesive category, so pushouts along monomorphisms are stable under base change.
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

/-- The map from the standard simplex classifying a nondegenerate simplex is injective on the
simplices outside the boundary. -/
theorem injOn_yonedaEquiv_symm_app_compl_boundary (x : K.nonDegenerate n)
    (d : SimplexCategoryᵒᵖ) :
    Set.InjOn ((yonedaEquiv.symm x.val).app d) ((boundary n).obj d)ᶜ := by
  obtain ⟨⟨m⟩⟩ := d
  intro a ha a' _ he
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective a
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective a'
  have hf : Epi f := (stdSimplex.objEquiv_symm_notMem_boundary_iff f).1 ha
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
theorem exists_isPushout_boundary_and_card_lt_of_isMax [Finite (K.nonDegenerate n)]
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

/-- **Induction on the cells of a finite simplicial set.** A property holds for every finite
simplicial set if it holds for the empty ones, and if it holds for `K` whenever `K` is obtained from
a simplicial set `A` by attaching a simplex `Δ[n]` along its boundary, and it holds for `A` and for
`∂Δ[n]`. -/
@[elab_as_elim]
theorem induction_of_finite {motive : SSet.{u} → Prop}
    (of_not_nonempty : ∀ K : SSet.{u}, ¬ K.Nonempty → motive K)
    (of_isPushout : ∀ {n : ℕ} {A K : SSet.{u}} {t : (∂Δ[n] : SSet.{u}) ⟶ A} {i : A ⟶ K}
      {b : Δ[n] ⟶ K}, IsPushout t ∂Δ[n].ι i b → motive ∂Δ[n] → motive A → motive K)
    (K : SSet.{u}) [K.Finite] : motive K := by
  obtain ⟨d, _⟩ := K.hasDimensionLT_of_finite
  -- Induct on a bound `d` for the dimension, then on the number of simplices of top dimension.
  induction d generalizing K with
  | zero => exact of_not_nonempty K ((K.notNonempty_iff_hasDimensionLT_zero).2 ‹_›)
  | succ n ih =>
    induction hm : Nat.card (K.nonDegenerate n) using Nat.strong_induction_on generalizing K with
    | _ m hm' =>
      subst hm
      by_cases hn : Nonempty (K.nonDegenerate n)
      · obtain ⟨x⟩ := hn
        have hx : IsMax (N.mk x.val x.property) := by
          rw [isMax_iff_forall_not_lt]
          exact fun y hy ↦ Nat.not_lt_of_ge (K.dim_le_of_nonDegenerate ⟨_, y.nonDegenerate⟩ n)
            (N.dim_lt_of_lt hy)
        obtain ⟨A, t, sq, hcard⟩ := exists_isPushout_boundary_and_card_lt_of_isMax x hx
        exact of_isPushout sq (ih _ inferInstance) (hm' _ hcard A inferInstance rfl)
      · have : K.HasDimensionLT n := by
          refine ⟨fun i hi ↦ ?_⟩
          rcases hi.eq_or_lt with rfl | hi
          · exact Set.eq_univ_of_forall fun x ↦
              (K.mem_degenerate_iff_notMem_nonDegenerate x).2 (fun hx ↦ hn ⟨⟨x, hx⟩⟩)
          · exact K.degenerate_eq_univ_of_hasDimensionLT (n + 1) i hi
        exact ih K this

/-- **Base change of a cell attachment.** Let `sq` be a pushout square of simplicial sets with
corner `K`, along a monomorphism `g : A ⟶ D`, and let `q : Y ⟶ K`. If `YB`, `YD` and `YA` are the
base changes of `Y` to the other three corners, where `YA` is formed from `YB`, then `YA ⟶ YD` is a
monomorphism and a base change of `g`, and `Y` is the pushout of `YB` and `YD` along `YA`. -/
theorem exists_isPushout_of_isPullback {A B D K Y YA YB YD : SSet.{u}}
    {t : A ⟶ B} {g : A ⟶ D} {i : B ⟶ K} {b : D ⟶ K} (sq : IsPushout t g i b) [Mono g]
    {q : Y ⟶ K} {i' : YB ⟶ Y} {qB : YB ⟶ B} {b' : YD ⟶ Y} {qD : YD ⟶ D}
    {t' : YA ⟶ YB} {qA : YA ⟶ A}
    (pB : IsPullback i' qB q i) (pD : IsPullback b' qD q b) (pA : IsPullback t' qA qB t) :
    ∃ g' : YA ⟶ YD, Mono g' ∧ IsPullback g' qA qD g ∧ IsPushout t' g' i' b' := by
  have h : IsPullback (t' ≫ i') qA q (g ≫ b) := sq.w ▸ pA.paste_horiz pB
  have pg := h.of_right' pD
  exact ⟨_, (MorphismProperty.monomorphisms SSet.{u}).of_isPullback pg.flip (.infer_property g),
    pg, (Adhesive.van_kampen' sq _ _ _ _ _ _ _ _ pA pg ⟨pB.w⟩ ⟨pD.w⟩ ⟨by simp⟩).2 ⟨pB, pD⟩⟩

end SSet
