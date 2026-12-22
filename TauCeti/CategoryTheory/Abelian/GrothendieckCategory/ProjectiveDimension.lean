/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Subobject.Lattice

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.TransfiniteComposition

/-!
# Auslander's lemma on well-ordered unions of subobjects

Let `X` be an object of a Grothendieck abelian category, for instance a module over a ring or over
a preadditive category, and let `(A i)` be an increasing family of subobjects of `X`, indexed by a
well-ordered type, whose union is `X`. If each quotient `A i / ⋃_{j < i} A j` has projective
dimension at most `n`, then `X` has projective dimension at most `n`
(`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq_top`). This is
Auslander's Proposition 3 in [Au], stated there for modules over a ring.

The subobjects `B i = ⋃_{j < i} A j` form a continuous chain starting at `0` whose successive
quotients are the `A i / B i`, as unions of subobjects are directed colimits in a Grothendieck
abelian category. When the index type has no largest element, `X` is the colimit of this chain,
and `CategoryTheory.hasProjectiveDimensionLE_of_transfiniteCompositionOfShape` applies. When it
has a largest element `m`, the chain ends at `B m`, and `A m = X` is an extension of `A m / B m`
by `B m`.

## References

* [Au] M. Auslander, *On the dimension of modules and algebras III. Global dimension*, Nagoya Math.
  J. 9 (1955), 67–77, Proposition 3, p. 68.
-/

public section

universe w v u

namespace CategoryTheory.IsGrothendieckAbelian

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C] {X : C}

section Chain

variable {J : Type w} [LinearOrder J] (A : J → Subobject X)

/-- The union `⋃_{j < i} A j` of the subobjects strictly before `i`. -/
private noncomputable abbrev strictSup (i : J) : Subobject X :=
  ⨆ (j) (_ : j < i), A j

private lemma monotone_strictSup : Monotone (strictSup A) :=
  fun _ _ h ↦ iSup₂_mono' fun j hj ↦ ⟨j, hj.trans_le h, le_rfl⟩

/-- The chain `i ↦ ⋃_{j < i} A j` of subobjects of `X`, as a functor to `C`. -/
private noncomputable abbrev chain : J ⥤ C :=
  (monotone_strictSup A).functor ⋙ Subobject.underlying

private lemma strictSup_eq_iSup {m : J} (hm : Order.IsSuccLimit m) :
    strictSup A m = ⨆ k : Set.Iio m, strictSup A k := by
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
    (iSup_le fun k ↦ monotone_strictSup A k.property.le)
  obtain ⟨k, hjk, hkm⟩ := hm.isSuccPrelimit.nonempty_Ioo_of_lt hj
  exact le_iSup_of_le ⟨k, hkm⟩ (le_iSup₂_of_le j hjk le_rfl)

variable [WellFoundedLT J]

private instance : (chain A).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    have := hm.nonempty_Iio.to_subtype
    let G := (monotone_strictSup A).functor ⋙ Subobject.representative
    let c := (Set.principalSegIio m).cocone (G ⋙ MonoOver.forget _)
    have : Mono c.pt.hom := by dsimp [c]; infer_instance
    apply isColimitMapCoconeOfSubobjectMkEqISup ((Set.principalSegIio m).monotone.functor ⋙ G) c
    dsimp [c, G]
    simpa only [Subobject.mk_arrow] using strictSup_eq_iSup A hm⟩

/-- The cocone over the chain `i ↦ ⋃_{j < i} A j` with vertex `X`, given by the inclusions. -/
private noncomputable def coconeTop :
    Cocone (((monotone_strictSup A).functor ⋙ Subobject.representative) ⋙ MonoOver.forget X) where
  pt := Over.mk (𝟙 X)
  ι :=
    { app i := Over.homMk (strictSup A i).arrow
      naturality i i' f := by
        ext
        -- `Subobject.underlying` is defined as `representative ⋙ MonoOver.forget ⋙ Over.forget`,
        -- so the left component of this square is the map of underlying objects; Mathlib has no
        -- rewrite lemma for this unfolding.
        change Subobject.underlying.map ((monotone_strictSup A).functor.map f) ≫
          (strictSup A i').arrow = (strictSup A i).arrow ≫ 𝟙 X
        rw [Category.comp_id]
        exact Subobject.underlying_arrow ((monotone_strictSup A).functor.map f) }

/-- If the subobjects `⋃_{j < i} A j` have union `X`, then `X` is the colimit of their chain. -/
private noncomputable def isColimitCoconeOfISupEqTop [Nonempty J] (htop : ⨆ i, strictSup A i = ⊤) :
    IsColimit ((Over.forget X).mapCocone (coconeTop A)) := by
  have : Mono (coconeTop A).pt.hom := by dsimp [coconeTop]; infer_instance
  refine isColimitMapCoconeOfSubobjectMkEqISup _ (coconeTop A) ?_
  dsimp [coconeTop]
  simpa only [Subobject.mk_arrow, ← Subobject.top_eq_id] using htop.symm

variable [OrderBot J] [SuccOrder J]

/-- A colimit of the chain `i ↦ ⋃_{j < i} A j` exhibits its inclusion of `⋃_{j < ⊥} A j = 0` as
a transfinite composition of monomorphisms. -/
private noncomputable def transfiniteCompositionOfShape {c : Cocone (chain A)} (hc : IsColimit c) :
    (MorphismProperty.monomorphisms C).TransfiniteCompositionOfShape J (c.ι.app ⊥) where
  F := chain A
  isoBot := Iso.refl _
  incl := c.ι
  isColimit := hc
  map_mem _ _ := inferInstanceAs (Mono (Subobject.ofLE _ _ _))

omit [WellFoundedLT J] [SuccOrder J] in
private lemma isZero_chain_obj_bot : IsZero ((chain A).obj ⊥) :=
  (isZero_zero C).of_iso
    (Subobject.isoOfEq _ _ (by simp [strictSup]) ≪≫ Subobject.botCoeIsoZero)

variable {A}

omit [WellFoundedLT J] [OrderBot J] in
private lemma hasProjectiveDimensionLE_cokernel_chain_map (hA : Monotone A) {n : ℕ}
    (h : ∀ i, HasProjectiveDimensionLE
      (cokernel (Subobject.ofLE (strictSup A i) (A i) (iSup₂_le fun _ hj ↦ hA hj.le))) n)
    (j : J) (hj : ¬IsMax j) :
    HasProjectiveDimensionLE (cokernel ((chain A).map (homOfLE (Order.le_succ j)))) n := by
  have heq : strictSup A (Order.succ j) = A j :=
    le_antisymm (iSup₂_le fun k hk ↦ hA ((Order.lt_succ_iff_of_not_isMax hj).1 hk))
      (le_iSup₂_of_le j (Order.lt_succ_of_not_isMax hj) le_rfl)
  have e : cokernel (Subobject.ofLE (strictSup A j) (strictSup A (Order.succ j))
      (monotone_strictSup A (Order.le_succ j))) ≅
      cokernel (Subobject.ofLE (strictSup A j) (A j) (iSup₂_le fun _ hk ↦ hA hk.le)) :=
    cokernel.mapIso _ _ (Iso.refl _) (Subobject.isoOfEq _ _ heq)
      (by simp [Subobject.ofLE_comp_ofLE])
  exact hasProjectiveDimensionLT_of_iso e.symm (n + 1)

end Chain

/-- **Auslander's lemma.** In a Grothendieck abelian category, let `(A i)` be an increasing
family of subobjects of `X`, indexed by a well-ordered type, with union `X`. If every quotient
`A i / ⋃_{j < i} A j` has projective dimension at most `n`, then so does `X`.
[Au, Prop. 3, p. 68] -/
theorem hasProjectiveDimensionLE_of_iSup_eq_top {J : Type w} [LinearOrder J] [WellFoundedLT J]
    (A : J → Subobject X) (hA : Monotone A) (htop : ⨆ i, A i = ⊤) {n : ℕ}
    (h : ∀ i, HasProjectiveDimensionLE
      (cokernel (Subobject.ofLE (⨆ (j) (_ : j < i), A j) (A i) (iSup₂_le fun _ hj ↦ hA hj.le)))
      n) :
    HasProjectiveDimensionLE X n := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have : IsZero X := (isZero_zero C).of_iso ((asIso (⊤ : Subobject X).arrow).symm ≪≫
      Subobject.isoOfEq _ _ (by rw [← htop, iSup_of_empty]) ≪≫ Subobject.botCoeIsoZero)
    have := this.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge X 0 (n + 1) (by lia)
  let := WellFoundedLT.toOrderBot J
  let := SuccOrder.ofLinearWellFoundedLT J
  have hsucc := hasProjectiveDimensionLE_cokernel_chain_map hA h
  by_cases hmax : ∃ m : J, IsMax m
  · obtain ⟨m, hm⟩ := hmax
    let : OrderTop J := { top := m, le_top _ := le_of_not_gt hm.not_lt }
    have : HasProjectiveDimensionLE (strictSup A ⊤ : C) n :=
      hasProjectiveDimensionLE_of_transfiniteCompositionOfShape
        (transfiniteCompositionOfShape A (colimitOfDiagramTerminal isTerminalTop (chain A)))
        (isZero_chain_obj_bot A) hsucc
    have hS : (ShortComplex.mk _ _ (cokernel.condition (Subobject.ofLE (strictSup A ⊤) (A ⊤)
        (iSup₂_le fun _ hj ↦ hA hj.le)))).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    have := hS.hasProjectiveDimensionLT_X₂ (n + 1) this (h ⊤)
    have hAtop : A ⊤ = ⊤ := top_unique (htop ▸ iSup_le fun _ ↦ hA le_top)
    exact hasProjectiveDimensionLT_of_iso
      (Subobject.isoOfEq _ _ hAtop ≪≫ asIso (⊤ : Subobject X).arrow) (n + 1)
  · simp only [not_exists] at hmax
    refine hasProjectiveDimensionLE_of_transfiniteCompositionOfShape
      (transfiniteCompositionOfShape A (isColimitCoconeOfISupEqTop A ?_))
      (isZero_chain_obj_bot A) hsucc
    refine top_unique (htop ▸ iSup_le fun i ↦ le_iSup_of_le (Order.succ i) ?_)
    exact le_iSup₂_of_le i (Order.lt_succ_of_not_isMax (hmax i)) le_rfl

end CategoryTheory.IsGrothendieckAbelian
