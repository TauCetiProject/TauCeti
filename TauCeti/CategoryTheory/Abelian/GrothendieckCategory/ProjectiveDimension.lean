/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.TransfiniteComposition
import TauCeti.CategoryTheory.Subobject.Cokernel
import TauCeti.Order.CompleteLattice.Basic

/-!
# Auslander's lemma on well-ordered unions of subobjects

Let `X` be an object of a Grothendieck abelian category, for instance a module over a ring or over
a preadditive category, and let `(A i)` be an increasing family of subobjects of `X`, indexed by a
well-ordered type, whose union is `X`. If each quotient `A i / ⋃_{j < i} A j` has projective
dimension at most `n`, then `X` has projective dimension at most `n`
(`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq_top`). This is
Auslander's Proposition 3 in [Au], stated there for modules over a ring. More generally, a
subobject `S` of `X` which is the union of such a family has projective dimension at most `n`
(`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq`).

The subobjects `B i = ⋃_{j < i} A j` form a continuous chain starting at `0` whose successive
quotients are the `A i / B i`, as unions of subobjects are directed colimits in a Grothendieck
abelian category. When the index type has no largest element, `X` is the colimit of this chain,
and `CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.hasProjectiveDimensionLE`
applies. When it has a largest element `m`, the chain ends at `B m`, and `A m = X` is an extension
of `A m / B m` by `B m`.

The continuity of the chain is
`CategoryTheory.IsGrothendieckAbelian.isWellOrderContinuous_of_subobjectMk_eq_iSup`, whose proof
follows Mathlib's continuity instance for
`CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms.functor` in
`Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives` (Joël Riou).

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

variable [WellFoundedLT J]

private instance : (chain A).IsWellOrderContinuous :=
  isWellOrderContinuous_of_subobjectMk_eq_iSup
    ((monotone_strictSup A).functor ⋙ Subobject.representative) fun m hm ↦ by
      dsimp
      simpa only [Subobject.mk_arrow] using
        TauCeti.biSup_lt_eq_iSup_Iio_biSup_lt A hm.isSuccPrelimit

/-- The cocone over the chain `i ↦ ⋃_{j < i} A j` with vertex `X`, given by the inclusions. -/
private noncomputable def coconeTop :
    Cocone (((monotone_strictSup A).functor ⋙ Subobject.representative) ⋙ MonoOver.forget X) where
  pt := Over.mk (𝟙 X)
  ι := (Functor.isTerminalConst J Over.mkIdTerminal).from _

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
  have heq : strictSup A (Order.succ j) = A j := by
    simpa only [strictSup, Order.lt_succ_iff_of_not_isMax hj] using biSup_le_eq_of_monotone hA j
  exact hasProjectiveDimensionLT_of_iso
    (Subobject.cokernelOfLEIsoOfEq rfl heq _ (iSup₂_le fun _ hk ↦ hA hk.le)).symm (n + 1)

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
      (transfiniteCompositionOfShape A (colimitOfDiagramTerminal isTerminalTop (chain A)))
        |>.hasProjectiveDimensionLE (isZero_chain_obj_bot A) hsucc
    have hS := TauCeti.cokernelSequence_shortExact
      (Subobject.ofLE (strictSup A ⊤) (A ⊤) (iSup₂_le fun _ hj ↦ hA hj.le))
    have : HasProjectiveDimensionLE (A ⊤ : C) n := hS.hasProjectiveDimensionLT_X₂ (n + 1) this (h ⊤)
    have hAtop : A ⊤ = ⊤ := by
      simpa only [le_top, iSup_pos, htop] using (biSup_le_eq_of_monotone hA (⊤ : J)).symm
    exact hasProjectiveDimensionLT_of_iso
      (Subobject.isoOfEq _ _ hAtop ≪≫ asIso (⊤ : Subobject X).arrow) (n + 1)
  · simp only [not_exists] at hmax
    let : NoMaxOrder J := noMaxOrder_iff.mpr hmax
    exact (transfiniteCompositionOfShape A (isColimitCoconeOfISupEqTop A
      ((biSup_lt_eq_iSup (f := A)).trans htop))).hasProjectiveDimensionLE
        (isZero_chain_obj_bot A) hsucc

/-- **Auslander's lemma for a subobject.** In a Grothendieck abelian category, let `(A i)` be an
increasing family of subobjects of `X`, indexed by a well-ordered type, with union `S`. If every
quotient `A i / ⋃_{j < i} A j` has projective dimension at most `n`, then so does `S`.
This is `CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq_top` for the
subobjects `A i` of `S`. [Au, Prop. 3, p. 68] -/
theorem hasProjectiveDimensionLE_of_iSup_eq {J : Type w} [LinearOrder J] [WellFoundedLT J]
    {S : Subobject X} (A : J → Subobject X) (hA : Monotone A) (hS : ⨆ i, A i = S) {n : ℕ}
    (h : ∀ i, HasProjectiveDimensionLE
      (cokernel (Subobject.ofLE (⨆ (j) (_ : j < i), A j) (A i) (iSup₂_le fun _ hj ↦ hA hj.le)))
      n) :
    HasProjectiveDimensionLE (S : C) n := by
  have hle (i : J) : A i ≤ S := hS ▸ le_iSup A i
  have hlt (i : J) : ⨆ (j) (_ : j < i), A j ≤ S := iSup₂_le fun j _ ↦ hle j
  let e := Subobject.subobjectOrderIso S
  -- By definition, `e.symm` sends `B ≤ S` to the subobject `Subobject.mk (ofLE B S _)` of `S`.
  have he {B : Subobject X} (hB : B ≤ S) :
      e.symm ⟨B, hB⟩ = Subobject.mk (Subobject.ofLE B S hB) := rfl
  let A' (i : J) : Subobject (S : C) := e.symm ⟨A i, hle i⟩
  have hA' : Monotone A' := fun i j hij ↦ e.symm.monotone (Subtype.mk_le_mk.mpr (hA hij))
  have hlt' (i : J) : ⨆ (j) (_ : j < i), A' j = e.symm ⟨⨆ (j) (_ : j < i), A j, hlt i⟩ := by
    simp only [A', ← e.symm.map_iSup]
    congr 1
    exact Subtype.ext (by simp)
  refine hasProjectiveDimensionLE_of_iSup_eq_top A' hA' ?_ fun i ↦ ?_
  · rw [← e.symm.map_iSup, ← e.symm.map_top]
    congr 1
    exact Subtype.ext (by simpa using hS)
  · have hi : e.symm ⟨⨆ (j) (_ : j < i), A j, hlt i⟩ ≤ A' i :=
      e.symm.monotone (Subtype.mk_le_mk.mpr (iSup₂_le fun _ hj ↦ hA hj.le))
    exact hasProjectiveDimensionLT_of_iso
      (Subobject.cokernelOfLEIsoOfEq ((hlt' i).trans (he _)) (he _) _ (by rwa [← he, ← he]) ≪≫
        Subobject.cokernelOfLEMkOfLEIso (hle i) (hlt i) _ _).symm (n + 1)

end CategoryTheory.IsGrothendieckAbelian
