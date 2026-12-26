/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.TransfiniteComposition
import TauCeti.CategoryTheory.Subobject.Cokernel
import TauCeti.Order.CompleteLattice.Basic

/-!
# Auslander's lemma on well-ordered unions of subobjects, and Pierce's lemma

Let `X` be an object of a Grothendieck abelian category, for instance a module over a ring or over
a preadditive category, and let `(A i)` be an increasing family of subobjects of `X`, indexed by a
well-ordered type, whose union is `X`. If each quotient `A i / ⋃_{j < i} A j` has projective
dimension at most `n`, then `X` has projective dimension at most `n`
(`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq_top`). This is
Auslander's Proposition 3 in [Au], stated there for modules over a ring. More generally, a
subobject `S` of `X` which is the union of such a family has projective dimension at most `n`
(`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq`). For an arbitrary
family `(φ i)` indexed by a well-ordered type, the union `⋃_i φ i` has projective dimension at most
`n` when every quotient `⋃_{j ≤ i} φ j / ⋃_{j < i} φ j` does
(`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_iSup`).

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

**Pierce's lemma**
(`CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_iSup_of_mk_le_aleph`) follows: if
the union of every countable subfamily of a family of subobjects has projective dimension at most
`m`, then the union of a family of at most `ℵₙ` subobjects has projective dimension at most
`m + n`. Index the family by the initial ordinal of its cardinality; each proper initial segment
has at most `ℵₙ₋₁` elements, so induction on `n` and the family version of Auslander's lemma
apply. This is Lemma 2.1 of [Pi], stated there for left ideals of a ring.

## References

* [Au] M. Auslander, *On the dimension of modules and algebras III. Global dimension*, Nagoya Math.
  J. 9 (1955), 67–77, Proposition 3, p. 68.
* [Pi] R. S. Pierce, *The global dimension of Boolean rings*, J. Algebra 7 (1967), 91–99, §2,
  Lemma 2.1, p. 92.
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
        Subobject.cokernelOfLEIsoOfLE (hle i) (hlt i) _ _).symm (n + 1)

/-- **Auslander's lemma for a family of subobjects.** In a Grothendieck abelian category, let
`(φ i)` be a family of subobjects of `X` indexed by a well-ordered type. If every quotient
`⋃_{j ≤ i} φ j / ⋃_{j < i} φ j` has projective dimension at most `n`, then so does the union
`⋃_i φ i`. This is `CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq` for
the increasing family `i ↦ ⋃_{j ≤ i} φ j`. [Au, Prop. 3, p. 68] -/
theorem hasProjectiveDimensionLE_iSup {J : Type w} [LinearOrder J] [WellFoundedLT J]
    (φ : J → Subobject X) {n : ℕ}
    (h : ∀ i, HasProjectiveDimensionLE (cokernel (Subobject.ofLE (⨆ (j) (_ : j < i), φ j)
      (⨆ (j) (_ : j ≤ i), φ j) (biSup_mono fun _ hj ↦ hj.le))) n) :
    HasProjectiveDimensionLE ((⨆ i, φ i : Subobject X) : C) n := by
  let A (i : J) : Subobject X := ⨆ (j) (_ : j ≤ i), φ j
  have hlt (i : J) : ⨆ (j) (_ : j < i), A j = ⨆ (j) (_ : j < i), φ j :=
    le_antisymm (iSup₂_le fun _ hj ↦ biSup_mono fun _ hk ↦ hk.trans_lt hj)
      (iSup₂_mono fun j _ ↦ le_iSup₂_of_le (f := fun k (_ : k ≤ j) ↦ φ k) j le_rfl le_rfl)
  refine hasProjectiveDimensionLE_of_iSup_eq A (fun i i' hi ↦ biSup_mono fun _ hj ↦ hj.trans hi)
    biSup_le_eq_iSup fun i ↦ ?_
  exact hasProjectiveDimensionLT_of_iso (Subobject.cokernelOfLEIsoOfEq (hlt i).symm rfl _ _) _

open Cardinal in
/-- **Pierce's lemma.** In a Grothendieck abelian category, let `(B i)` be a family of at most
`ℵₙ` subobjects of `X`. If the union of every countable subfamily has projective dimension at most
`m`, then the union `⋃_i B i` has projective dimension at most `m + n`. [Pi, Lemma 2.1, p. 92] -/
theorem hasProjectiveDimensionLE_iSup_of_mk_le_aleph {m : ℕ} (n : ℕ) {ι : Type w}
    (B : ι → Subobject X)
    (h : ∀ (κ : Type w) [Countable κ] (f : κ → ι),
      HasProjectiveDimensionLE ((⨆ k, B (f k) : Subobject X) : C) m)
    (hι : #ι ≤ ℵ_ n) :
    HasProjectiveDimensionLE ((⨆ i, B i : Subobject X) : C) (m + n) := by
  induction n generalizing ι with
  | zero =>
    have : Countable ι := mk_le_aleph0_iff.1 (by simpa using hι)
    exact h ι id
  | succ n ih =>
    -- Index the family by the initial ordinal `J` of its cardinality.
    let J := (#ι).ord.ToType
    have hJ : #J = #ι := mk_ord_toType _
    obtain ⟨e⟩ : Nonempty (J ≃ ι) := Cardinal.eq.1 hJ
    -- Every proper initial segment of `J` has at most `ℵₙ` elements.
    have hIio (j : J) : #(Set.Iio j) ≤ ℵ_ n := by
      have hj := mk_Iio_lt j (by rw [hJ, Ordinal.type_toType])
      rw [hJ] at hj
      rw [← Order.lt_succ_iff, succ_aleph]
      exact hj.trans_le (by exact_mod_cast hι)
    have hIic (j : J) : #(Set.Iic j) ≤ ℵ_ n := by
      rw [← Set.insert_Iio]
      exact mk_insert_le.trans ((add_le_add_left (hIio j) 1).trans
        (add_one_of_aleph0_le (aleph0_le_aleph n)).le)
    rw [← e.iSup_comp]
    refine hasProjectiveDimensionLE_iSup (fun j ↦ B (e j)) fun j ↦ ?_
    -- Both `⋃_{k < j} B (e k)` and `⋃_{k ≤ j} B (e k)` have projective dimension at most `m + n`.
    have hlt : HasProjectiveDimensionLE ((⨆ (k) (_ : k < j), B (e k) : Subobject X) : C)
        (m + n) := by
      rw [iSup_subtype']
      exact ih (fun k : Set.Iio j ↦ B (e k)) (fun κ _ f ↦ h κ fun k ↦ e (f k)) (hIio j)
    have hle : HasProjectiveDimensionLE ((⨆ (k) (_ : k ≤ j), B (e k) : Subobject X) : C)
        (m + n) := by
      rw [iSup_subtype']
      exact ih (fun k : Set.Iic j ↦ B (e k)) (fun κ _ f ↦ h κ fun k ↦ e (f k)) (hIic j)
    have : HasProjectiveDimensionLT ((⨆ (k) (_ : k ≤ j), B (e k) : Subobject X) : C)
        (m + n + 1 + 1) :=
      hasProjectiveDimensionLT_of_ge _ (m + n + 1) _ (by lia)
    exact (TauCeti.cokernelSequence_shortExact (Subobject.ofLE _ _
      (biSup_mono fun _ hk ↦ hk.le))).hasProjectiveDimensionLT_X₃ (m + n + 1) hlt this

end CategoryTheory.IsGrothendieckAbelian
