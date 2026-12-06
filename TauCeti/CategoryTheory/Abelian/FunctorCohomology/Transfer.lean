/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Transfer quotient and norm map for functor cohomology

Given a finite family of morphisms `f : ι → (V' ⟶ V'')` of functors `C ⥤ Type w` over `V` (so
`f i ≫ p' = p` for `p : V' ⟶ V` and `p' : V'' ⟶ V`), we construct the transfer quotient `Q` of
`ℤ[V']` by the differences of *permuted pairs* in `V' ×_V V'` (`fiberPairFunctor p`,
`permutedPairs f p`), together with `m : ℤ[V'] ⟶ Q` (`transferProj`), `l : Q ⟶ ℤ[V]`
(`transferDescent`), and `ν : Q ⟶ ℤ[V'']` (`transferNorm`). They satisfy `m ≫ l = ℤ[p]`,
`m ≫ ν = ∑ i, ℤ[f i]`, and `ν ≫ ℤ[p'] = Fintype.card ι • l` (inducing the corresponding transfer
relation `precomp_transferNorm_comp_free` on `Extⁿ(-, F)`), while fibre differences vanish locally
on `permutedPairs f p` and generators in `Subfunctor.range p` lie in the image of `l`.

## Provenance

Adapted from `New.Variety.permutedPairs` and `New.Variety.exists_transfer_map`
(`src/Lib/Cohomology/Etale/RelativeChains.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), using Mathlib's
`Types.PullbackObj`, `AddCommGrpCat.free`, `Subfunctor`, `cokernel`, and `Ext`.
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {V V' V'' : C ⥤ Type w}

/-- The fibre product `V' ×_V V'` of `p : V' ⟶ V` with itself, as a functor `C ⥤ Type w`. -/
@[expose, simps]
def fiberPairFunctor (p : V' ⟶ V) : C ⥤ Type w where
  obj c := Types.PullbackObj (p.app c) (p.app c)
  map g := TypeCat.ofHom fun x ↦ ⟨(V'.map g x.val.fst, V'.map g x.val.snd), by
    rw [NatTrans.naturality_apply p g x.val.fst, NatTrans.naturality_apply p g x.val.snd,
      x.property]⟩

/-- The first projection `V' ×_V V' ⟶ V'`. -/
def fiberPairFst (p : V' ⟶ V) : fiberPairFunctor p ⟶ V' where
  app _ := TypeCat.ofHom fun x ↦ x.val.fst

@[simp]
theorem fiberPairFst_app (p : V' ⟶ V) (c : C) (x : (fiberPairFunctor p).obj c) :
    (fiberPairFst p).app c x = x.val.fst :=
  (rfl)

/-- The second projection `V' ×_V V' ⟶ V'`. -/
def fiberPairSnd (p : V' ⟶ V) : fiberPairFunctor p ⟶ V' where
  app _ := TypeCat.ofHom fun x ↦ x.val.snd

@[simp]
theorem fiberPairSnd_app (p : V' ⟶ V) (c : C) (x : (fiberPairFunctor p).obj c) :
    (fiberPairSnd p).app c x = x.val.snd :=
  (rfl)

/-- The two projections from `V' ×_V V'` equalize `p`. -/
@[reassoc]
theorem fiberPairFst_comp (p : V' ⟶ V) : fiberPairFst p ≫ p = fiberPairSnd p ≫ p :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.property)

/-- The subfunctor of `V' ×_V V'` consisting of *permuted pairs*: pairs `(w₀, w₁)` in a fibre of
`p` whose tuples `(f i c w₁)ᵢ` and `(f i c w₀)ᵢ` agree up to a permutation of `ι`. -/
def permutedPairs {ι : Type*} (f : ι → (V' ⟶ V'')) (p : V' ⟶ V) :
    Subfunctor (fiberPairFunctor p) where
  obj c := { x : (fiberPairFunctor p).obj c |
    ∃ e : ι ≃ ι, ∀ i : ι, (f i).app c x.val.snd = (f (e i)).app c x.val.fst }
  map g := fun x ⟨e, he⟩ ↦ ⟨e, fun i ↦
    (NatTrans.naturality_apply (f i) g x.val.snd).trans
      ((congrArg (V''.map g) (he i)).trans (NatTrans.naturality_apply (f (e i)) g x.val.fst).symm)⟩

/-- Membership characterization for `permutedPairs f p`. -/
@[simp]
theorem mem_permutedPairs_iff {ι : Type*} (f : ι → (V' ⟶ V'')) (p : V' ⟶ V) {c : C}
    (x : (fiberPairFunctor p).obj c) :
    x ∈ (permutedPairs f p).obj c ↔
      ∃ e : ι ≃ ι, ∀ i : ι, (f i).app c x.val.snd = (f (e i)).app c x.val.fst :=
  Iff.rfl

section Transfer

variable {ι : Type*} (f : ι → (V' ⟶ V'')) (p : V' ⟶ V)

/-- The difference morphism `ℤ[permutedPairs f p] ⟶ ℤ[V']` sending `[(w₀, w₁)] ↦ [w₀] - [w₁]`. -/
noncomputable def transferDiff :
    (permutedPairs f p).toFunctor ⋙ AddCommGrpCat.free ⟶ V' ⋙ AddCommGrpCat.free :=
  Functor.whiskerRight ((permutedPairs f p).ι ≫ fiberPairFst p) AddCommGrpCat.free -
    Functor.whiskerRight ((permutedPairs f p).ι ≫ fiberPairSnd p) AddCommGrpCat.free

/-- On components, `transferDiff f p` is the difference of the free maps induced by the two
projections from `permutedPairs f p` to `V'`. -/
@[simp]
theorem transferDiff_app (c : C) :
    (transferDiff f p).app c =
      AddCommGrpCat.free.map (((permutedPairs f p).ι ≫ fiberPairFst p).app c) -
        AddCommGrpCat.free.map (((permutedPairs f p).ι ≫ fiberPairSnd p).app c) :=
  (rfl)

/-- On a generator `FreeAddCommGroup.of y`, `transferDiff f p` sends `[y]` to
`[y.fst] - [y.snd]`. -/
theorem transferDiff_app_of {c : C} (y : (permutedPairs f p).obj c) :
    (transferDiff f p).app c (FreeAddCommGroup.of y) =
      FreeAddCommGroup.of y.val.val.fst - FreeAddCommGroup.of y.val.val.snd :=
  (rfl)

/-- The transfer quotient `Q = coker(transferDiff f p)` of `ℤ[V']` by permuted-pair differences. -/
noncomputable def transferQuot : C ⥤ AddCommGrpCat.{w} := cokernel (transferDiff f p)

/-- The quotient epimorphism `m : ℤ[V'] ⟶ Q`. -/
noncomputable def transferProj : V' ⋙ AddCommGrpCat.free ⟶ transferQuot f p :=
  cokernel.π (transferDiff f p)

instance : Epi (transferProj f p) := inferInstanceAs (Epi (cokernel.π (transferDiff f p)))

/-- `transferProj f p` annihilates `transferDiff f p`. -/
@[reassoc (attr := simp)]
theorem transferDiff_comp_transferProj : transferDiff f p ≫ transferProj f p = 0 :=
  cokernel.condition (transferDiff f p)

/-- Universal property of `transferQuot f p`: any morphism `g : ℤ[V'] ⟶ G` annihilating
`transferDiff f p` descends to `transferQuot f p ⟶ G`. -/
noncomputable def transferQuot.desc {G : C ⥤ AddCommGrpCat.{w}}
    (g : V' ⋙ AddCommGrpCat.free ⟶ G) (hg : transferDiff f p ≫ g = 0) :
    transferQuot f p ⟶ G :=
  cokernel.desc (transferDiff f p) g hg

/-- Descending along `transferQuot.desc` recovers `g` after precomposing with `transferProj f p`. -/
@[reassoc (attr := simp)]
theorem transferProj_desc {G : C ⥤ AddCommGrpCat.{w}} (g : V' ⋙ AddCommGrpCat.free ⟶ G)
    (hg : transferDiff f p ≫ g = 0) :
    transferProj f p ≫ transferQuot.desc f p g hg = g :=
  cokernel.π_desc _ _ _

/-- Two morphisms out of `transferQuot f p` agree if they agree after precomposing with
`transferProj f p`. -/
@[ext]
theorem transferQuot.hom_ext {G : C ⥤ AddCommGrpCat.{w}} {h₁ h₂ : transferQuot f p ⟶ G}
    (h : transferProj f p ≫ h₁ = transferProj f p ≫ h₂) : h₁ = h₂ :=
  (cancel_epi (transferProj f p)).mp h

/-- `ℤ[p]` annihilates `transferDiff f p` because `p` agrees on both entries of a fibre pair. -/
@[reassoc (attr := simp)]
theorem transferDiff_comp_free :
    transferDiff f p ≫ Functor.whiskerRight p AddCommGrpCat.free = 0 := by
  rw [transferDiff, Preadditive.sub_comp, ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp,
    Category.assoc, Category.assoc, fiberPairFst_comp, sub_self]

/-- The descent morphism `l : Q ⟶ ℤ[V]` induced by `ℤ[p]`. -/
noncomputable def transferDescent : transferQuot f p ⟶ V ⋙ AddCommGrpCat.free :=
  cokernel.desc _ (Functor.whiskerRight p AddCommGrpCat.free) (transferDiff_comp_free f p)

/-- First transfer identity: `m ≫ l = ℤ[p]`. -/
@[reassoc (attr := simp)] theorem transferProj_comp_transferDescent :
    transferProj f p ≫ transferDescent f p = Functor.whiskerRight p AddCommGrpCat.free :=
  cokernel.π_desc _ _ _

/-- `∑ i, ℤ[f i]` annihilates `transferDiff f p` because permuted pairs reorder the summands. -/
@[reassoc (attr := simp)]
theorem transferDiff_comp_sum_free [Fintype ι] :
    transferDiff f p ≫ ∑ i : ι, Functor.whiskerRight (f i) AddCommGrpCat.free = 0 := by
  refine NatTrans.ext (funext fun c ↦ AddCommGrpCat.hom_ext <|
    FreeAddCommGroup.lift.symm.injective (funext fun y ↦ ?_))
  obtain ⟨e, he⟩ := y.property
  let ev : (((permutedPairs f p).toFunctor ⋙ AddCommGrpCat.free).obj c ⟶
      (V'' ⋙ AddCommGrpCat.free).obj c) →+ ((V'' ⋙ AddCommGrpCat.free).obj c) :=
    (AddMonoidHom.eval (FreeAddCommGroup.of y)).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom
  have h1 : ev ((transferDiff f p ≫ ∑ i : ι, Functor.whiskerRight (f i) AddCommGrpCat.free).app c) =
      0 := by
    rw [transferDiff, Preadditive.sub_comp, Preadditive.comp_sum, Preadditive.comp_sum,
      NatTrans.app_sub, NatTrans.app_sum, NatTrans.app_sum, map_sub, map_sum, map_sum, sub_eq_zero]
    exact (Fintype.sum_equiv e _ _ fun i ↦ by exact congrArg FreeAddCommGroup.of (he i)).symm
  -- `FreeAddCommGroup.lift.symm g y` is definitionally `g (FreeAddCommGroup.of y) = ev g`.
  exact h1

/-- The transfer norm morphism `ν : Q ⟶ ℤ[V'']` induced by `∑ i, ℤ[f i]`. -/
noncomputable def transferNorm [Fintype ι] : transferQuot f p ⟶ V'' ⋙ AddCommGrpCat.free :=
  cokernel.desc _ (∑ i : ι, Functor.whiskerRight (f i) AddCommGrpCat.free)
    (transferDiff_comp_sum_free f p)

/-- Second transfer identity: `m ≫ ν = ∑ i, ℤ[f i]`. -/
@[reassoc (attr := simp)] theorem transferProj_comp_transferNorm [Fintype ι] :
    transferProj f p ≫ transferNorm f p = ∑ i : ι, Functor.whiskerRight (f i) AddCommGrpCat.free :=
  cokernel.π_desc _ _ _

/-- Third transfer identity: if `f i ≫ p' = p` for all `i`, then `ν ≫ ℤ[p'] = |ι| • l`. -/
@[reassoc]
theorem transferNorm_comp_free [Fintype ι] {p' : V'' ⟶ V} (hf : ∀ i : ι, f i ≫ p' = p) :
    transferNorm f p ≫ Functor.whiskerRight p' AddCommGrpCat.free =
      Fintype.card ι • transferDescent f p := by
  refine (cancel_epi (transferProj f p)).mp ?_
  rw [transferProj_comp_transferNorm_assoc, Preadditive.sum_comp, Linear.comp_smul,
    transferProj_comp_transferDescent]
  simp_rw [← Functor.whiskerRight_comp, hf, Finset.sum_const, Finset.card_univ]

/-- On `Extⁿ(-, F)`, pulling back along `ℤ[p']` followed by `transferNorm f p` equals
`Fintype.card ι` times pulling back along `transferDescent f p`. -/
theorem precomp_transferNorm_comp_free [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [Fintype ι]
    {p' : V'' ⟶ V} (hf : ∀ i : ι, f i ≫ p' = p) (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ)
    (x : Ext.{t} (V ⋙ AddCommGrpCat.free) F n) :
    (Ext.mk₀ (transferNorm f p)).comp
        ((Ext.mk₀ (Functor.whiskerRight p' AddCommGrpCat.free)).comp x (zero_add n)) (zero_add n) =
      Fintype.card ι • (Ext.mk₀ (transferDescent f p)).comp x (zero_add n) := by
  -- `Ext.addEquiv₀.symm g` is definitionally `Ext.mk₀ g`, and
  -- `(Ext.bilinearComp _ _ _ 0 n n (zero_add n)).flip x α` is definitionally
  -- `α.comp x (zero_add n)`.
  have hsmul : Ext.mk₀ (Fintype.card ι • transferDescent f p) =
      Fintype.card ι • Ext.mk₀ (transferDescent f p) :=
    map_nsmul Ext.addEquiv₀.symm (Fintype.card ι) (transferDescent f p)
  rw [← Ext.comp_assoc _ _ x rfl (zero_add n) (zero_add n), Ext.mk₀_comp_mk₀,
    transferNorm_comp_free f p hf, hsmul]
  exact map_nsmul ((Ext.bilinearComp _ _ _ 0 n n (zero_add n)).flip x) (Fintype.card ι)
    (Ext.mk₀ (transferDescent f p))

/-- Any fibre pair `(w₀, w₁)` landing in `permutedPairs f p` after `g : c ⟶ d` has `[w₀] - [w₁]`
killed in `transferQuot f p` after `g`. -/
theorem transferProj_sub_map_eq_zero_of_mem_permutedPairs {c d : C}
    (x : (fiberPairFunctor p).obj c) (g : c ⟶ d)
    (hg : (fiberPairFunctor p).map g x ∈ (permutedPairs f p).obj d) :
    (transferQuot f p).map g ((transferProj f p).app c
      (FreeAddCommGroup.of x.val.fst - FreeAddCommGroup.of x.val.snd)) = 0 := by
  have hnat := NatTrans.naturality_apply (transferProj f p) g
    (FreeAddCommGroup.of x.val.fst - FreeAddCommGroup.of x.val.snd)
  have hcond := ConcreteCategory.congr_hom
    (NatTrans.congr_app (transferDiff_comp_transferProj f p) d)
    (FreeAddCommGroup.of ⟨(fiberPairFunctor p).map g x, hg⟩)
  have hmap : (V' ⋙ AddCommGrpCat.free).map g
      (FreeAddCommGroup.of x.val.fst - FreeAddCommGroup.of x.val.snd) =
      (transferDiff f p).app d (FreeAddCommGroup.of ⟨(fiberPairFunctor p).map g x, hg⟩) := by
    rw [transferDiff_app_of]
    exact map_sub _ _ _
  exact hnat.symm.trans ((congrArg ((transferProj f p).app d) hmap).trans
    (hcond.trans (by rw [NatTrans.app_zero]; exact AddMonoidHom.zero_apply _)))

/-- Every generator `[y]` with `y ∈ (Subfunctor.range p).obj c` lies in the image of
`(transferDescent f p).app c`. -/
theorem mem_range_transferDescent_of_mem_range {c : C} {y : V.obj c}
    (hy : y ∈ (Subfunctor.range p).obj c) :
    FreeAddCommGroup.of y ∈ Set.range ((transferDescent f p).app c) := by
  obtain ⟨w, rfl⟩ := hy
  exact ⟨(transferProj f p).app c (FreeAddCommGroup.of w), ConcreteCategory.congr_hom
    (NatTrans.congr_app (transferProj_comp_transferDescent f p) c) (FreeAddCommGroup.of w)⟩

end Transfer

end CategoryTheory
