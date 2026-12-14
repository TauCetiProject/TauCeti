/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.AlgebraicGeometry.BaseChangeSection
import Mathlib.Data.Fintype.Card

/-!
# The scheme of tuples of sections

Let `g : Z ⟶ S` be a morphism of schemes and `ι` a finite type. The `ι`-fold fibre power
`Z ×_S ⋯ ×_S Z` (`sectionTupleScheme g ι`) is the scheme of `ι`-tuples of sections of `g`: its
`T`-points over `S` are the families `x : ι → (T ⟶ Z)` of `T`-points of `Z` over `S`, that is,
the families of sections of `Z_T ⟶ T`. Over it lives the universal family of sections
(`universalSection`) of the base change of `Z`.

## Main definitions

* `TauCeti.AlgebraicGeometry.sectionTupleScheme g ι`: the scheme of `ι`-tuples of sections of
  `g`, the fibre power of `Z` over `S`.
* `TauCeti.AlgebraicGeometry.universalSection g ι i`: the universal `i`-th section over it.
* `TauCeti.AlgebraicGeometry.sectionTuplePair` and `TauCeti.AlgebraicGeometry.sectionTupleMapOfFun`:
  projection to a pair of factors and contravariant reindexing.
* `TauCeti.AlgebraicGeometry.sectionTupleMapOfFun_mem_of_injective`: multiplicative morphism
  properties stable under base change pass to forgetful maps.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {Z S : Scheme.{u}} (g : Z ⟶ S) (ι : Type) [Fintype ι]

/-- The **scheme of `ι`-tuples of sections** of `g : Z ⟶ S`: the `ι`-fold fibre power
`Z ×_S ⋯ ×_S Z`. Its `T`-points over `S` are the families of `T`-points of `Z` over `S`
(`WidePullback.lift`), that is, the families of sections of the base change `Z_T ⟶ T`. -/
noncomputable abbrev sectionTupleScheme : Scheme.{u} :=
  widePullback S (fun _ : ι ↦ Z) fun _ ↦ g

/-- The **universal `i`-th section** over the scheme of tuples of sections: the section of the
base change of `Z` to `sectionTupleScheme g ι` given by the `i`-th projection. -/
noncomputable def universalSection (i : ι) :
    sectionTupleScheme g ι ⟶ pullback (WidePullback.base fun _ : ι ↦ g) g :=
  graphSection (T := Over.mk (WidePullback.base _)) (Over.homMk (WidePullback.π _ i))

/-- The universal section is a section of the base change of `g`. -/
@[reassoc (attr := simp)]
theorem universalSection_fst (i : ι) :
    universalSection g ι i ≫ pullback.fst _ g = 𝟙 _ :=
  graphSection_fst _

/-- The universal `i`-th section followed by the projection to `Z` is the `i`-th projection. -/
@[reassoc (attr := simp)]
theorem universalSection_snd (i : ι) :
    universalSection g ι i ≫ pullback.snd _ g = WidePullback.π _ i :=
  graphSection_snd _

section Reindexing

variable {X Y : Scheme.{u}} (ν : Y ⟶ X)

section Pair

variable (J : Type) [Fintype J]

/-- Projection of `sectionTupleScheme ν J` onto the `(i, j)` pair of factors in `Y ×_X Y`. -/
noncomputable def sectionTuplePair (i j : J) : sectionTupleScheme ν J ⟶ pullback ν ν :=
  pullback.lift (WidePullback.π _ i) (WidePullback.π _ j) (by simp [WidePullback.π_arrow])

@[reassoc (attr := simp)]
theorem sectionTuplePair_fst (i j : J) :
    sectionTuplePair ν J i j ≫ pullback.fst ν ν = WidePullback.π _ i := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sectionTuplePair_snd (i j : J) :
    sectionTuplePair ν J i j ≫ pullback.snd ν ν = WidePullback.π _ j := pullback.lift_snd _ _ _

end Pair

section Maps

variable {J J' J'' : Type} [Fintype J] [Fintype J'] [Fintype J'']

/-- Contravariant map on `sectionTupleScheme ν` induced by `f : J' → J`. -/
noncomputable def sectionTupleMapOfFun (f : J' → J) :
    sectionTupleScheme ν J ⟶ sectionTupleScheme ν J' :=
  WidePullback.lift (WidePullback.base _) (fun j' ↦ WidePullback.π _ (f j'))
    (fun j' ↦ WidePullback.π_arrow _ (f j'))

@[reassoc (attr := simp)]
theorem sectionTupleMapOfFun_base (f : J' → J) :
    sectionTupleMapOfFun ν f ≫ WidePullback.base _ = WidePullback.base _ := by
  simp [sectionTupleMapOfFun]

@[reassoc (attr := simp)]
theorem sectionTupleMapOfFun_π (f : J' → J) (j' : J') :
    sectionTupleMapOfFun ν f ≫ WidePullback.π _ j' = WidePullback.π _ (f j') := by
  simp [sectionTupleMapOfFun]

@[simp]
theorem sectionTupleMapOfFun_id :
    sectionTupleMapOfFun ν (id : J → J) = 𝟙 (sectionTupleScheme ν J) := by ext <;> simp

@[reassoc (attr := simp)]
theorem sectionTupleMapOfFun_comp (f : J' → J) (g : J'' → J') :
    sectionTupleMapOfFun ν f ≫ sectionTupleMapOfFun ν g = sectionTupleMapOfFun ν (f ∘ g) := by
  ext <;> simp

/-- Reindexing the factors of a section tuple by an equivalence. -/
noncomputable def sectionTupleIsoOfEquiv (e : J' ≃ J) :
    sectionTupleScheme ν J ≅ sectionTupleScheme ν J' where
  hom := sectionTupleMapOfFun ν e
  inv := sectionTupleMapOfFun ν e.symm
  hom_inv_id := by ext1 <;> simp
  inv_hom_id := by ext1 <;> simp

@[simp]
theorem sectionTupleIsoOfEquiv_hom (e : J' ≃ J) :
    (sectionTupleIsoOfEquiv ν e).hom = sectionTupleMapOfFun ν e := (rfl)

@[simp]
theorem sectionTupleIsoOfEquiv_inv (e : J' ≃ J) :
    (sectionTupleIsoOfEquiv ν e).inv = sectionTupleMapOfFun ν e.symm := (rfl)

end Maps

/-- Adding one factor to `sectionTupleScheme ν I` gives `pullback (WidePullback.base _) ν`. -/
noncomputable def sectionTupleOptionIso (I : Type) [Fintype I] :
    sectionTupleScheme ν (Option I) ≅ pullback (WidePullback.base (fun _ : I ↦ ν)) ν where
  hom := pullback.lift (sectionTupleMapOfFun ν Option.some) (WidePullback.π _ none) (by simp)
  inv := WidePullback.lift (pullback.fst _ _ ≫ WidePullback.base _)
    (Option.rec (pullback.snd _ _) (fun i ↦ pullback.fst _ _ ≫ WidePullback.π _ i))
    (fun j ↦ by cases j with
      | none => exact pullback.condition.symm
      | some i => simp [WidePullback.π_arrow])
  hom_inv_id := by ext1 <;> [ (rename_i j; cases j <;> simp); simp ]
  inv_hom_id := by ext1 <;> [ ext1 <;> simp; simp ]

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_hom_fst (I : Type) [Fintype I] :
    (sectionTupleOptionIso ν I).hom ≫ pullback.fst _ ν = sectionTupleMapOfFun ν Option.some :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_hom_snd (I : Type) [Fintype I] :
    (sectionTupleOptionIso ν I).hom ≫ pullback.snd _ ν = WidePullback.π _ none :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_inv_base (I : Type) [Fintype I] :
    (sectionTupleOptionIso ν I).inv ≫ WidePullback.base _ =
      pullback.fst _ ν ≫ WidePullback.base (fun _ : I ↦ ν) :=
  WidePullback.lift_base _ _ _ _

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_inv_π_none (I : Type) [Fintype I] :
    (sectionTupleOptionIso ν I).inv ≫ WidePullback.π _ none = pullback.snd _ ν :=
  WidePullback.lift_π _ _ _ _ none

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_inv_π_some (I : Type) [Fintype I] (i : I) :
    (sectionTupleOptionIso ν I).inv ≫ WidePullback.π _ (some i) =
      pullback.fst _ ν ≫ WidePullback.π _ i :=
  WidePullback.lift_π _ _ _ _ (some i)

private theorem sectionTupleMapOfFun_subtype_ne (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (hν : P ν)
    {J : Type} [Fintype J] [DecidableEq J] (j₀ : J) :
    P (sectionTupleMapOfFun ν (Function.Embedding.subtype (fun j : J ↦ j ≠ j₀))) := by
  let J'' := {j : J // j ≠ j₀}
  let eqv : Option J'' ≃ J :=
    { toFun := Option.rec j₀ Subtype.val
      invFun := fun j ↦ if h : j = j₀ then none else some ⟨j, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some x => simp [x.property]
      right_inv := fun j ↦ by by_cases h : j = j₀ <;> simp [h] }
  let iso := sectionTupleIsoOfEquiv ν eqv
  -- The equivalence on `some` is the inclusion of the complement of `j₀`.
  have hsome : eqv ∘ Option.some = Subtype.val := funext fun _ ↦ rfl
  have heq : sectionTupleMapOfFun ν (Function.Embedding.subtype (fun j : J ↦ j ≠ j₀)) =
      iso.hom ≫ (sectionTupleOptionIso ν J'').hom ≫ pullback.fst _ ν := by
    rw [sectionTupleOptionIso_hom_fst]
    exact ((sectionTupleMapOfFun_comp ν eqv Option.some).trans
      (congrArg (sectionTupleMapOfFun ν) hsome)).symm
  rw [heq]
  exact P.comp_mem _ _ (P.of_isIso iso.hom) (P.comp_mem _ _ (P.of_isIso _) (P.pullback_fst _ ν hν))

private theorem sectionTupleMapOfFun_mem_aux (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (hν : P ν) :
    ∀ {n : ℕ} {J J' : Type} [Fintype J] [Fintype J'] (e : J' ↪ J),
      Fintype.card J - Fintype.card J' = n → P (sectionTupleMapOfFun ν e)
  | 0, J, J', _, _, e, hn => by
    let eqv := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective, le_antisymm (Fintype.card_le_of_injective e e.injective)
        (Nat.sub_eq_zero_iff_le.mp hn)⟩)
    exact P.of_isIso (sectionTupleIsoOfEquiv ν eqv).hom
  | n + 1, J, J', _, _, e, hn => by
    have : DecidableEq J := Classical.decEq J
    have hlt : Fintype.card J' < Fintype.card J := by omega
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, j₀ ∉ Set.range e := by
      by_contra h; push Not at h
      exact absurd (Fintype.card_le_of_surjective e fun j ↦ h j) (not_le_of_gt hlt)
    let e₁ : J' ↪ {j : J // j ≠ j₀} := ⟨fun j' ↦ ⟨e j', fun h ↦ hj₀ ⟨j', h⟩⟩,
      fun a b h ↦ e.injective (congrArg Subtype.val h)⟩
    have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
    have hcardJ'' : Fintype.card {j : J // j ≠ j₀} = Fintype.card J - 1 := by
      simp [Fintype.card_subtype_compl]
    have hP₁ := sectionTupleMapOfFun_mem_aux P hν (n := n) e₁ (by omega)
    have he : e = e₁.trans (Function.Embedding.subtype _) := Function.Embedding.ext fun _ ↦ rfl
    rw [he, Function.Embedding.coe_trans, ← sectionTupleMapOfFun_comp]
    exact P.comp_mem _ _ (sectionTupleMapOfFun_subtype_ne ν P hν j₀) hP₁

/-- Any multiplicative morphism property stable under base change passes from `ν` to every
forgetful map `sectionTupleMapOfFun ν e` along an injection `e : J' ↪ J`. -/
theorem sectionTupleMapOfFun_mem_of_injective (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (hν : P ν)
    {J J' : Type} [Fintype J] [Fintype J'] (e : J' ↪ J) :
    P (sectionTupleMapOfFun ν e) :=
  sectionTupleMapOfFun_mem_aux ν P hν e rfl

end Reindexing

end TauCeti.AlgebraicGeometry
