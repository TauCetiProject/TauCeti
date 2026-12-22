/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.CategoryTheory.Limits.Shapes.WidePullback.Basic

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

open CategoryTheory Limits TauCeti.CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {Z S : Scheme.{u}} (g : Z ⟶ S) (ι : Type) [Finite ι]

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

variable (J : Type) [Finite J]

/-- Projection of `sectionTupleScheme ν J` onto the `(i, j)` pair of factors in `Y ×_X Y`. -/
noncomputable def sectionTuplePair (i j : J) : sectionTupleScheme ν J ⟶ pullback ν ν :=
  pullback.lift (WidePullback.π _ i) (WidePullback.π _ j) (by simp [WidePullback.π_arrow])

@[reassoc (attr := simp)]
theorem sectionTuplePair_fst (i j : J) :
    sectionTuplePair ν J i j ≫ pullback.fst ν ν = WidePullback.π _ i := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem sectionTuplePair_snd (i j : J) :
    sectionTuplePair ν J i j ≫ pullback.snd ν ν = WidePullback.π _ j := pullback.lift_snd _ _ _

/-- The pair of coordinates of a lifted tuple is the corresponding pullback lift. -/
@[reassoc (attr := simp)]
theorem lift_sectionTuplePair {T : Scheme.{u}} (b : T ⟶ X) (y : J → (T ⟶ Y))
    (hb : ∀ j, y j ≫ ν = b) (i j : J) :
    WidePullback.lift b y hb ≫ sectionTuplePair ν J i j =
      pullback.lift (y i) (y j) ((hb i).trans (hb j).symm) := by
  ext1 <;> simp

end Pair

section Maps

variable {J J' J'' : Type} [Finite J] [Finite J'] [Finite J'']

/-- Contravariant map on `sectionTupleScheme ν` induced by `f : J' → J`. -/
noncomputable def sectionTupleMapOfFun (f : J' → J) :
    sectionTupleScheme ν J ⟶ sectionTupleScheme ν J' :=
  widePullbackMapOfFun (fun _ : J ↦ ν) f

@[reassoc (attr := simp)]
theorem sectionTupleMapOfFun_base (f : J' → J) :
    sectionTupleMapOfFun ν f ≫ WidePullback.base _ = WidePullback.base _ :=
  widePullbackMapOfFun_base (fun _ : J ↦ ν) f

@[reassoc (attr := simp)]
theorem sectionTupleMapOfFun_π (f : J' → J) (j' : J') :
    sectionTupleMapOfFun ν f ≫ WidePullback.π _ j' = WidePullback.π _ (f j') :=
  widePullbackMapOfFun_π (fun _ : J ↦ ν) f j'

@[simp]
theorem sectionTupleMapOfFun_id :
    sectionTupleMapOfFun ν (id : J → J) = 𝟙 (sectionTupleScheme ν J) :=
  widePullbackMapOfFun_id (fun _ : J ↦ ν)

@[reassoc (attr := simp)]
theorem sectionTupleMapOfFun_comp (f : J' → J) (g : J'' → J') :
    sectionTupleMapOfFun ν f ≫ sectionTupleMapOfFun ν g = sectionTupleMapOfFun ν (f ∘ g) :=
  widePullbackMapOfFun_comp (fun _ : J ↦ ν) f g

/-- Reindexing the factors of a section tuple by an equivalence. -/
noncomputable def sectionTupleIsoOfEquiv (e : J' ≃ J) :
    sectionTupleScheme ν J ≅ sectionTupleScheme ν J' :=
  widePullbackIsoOfEquiv (fun _ : J ↦ ν) e

@[simp]
theorem sectionTupleIsoOfEquiv_hom (e : J' ≃ J) :
    (sectionTupleIsoOfEquiv ν e).hom = sectionTupleMapOfFun ν e :=
  widePullbackIsoOfEquiv_hom (fun _ : J ↦ ν) e

@[simp]
theorem sectionTupleIsoOfEquiv_inv (e : J' ≃ J) :
    (sectionTupleIsoOfEquiv ν e).inv = sectionTupleMapOfFun ν e.symm := by
  ext1
  · rename_i j
    rw [sectionTupleMapOfFun_π]
    conv_lhs => rw [← e.apply_symm_apply j]
    exact (widePullbackIsoOfEquiv_inv_π (fun _ : J ↦ ν) e (e.symm j)).trans
      (by simp)
  · simp [sectionTupleIsoOfEquiv]

end Maps

/-- Adding one factor to `sectionTupleScheme ν I` gives `pullback (WidePullback.base _) ν`. -/
noncomputable def sectionTupleOptionIso (I : Type) [Finite I] :
    sectionTupleScheme ν (Option I) ≅ pullback (WidePullback.base (fun _ : I ↦ ν)) ν :=
  widePullbackOptionIso (fun _ : Option I ↦ ν)

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_hom_fst (I : Type) [Finite I] :
    (sectionTupleOptionIso ν I).hom ≫ pullback.fst _ ν = sectionTupleMapOfFun ν Option.some :=
  widePullbackOptionIso_hom_fst (fun _ : Option I ↦ ν)

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_hom_snd (I : Type) [Finite I] :
    (sectionTupleOptionIso ν I).hom ≫ pullback.snd _ ν = WidePullback.π _ none :=
  widePullbackOptionIso_hom_snd (fun _ : Option I ↦ ν)

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_inv_base (I : Type) [Finite I] :
    (sectionTupleOptionIso ν I).inv ≫ WidePullback.base _ =
      pullback.fst _ ν ≫ WidePullback.base (fun _ : I ↦ ν) :=
  widePullbackOptionIso_inv_base (fun _ : Option I ↦ ν)

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_inv_π_none (I : Type) [Finite I] :
    (sectionTupleOptionIso ν I).inv ≫ WidePullback.π _ none = pullback.snd _ ν :=
  widePullbackOptionIso_inv_π_none (fun _ : Option I ↦ ν)

@[reassoc (attr := simp)]
theorem sectionTupleOptionIso_inv_π_some (I : Type) [Finite I] (i : I) :
    (sectionTupleOptionIso ν I).inv ≫ WidePullback.π _ (some i) =
      pullback.fst _ ν ≫ WidePullback.π _ i :=
  widePullbackOptionIso_inv_π_some (fun _ : Option I ↦ ν) i

/-- Any multiplicative morphism property stable under base change passes from `ν` to every
forgetful map `sectionTupleMapOfFun ν e` along an injection `e : J' ↪ J`. -/
theorem sectionTupleMapOfFun_mem_of_injective (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (hν : P ν)
    {J J' : Type} [Finite J] [Finite J'] (e : J' ↪ J) :
    P (sectionTupleMapOfFun ν e) :=
  widePullbackMapOfFun_mem_of_injective P (fun _ : J ↦ ν) e fun _ _ ↦ hν

end Reindexing

end TauCeti.AlgebraicGeometry
