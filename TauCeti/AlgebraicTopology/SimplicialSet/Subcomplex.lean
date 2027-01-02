/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.CategoryTheory.Subfunctor.Image
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
import TauCeti.CategoryTheory.Subfunctor.Image

/-!
# Subcomplexes transported along isomorphisms, and the empty subcomplex

An isomorphism `e : X ≅ Y` of simplicial sets carries a subcomplex `A` of `X` to the subcomplex
`A.preimage e.inv` of `Y`, and the inclusions of the two subcomplexes are isomorphic arrows. Hence
any class of morphisms that respects isomorphisms, such as the (inner) anodyne extensions, contains
one inclusion exactly when it contains the other. Likewise, two monomorphisms into the same
simplicial set with the same range have isomorphic sources, compatibly with the monomorphisms, and
for monomorphisms `i : A ⟶ B` and `f : B ⟶ Z` the inclusion of the range of `i ≫ f` into the
range of `f` is isomorphic, as an arrow, to `i`.

The preimage of a subcomplex along a morphism of simplicial sets is its preimage as a subfunctor,
so results about subfunctors of type-valued functors apply to subcomplexes.

The empty subcomplex `⊥` has no simplices, so it is not `Nonempty`; for instance, slices and
coslices over a diagram restricted to `⊥` are the whole simplicial set.

A simplicial set covered by a family of subcomplexes is their union, so maps out of it are
determined by their restrictions to the members of the family; when the family is an increasing
sequence, compatible maps out of its members glue to a map out of the simplicial set.

## Main results

* `SSet.Subcomplex.isoOfPreimageEq`: for `A.preimage e.inv = B`, the restriction of `e` to an
  isomorphism `(A : SSet) ≅ B`, compatible with the inclusions.
* `SSet.Subcomplex.morphismProperty_ι_iff_of_preimage_eq`: for `A.preimage e.inv = B` and a class
  `W` of morphisms respecting isomorphisms, `W A.ι ↔ W B.ι`.
* `SSet.Subcomplex.isoOfRangeEq`: for monomorphisms `f : X ⟶ Z` and `g : Y ⟶ Z` with the same
  range, the isomorphism `X ≅ Y` through which `f` factors as `g`.
* `SSet.Subcomplex.exists_comp_eq_iff_range_le`: a map factors through a monomorphism `g` exactly
  when its range is contained in that of `g`.
* `SSet.Subcomplex.range_comp_of_epi`: precomposition with an epimorphism does not change the
  range of a morphism.
* `SSet.Subcomplex.lift_lift_ι_comp_lift`, `SSet.Subcomplex.lift_ι_comp_homOfLE`: the inclusions
  between subcomplexes contained in each other compose to the identity, also when one of them is an
  iterated subcomplex.
* `SSet.Subcomplex.morphismProperty_iff_homOfLE_of_range_eq`: for monomorphisms `i : A ⟶ B` and
  `f : B ⟶ Z` and a class `W` of morphisms respecting isomorphisms, `W i` holds exactly when `W`
  holds for the inclusion of the range of `i ≫ f` into the range of `f`.
* `SSet.Subcomplex.preimage_eq_subfunctor_preimage`: the preimage of a subcomplex is its preimage
  as a subfunctor.
* `SSet.Subcomplex.morphismProperty_preimage_ι_iff`: for a monomorphism `f` into `X`, a subcomplex
  `A` of `X` and a class `W` of morphisms respecting isomorphisms, `W` holds for the inclusion of
  the preimage of `A` exactly when it holds for the inclusion of `A ⊓ range f` into `range f`.
* `SSet.Subcomplex.image_injective`: subcomplexes with the same image under a monomorphism are
  equal.
* `SSet.Subcomplex.not_nonempty_bot`: the empty subcomplex `⊥` is not nonempty.
* `SSet.Subcomplex.isColimitιCocone`: a simplicial set covered by a directed family of subcomplexes
  is the colimit of the family.
* `SSet.Subcomplex.hom_ext_of_iSup_eq_top`, `SSet.Subcomplex.exists_ι_comp_eq_of_iSup_eq_top`:
  maps out of a simplicial set covered by subcomplexes, respectively by an increasing sequence of
  subcomplexes, are determined by, respectively glued from, their restrictions.
* `SSet.Subcomplex.isPushout_of_sup_eq_top`: a simplicial set covered by two subcomplexes is their
  pushout along the intersection.
-/

public section

open CategoryTheory

universe u

namespace SSet.Subcomplex

variable {X Y Z : SSet.{u}}

/-- If an isomorphism `e : X ≅ Y` carries a subcomplex `A` of `X` to a subcomplex `B` of `Y`, it
restricts to an isomorphism between `A` and `B`. -/
def isoOfPreimageEq (e : X ≅ Y) {A : X.Subcomplex} {B : Y.Subcomplex} (h : A.preimage e.inv = B) :
    (A : SSet) ≅ B where
  hom := homOfLE (by rw [← h, ← preimage_comp, e.hom_inv_id, preimage_id]) ≫ fromPreimage _ e.hom
  inv := homOfLE h.ge ≫ fromPreimage _ e.inv
  hom_inv_id := by
    rw [← cancel_mono A.ι]
    simp
  inv_hom_id := by
    rw [← cancel_mono B.ι]
    simp

section

variable (e : X ≅ Y) {A : X.Subcomplex} {B : Y.Subcomplex} (h : A.preimage e.inv = B)

/-- The restriction of `e` to `A ≅ B` commutes with the inclusions and `e.hom`. -/
@[reassoc (attr := simp)]
lemma isoOfPreimageEq_hom_ι : (isoOfPreimageEq e h).hom ≫ B.ι = A.ι ≫ e.hom := by
  simp [isoOfPreimageEq]

/-- The restriction of `e` to `A ≅ B` commutes with the inclusions and `e.inv`. -/
@[reassoc (attr := simp)]
lemma isoOfPreimageEq_inv_ι : (isoOfPreimageEq e h).inv ≫ A.ι = B.ι ≫ e.inv := by
  simp [isoOfPreimageEq]

end

/-- If an isomorphism `e : X ≅ Y` carries a subcomplex `A` of `X` to a subcomplex `B` of `Y`, then a
class of morphisms respecting isomorphisms contains the inclusion of `A` exactly when it contains
the inclusion of `B`. -/
lemma morphismProperty_ι_iff_of_preimage_eq (W : MorphismProperty SSet.{u}) [W.RespectsIso]
    (e : X ≅ Y) {A : X.Subcomplex} {B : Y.Subcomplex} (h : A.preimage e.inv = B) :
    W A.ι ↔ W B.ι :=
  W.arrow_mk_iso_iff (Arrow.isoMk (isoOfPreimageEq e h) e (isoOfPreimageEq_hom_ι e h))

section range

variable (f : X ⟶ Z) (g : Y ⟶ Z) [Mono f] [Mono g] (h : range f = range g)

/-- Two monomorphisms into the same simplicial set with the same range have isomorphic sources:
both sources are isomorphic to the common range. -/
noncomputable def isoOfRangeEq : X ≅ Y :=
  asIso (toRange f) ≪≫ Subcomplex.eqToIso h ≪≫ (asIso (toRange g)).symm

/-- The isomorphism of sources of two monomorphisms with the same range is compatible with the
monomorphisms. -/
@[reassoc (attr := simp)]
lemma isoOfRangeEq_hom_comp : (isoOfRangeEq f g h).hom ≫ g = f := by
  have hg : inv (toRange g) ≫ g = (range g).ι := by
    rw [IsIso.inv_comp_eq, toRange_ι]
  simp only [isoOfRangeEq, Iso.trans_hom, asIso_hom, Subcomplex.eqToIso_hom, Iso.symm_hom,
    asIso_inv, Category.assoc, hg, homOfLE_ι, toRange_ι]

/-- The inverse of the isomorphism of sources of two monomorphisms with the same range is
compatible with the monomorphisms. -/
@[reassoc (attr := simp)]
lemma isoOfRangeEq_inv_comp : (isoOfRangeEq f g h).inv ≫ f = g := by
  rw [Iso.inv_comp_eq, isoOfRangeEq_hom_comp]

end range

/-- A map `f` factors through a monomorphism `g` exactly when the range of `f` is contained in that
of `g`. -/
lemma exists_comp_eq_iff_range_le (f : X ⟶ Z) (g : Y ⟶ Z) [Mono g] :
    (∃ a : X ⟶ Y, a ≫ g = f) ↔ range f ≤ range g := by
  refine ⟨?_, fun h ↦ ⟨lift f h ≫ inv (toRange g), ?_⟩⟩
  · rintro ⟨a, rfl⟩
    exact Subfunctor.range_comp_le a g
  · have hg : inv (toRange g) ≫ g = (range g).ι := by
      rw [IsIso.inv_comp_eq, toRange_ι]
    rw [Category.assoc, hg, lift_ι]

/-- Precomposition with an epimorphism does not change the range of a morphism. -/
lemma range_comp_of_epi (e : X ⟶ Y) [Epi e] (f : Y ⟶ Z) : range (e ≫ f) = range f := by
  rw [range_comp, range_eq_top, image_top]

/-- If `A` lies in a subcomplex `C` of `B`, and `C` lies in `A`, then the inclusions of `A` into `C`
and of `C` into `A` compose to the identity. -/
@[reassoc]
lemma lift_lift_ι_comp_lift {A B : X.Subcomplex} {C : (B : SSet).Subcomplex}
    (h : range A.ι ≤ B) (h' : range (lift A.ι h) ≤ C)
    (h'' : range (C.ι ≫ B.ι) ≤ A) : lift _ h' ≫ lift _ h'' = 𝟙 (A : SSet) := by
  rw [← cancel_mono A.ι, Category.assoc, lift_ι, lift_ι_assoc, lift_ι,
    Category.id_comp]

/-- The inclusions between two subcomplexes contained in each other compose to the identity. -/
@[reassoc]
lemma lift_ι_comp_homOfLE {A B : X.Subcomplex} (h : range A.ι ≤ B) (h' : B ≤ A) :
    lift A.ι h ≫ homOfLE h' = 𝟙 (A : SSet) := by
  rw [← cancel_mono A.ι, Category.assoc, homOfLE_ι, lift_ι, Category.id_comp]

/-- Let `i : A ⟶ B` and `f : B ⟶ Z` be monomorphisms of simplicial sets, and let `S ≤ T` be the
ranges of `i ≫ f` and of `f`. Then a class of morphisms respecting isomorphisms contains `i`
exactly when it contains the inclusion of `S` into `T`: the two are isomorphic arrows, through
`toRange (i ≫ f)` and `toRange f`. -/
lemma morphismProperty_iff_homOfLE_of_range_eq (W : MorphismProperty SSet.{u}) [W.RespectsIso]
    {A B : SSet.{u}} (i : A ⟶ B) (f : B ⟶ Z) [Mono i] [Mono f] {S T : Z.Subcomplex} (hST : S ≤ T)
    (hS : range (i ≫ f) = S) (hT : range f = T) :
    W i ↔ W (homOfLE hST) := by
  subst hS hT
  refine W.arrow_mk_iso_iff (Arrow.isoMk (asIso (toRange (i ≫ f))) (asIso (toRange f)) ?_)
  rw [← cancel_mono (range f).ι]
  simp

/-- Subcomplexes with the same image under a monomorphism are equal. -/
lemma image_injective (f : X ⟶ Y) [Mono f] :
    Function.Injective fun A : X.Subcomplex ↦ A.image f :=
  Function.LeftInverse.injective (g := fun B ↦ B.preimage f) fun A ↦ A.preimage_image f

/-- The preimage of a subcomplex along a morphism of simplicial sets is its preimage as a
subfunctor. -/
lemma preimage_eq_subfunctor_preimage (A : X.Subcomplex) (p : Y ⟶ X) :
    A.preimage p = Subfunctor.preimage A p :=
  Subfunctor.ext (funext fun n ↦ by rw [preimage_obj, Subfunctor.preimage_obj])

/-- Let `f : Y ⟶ X` be a monomorphism of simplicial sets and `A` a subcomplex of `X`. A class of
morphisms respecting isomorphisms contains the inclusion of the preimage of `A` into `Y` exactly
when it contains the inclusion of the simplices of `A` in the range of `f` into the range of `f`. -/
lemma morphismProperty_preimage_ι_iff (W : MorphismProperty SSet.{u})
    [W.RespectsIso] (A : X.Subcomplex) (f : Y ⟶ X) [Mono f] :
    W (A.preimage f).ι ↔ W (homOfLE (inf_le_right : A ⊓ range f ≤ range f)) := by
  refine morphismProperty_iff_homOfLE_of_range_eq W _ f _ ?_ rfl
  rw [← image_eq_range, image, preimage_eq_subfunctor_preimage,
    Subfunctor.image_preimage_eq_range_inf, inf_comm]

/-- `Subfunctor.fromPreimage A p` factors through `A.fromPreimage p` via `homOfLE`. -/
@[simp]
lemma homOfLE_fromPreimage (A : X.Subcomplex) (p : Y ⟶ X)
    (h : Subfunctor.preimage A p ≤ A.preimage p) :
    homOfLE h ≫ A.fromPreimage p = Subfunctor.fromPreimage A p :=
  hom_ext (by simp [Subfunctor.fromPreimage_ι])

/-- The empty subcomplex has no simplices: it has dimension `< 0`. -/
@[simp]
lemma not_nonempty_bot : ¬ ((⊥ : X.Subcomplex) : SSet.{u}).Nonempty :=
  (notNonempty_iff_hasDimensionLT_zero _).2 inferInstance

open scoped Simplicial in
/-- A simplex lies in the range iff its representing map factors through the morphism. -/
lemma yonedaEquiv_mem_range_iff {U V : SSet.{u}} {d : ℕ} (f : U ⟶ V)
    (g : Δ[d] ⟶ V) :
    yonedaEquiv g ∈ (Subcomplex.range f).obj _ ↔ ∃ k, k ≫ f = g := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨yonedaEquiv.symm x, yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hx)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨yonedaEquiv k, (yonedaEquiv_comp _ _).symm⟩

/-- Maps out of a simplicial set covered by a family of subcomplexes are determined by their
restrictions to the members of the family. -/
lemma hom_ext_of_iSup_eq_top {ι : Sort*} {A : ι → X.Subcomplex} (hA : ⨆ i, A i = ⊤)
    {f g : X ⟶ Y} (h : ∀ i, (A i).ι ≫ f = (A i).ι ≫ g) : f = g := by
  ext m x
  have hx : x ∈ (⨆ i, A i).obj m := by rw [hA]; trivial
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  exact ConcreteCategory.congr_hom (congr_app (h i) m) ⟨x, hi⟩

/-- A simplicial set covered by two subcomplexes is their pushout along the intersection. -/
lemma isPushout_of_sup_eq_top {A B : X.Subcomplex} (h : A ⊔ B = ⊤) :
    IsPushout (homOfLE (inf_le_left : A ⊓ B ≤ A)) (homOfLE (inf_le_right : A ⊓ B ≤ B)) A.ι B.ι :=
  (BicartSq.isPushout ⟨h, rfl⟩).of_iso (.refl _) (.refl _) (.refl _) (topIso X)
    (by simp) (by simp) (by simp) (by simp)

/-- The inclusions of a monotone family of subcomplexes of `X`, as a cocone with apex `X`. -/
@[expose, simps]
def ιCocone {J : Type*} [Preorder J] (A : J →o X.Subcomplex) :
    Limits.Cocone (A.monotone.functor ⋙ toSSetFunctor) where
  pt := X
  ι := { app j := (A j).ι }

/-- A simplicial set covered by a directed family of subcomplexes is the colimit of the family. -/
noncomputable def isColimitιCocone {J : Type*} [Preorder J] [IsDirectedOrder J]
    {A : J →o X.Subcomplex} (hA : ⨆ j, A j = ⊤) : Limits.IsColimit (ιCocone A) :=
  let c := Preorder.colimitCoconeOfIsLUB A.monotone.functor (pt := ⊤)
    (by rw [← hA]; exact isLUB_iSup)
  (Limits.isColimitOfPreserves toSSetFunctor c.isColimit).ofIsoColimit
    (Limits.Cocone.ext (topIso X))

/-- Maps out of the members of an increasing sequence of subcomplexes covering a simplicial set,
compatible with the inclusions, glue to a map out of the simplicial set. -/
lemma exists_ι_comp_eq_of_iSup_eq_top {A : ℕ →o X.Subcomplex} (hA : ⨆ n, A n = ⊤)
    (f : ∀ n, (A n : SSet.{u}) ⟶ Y)
    (hf : ∀ n, homOfLE (A.monotone n.le_succ) ≫ f (n + 1) = f n) :
    ∃ g : X ⟶ Y, ∀ n, (A n).ι ≫ g = f n := by
  have hf' (a b : ℕ) (hab : a ≤ b) : homOfLE (A.monotone hab) ≫ f b = f a := by
    induction b, hab using Nat.le_induction with
    | base => rw [homOfLE_refl, Category.id_comp]
    | succ b hab ih => rw [← ih, ← hf b, homOfLE_comp_assoc]
  let s : Limits.Cocone (A.monotone.functor ⋙ toSSetFunctor) :=
    { pt := Y
      ι := { app := f
             naturality := fun a b φ ↦ by
               rw [Functor.comp_map, toSSetFunctor_map, Functor.const_obj_map]
               exact (hf' a b (leOfHom φ)).trans (Category.comp_id _).symm } }
  exact ⟨(isColimitιCocone hA).desc s, (isColimitιCocone hA).fac s⟩

/-- If a subcomplex `D` of `B` is contained in the range of `f : A ⟶ B`, then the restriction of
`f` to the preimage of `D` has range `D`. -/
lemma range_preimage_ι_comp_of_le_range {A B : SSet.{u}} (f : A ⟶ B)
    {D : B.Subcomplex} (hD : D ≤ range f) : range ((D.preimage f).ι ≫ f) = D := by
  refine (Subfunctor.range_comp _ _).trans ?_
  rw [Subfunctor.range_ι, Subcomplex.preimage_eq_subfunctor_preimage,
    Subfunctor.image_preimage_eq_range_inf]
  exact inf_eq_right.2 hD

/-- If a subcomplex lies in the range of a monomorphism, its preimage maps isomorphically
onto it. The comparison with the ambient inclusion is `Subcomplex.fromPreimage_ι`. -/
lemma isIso_fromPreimage_of_le_range {A B : SSet.{u}} (f : A ⟶ B) [Mono f]
    {D : B.Subcomplex} (hD : D ≤ range f) : IsIso (D.fromPreimage f) := by
  have hr : range ((D.preimage f).ι ≫ f) = range D.ι :=
    (range_preimage_ι_comp_of_le_range f hD).trans (Subfunctor.range_ι D).symm
  have he : D.fromPreimage f = (isoOfRangeEq ((D.preimage f).ι ≫ f) D.ι hr).hom := by
    rw [← cancel_mono D.ι, fromPreimage_ι, isoOfRangeEq_hom_comp]
  rw [he]
  infer_instance

end SSet.Subcomplex
