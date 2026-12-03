/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.MorphismProperty.Basic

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

## Main results

* `SSet.Subcomplex.isoOfPreimageEq`: for `A.preimage e.inv = B`, the restriction of `e` to an
  isomorphism `(A : SSet) ≅ B`, compatible with the inclusions.
* `SSet.Subcomplex.morphismProperty_ι_iff_of_preimage_eq`: for `A.preimage e.inv = B` and a class
  `W` of morphisms respecting isomorphisms, `W A.ι ↔ W B.ι`.
* `SSet.Subcomplex.isoOfRangeEq`: for monomorphisms `f : X ⟶ Z` and `g : Y ⟶ Z` with the same
  range, the isomorphism `X ≅ Y` through which `f` factors as `g`.
* `SSet.Subcomplex.exists_comp_eq_iff_range_le`: a map factors through a monomorphism `g` exactly
  when its range is contained in that of `g`.
* `SSet.Subcomplex.lift_lift_ι_comp_lift`, `SSet.Subcomplex.lift_ι_comp_homOfLE`: the inclusions
  between subcomplexes contained in each other compose to the identity, also when one of them is an
  iterated subcomplex.
* `SSet.Subcomplex.morphismProperty_iff_homOfLE_of_range_eq`: for monomorphisms `i : A ⟶ B` and
  `f : B ⟶ Z` and a class `W` of morphisms respecting isomorphisms, `W i` holds exactly when `W`
  holds for the inclusion of the range of `i ≫ f` into the range of `f`.
* `SSet.Subcomplex.preimage_eq_subfunctor_preimage`: the preimage of a subcomplex is its preimage
  as a subfunctor.
* `SSet.Subcomplex.exists_desc_iSup_range`: compatible maps out of a family of simplicial sets over
  `X` glue to a map out of the union of their ranges in `X`.
* `SSet.Subcomplex.not_nonempty_bot`: the empty subcomplex `⊥` is not nonempty.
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

/-- The preimage of a subcomplex along a morphism of simplicial sets is its preimage as a
subfunctor. -/
lemma preimage_eq_subfunctor_preimage (A : X.Subcomplex) (p : Y ⟶ X) :
    A.preimage p = Subfunctor.preimage A p :=
  Subfunctor.ext (funext fun n ↦ by rw [preimage_obj, Subfunctor.preimage_obj])

/-- **Gluing maps along a jointly surjective family.** Maps `g i : Z i ⟶ Y` glue to the union of
the ranges of maps `f i : Z i ⟶ X` as soon as `g i` and `g j` agree on all simplices of `Z i` and
`Z j` with the same image in `X`. The maps `f i` need not be monomorphisms. -/
lemma exists_desc_iSup_range {ι : Type*} {Z : ι → SSet.{u}} (f : ∀ i, Z i ⟶ X) (g : ∀ i, Z i ⟶ Y)
    (h : ∀ i j n (z : (Z i).obj n) (w : (Z j).obj n), (f i).app n z = (f j).app n w →
      (g i).app n z = (g j).app n w) :
    ∃ φ : ((⨆ i, range (f i) : X.Subcomplex) : SSet) ⟶ Y,
      ∀ i, lift (f i) (le_iSup (fun i ↦ range (f i)) i) ≫ φ = g i := by
  have hx {n : SimplexCategoryᵒᵖ} (x : ((⨆ i, range (f i) : X.Subcomplex) : SSet).obj n) :
      ∃ (i : ι) (z : (Z i).obj n), (f i).app n z = x.val := by
    simpa using x.property
  choose i z hz using @hx
  refine ⟨{ app n := ↾fun x ↦ (g (i x)).app n (z x), naturality n m a := ?_ }, fun j ↦ ?_⟩
  · ext x
    have e : ((⨆ i, range (f i) : X.Subcomplex) : SSet).map a x =
      ⟨X.map a x.val, Subfunctor.map _ a x.property⟩ := rfl
    simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply, TypeCat.Fun.toFun_apply,
      ← NatTrans.naturality_apply]
    exact h _ _ _ _ _ (by rw [hz, NatTrans.naturality_apply, hz, e])
  · ext n x
    exact h _ _ _ _ _ (hz _)

/-- Maps out of the union of the ranges of maps `f i : Z i ⟶ X` are equal when their restrictions
to every `Z i` are. -/
lemma hom_ext_iSup_range {ι : Type*} {Z : ι → SSet.{u}} {f : ∀ i, Z i ⟶ X}
    {φ ψ : ((⨆ i, range (f i) : X.Subcomplex) : SSet) ⟶ Y}
    (h : ∀ i, lift (f i) (le_iSup (fun i ↦ range (f i)) i) ≫ φ =
      lift (f i) (le_iSup (fun i ↦ range (f i)) i) ≫ ψ) : φ = ψ := by
  ext n ⟨x, hx⟩
  obtain ⟨i, z, rfl⟩ : ∃ (i : ι) (z : (Z i).obj n), (f i).app n z = x := by simpa using hx
  exact congr($(h i).app n z)

/-- The empty subcomplex has no simplices: it has dimension `< 0`. -/
@[simp]
lemma not_nonempty_bot : ¬ ((⊥ : X.Subcomplex) : SSet.{u}).Nonempty :=
  (notNonempty_iff_hasDimensionLT_zero _).2 inferInstance

end SSet.Subcomplex
