/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The top cohomology reflection on a derived aisle

Let `C` be an abelian category. If `X` lies in the aisle `D^{≤ q}(C)`, the natural projection
`X ⟶ Hᵠ(X)[-q]` exhibits the reflection onto objects concentrated in degree `q`. At `q = 0` this
is the zeroth Postnikov projection for a connective complex in cohomological indexing.

* `homologyFunctorSingleAdjunction` packages the additive bijection `homAddEquivOfIsLE` as
  an adjunction. Its unit `topCohomologyπ` is the canonical truncation map under the natural
  comparison `truncGEIsoTopCohomology`.
* `topCohomologyTriangle_distinguished` retains the inclusion of the lower part, the projection
  and the connecting map, with naturality of all three maps.
* `existsUnique_topCohomologyπ_comp` gives unique factorization to every `Y ≥ q`.
  `homAddEquivOfIsLEOfIsGE` computes all such morphisms by applying `Hᵠ`. There is no lower
  bound on `X` or upper bound on `Y`.

## References

* A. A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, §1.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Triangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open TStructure

section Projection

variable (X : DerivedCategory C) (q : ℤ) [X.IsLE q]

/-- The canonical map from an object of `D^{≤ q}(C)` to its cohomology in degree `q`,
placed in degree `q`. -/
def topCohomologyπ : X ⟶ (singleFunctor C q).obj ((homologyFunctor C q).obj X) :=
  (homAddEquivOfIsLE _).symm (𝟙 _)

/-- The top cohomology projection induces the identity on cohomology in degree `q`,
using the canonical identification for an object placed in that degree. -/
@[reassoc (attr := simp)]
lemma homologyFunctor_map_topCohomologyπ :
    (homologyFunctor C q).map (X.topCohomologyπ q) ≫
      (singleFunctorCompHomologyFunctorIso C q).hom.app ((homologyFunctor C q).obj X) = 𝟙 _ := by
  rw [← homAddEquivOfIsLE_apply, topCohomologyπ, AddEquiv.apply_symm_apply]

instance isIso_homologyFunctor_map_topCohomologyπ :
    IsIso ((homologyFunctor C q).map (X.topCohomologyπ q)) := by
  rw [← isIso_comp_right_iff _ ((singleFunctorCompHomologyFunctorIso C q).hom.app _),
    homologyFunctor_map_topCohomologyπ]
  infer_instance

/-- The canonical identification of the truncation of `X ≤ q` in degrees at least `q`
with `Hᵠ(X)[-q]`. -/
def truncGEIsoTopCohomology :
    (t.truncGE q).obj X ≅ (singleFunctor C q).obj ((homologyFunctor C q).obj X) :=
  have : IsIso (t.descTruncGE (X.topCohomologyπ q) q) := by
    rw [isIso_descTruncGE_iff]
    intro i hi
    obtain rfl | hi := hi.eq_or_lt
    · infer_instance
    · exact (X.isZero_of_isLE q i hi).isIso (isZero_of_isLE _ q i hi) _
  asIso (t.descTruncGE (X.topCohomologyπ q) q)

@[reassoc (attr := simp)]
lemma truncGEπ_app_truncGEIsoTopCohomology_hom :
    (t.truncGEπ q).app X ≫ (X.truncGEIsoTopCohomology q).hom = X.topCohomologyπ q :=
  t.π_descTruncGE _ _

/-- The top cohomology projection is an isomorphism precisely for objects concentrated
in degree `q`. -/
lemma isIso_topCohomologyπ_iff :
    IsIso (X.topCohomologyπ q) ↔ X.IsGE q := by
  rw [← truncGEπ_app_truncGEIsoTopCohomology_hom, isIso_comp_right_iff]
  exact (t.isGE_iff_isIso_truncGEπ_app q X).symm

variable {X q}

/-- Naturality in the source of the additive bijection for maps into an object
placed in the top degree. -/
lemma comp_homAddEquivOfIsLE {X' : DerivedCategory C} [X'.IsLE q] {B : C} (f : X' ⟶ X)
    (g : X ⟶ (singleFunctor C q).obj B) :
    homAddEquivOfIsLE B (f ≫ g) = (homologyFunctor C q).map f ≫ homAddEquivOfIsLE B g := by
  rw [homAddEquivOfIsLE_apply, homAddEquivOfIsLE_apply, Functor.map_comp, Category.assoc]

/-- Every morphism to `B[-q]` factors through the top cohomology projection using
the map induced on cohomology. -/
@[reassoc]
lemma topCohomologyπ_comp_homAddEquivOfIsLE {B : C} (f : X ⟶ (singleFunctor C q).obj B) :
    X.topCohomologyπ q ≫ (singleFunctor C q).map (homAddEquivOfIsLE B f) = f := by
  apply (homAddEquivOfIsLE B).injective
  rw [homAddEquivOfIsLE_comp, homAddEquivOfIsLE_apply (X.topCohomologyπ q),
    homologyFunctor_map_topCohomologyπ, Category.id_comp]

/-- The top cohomology projection is natural on the aisle. -/
@[reassoc]
lemma topCohomologyπ_naturality {Y : DerivedCategory C} (f : X ⟶ Y)
    (q : ℤ) [X.IsLE q] [Y.IsLE q] :
    f ≫ Y.topCohomologyπ q = X.topCohomologyπ q ≫
      (singleFunctor C q).map ((homologyFunctor C q).map f) := by
  apply (homAddEquivOfIsLE _).injective
  rw [comp_homAddEquivOfIsLE, homAddEquivOfIsLE_comp]
  simp

end Projection

section Universal

variable {X Y : DerivedCategory C} {q : ℤ} [X.IsLE q]

/-- Comparison with the ordinary truncation is natural in the connective input. -/
@[reassoc]
lemma truncGEIsoTopCohomology_hom_naturality (f : X ⟶ Y)
    (q : ℤ) [X.IsLE q] [Y.IsLE q] :
    (t.truncGE q).map f ≫ (Y.truncGEIsoTopCohomology q).hom =
      (X.truncGEIsoTopCohomology q).hom ≫
        (singleFunctor C q).map ((homologyFunctor C q).map f) := by
  apply t.from_truncGE_obj_ext
  erw [← Category.assoc, t.truncGEπ_naturality, Category.assoc,
    truncGEπ_app_truncGEIsoTopCohomology_hom,
    truncGEπ_app_truncGEIsoTopCohomology_hom_assoc]
  exact topCohomologyπ_naturality f q

/-- Every morphism `X ⟶ Y` with `X ≤ q ≤ Y` factors uniquely through the single
object `Hᵠ(X)[-q]` via the top cohomology projection. -/
theorem existsUnique_topCohomologyπ_comp (f : X ⟶ Y) (q : ℤ) [X.IsLE q] [Y.IsGE q] :
    ∃! g : (singleFunctor C q).obj ((homologyFunctor C q).obj X) ⟶ Y,
      X.topCohomologyπ q ≫ g = f := by
  let e := X.truncGEIsoTopCohomology q
  refine ⟨e.inv ≫ t.descTruncGE f q, ?_, ?_⟩
  · dsimp only
    rw [← truncGEπ_app_truncGEIsoTopCohomology_hom, Category.assoc,
      Iso.hom_inv_id_assoc, t.π_descTruncGE]
  · intro g hg
    rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc]
    apply t.from_truncGE_obj_ext
    rw [← Category.assoc, t.π_descTruncGE]
    exact (congrArg (· ≫ g) (truncGEπ_app_truncGEIsoTopCohomology_hom X q)).trans hg

end Universal

section Adjunction

variable (C) (q : ℤ)

/-- The single object functor valued in the aisle of the canonical t-structure. -/
def singleFunctorLE : C ⥤ ((t (C := C)).le q).FullSubcategory :=
  (t.le q).lift (singleFunctor C q) (fun _ ↦ t.le_of_isLE _ _)

/-- On the aisle `D^{≤ q}(C)`, cohomology in degree `q` is left adjoint to
placing an object in degree `q`. Its unit is the top cohomology projection. -/
def homologyFunctorSingleAdjunction :
    (t.le q).ι ⋙ homologyFunctor C q ⊣ singleFunctorLE C q where
  unit :=
    { app X :=
        have : X.obj.IsLE q := ⟨X.property⟩
        ObjectProperty.homMk (X.obj.topCohomologyπ q)
      naturality X Y f := by
        have : X.obj.IsLE q := ⟨X.property⟩
        have : Y.obj.IsLE q := ⟨Y.property⟩
        apply ObjectProperty.hom_ext
        exact topCohomologyπ_naturality f.hom q }
  counit := (singleFunctorCompHomologyFunctorIso C q).hom
  left_triangle_components X := by
    have : X.obj.IsLE q := ⟨X.property⟩
    exact homologyFunctor_map_topCohomologyπ X.obj q
  right_triangle_components B := by
    apply ObjectProperty.hom_ext
    have h := topCohomologyπ_comp_homAddEquivOfIsLE (𝟙 ((singleFunctor C q).obj B))
    rw [homAddEquivOfIsLE_apply, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h

/-- The inverse adjunction bijection is the original additive comparison by cohomology. -/
lemma homologyFunctorSingleAdjunction_homEquiv_symm_apply
    (X : ((t (C := C)).le q).FullSubcategory) (A : C)
    (f : X ⟶ (singleFunctorLE C q).obj A) :
    ((homologyFunctorSingleAdjunction C q).homEquiv X A).symm f =
      (homologyFunctor C q).map f.hom ≫ (singleFunctorCompHomologyFunctorIso C q).hom.app A :=
  rfl

end Adjunction

section Triangle

open Pretriangulated

variable (X : DerivedCategory C) (q : ℤ) [X.IsLE q]

/-- The connecting map in the triangle cutting off the top cohomology object. -/
def topCohomologyδ :
    (singleFunctor C q).obj ((homologyFunctor C q).obj X) ⟶ ((t.truncLT q).obj X)⟦(1 : ℤ)⟧ :=
  (X.truncGEIsoTopCohomology q).inv ≫ (t.truncGEδLT q).app X

/-- The truncation triangle with `Hᵠ(X)[-q]` as its third vertex. -/
lemma topCohomologyTriangle_distinguished :
    Triangle.mk ((t.truncLTι q).app X) (X.topCohomologyπ q) (X.topCohomologyδ q) ∈
      distTriang (DerivedCategory C) := by
  refine isomorphic_distinguished _ (t.triangleLTGE_distinguished q X) _ (Iso.symm ?_)
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (X.truncGEIsoTopCohomology q)
    ?_ ?_ ?_
  · simp
  · simp
  · simp [topCohomologyδ]

variable {X q}

/-- Naturality of the boundary of the top cohomology triangle. -/
@[reassoc]
lemma topCohomologyδ_naturality {Y : DerivedCategory C} (f : X ⟶ Y)
    (q : ℤ) [X.IsLE q] [Y.IsLE q] :
    (singleFunctor C q).map ((homologyFunctor C q).map f) ≫ Y.topCohomologyδ q =
      X.topCohomologyδ q ≫ ((t.truncLT q).map f)⟦(1 : ℤ)⟧' := by
  rw [← cancel_epi (X.truncGEIsoTopCohomology q).hom, ← Category.assoc,
    ← truncGEIsoTopCohomology_hom_naturality, topCohomologyδ, topCohomologyδ,
    Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id_assoc]
  exact (t.truncGEδLT q).naturality f

end Triangle

section TopDegree

variable (X Y : DerivedCategory C) (q : ℤ) [X.IsLE q] [Y.IsGE q]

/-- Every morphism in the common extremal degree lifts to a derived morphism. -/
theorem homologyFunctor_map_surjective_of_isLE_of_isGE :
    Function.Surjective (fun f : X ⟶ Y ↦ (homologyFunctor C q).map f) := by
  let Z := (t.truncLT (q + 1)).obj Y
  let a := (isoSingleFunctorHomology Z q).inv ≫ (t.truncLTι (q + 1)).app Y
  have ha : IsIso ((homologyFunctor C q).map a) := by
    have := isIso_homologyFunctor_map_truncLTι_app Y (lt_add_one q)
    unfold a
    rw [Functor.map_comp]
    infer_instance
  intro f
  let e := (singleFunctorCompHomologyFunctorIso C q).hom.app ((homologyFunctor C q).obj Z)
  let g := f ≫ inv ((homologyFunctor C q).map a) ≫ e
  refine ⟨(homAddEquivOfIsLE _).symm g ≫ a, ?_⟩
  have h := (homAddEquivOfIsLE (Y := X) (q := q) _).apply_symm_apply g
  rw [homAddEquivOfIsLE_apply] at h
  dsimp only
  rw [Functor.map_comp, ← cancel_mono (inv ((homologyFunctor C q).map a) ≫ e),
    Category.assoc, IsIso.hom_inv_id_assoc]
  exact h

/-- Morphisms `X ⟶ Y` with `X ≤ q ≤ Y` identify additively with morphisms from
`Hᵠ(X)` to `Hᵠ(Y)`. Neither input needs to be bounded on the other side. -/
def homAddEquivOfIsLEOfIsGE :
    (X ⟶ Y) ≃+ ((homologyFunctor C q).obj X ⟶ (homologyFunctor C q).obj Y) :=
  AddEquiv.ofBijective (homologyFunctor C q).mapAddHom
    ⟨fun _ _ h ↦ hom_ext_of_isLE_of_isGE (q := q) h,
      homologyFunctor_map_surjective_of_isLE_of_isGE X Y q⟩

@[simp]
lemma homAddEquivOfIsLEOfIsGE_apply (f : X ⟶ Y) :
    homAddEquivOfIsLEOfIsGE X Y q f = (homologyFunctor C q).map f := rfl

include q in
/-- The positive suspension groups vanish for the same pair of bounds. -/
theorem eq_zero_of_shift_pos_of_isLE_of_isGE {i : ℤ} (hi : 0 < i)
    (f : X⟦i⟧ ⟶ Y) : f = 0 :=
  t.zero_of_isLE_of_isGE f (q - i) q (by lia) (t.isLE_shift X q i (q - i)) inferInstance

end TopDegree

end DerivedCategory
end
end
