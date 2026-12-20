/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.CategoryTheory.CosetPresheaf

/-!
# The presheaf of double cosets of two subgroup presheaves

Let `i : N ⟶ G` and `j : M ⟶ G` be morphisms of group-valued functors. The images of `N(X)` and
`M(X)` are subgroups of `G(X)` for every `X`, compatibly with the functor maps. This file
constructs the functor `X ↦ i(N(X)) \ G(X) / j(M(X))` of double cosets, with its projection from
`G` and its universal property: maps out of it are the natural maps out of `G` that are invariant
under left multiplication by `N` and right multiplication by `M`. The images need not be normal.
For `N = M` and `i = j` the inclusion of a family of subgroups, this is the quotient set
`P(X) \ G(X) / P(X)` of a loop group by the positive loop group at each ring.

As for `TauCeti.CategoryTheory.cosetPresheaf`, the double cosets are lifted to a larger universe
`w'`.

## Main declarations

* `TauCeti.CategoryTheory.doubleCosetPresheaf i j`: the functor of double cosets, with the class
  `doubleCosetPresheaf.mk i j X g` of a section `g` and the comparison
  `doubleCosetPresheaf.objEquiv` with `DoubleCoset.Quotient`.
* `TauCeti.CategoryTheory.doubleCosetPresheaf.π`: the projection from `G`.
* `TauCeti.CategoryTheory.doubleCosetPresheaf.homEquiv`: the universal property, with inverse
  `doubleCosetPresheaf.desc`.
* `TauCeti.CategoryTheory.doubleCosetPresheaf.map_mk`: the functor maps act on representatives.
-/

public section

open CategoryTheory

universe w' w v u

noncomputable section

namespace TauCeti.CategoryTheory

variable {D : Type u} [Category.{v} D] {N M G : D ⥤ GrpCat.{w}} (i : N ⟶ G) (j : M ⟶ G)

/-- The functor `X ↦ i(N(X)) \ G(X) / j(M(X))` of double cosets of the images of `i : N ⟶ G`
and `j : M ⟶ G`. -/
def doubleCosetPresheaf : D ⥤ Type (max w w') where
  obj X := ULift.{w'} (DoubleCoset.Quotient ((i.app X).hom.range : Set (G.obj X))
    (j.app X).hom.range)
  map {X Y} f := ↾fun q ↦ ULift.up <| Quotient.map' (G.map f).hom (fun x y hxy ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.rel_iff.mp hxy
    exact DoubleCoset.rel_iff.mpr ⟨_, i.map_mem_range_app f ha, _, j.map_mem_range_app f hb,
      by simp only [map_mul]⟩) q.down
  map_id X := by
    ext ⟨q⟩
    induction q using Quotient.inductionOn with | _ g => exact congrArg Quotient.mk'' (by simp)
  map_comp f f' := by
    ext ⟨q⟩
    induction q using Quotient.inductionOn with | _ g => exact congrArg Quotient.mk'' (by simp)

namespace doubleCosetPresheaf

/-- The sections of the double coset presheaf are the double cosets, up to the universe lift. -/
def objEquiv (X : D) :
    (doubleCosetPresheaf.{w'} i j).obj X ≃
      DoubleCoset.Quotient ((i.app X).hom.range : Set (G.obj X)) (j.app X).hom.range :=
  Equiv.ulift

/-- The double coset of a section of `G`. -/
def mk (X : D) (g : G.obj X) : (doubleCosetPresheaf.{w'} i j).obj X :=
  (objEquiv i j X).symm (DoubleCoset.mk (i.app X).hom.range
    (j.app X).hom.range g)

/-- The comparison with `DoubleCoset.Quotient` preserves representatives. -/
theorem objEquiv_mk (X : D) (g : G.obj X) :
    objEquiv.{w'} i j X (mk i j X g) =
      DoubleCoset.mk (i.app X).hom.range (j.app X).hom.range g :=
  (rfl)

/-- The inverse comparison with `DoubleCoset.Quotient` preserves representatives. -/
theorem objEquiv_symm_mk (X : D) (g : G.obj X) :
    (objEquiv.{w'} i j X).symm
      (DoubleCoset.mk (i.app X).hom.range (j.app X).hom.range g) =
      mk i j X g :=
  (rfl)

/-- Every section of the double coset presheaf has a representative. -/
theorem mk_surjective (X : D) : Function.Surjective (mk.{w'} i j X) := fun q ↦ by
  obtain ⟨g, hg⟩ := Quotient.exists_rep (objEquiv i j X q)
  exact ⟨g, (objEquiv i j X).injective hg⟩

/-- To prove a property of a section of the double coset presheaf, it suffices to prove it for
representatives. -/
@[elab_as_elim]
theorem induction_on {X : D} {P : (doubleCosetPresheaf.{w'} i j).obj X → Prop}
    (q : (doubleCosetPresheaf.{w'} i j).obj X) (h : ∀ g, P (mk i j X g)) : P q := by
  obtain ⟨g, rfl⟩ := mk_surjective i j X q
  exact h g

/-- Two sections of `G` have the same double coset exactly when they differ by a section in the
image of `N` on the left and a section in the image of `M` on the right. -/
theorem mk_eq_mk_iff (X : D) (g g' : G.obj X) :
    mk.{w'} i j X g = mk i j X g' ↔
      ∃ n ∈ (i.app X).hom.range, ∃ m ∈ (j.app X).hom.range, g' = n * g * m :=
  (objEquiv i j X).symm.injective.eq_iff.trans DoubleCoset.eq

/-- Multiplying a representative on the left by the image of `N` and on the right by the image
of `M` does not change its double coset. -/
theorem mk_mul_mul_of_mem {X : D} (g : G.obj X) {n m : G.obj X} (hn : n ∈ (i.app X).hom.range)
    (hm : m ∈ (j.app X).hom.range) : mk.{w'} i j X (n * g * m) = mk i j X g :=
  ((mk_eq_mk_iff i j X g (n * g * m)).mpr ⟨n, hn, m, hm, rfl⟩).symm

/-- Functor maps of the double coset presheaf are computed on representatives. -/
@[simp]
theorem map_mk {X Y : D} (f : X ⟶ Y) (g : G.obj X) :
    (doubleCosetPresheaf.{w'} i j).map f (mk i j X g) = mk i j Y (G.map f g) :=
  (rfl)

/-- The projection from `G` onto its double cosets. -/
def π : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ doubleCosetPresheaf.{w'} i j where
  app X := ↾fun g ↦ mk i j X g.down
  naturality _ _ _ := rfl

/-- The projection sends a section to its double coset. -/
@[simp]
theorem π_app_up (X : D) (g : G.obj X) :
    dsimp% (π.{w'} i j).app X (ULift.up g) = mk i j X g :=
  (rfl)

/-- Every section of the double coset presheaf lifts to `G`. -/
theorem π_app_surjective (X : D) : Function.Surjective ((π.{w'} i j).app X) := fun q ↦ by
  obtain ⟨g, rfl⟩ := mk_surjective i j X q
  exact ⟨ULift.up g, π_app_up i j X g⟩

/-- A map out of the double coset presheaf is determined by its restriction to `G`. -/
theorem hom_ext {F : D ⥤ Type (max w w')} {f f' : doubleCosetPresheaf.{w'} i j ⟶ F}
    (h : π i j ≫ f = π i j ≫ f') : f = f' := by
  ext X q
  induction q using induction_on i j with
  | h g => exact congrArg (fun t ↦ t.app X (ULift.up g)) h

section desc

variable {F : D ⥤ Type (max w w')} (f : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F)
  (hf : ∀ (X : D) (g : G.obj X) (n : (i.app X).hom.range) (m : (j.app X).hom.range),
    f.app X (ULift.up (n.val * g * m.val)) = f.app X (ULift.up g))

/-- A natural map out of `G` that is invariant under left multiplication by the image of `N` and
right multiplication by the image of `M` descends to the double coset presheaf. -/
def desc : doubleCosetPresheaf.{w'} i j ⟶ F where
  app X := ↾fun q ↦ Quotient.liftOn' (objEquiv i j X q) (fun g ↦ f.app X (ULift.up g))
    (fun g g' hgg' ↦ by
      obtain ⟨n, hn, m, hm, rfl⟩ := DoubleCoset.rel_iff.mp hgg'
      exact (hf X g ⟨n, hn⟩ ⟨m, hm⟩).symm)
  naturality {X Y} χ := by
    ext q
    induction q using induction_on i j with
    | h g => exact congrArg (fun t ↦ t (ULift.up g)) (f.naturality χ)

/-- The descended map has the prescribed value on representatives. -/
@[simp]
theorem desc_app_mk (X : D) (g : G.obj X) :
    (desc i j f hf).app X (mk i j X g) = f.app X (ULift.up g) :=
  (rfl)

/-- The descended map, composed with the projection, is the original map. -/
@[reassoc (attr := simp)]
theorem π_desc : π i j ≫ desc i j f hf = f := by
  ext X ⟨g⟩
  exact desc_app_mk i j f hf X g

end desc

/-- **The universal property of the double coset presheaf.** Maps out of it are the natural maps
out of `G` that are invariant under left multiplication by the image of `N` and right
multiplication by the image of `M`. -/
def homEquiv (F : D ⥤ Type (max w w')) :
    (doubleCosetPresheaf.{w'} i j ⟶ F) ≃
      {f : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F //
        ∀ (X : D) (g : G.obj X) (n : (i.app X).hom.range) (m : (j.app X).hom.range),
          f.app X (ULift.up (n.val * g * m.val)) = f.app X (ULift.up g)} where
  toFun f := ⟨π i j ≫ f, fun X g n m ↦
    congrArg (f.app X) (mk_mul_mul_of_mem i j g n.property m.property)⟩
  invFun f := desc i j f.val f.property
  left_inv _ := hom_ext i j (π_desc i j _ _)
  right_inv _ := Subtype.ext (π_desc i j _ _)

/-- The universal property restricts a map along the projection. -/
@[simp]
theorem homEquiv_apply (F : D ⥤ Type (max w w')) (f : doubleCosetPresheaf.{w'} i j ⟶ F) :
    (homEquiv i j F f).val = π i j ≫ f :=
  (rfl)

/-- The inverse of the universal property descends an invariant map. -/
@[simp]
theorem homEquiv_symm_apply (F : D ⥤ Type (max w w'))
    (f : {f : (G ⋙ forget GrpCat.{w}) ⋙ uliftFunctor.{w'} ⟶ F //
      ∀ (X : D) (g : G.obj X) (n : (i.app X).hom.range) (m : (j.app X).hom.range),
        f.app X (ULift.up (n.val * g * m.val)) = f.app X (ULift.up g)}) :
    (homEquiv i j F).symm f = desc i j f.val f.property :=
  (rfl)

end doubleCosetPresheaf

end TauCeti.CategoryTheory

end
