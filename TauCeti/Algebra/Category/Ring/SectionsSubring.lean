/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Algebraic API for `RingCat.sectionsSubring`

For a diagram of rings `F : J ⥤ RingCat.{v}`, Mathlib's `RingCat.sectionsSubring F` is the subring
of `∀ j, F.obj j` consisting of compatible families `(F.map g).hom (x i) = x j` for all morphisms
`g : i ⟶ j`. This file provides its algebraic API:

* `TauCeti.SectionsSubring.eval` and `TauCeti.SectionsSubring.lift`: coordinate projections,
  extensionality (`TauCeti.SectionsSubring.ext_iff`), and the universal property for ring
  homomorphisms.
* `TauCeti.SectionsSubring.isUnit_iff`: an element is a unit in `RingCat.sectionsSubring F` if and
  only if every coordinate is a unit.
* `TauCeti.SectionsSubring.eval_surjective`: for cofiltered finite surjective systems, every
  coordinate projection is surjective.
* `TauCeti.SectionsSubring.restrict` and `TauCeti.SectionsSubring.restrictEquiv`: restriction to an
  initial subdiagram `G : K ⥤ J` is a ring isomorphism preserving all retained coordinate
  evaluations.

The topological and uniform counterparts live in
`TauCeti.Topology.Algebra.Ring.SectionsSubring.Basic`.

## References

* T. Gee and J. Newton, *Patching and the completed homology of locally symmetric spaces*,
  Definition 2.1.11 and Remark 2.1.13, pp. 10–11 (motivating source for the inverse-limit ring and
  cofinal reindexing).
-/

public section

open CategoryTheory

namespace TauCeti.SectionsSubring

section Algebraic

universe u v w

variable {J : Type u} [Category.{w} J] (F : J ⥤ RingCat.{v})

/-- The `j`-th coordinate projection from `RingCat.sectionsSubring F` to `F.obj j`. -/
def eval (j : J) : RingCat.sectionsSubring F →+* F.obj j :=
  (Pi.evalRingHom (fun j ↦ F.obj j) j).comp (RingCat.sectionsSubring F).subtype

@[simp]
theorem eval_apply (j : J) (x : RingCat.sectionsSubring F) : eval F j x = x.val j := by
  simp [eval]

theorem map_eval {i j : J} (g : i ⟶ j) (x : RingCat.sectionsSubring F) :
    (F.map g).hom (eval F i x) = eval F j x :=
  x.property g

theorem map_comp_eval {i j : J} (g : i ⟶ j) :
    (F.map g).hom.comp (eval F i) = eval F j :=
  RingHom.ext fun x ↦ map_eval F g x

/-- Two compatible sections agree if and only if all their coordinate evaluations agree. -/
theorem ext_iff {x y : RingCat.sectionsSubring F} :
    x = y ↔ ∀ j, eval F j x = eval F j y :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Subtype.ext (funext h)⟩

/-- Universal property of `RingCat.sectionsSubring F`: a compatible family of ring homomorphisms
into the coordinate rings lifts uniquely to `RingCat.sectionsSubring F`. -/
def lift {S : Type*} [NonAssocSemiring S] (φ : ∀ j, S →+* F.obj j)
    (hφ : ∀ {i j} (g : i ⟶ j) (s : S), (F.map g).hom (φ i s) = φ j s) :
    S →+* RingCat.sectionsSubring F :=
  (RingHom.pi φ).codRestrict (RingCat.sectionsSubring F) fun s _ _ g ↦ hφ g s

@[simp]
theorem val_lift {S : Type*} [NonAssocSemiring S] (φ : ∀ j, S →+* F.obj j)
    (hφ : ∀ {i j} (g : i ⟶ j) (s : S), (F.map g).hom (φ i s) = φ j s) (j : J) (s : S) :
    (lift F φ hφ s).val j = φ j s := by
  rw [lift]
  exact congrFun (RingHom.codRestrict_apply (RingHom.pi φ) _ _ s) j

theorem eval_lift {S : Type*} [NonAssocSemiring S] (φ : ∀ j, S →+* F.obj j)
    (hφ : ∀ {i j} (g : i ⟶ j) (s : S), (F.map g).hom (φ i s) = φ j s) (j : J) (s : S) :
    eval F j (lift F φ hφ s) = φ j s := by
  rw [eval_apply, val_lift]

@[simp]
theorem eval_comp_lift {S : Type*} [NonAssocSemiring S] (φ : ∀ j, S →+* F.obj j)
    (hφ : ∀ {i j} (g : i ⟶ j) (s : S), (F.map g).hom (φ i s) = φ j s) (j : J) :
    (eval F j).comp (lift F φ hφ) = φ j :=
  RingHom.ext fun s ↦ eval_lift F φ hφ j s

/-- Two ring homomorphisms into `RingCat.sectionsSubring F` are equal if their compositions with
all coordinate projections agree. -/
theorem hom_ext {S : Type*} [NonAssocSemiring S] {g₁ g₂ : S →+* RingCat.sectionsSubring F}
    (h : ∀ j, (eval F j).comp g₁ = (eval F j).comp g₂) : g₁ = g₂ :=
  RingHom.ext fun s ↦ (ext_iff F).mpr fun j ↦ RingHom.congr_fun (h j) s

/-- An element of `RingCat.sectionsSubring F` is a unit if and only if each of its coordinates is
a unit. -/
theorem isUnit_iff {x : RingCat.sectionsSubring F} :
    IsUnit x ↔ ∀ j, IsUnit (eval F j x) := by
  refine ⟨fun hx j ↦ hx.map (eval F j), fun hx ↦ ?_⟩
  choose u hu using hx
  have hinv : (fun j ↦ (↑(u j)⁻¹ : F.obj j)) ∈ RingCat.sectionsSubring F := by
    intro i j g
    have hmap : (F.map g).hom (u i : F.obj i) = (u j : F.obj j) := by
      rw [hu i, hu j]
      exact map_eval F g x
    calc (F.map g).hom ↑(u i)⁻¹ = (F.map g).hom ↑(u i)⁻¹ * ((u j : F.obj j) * ↑(u j)⁻¹) := by
          simp
      _ = ((F.map g).hom ↑(u i)⁻¹ * (F.map g).hom (u i : F.obj i)) * ↑(u j)⁻¹ := by
          rw [hmap, mul_assoc]
      _ = ↑(u j)⁻¹ := by
          rw [← map_mul, Units.inv_mul, map_one, one_mul]
  refine isUnit_iff_exists.mpr ⟨⟨_, hinv⟩, Subtype.ext (funext fun j ↦ ?_),
    Subtype.ext (funext fun j ↦ ?_)⟩
  · simp [← eval_apply F j x, ← hu j]
  · simp [← eval_apply F j x, ← hu j]

end Algebraic

section Cofiltered

universe u v w

variable {J : Type u} [Category.{w} J] (F : J ⥤ RingCat.{v}) [IsCofiltered J]

/-- For a cofiltered system of finite rings with surjective transitions, every coordinate projection
from `RingCat.sectionsSubring F` is surjective. -/
theorem eval_surjective [∀ j, Finite (F.obj j)]
    (hs : ∀ {i j} (g : i ⟶ j), Function.Surjective (F.map g).hom) (j : J) :
    Function.Surjective (eval F j) := by
  have : ∀ k : J, Nonempty ((F ⋙ forget RingCat).obj k) := fun k ↦ ⟨(0 : F.obj k)⟩
  have : ∀ k : J, Finite ((F ⋙ forget RingCat).obj k) := fun k ↦ inferInstanceAs (Finite (F.obj k))
  have h := (F ⋙ forget RingCat).eval_section_surjective_of_surjective (fun _ _ g ↦ hs g) j
  intro y
  obtain ⟨⟨s, hs_compat⟩, hval⟩ := h y
  exact ⟨⟨s, hs_compat⟩, hval⟩

end Cofiltered

section Initial

universe u u' v w w'

variable {J : Type u} [Category.{w} J] (F : J ⥤ RingCat.{v})
  {K : Type u'} [Category.{w'} K] (G : K ⥤ J)

/-- Restriction of compatible sections along a functor `G : K ⥤ J`. -/
def restrict : RingCat.sectionsSubring F →+* RingCat.sectionsSubring (G ⋙ F) :=
  lift (G ⋙ F) (fun k ↦ eval F (G.obj k)) fun g x ↦ map_eval F (G.map g) x

@[simp]
theorem val_restrict (k : K) (x : RingCat.sectionsSubring F) :
    (restrict F G x).val k = x.val (G.obj k) := by
  rw [restrict, val_lift (G ⋙ F) (fun k ↦ eval F (G.obj k)) (fun g x ↦ map_eval F (G.map g) x),
    eval_apply]

theorem eval_restrict (k : K) (x : RingCat.sectionsSubring F) :
    eval (G ⋙ F) k (restrict F G x) = eval F (G.obj k) x := by
  rw [eval_apply, val_restrict, eval_apply]

variable [G.Initial]

private noncomputable def extendVal (y : RingCat.sectionsSubring (G ⋙ F)) (j : J) : F.obj j :=
  let c : CostructuredArrow G j := Classical.arbitrary (CostructuredArrow G j)
  (F.map c.hom).hom (eval (G ⋙ F) c.left y)

private theorem extendVal_eq (y : RingCat.sectionsSubring (G ⋙ F)) {j : J}
    (c : CostructuredArrow G j) :
    extendVal F G y j = (F.map c.hom).hom (eval (G ⋙ F) c.left y) := by
  refine CategoryTheory.constant_of_preserves_morphisms
    (fun d : CostructuredArrow G j ↦ (F.map d.hom).hom (eval (G ⋙ F) d.left y))
    (fun {d₁ d₂} u ↦ ?_) (Classical.arbitrary _) c
  have hw : G.map u.left ≫ d₂.hom = d₁.hom := CostructuredArrow.w u
  rw [← hw, Functor.map_comp, RingCat.hom_comp, RingHom.comp_apply]
  exact congrArg (F.map d₂.hom).hom (map_eval (G ⋙ F) u.left y)

private theorem extendVal_mem (y : RingCat.sectionsSubring (G ⋙ F)) :
    (fun j ↦ extendVal F G y j) ∈ RingCat.sectionsSubring F := by
  intro i j g
  let c : CostructuredArrow G i := Classical.arbitrary (CostructuredArrow G i)
  let c' : CostructuredArrow G j := CostructuredArrow.mk (c.hom ≫ g)
  dsimp only
  rw [extendVal_eq F G y c, extendVal_eq F G y c']
  simp [c', Functor.map_comp]

private noncomputable def extend :
    RingCat.sectionsSubring (G ⋙ F) →+* RingCat.sectionsSubring F where
  toFun y := ⟨fun j ↦ extendVal F G y j, extendVal_mem F G y⟩
  map_one' := Subtype.ext <| funext fun j ↦ by
    dsimp only
    rw [extendVal_eq F G 1 (Classical.arbitrary (CostructuredArrow G j))]
    simp
  map_mul' y₁ y₂ := Subtype.ext <| funext fun j ↦ by
    let c := Classical.arbitrary (CostructuredArrow G j)
    simp only [Subring.coe_mul, Pi.mul_apply, extendVal_eq F G (y₁ * y₂) c, extendVal_eq F G y₁ c,
      extendVal_eq F G y₂ c, map_mul]
  map_zero' := Subtype.ext <| funext fun j ↦ by
    dsimp only
    rw [extendVal_eq F G 0 (Classical.arbitrary (CostructuredArrow G j))]
    simp
  map_add' y₁ y₂ := Subtype.ext <| funext fun j ↦ by
    let c := Classical.arbitrary (CostructuredArrow G j)
    simp only [Subring.coe_add, Pi.add_apply, extendVal_eq F G (y₁ + y₂) c,
      extendVal_eq F G y₁ c, extendVal_eq F G y₂ c, map_add]

private theorem val_extend (y : RingCat.sectionsSubring (G ⋙ F)) (j : J) :
    (extend F G y).val j = extendVal F G y j :=
  rfl

private theorem eval_extend (y : RingCat.sectionsSubring (G ⋙ F)) (j : J) :
    eval F j (extend F G y) = extendVal F G y j := by
  rw [eval_apply, val_extend]

/-- Restriction to an initial subdiagram `G : K ⥤ J` is a ring isomorphism. -/
noncomputable def restrictEquiv :
    RingCat.sectionsSubring F ≃+* RingCat.sectionsSubring (G ⋙ F) :=
  RingEquiv.ofRingHom (restrict F G) (extend F G)
    (hom_ext (G ⋙ F) fun k ↦ RingHom.ext fun y ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply, eval_restrict, eval_extend]
      rw [extendVal_eq F G y (CostructuredArrow.mk (𝟙 (G.obj k)))]
      simp)
    (hom_ext F fun j ↦ RingHom.ext fun x ↦ by
      let c := Classical.arbitrary (CostructuredArrow G j)
      simp only [RingHom.comp_apply, RingHom.id_apply, eval_extend]
      rw [extendVal_eq F G (restrict F G x) c, eval_restrict]
      exact map_eval F c.hom x)

@[simp]
theorem restrictEquiv_apply (x : RingCat.sectionsSubring F) :
    restrictEquiv F G x = restrict F G x := by
  rw [restrictEquiv, RingEquiv.ofRingHom_apply]

theorem eval_restrictEquiv_symm (y : RingCat.sectionsSubring (G ⋙ F)) (k : K) :
    eval F (G.obj k) ((restrictEquiv F G).symm y) = eval (G ⋙ F) k y := by
  have h := congrArg (eval (G ⋙ F) k) ((restrictEquiv F G).apply_symm_apply y)
  simpa only [restrictEquiv_apply, eval_restrict] using h

/-- Evaluating `(restrictEquiv F G).symm y` at any index `j` receiving a morphism from `G.obj k`
agrees with applying `F.map g` to the `k`-th coordinate of `y`. -/
theorem map_eval_restrictEquiv_symm (y : RingCat.sectionsSubring (G ⋙ F)) {k : K} {j : J}
    (g : G.obj k ⟶ j) :
    (F.map g).hom (eval (G ⋙ F) k y) = eval F j ((restrictEquiv F G).symm y) := by
  rw [← eval_restrictEquiv_symm F G y k, map_eval]

end Initial

end TauCeti.SectionsSubring
