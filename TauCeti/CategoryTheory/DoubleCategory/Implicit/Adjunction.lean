/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.TwoCategory
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Adjunction
import TauCeti.CategoryTheory.Bicategory.Adj.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

/-!
# Singleton-path adjunctions in implicit 2-categories

A horizontal singleton-path adjunction in a strict double category with free horizontal paths
packages source and target objects, generating left and right arrows, and a bicategorical
adjunction between their singleton paths in `HorizontalBicategory`.

Generator-preserving strict 2-functors (`ImplicitTwoFunctor`) map horizontal singleton-path
adjunctions functorially, conjugating the unit and counit by the singleton-preservation
equalities. When a horizontal representation is present, horizontal singleton-path adjunctions
correspond bijectively to specified adjunctions in the represented generator bicategory.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 2.1, 3.1, and Proposition 2.7.
-/

public section

universe s s₁ s₂ s₃ u u₁ u₂ u₃ h h₁ h₂ h₃ v

namespace TauCeti

open CategoryTheory CategoryTheory.Bicategory Quiver
open scoped Bicategory

namespace StrictDoubleCategory

section

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V}

/-- A specified adjunction between singleton paths in the horizontal strict path 2-category
of `D`. Its external fields expose the underlying objects and generating arrows. -/
structure HorizontalSingletonAdjunction
    (D : StrictDoubleCategory.{s} O (pathCategory O H) V) where
  /-- The source object of the left adjoint. -/
  src : O
  /-- The target object of the left adjoint. -/
  dst : O
  /-- The generating left adjoint. -/
  left : @Quiver.Hom O H src dst
  /-- The generating right adjoint. -/
  right : @Quiver.Hom O H dst src
  /-- The specified bicategorical adjunction between the singleton paths. -/
  adj : CategoryTheory.Bicategory.Adjunction
    (B := D.HorizontalBicategory) (a := ⟨src⟩) (b := ⟨dst⟩)
    (StrictDoubleCategory.HorizontalGlobular.mk (@Quiver.Hom.toPath O H src dst left))
    (StrictDoubleCategory.HorizontalGlobular.mk (@Quiver.Hom.toPath O H dst src right))

namespace HorizontalSingletonAdjunction

/-- Extensionality for horizontal singleton-path adjunctions across equalities of endpoints
and heterogeneous equalities of generating arrows and adjunction data. -/
theorem ext {A₁ A₂ : HorizontalSingletonAdjunction D}
    (hsrc : A₁.src = A₂.src) (hdst : A₁.dst = A₂.dst)
    (hl : HEq A₁.left A₂.left) (hr : HEq A₁.right A₂.right)
    (hadj : HEq A₁.adj A₂.adj) : A₁ = A₂ := by
  rcases A₁ with ⟨s₁, d₁, l₁, r₁, adj₁⟩
  rcases A₂ with ⟨s₂, d₂, l₂, r₂, adj₂⟩
  cases hsrc
  cases hdst
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hadj
  rfl

/-- Horizontal singleton-path adjunctions are determined by their endpoints, generating arrows,
and the unit and counit 2-cells. -/
theorem ext_unit_counit {A₁ A₂ : HorizontalSingletonAdjunction D}
    (hsrc : A₁.src = A₂.src) (hdst : A₁.dst = A₂.dst)
    (hl : HEq A₁.left A₂.left) (hr : HEq A₁.right A₂.right)
    (hunit : HEq A₁.adj.unit A₂.adj.unit)
    (hcounit : HEq A₁.adj.counit A₂.adj.counit) : A₁ = A₂ := by
  refine ext hsrc hdst hl hr ?_
  rcases A₁ with ⟨s₁, d₁, l₁, r₁, adj₁⟩
  rcases A₂ with ⟨s₂, d₂, l₂, r₂, adj₂⟩
  cases hsrc
  cases hdst
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  exact heq_of_eq (Adjunction.ext (eq_of_heq hunit) (eq_of_heq hcounit))

/-- Package a horizontal singleton-path adjunction as an arrow in `Bicategory.Adj`.
The body is exposed so the underlying adjoints and adjunction data compute. -/
@[expose]
def toAdjHom (A : HorizontalSingletonAdjunction D) :
    @Adj.Hom D.HorizontalBicategory _ ⟨A.src⟩ ⟨A.dst⟩ :=
  Adj.Hom.mk A.adj

@[simp]
theorem toAdjHom_l (A : HorizontalSingletonAdjunction D) :
    A.toAdjHom.l = ⟨@Quiver.Hom.toPath O H A.src A.dst A.left⟩ := (rfl)

@[simp]
theorem toAdjHom_r (A : HorizontalSingletonAdjunction D) :
    A.toAdjHom.r = ⟨@Quiver.Hom.toPath O H A.dst A.src A.right⟩ := (rfl)

@[simp]
theorem toAdjHom_adj (A : HorizontalSingletonAdjunction D) :
    A.toAdjHom.adj = A.adj := (rfl)

end HorizontalSingletonAdjunction

end

namespace HorizontalRepresentation

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V} (R : D.HorizontalRepresentation)

/-- Under a horizontal representation, specified adjunctions between generating arrows
correspond bijectively to horizontal singleton-path adjunctions in `D`. The body is exposed
so the endpoint objects and generating arrows compute in dependent adjunction types. -/
@[expose]
def singletonAdjunctionBundleEquiv :
    (Σ a b : R.GeneratorBicategory, Adj.Hom a b) ≃
      HorizontalSingletonAdjunction D where
  toFun d := ⟨d.1.obj, d.2.1.obj, d.2.2.l, d.2.2.r, R.singletonAdjunctionEquiv.symm d.2.2.adj⟩
  invFun A := ⟨⟨A.src⟩, ⟨A.dst⟩, Adj.Hom.mk (R.singletonAdjunctionEquiv A.adj)⟩
  left_inv d := by
    rcases d with ⟨⟨a⟩, ⟨b⟩, F⟩
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    dsimp only
    -- Unfold `R.singletonPseudofunctor` to match singleton paths with `Equiv.apply_symm_apply`.
    erw [Equiv.apply_symm_apply]
  right_inv A := by
    rcases A with ⟨a, b, f, g, adj⟩
    refine HorizontalSingletonAdjunction.ext rfl rfl HEq.rfl HEq.rfl ?_
    dsimp only
    -- Unfold `R.singletonPseudofunctor` to match singleton paths with `Equiv.symm_apply_apply`.
    erw [Equiv.symm_apply_apply]

@[simp]
theorem singletonAdjunctionBundleEquiv_apply_src
    (d : Σ a b : R.GeneratorBicategory, Adj.Hom a b) :
    (R.singletonAdjunctionBundleEquiv d).src = d.1.obj := (rfl)

@[simp]
theorem singletonAdjunctionBundleEquiv_apply_dst
    (d : Σ a b : R.GeneratorBicategory, Adj.Hom a b) :
    (R.singletonAdjunctionBundleEquiv d).dst = d.2.1.obj := (rfl)

@[simp]
theorem singletonAdjunctionBundleEquiv_apply_left
    (d : Σ a b : R.GeneratorBicategory, Adj.Hom a b) :
    (R.singletonAdjunctionBundleEquiv d).left = d.2.2.l := (rfl)

@[simp]
theorem singletonAdjunctionBundleEquiv_apply_right
    (d : Σ a b : R.GeneratorBicategory, Adj.Hom a b) :
    (R.singletonAdjunctionBundleEquiv d).right = d.2.2.r := (rfl)

@[simp]
theorem singletonAdjunctionBundleEquiv_apply_adj
    (d : Σ a b : R.GeneratorBicategory, Adj.Hom a b) :
    (R.singletonAdjunctionBundleEquiv d).adj = R.singletonAdjunctionEquiv.symm d.2.2.adj :=
  (rfl)

@[simp]
theorem singletonAdjunctionBundleEquiv_symm_apply (A : HorizontalSingletonAdjunction D) :
    R.singletonAdjunctionBundleEquiv.symm A =
      ⟨⟨A.src⟩, ⟨A.dst⟩, Adj.Hom.mk (R.singletonAdjunctionEquiv A.adj)⟩ :=
  (rfl)

end HorizontalRepresentation

end StrictDoubleCategory

namespace ImplicitTwoFunctor

open StrictDoubleCategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {D₁ : ImplicitTwoCategory.{s₁} O₁ H₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {D₂ : ImplicitTwoCategory.{s₂} O₂ H₂}
  {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃} {D₃ : ImplicitTwoCategory.{s₃} O₃ H₃}

/-- Transport a horizontal singleton-path adjunction along a generator-preserving strict
2-functor, conjugating its unit and counit by the singleton-preservation equalities.
The body is exposed so the mapped object and generator fields compute in dependent
adjunction types. -/
@[expose]
def mapSingletonAdjunction (K : ImplicitTwoFunctor D₁ D₂)
    (A : HorizontalSingletonAdjunction D₁) : HorizontalSingletonAdjunction D₂ where
  src := (K.obj ⟨A.src⟩).obj
  dst := (K.obj ⟨A.dst⟩).obj
  left := K.generator A.left
  right := K.generator A.right
  adj :=
    { unit := (K.toStrictPseudofunctor.mapAdjunction A.adj).unit ≫
        eqToHom (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (K.map_singleton A.left))
          (HorizontalGlobular.ext (K.map_singleton A.right)))
      counit := eqToHom (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (K.map_singleton A.right))
          (HorizontalGlobular.ext (K.map_singleton A.left))).symm ≫
        (K.toStrictPseudofunctor.mapAdjunction A.adj).counit
      left_triangle := by
        have aux {x y : D₂.HorizontalBicategory} {l₁ l₂ : x ⟶ y} {r₁ r₂ : y ⟶ x}
            (hl : l₁ = l₂) (hr : r₁ = r₂) (M : l₁ ⊣ r₁) :
            leftZigzag (M.unit ≫ eqToHom (congrArg₂ (· ≫ ·) hl hr))
              (eqToHom (congrArg₂ (· ≫ ·) hr hl).symm ≫ M.counit) =
              (λ_ l₂).hom ≫ (ρ_ l₂).inv := by
          subst hl hr
          simp
        exact aux (HorizontalGlobular.ext (K.map_singleton A.left))
          (HorizontalGlobular.ext (K.map_singleton A.right))
          (K.toStrictPseudofunctor.mapAdjunction A.adj)
      right_triangle := by
        have aux {x y : D₂.HorizontalBicategory} {l₁ l₂ : x ⟶ y} {r₁ r₂ : y ⟶ x}
            (hl : l₁ = l₂) (hr : r₁ = r₂) (M : l₁ ⊣ r₁) :
            rightZigzag (M.unit ≫ eqToHom (congrArg₂ (· ≫ ·) hl hr))
              (eqToHom (congrArg₂ (· ≫ ·) hr hl).symm ≫ M.counit) =
              (ρ_ r₂).hom ≫ (λ_ r₂).inv := by
          subst hl hr
          simp
        exact aux (HorizontalGlobular.ext (K.map_singleton A.left))
          (HorizontalGlobular.ext (K.map_singleton A.right))
          (K.toStrictPseudofunctor.mapAdjunction A.adj) }

@[simp]
theorem mapSingletonAdjunction_src (K : ImplicitTwoFunctor D₁ D₂)
    (A : HorizontalSingletonAdjunction D₁) :
    (K.mapSingletonAdjunction A).src = (K.obj ⟨A.src⟩).obj := (rfl)

@[simp]
theorem mapSingletonAdjunction_dst (K : ImplicitTwoFunctor D₁ D₂)
    (A : HorizontalSingletonAdjunction D₁) :
    (K.mapSingletonAdjunction A).dst = (K.obj ⟨A.dst⟩).obj := (rfl)

@[simp]
theorem mapSingletonAdjunction_left (K : ImplicitTwoFunctor D₁ D₂)
    (A : HorizontalSingletonAdjunction D₁) :
    (K.mapSingletonAdjunction A).left = K.generator A.left := (rfl)

@[simp]
theorem mapSingletonAdjunction_right (K : ImplicitTwoFunctor D₁ D₂)
    (A : HorizontalSingletonAdjunction D₁) :
    (K.mapSingletonAdjunction A).right = K.generator A.right := (rfl)

/-- The transported unit is the pseudofunctor-mapped unit followed by the singleton-path
comparison equality. -/
@[simp]
theorem mapSingletonAdjunction_adj_unit (K : ImplicitTwoFunctor D₁ D₂)
    (A : HorizontalSingletonAdjunction D₁) :
    (K.mapSingletonAdjunction A).adj.unit =
      (K.toStrictPseudofunctor.mapAdjunction A.adj).unit ≫
        eqToHom (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (K.map_singleton A.left))
          (HorizontalGlobular.ext (K.map_singleton A.right))) := (rfl)

/-- The transported counit is the singleton-path comparison equality followed by the
pseudofunctor-mapped counit. -/
@[simp]
theorem mapSingletonAdjunction_adj_counit (K : ImplicitTwoFunctor D₁ D₂)
    (A : HorizontalSingletonAdjunction D₁) :
    (K.mapSingletonAdjunction A).adj.counit =
      eqToHom (congrArg₂ (· ≫ ·) (HorizontalGlobular.ext (K.map_singleton A.right))
          (HorizontalGlobular.ext (K.map_singleton A.left))).symm ≫
        (K.toStrictPseudofunctor.mapAdjunction A.adj).counit := (rfl)

/-- The transported adjunction is heterogeneously equal to `K.toStrictPseudofunctor.mapAdjunction`.
-/
theorem mapSingletonAdjunction_adj_heq (K : ImplicitTwoFunctor D₁ D₂)
    (A : HorizontalSingletonAdjunction D₁) :
    HEq (K.mapSingletonAdjunction A).adj (K.toStrictPseudofunctor.mapAdjunction A.adj) := by
  have aux {x y : D₂.HorizontalBicategory} {l₁ l₂ : x ⟶ y} {r₁ r₂ : y ⟶ x}
      (hl : l₁ = l₂) (hr : r₁ = r₂) (M : l₁ ⊣ r₁) (N : l₂ ⊣ r₂)
      (hu : N.unit = M.unit ≫ eqToHom (congrArg₂ (· ≫ ·) hl hr))
      (hc : N.counit = eqToHom (congrArg₂ (· ≫ ·) hr hl).symm ≫ M.counit) : HEq N M := by
    subst hl hr
    exact heq_of_eq (Adjunction.ext (by simpa using hu) (by simpa using hc))
  exact aux (HorizontalGlobular.ext (K.map_singleton A.left))
    (HorizontalGlobular.ext (K.map_singleton A.right))
    (K.toStrictPseudofunctor.mapAdjunction A.adj) (K.mapSingletonAdjunction A).adj
    (mapSingletonAdjunction_adj_unit K A) (mapSingletonAdjunction_adj_counit K A)

/-- The identity implicit 2-functor acts trivially on horizontal singleton-path adjunctions. -/
@[simp]
theorem id_mapSingletonAdjunction (A : HorizontalSingletonAdjunction D₁) :
    (ImplicitTwoFunctor.id D₁).mapSingletonAdjunction A = A := by
  rcases A with ⟨a, b, l, r, adj⟩
  refine HorizontalSingletonAdjunction.ext rfl rfl HEq.rfl HEq.rfl ?_
  refine (mapSingletonAdjunction_adj_heq (ImplicitTwoFunctor.id D₁) ⟨a, b, l, r, adj⟩).trans ?_
  rw [id_toStrictPseudofunctor, StrictPseudofunctor.id_mapAdjunction]
  exact HEq.rfl

/-- Mapping a horizontal singleton-path adjunction along a composite of implicit 2-functors
agrees with applying the two transported-adjunction maps successively. -/
@[simp]
theorem comp_mapSingletonAdjunction (F : ImplicitTwoFunctor D₁ D₂)
    (G : ImplicitTwoFunctor D₂ D₃) (A : HorizontalSingletonAdjunction D₁) :
    (F.comp G).mapSingletonAdjunction A =
      G.mapSingletonAdjunction (F.mapSingletonAdjunction A) := by
  refine HorizontalSingletonAdjunction.ext rfl rfl HEq.rfl HEq.rfl ?_
  have h1 := mapSingletonAdjunction_adj_heq (F.comp G) A
  have h2 := mapSingletonAdjunction_adj_heq G (F.mapSingletonAdjunction A)
  have h3 := mapSingletonAdjunction_adj_heq F A
  rw [comp_toStrictPseudofunctor, StrictPseudofunctor.comp_mapAdjunction] at h1
  exact h1.trans ((G.toStrictPseudofunctor.mapAdjunction_congr_heq
    (HorizontalGlobular.ext (F.map_singleton A.left))
    (HorizontalGlobular.ext (F.map_singleton A.right)) h3.symm).trans h2.symm)

end ImplicitTwoFunctor

end TauCeti
