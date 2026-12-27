/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Comma
import TauCeti.CategoryTheory.Comma.Arrow.Accessible

/-!
# Algebraic weak factorization systems

An algebraic weak factorization system on `C` is a functorial factorization `f = p_f ∘ i_f`
together with a comonad structure on the copointed endofunctor `f ↦ i_f` of the arrow category and
a monad structure on the pointed endofunctor `f ↦ p_f`, such that the canonical transformation
between their composites is a distributive law of the comonad over the monad. Coalgebras for the
comonad and algebras for the monad are the maps of the left and of the right class equipped with
coherent choices of lifts.

The comultiplication and the multiplication are transformations of functors on arrows, but one half
of each is trivial: the domain component of the comultiplication and the codomain component of the
multiplication are identities. So the data beyond the functorial factorization are the middle
components `Z f ⟶ Z i_f` and `Z p_f ⟶ Z f`, and the canonical transformation is formed by these.

## Main definitions

* `AlgebraicWFS L R`: algebraic weak factorization systems whose functorial factorization has its
  first factors in `L` and its second factors in `R`.
* `AlgebraicWFS.toComonad`, `AlgebraicWFS.toMonad`: the comonad and the monad on `Arrow C`.
* `AlgebraicWFS.IsAccessible`: the base category is locally presentable and the middle-object
  functor is accessible.

## Main results

* `AlgebraicWFS.IsAccessible.isAccessible_toMonad` and
  `AlgebraicWFS.IsAccessible.isAccessible_toComonad`: the monad and the comonad of an accessible
  algebraic weak factorization system are accessible functors on the arrow category.

## References

* J. Bourke, R. Garner, *Algebraic weak factorisation systems I: accessible AWFS*, §2.2 and §4.5.
* R. Garner, M. Kędziorek, E. Riehl, *Lifting accessible model structures*, Definition 3.2.
-/

public section

namespace CategoryTheory.MorphismProperty

open FunctorialFactorizationData

universe w v u

variable {C : Type u} [Category.{v} C]

/-- An algebraic weak factorization system whose functorial factorization has its first factors in
`L` and its second factors in `R`: a comultiplication `δ` making the first-factor endofunctor a
comonad, a multiplication `μ` making the second-factor endofunctor a monad, and the canonical
transformation `Δ`, formed by the middle components of `δ` and `μ`, which is a distributive law. -/
structure AlgebraicWFS (L R : MorphismProperty C) where
  /-- The underlying functorial factorization. -/
  fact : FunctorialFactorizationData L R
  /-- The comultiplication of the first-factor comonad. -/
  δ : lFun fact ⟶ lFun fact ⋙ lFun fact
  /-- The multiplication of the second-factor monad. -/
  μ : rFun fact ⋙ rFun fact ⟶ rFun fact
  left_counit (f : Arrow C) : δ.app f ≫ (copoint fact).app ((lFun fact).obj f) = 𝟙 _
  right_counit (f : Arrow C) : δ.app f ≫ (lFun fact).map ((copoint fact).app f) = 𝟙 _
  coassoc (f : Arrow C) :
    δ.app f ≫ (lFun fact).map (δ.app f) = δ.app f ≫ δ.app ((lFun fact).obj f)
  left_unit (f : Arrow C) : (point fact).app ((rFun fact).obj f) ≫ μ.app f = 𝟙 _
  right_unit (f : Arrow C) : (rFun fact).map ((point fact).app f) ≫ μ.app f = 𝟙 _
  assoc (f : Arrow C) :
    (rFun fact).map (μ.app f) ≫ μ.app f = μ.app ((rFun fact).obj f) ≫ μ.app f
  /-- The canonical transformation, determined by `Δ_left` and `Δ_right`. -/
  Δ : rFun fact ⋙ lFun fact ⟶ lFun fact ⋙ rFun fact
  Δ_left (f : Arrow C) : (Δ.app f).left = (δ.app f).right
  Δ_right (f : Arrow C) : (Δ.app f).right = (μ.app f).left
  Δ_point (f : Arrow C) :
    (lFun fact).map ((point fact).app f) ≫ Δ.app f = (point fact).app ((lFun fact).obj f)
  Δ_copoint (f : Arrow C) :
    Δ.app f ≫ (rFun fact).map ((copoint fact).app f) = (copoint fact).app ((rFun fact).obj f)
  Δ_μ (f : Arrow C) :
    (lFun fact).map (μ.app f) ≫ Δ.app f =
      Δ.app ((rFun fact).obj f) ≫ (rFun fact).map (Δ.app f) ≫ μ.app ((lFun fact).obj f)
  Δ_δ (f : Arrow C) :
    Δ.app f ≫ (rFun fact).map (δ.app f) =
      δ.app ((rFun fact).obj f) ≫ (lFun fact).map (Δ.app f) ≫ Δ.app ((lFun fact).obj f)

namespace AlgebraicWFS

attribute [reassoc] left_counit right_counit coassoc left_unit right_unit assoc Δ_point Δ_copoint
  Δ_μ Δ_δ

variable {L R : MorphismProperty C} (A : AlgebraicWFS L R)

/-- The domain component of the comultiplication is an identity. -/
@[simp]
lemma δ_app_left (f : Arrow C) : (A.δ.app f).left = 𝟙 f.left := by
  -- The domain component of the left counit law; the copoint has identity domain components.
  have h : (A.δ.app f).left ≫ ((copoint A.fact).app ((lFun A.fact).obj f)).left = 𝟙 f.left :=
    congrArg (fun k ↦ k.left) (A.left_counit f)
  rw [copoint_app_left] at h
  exact (Category.comp_id _).symm.trans h

/-- The codomain component of the multiplication is an identity. -/
@[simp]
lemma μ_app_right (f : Arrow C) : (A.μ.app f).right = 𝟙 f.right := by
  -- The codomain component of the left unit law; the point has identity codomain components.
  have h : ((point A.fact).app ((rFun A.fact).obj f)).right ≫ (A.μ.app f).right = 𝟙 f.right :=
    congrArg (fun k ↦ k.right) (A.left_unit f)
  rw [point_app_right] at h
  exact (Category.id_comp _).symm.trans h

/-- The comonad on the arrow category whose underlying functor takes the first factor. -/
@[expose]
def toComonad : Comonad (Arrow C) where
  toFunctor := A.fact.lFun
  ε := A.fact.copoint
  δ := A.δ
  coassoc := A.coassoc
  left_counit := A.left_counit
  right_counit := A.right_counit

@[simp]
lemma toComonad_toFunctor : A.toComonad.toFunctor = A.fact.lFun := rfl

@[simp]
lemma toComonad_ε : A.toComonad.ε = A.fact.copoint := rfl

@[simp]
lemma toComonad_δ : A.toComonad.δ = A.δ := rfl

/-- The monad on the arrow category whose underlying functor takes the second factor. -/
@[expose]
def toMonad : Monad (Arrow C) where
  toFunctor := A.fact.rFun
  η := A.fact.point
  μ := A.μ
  assoc := A.assoc
  left_unit := A.left_unit
  right_unit := A.right_unit

@[simp]
lemma toMonad_toFunctor : A.toMonad.toFunctor = A.fact.rFun := rfl

@[simp]
lemma toMonad_η : A.toMonad.η = A.fact.point := rfl

@[simp]
lemma toMonad_μ : A.toMonad.μ = A.μ := rfl

/-- An algebraic weak factorization system is accessible when its base category is locally
presentable and the middle-object functor of its factorization is accessible. -/
structure IsAccessible : Prop where
  /-- The base category is locally presentable. -/
  isLocallyPresentable : IsLocallyPresentable.{w} C
  /-- The middle-object functor is accessible. -/
  isAccessible_Z : A.fact.Z.IsAccessible.{w}

namespace IsAccessible

variable {A}

/-- The monad of an accessible algebraic weak factorization system is an accessible functor on the
arrow category. -/
theorem isAccessible_toMonad (h : A.IsAccessible.{w}) :
    A.toMonad.toFunctor.IsAccessible.{w} := by
  have := h.isLocallyPresentable
  -- The domain of `p_f` is the middle object of `f`, and its codomain is the codomain of `f`.
  have : (A.toMonad.toFunctor ⋙ Arrow.leftFunc).IsAccessible.{w} := h.isAccessible_Z
  have : (A.toMonad.toFunctor ⋙ Arrow.rightFunc).IsAccessible.{w} :=
    inferInstanceAs (Arrow.rightFunc : Arrow C ⥤ C).IsAccessible
  exact Arrow.isAccessible_of_comp _

/-- The comonad of an accessible algebraic weak factorization system is an accessible functor on
the arrow category. -/
theorem isAccessible_toComonad (h : A.IsAccessible.{w}) :
    A.toComonad.toFunctor.IsAccessible.{w} := by
  have := h.isLocallyPresentable
  -- The domain of `i_f` is the domain of `f`, and its codomain is the middle object of `f`.
  have : (A.toComonad.toFunctor ⋙ Arrow.leftFunc).IsAccessible.{w} :=
    inferInstanceAs (Arrow.leftFunc : Arrow C ⥤ C).IsAccessible
  have : (A.toComonad.toFunctor ⋙ Arrow.rightFunc).IsAccessible.{w} := h.isAccessible_Z
  exact Arrow.isAccessible_of_comp _

end IsAccessible

end AlgebraicWFS

end CategoryTheory.MorphismProperty
