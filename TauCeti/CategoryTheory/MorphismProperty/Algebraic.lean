/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.CategoryTheory.Monad.OverCodomain.Basic
public import TauCeti.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.Presentable.Comma
import TauCeti.CategoryTheory.MorphismProperty.Factorization.Accessible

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
components `Z f ⟶ Z i_f` and `Z p_f ⟶ Z f`, and the canonical transformation is formed by these:
two systems with the same functorial factorization and the same middle components are equal.

## Main definitions

* `AlgebraicWFS L R`: algebraic weak factorization systems whose functorial factorization has its
  first factors in `L` and its second factors in `R`.
* `AlgebraicWFS.toComonad`, `AlgebraicWFS.toMonad`: the comonad and the monad on `Arrow C`.
* `AlgebraicWFS.IsAccessible`: the base category is locally presentable and the middle-object
  functor is accessible.

## Main results

* `AlgebraicWFS.isOverDomain_toComonad`, `AlgebraicWFS.isOverCodomain_toMonad`: the comonad is over
  the domain and the monad is over the codomain.
* `AlgebraicWFS.ext_of_middle`: an algebraic weak factorization system is determined by its
  functorial factorization and the middle components of its comultiplication and multiplication.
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

attribute [reassoc (attr := simp)] left_counit right_counit coassoc left_unit right_unit
  Δ_point Δ_copoint
attribute [reassoc] assoc Δ_μ Δ_δ
attribute [simp] Δ_left Δ_right

variable {L R : MorphismProperty C} (A : AlgebraicWFS L R)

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

/-- The comonad of an algebraic weak factorization system is over the domain. -/
lemma isOverDomain_toComonad : A.toComonad.IsOverDomain where
  obj_left _ := rfl
  ε_app_left f := copoint_app_left A.fact f

/-- The monad of an algebraic weak factorization system is over the codomain. -/
lemma isOverCodomain_toMonad : A.toMonad.IsOverCodomain where
  obj_right _ := rfl
  η_app_right f := point_app_right A.fact f

/-- The domain component of the comultiplication is an identity. -/
@[simp]
lemma δ_app_left (f : Arrow C) : (A.δ.app f).left = 𝟙 f.left :=
  -- `i_{i_f}` and `f` have the same domain by definition, so the `eqToHom` in the general lemma is
  -- an identity by definition.
  A.isOverDomain_toComonad.δ_app_left f

/-- The codomain component of the multiplication is an identity. -/
@[simp]
lemma μ_app_right (f : Arrow C) : (A.μ.app f).right = 𝟙 f.right :=
  -- `p_{p_f}` and `f` have the same codomain by definition, so the `eqToHom` in the general lemma
  -- is an identity by definition.
  A.isOverCodomain_toMonad.μ_app_right f

/-! ### The middle components of the comultiplication and the multiplication -/

/-- The left counit law on the middle component of the comultiplication. -/
@[reassoc (attr := simp)]
lemma δ_app_right_p_app (f : Arrow C) :
    (A.δ.app f).right ≫ A.fact.p.app ((lFun A.fact).obj f) = 𝟙 (A.fact.Z.obj f) := by
  have h := congr(($(A.left_counit f)).right)
  rwa [Arrow.comp_right, copoint_app_right] at h

/-- The right counit law on the middle component of the comultiplication. -/
@[reassoc (attr := simp)]
lemma δ_app_right_Z_map_copoint (f : Arrow C) :
    (A.δ.app f).right ≫ A.fact.Z.map ((copoint A.fact).app f) = 𝟙 (A.fact.Z.obj f) := by
  have h := congr(($(A.right_counit f)).right)
  rwa [Arrow.comp_right, lFun_map_right] at h

/-- The coassociativity law on the middle component of the comultiplication. -/
@[reassoc]
lemma δ_app_right_Z_map_δ (f : Arrow C) :
    (A.δ.app f).right ≫ A.fact.Z.map (A.δ.app f) =
      (A.δ.app f).right ≫ (A.δ.app ((lFun A.fact).obj f)).right := by
  have h := congr(($(A.coassoc f)).right)
  rwa [Arrow.comp_right, Arrow.comp_right, lFun_map_right] at h

/-- The left unit law on the middle component of the multiplication. -/
@[reassoc (attr := simp)]
lemma i_app_μ_app_left (f : Arrow C) :
    A.fact.i.app ((rFun A.fact).obj f) ≫ (A.μ.app f).left = 𝟙 (A.fact.Z.obj f) := by
  have h := congr(($(A.left_unit f)).left)
  rwa [Arrow.comp_left, point_app_left] at h

/-- The right unit law on the middle component of the multiplication. -/
@[reassoc (attr := simp)]
lemma Z_map_point_μ_app_left (f : Arrow C) :
    A.fact.Z.map ((point A.fact).app f) ≫ (A.μ.app f).left = 𝟙 (A.fact.Z.obj f) := by
  have h := congr(($(A.right_unit f)).left)
  rwa [Arrow.comp_left, rFun_map_left] at h

/-- The associativity law on the middle component of the multiplication. -/
@[reassoc]
lemma Z_map_μ_μ_app_left (f : Arrow C) :
    A.fact.Z.map (A.μ.app f) ≫ (A.μ.app f).left =
      (A.μ.app ((rFun A.fact).obj f)).left ≫ (A.μ.app f).left := by
  have h := congr(($(A.assoc f)).left)
  rwa [Arrow.comp_left, Arrow.comp_left, rFun_map_left] at h

/-- An algebraic weak factorization system is determined by its functorial factorization and the
middle components of its comultiplication and multiplication. The equalities of middle components
are heterogeneous because the middle objects depend on the factorization; for two systems with the
same `fact` they are ordinary equalities. -/
theorem ext_of_middle {A B : AlgebraicWFS L R} (h : A.fact = B.fact)
    (hδ : ∀ f, HEq (A.δ.app f).right (B.δ.app f).right)
    (hμ : ∀ f, HEq (A.μ.app f).left (B.μ.app f).left) : A = B := by
  have hA := A.δ_app_left
  have hB := B.δ_app_left
  have hA' := A.μ_app_right
  have hB' := B.μ_app_right
  obtain ⟨F, δ, μ, _, _, _, _, _, _, Δ, hΔl, hΔr, _, _, _, _⟩ := A
  obtain ⟨F', δ', μ', _, _, _, _, _, _, Δ', hΔl', hΔr', _, _, _, _⟩ := B
  obtain rfl : F = F' := h
  obtain rfl : δ = δ' := by
    ext f
    · exact (hA f).trans (hB f).symm
    · exact eq_of_heq (hδ f)
  obtain rfl : μ = μ' := by
    ext f
    · exact eq_of_heq (hμ f)
    · exact (hA' f).trans (hB' f).symm
  obtain rfl : Δ = Δ' := by
    ext f
    · exact (hΔl f).trans (hΔl' f).symm
    · exact (hΔr f).trans (hΔr' f).symm
  rfl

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
  have := h.isAccessible_Z
  exact A.fact.isAccessible_rFun

/-- The comonad of an accessible algebraic weak factorization system is an accessible functor on
the arrow category. -/
theorem isAccessible_toComonad (h : A.IsAccessible.{w}) :
    A.toComonad.toFunctor.IsAccessible.{w} := by
  have := h.isLocallyPresentable
  have := h.isAccessible_Z
  exact A.fact.isAccessible_lFun

end IsAccessible

end AlgebraicWFS

end CategoryTheory.MorphismProperty
