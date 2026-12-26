/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Arrow.Hom
public import TauCeti.CategoryTheory.Monad.Algebra
public import TauCeti.CategoryTheory.Monad.Transport

/-!
# Monads on the arrow category that fix the codomain

The right half of an algebraic weak factorization system on `C` is a monad `R` on `Arrow C` that
replaces a map `f : A ⟶ B` by a map `R f : E f ⟶ B` with the same codomain, and whose unit and
multiplication are the identity on codomains. Such a monad is *over the codomain*; dually, the left
half is a comonad *over the domain*. This condition is not invariant under isomorphism of monads.
This file characterizes the monads that are isomorphic to a monad over the codomain:

* `CategoryTheory.Monad.exists_iso_isOverCodomain_iff_forall_isIso`: they are the monads whose unit
  has invertible codomain components;
* `CategoryTheory.Monad.exists_iso_isOverCodomain_iff_nonempty_identityAlgebras`: they are the
  monads for which the identities of `C` are algebras, functorially in the object of `C`, in such a
  way that every algebra `g : A ⟶ B` has the algebra map `(g, 𝟙 B)` to the identity of `B`. These
  algebra structures are constructed in `CategoryTheory.Monad.identityAlgebrasOfIsIso`.

The second criterion is the one that is visible on a double category of algebras, whose vertical
identities provide the algebra structures on identities. It is used to recognize the double
categories of algebras of algebraic weak factorization systems. Every statement is accompanied by
its dual for comonads.

## References

* J. Bourke and R. Garner, *Algebraic weak factorisation systems I: accessible AWFS*,
  J. Pure Appl. Algebra 220 (2016), §2.1, §2.2 and Proposition 5.
-/

public section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A monad `R` on the arrow category is *over the codomain* when `R f` has the same codomain as
`f`, and the unit at `f` is the identity on codomains. It follows that `R` commutes with the
codomain functor and that its multiplication is the identity on codomains, see
`CategoryTheory.Monad.isOverCodomain_iff`. -/
structure Monad.IsOverCodomain (R : Monad (Arrow C)) : Prop where
  /-- The monad preserves codomains. -/
  obj_right (f : Arrow C) : (R.obj f).right = f.right
  /-- The unit is the identity on codomains. -/
  η_app_right (f : Arrow C) : (R.η.app f).right = eqToHom (obj_right f).symm

/-- A comonad `R` on the arrow category is *over the domain* when `R f` has the same domain as `f`,
and the counit at `f` is the identity on domains. It follows that `R` commutes with the domain
functor and that its comultiplication is the identity on domains, see
`CategoryTheory.Comonad.isOverDomain_iff`. -/
@[to_dual Monad.IsOverCodomain]
structure Comonad.IsOverDomain (R : Comonad (Arrow C)) : Prop where
  /-- The comonad preserves domains. -/
  obj_left (f : Arrow C) : (R.obj f).left = f.left
  /-- The counit is the identity on domains. -/
  ε_app_left (f : Arrow C) : (R.ε.app f).left = eqToHom (obj_left f)

/-- An `IdentityAlgebras` structure for a monad `R` on the arrow category consists of `R`-algebra
structures on the identities of `C` such that every map `f : A ⟶ B` gives a map of algebras
`(f, f) : 𝟙 A ⟶ 𝟙 B`, and every algebra `g : A ⟶ B` has the map of algebras `(g, 𝟙 B) : g ⟶ 𝟙 B`.
Such a structure is unique when it exists. -/
structure Monad.IdentityAlgebras (R : Monad (Arrow C)) where
  /-- The structure map of the algebra on the identity of `A`. -/
  a (A : C) : R.obj (Arrow.mk (𝟙 A)) ⟶ Arrow.mk (𝟙 A)
  /-- The unit axiom of the algebra on the identity of `A`. -/
  unit (A : C) : R.η.app (Arrow.mk (𝟙 A)) ≫ a A = 𝟙 (Arrow.mk (𝟙 A))
  /-- The associativity axiom of the algebra on the identity of `A`. -/
  assoc (A : C) : R.μ.app (Arrow.mk (𝟙 A)) ≫ a A = R.map (a A) ≫ a A
  /-- Every map of `C` is a map of algebras between identities. -/
  map_comp_a {A B : C} (f : A ⟶ B) :
    R.map (Arrow.homMk' f f : Arrow.mk (𝟙 A) ⟶ Arrow.mk (𝟙 B)) ≫ a B = a A ≫ Arrow.homMk' f f
  /-- Every algebra has a map of algebras to the identity of its codomain. -/
  map_toMkId_comp_a (X : R.Algebra) :
    R.map X.A.toMkId ≫ a X.A.right = X.a ≫ X.A.toMkId

/-- An `IdentityCoalgebras` structure for a comonad `R` on the arrow category consists of
`R`-coalgebra structures on the identities of `C` such that every map `f : A ⟶ B` gives a map of
coalgebras `(f, f) : 𝟙 A ⟶ 𝟙 B`, and every coalgebra `g : A ⟶ B` has the map of coalgebras
`(𝟙 A, g) : 𝟙 A ⟶ g`. Such a structure is unique when it exists. -/
@[to_dual Monad.IdentityAlgebras]
structure Comonad.IdentityCoalgebras (R : Comonad (Arrow C)) where
  /-- The structure map of the coalgebra on the identity of `A`. -/
  a (A : C) : Arrow.mk (𝟙 A) ⟶ R.obj (Arrow.mk (𝟙 A))
  /-- The counit axiom of the coalgebra on the identity of `A`. -/
  counit (A : C) : a A ≫ R.ε.app (Arrow.mk (𝟙 A)) = 𝟙 (Arrow.mk (𝟙 A))
  /-- The coassociativity axiom of the coalgebra on the identity of `A`. -/
  coassoc (A : C) : a A ≫ R.δ.app (Arrow.mk (𝟙 A)) = a A ≫ R.map (a A)
  /-- Every map of `C` is a map of coalgebras between identities. -/
  a_comp_map {A B : C} (f : B ⟶ A) :
    a B ≫ R.map (Arrow.homMk' f f : Arrow.mk (𝟙 B) ⟶ Arrow.mk (𝟙 A)) = Arrow.homMk' f f ≫ a A
  /-- Every coalgebra has a map of coalgebras from the identity of its domain. -/
  a_comp_map_ofMkId (X : R.Coalgebra) :
    a X.A.left ≫ R.map X.A.ofMkId = X.A.ofMkId ≫ X.a

namespace Monad

variable {R : Monad (Arrow C)}

namespace IsOverCodomain

variable (h : R.IsOverCodomain)
include h

@[to_dual isIso_ε_app_left]
lemma isIso_η_app_right (f : Arrow C) : IsIso (R.η.app f).right := by
  rw [h.η_app_right]
  infer_instance

/-- A monad over the codomain acts as the identity on the codomain components of maps. -/
@[to_dual (reorder := f g) map_left]
lemma map_right {f g : Arrow C} (φ : f ⟶ g) :
    (R.map φ).right = eqToHom (h.obj_right f) ≫ φ.right ≫ eqToHom (h.obj_right g).symm := by
  have := congr(($(R.η.naturality φ)).right)
  simp only [Functor.id_obj, Functor.id_map, Arrow.comp_right, h.η_app_right] at this
  simp [this]

/-- The multiplication of a monad over the codomain is the identity on codomains. -/
@[to_dual δ_app_left]
lemma μ_app_right (f : Arrow C) :
    (R.μ.app f).right = eqToHom (h.obj_right (R.obj f)) := by
  have := congr(($(R.left_unit f)).right)
  simp only [Arrow.comp_right, h.η_app_right, Arrow.id_right] at this
  simpa using! congr(eqToHom (h.obj_right (R.obj f)) ≫ $this)

/-- The structure map of an algebra for a monad over the codomain is the identity on codomains. -/
@[to_dual coalgebra_a_left]
lemma algebra_a_right (X : R.Algebra) : X.a.right = eqToHom (h.obj_right X.A) := by
  have := congr(($(X.unit)).right)
  simp only [Arrow.comp_right, h.η_app_right, Arrow.id_right] at this
  simpa using! congr(eqToHom (h.obj_right X.A) ≫ $this)

/-- A monad over the codomain commutes with the codomain functor. -/
@[to_dual comp_leftFunc]
lemma comp_rightFunc : R.toFunctor ⋙ Arrow.rightFunc = Arrow.rightFunc :=
  Functor.ext h.obj_right fun _ _ φ => h.map_right φ

end IsOverCodomain

/-- The identity monad on the arrow category is over the codomain. -/
@[to_dual isOverDomain_id /-- The identity comonad on the arrow category is over the domain. -/]
lemma isOverCodomain_id : (Monad.id (Arrow C)).IsOverCodomain where
  obj_right _ := rfl
  η_app_right _ := rfl

/-- A monad is over the codomain exactly when it commutes strictly with the codomain functor and
its unit and multiplication have identity codomain components. -/
@[to_dual isOverDomain_iff]
lemma isOverCodomain_iff :
    R.IsOverCodomain ↔ ∃ h : R.toFunctor ⋙ Arrow.rightFunc = Arrow.rightFunc,
      (∀ f, (R.η.app f).right = eqToHom (Functor.congr_obj h f).symm) ∧
        ∀ f, (R.μ.app f).right = eqToHom (Functor.congr_obj h (R.obj f)) :=
  ⟨fun h => ⟨h.comp_rightFunc, h.η_app_right, h.μ_app_right⟩, fun ⟨h, hη, _⟩ =>
    ⟨Functor.congr_obj h, hη⟩⟩

section IsIso

/-- When the unit of `R` at `f` is invertible on codomains, every retraction of it, such as the
structure map of an algebra, is the inverse of the unit on codomains. -/
@[to_dual left_eq_inv_of_comp_ε]
lemma right_eq_inv_of_η_comp {f : Arrow C} [IsIso (R.η.app f).right] {a : R.obj f ⟶ f}
    (ha : R.η.app f ≫ a = 𝟙 f) : a.right = inv (R.η.app f).right :=
  IsIso.eq_inv_of_hom_inv_id congr(($ha).right)

/-- Two maps of arrows from `R f` to a monomorphism, such as an identity, agree when they agree
after composition with the unit, as soon as the unit is epi on codomains. In particular the identity
of an object then carries at most one algebra structure. -/
@[to_dual hom_ext_of_comp_ε]
lemma hom_ext_of_η_comp {f g : Arrow C} [Mono g.hom] [Epi (R.η.app f).right]
    {a b : R.obj f ⟶ g} (h : R.η.app f ≫ a = R.η.app f ≫ b) : a = b :=
  Arrow.hom_ext_of_mono_hom ((cancel_epi (R.η.app f).right).1 congr(($h).right))

/-- If the unit of `R` at `e` is epi on codomains, a map of arrows from `R e` into the left side of
a pullback square is determined by its composites with the unit and with the square. -/
lemma hom_ext_of_η_comp_of_isPullback {e f g : Arrow C} [Epi (R.η.app e).right] {φ : f ⟶ g}
    (hφ : IsPullback φ.left f.hom g.hom φ.right) {α β : R.obj e ⟶ f}
    (h : α ≫ φ = β ≫ φ) (hη : R.η.app e ≫ α = R.η.app e ≫ β) : α = β :=
  Arrow.hom_ext_of_isPullback hφ h ((cancel_epi (R.η.app e).right).1 congr(($hη).right))

/-- If the counit of `R` at `e` is mono on domains, a map of arrows to `R e` out of the right side
of a pushout square is determined by its composites with the counit and with the square. -/
lemma _root_.CategoryTheory.Comonad.hom_ext_of_comp_ε_of_isPushout {R : Comonad (Arrow C)}
    {e f g : Arrow C} [Mono (R.ε.app e).left] {φ : g ⟶ f}
    (hφ : IsPushout φ.left g.hom f.hom φ.right) {α β : f ⟶ R.obj e}
    (h : φ ≫ α = φ ≫ β) (hε : α ≫ R.ε.app e = β ≫ R.ε.app e) : α = β :=
  Arrow.hom_ext_of_isPushout hφ h ((cancel_mono (R.ε.app e).left).1 congr(($hε).left))

end IsIso

namespace IdentityAlgebras

variable (I : R.IdentityAlgebras)

/-- The algebra on the identity of `A`. -/
@[expose, to_dual (attr := simps) coalgebra /-- The coalgebra on the identity of `A`. -/]
def algebra (A : C) : R.Algebra where
  A := Arrow.mk (𝟙 A)
  a := I.a A
  unit := I.unit A
  assoc := I.assoc A

/-- The map of algebras `(f, f) : 𝟙 A ⟶ 𝟙 B` given by a map `f : A ⟶ B`. -/
@[to_dual (reorder := A B) coalgebraHom
/-- The map of coalgebras `(f, f) : 𝟙 B ⟶ 𝟙 A` given by a map `f : B ⟶ A`. -/]
def algebraHom {A B : C} (f : A ⟶ B) : I.algebra A ⟶ I.algebra B where
  f := Arrow.homMk' f f
  h := I.map_comp_a f

@[to_dual (attr := simp) (reorder := A B) coalgebraHom_f]
lemma algebraHom_f {A B : C} (f : A ⟶ B) : (I.algebraHom f).f = Arrow.homMk' f f := (rfl)

/-- The map of algebras `(g, 𝟙 B) : g ⟶ 𝟙 B` given by an algebra `g : A ⟶ B`. -/
@[to_dual ofCoalgebra
/-- The map of coalgebras `(𝟙 A, g) : 𝟙 A ⟶ g` given by a coalgebra `g : A ⟶ B`. -/]
def toAlgebra (X : R.Algebra) : X ⟶ I.algebra X.A.right where
  f := X.A.toMkId
  h := I.map_toMkId_comp_a X

@[to_dual (attr := simp) ofCoalgebra_f]
lemma toAlgebra_f (X : R.Algebra) : (I.toAlgebra X).f = X.A.toMkId := (rfl)

include I in
/-- If the identities of `C` are algebras for `R`, functorially and compatibly with every algebra,
then the unit of `R` is invertible on codomains. -/
@[to_dual isIso_ε_app_left /-- If the identities of `C` are coalgebras for `R`, functorially and
compatibly with every coalgebra, then the counit of `R` is invertible on domains. -/]
lemma isIso_η_app_right (f : Arrow C) : IsIso (R.η.app f).right := by
  -- The inverse is the codomain component of the map of algebras `R f ⟶ 𝟙 B` extending `(f, 𝟙 B)`.
  refine ⟨(R.map f.toMkId ≫ I.a f.right).right, ?_, ?_⟩
  · have h : R.η.app f ≫ R.map f.toMkId ≫ I.a f.right = f.toMkId :=
      (I.algebra f.right).η_app_comp_map_comp_a f.toMkId
    simpa using! congr(($h).right)
  · -- Two maps of algebras `R f ⟶ 𝟙` agree, since they agree after composition with the unit.
    have key : (R.map f.toMkId ≫ I.a f.right) ≫
        Arrow.homMk' (R.η.app f).right (R.η.app f).right = (R.obj f).toMkId := by
      rw [Category.assoc, ← I.map_comp_a, ← R.map_comp_assoc,
        ← Arrow.toMkId_naturality, R.map_comp_assoc]
      have := I.map_toMkId_comp_a (R.free.obj f)
      dsimp only [free_obj_A, free_obj_a] at this
      rw [this, R.right_unit_assoc]
    simpa using! congr(($key).right)

end IdentityAlgebras

variable (R)

/-- The retraction of the unit at the identity of `A`, when the unit is invertible on codomains. -/
@[to_dual
/-- The section of the counit at the identity of `A`, when the counit is invertible on domains. -/]
private noncomputable def retractionMkId (A : C) [IsIso (R.η.app (Arrow.mk (𝟙 A))).right] :
    R.obj (Arrow.mk (𝟙 A)) ⟶ Arrow.mk (𝟙 A) :=
  (R.obj (Arrow.mk (𝟙 A))).toMkId ≫
    Arrow.homMk' (inv (R.η.app (Arrow.mk (𝟙 A))).right) (inv (R.η.app (Arrow.mk (𝟙 A))).right)

@[to_dual sectionMkId_comp_ε]
private lemma η_comp_retractionMkId (A : C) [IsIso (R.η.app (Arrow.mk (𝟙 A))).right] :
    R.η.app (Arrow.mk (𝟙 A)) ≫ R.retractionMkId A = 𝟙 (Arrow.mk (𝟙 A)) :=
  Arrow.hom_ext_of_mono_hom (by simp [retractionMkId])

/-- The identity algebras of a monad whose unit is invertible on codomains, such as a monad over
the codomain. The structure map on the identity of `A` is the canonical map from `R (𝟙 A)` to the
identity of its codomain, followed by the inverse of the codomain component of the unit. -/
@[to_dual identityCoalgebrasOfIsIso /-- The identity coalgebras of a comonad whose counit is
invertible on domains, such as a comonad over the domain. The structure map on the identity of `A`
is the inverse of the domain component of the counit, followed by the canonical map to `R (𝟙 A)`
from the identity of its domain. -/]
noncomputable def identityAlgebrasOfIsIso [∀ f, IsIso (R.η.app f).right] : R.IdentityAlgebras where
  a A := R.retractionMkId A
  unit A := R.η_comp_retractionMkId A
  assoc A := hom_ext_of_η_comp (by
    dsimp only [Functor.id_obj]
    rw [← R.unit_naturality_assoc, η_comp_retractionMkId, R.left_unit_assoc, Category.comp_id])
  map_comp_a f := hom_ext_of_η_comp (by
    dsimp only [Functor.id_obj]
    rw [← R.unit_naturality_assoc, η_comp_retractionMkId,
      reassoc_of% R.η_comp_retractionMkId, Category.comp_id])
  map_toMkId_comp_a X := hom_ext_of_η_comp (by
    dsimp only [Functor.id_obj]
    rw [← R.unit_naturality_assoc, η_comp_retractionMkId, X.unit_assoc, Category.comp_id])

@[to_dual (attr := simp) identityCoalgebrasOfIsIso_a]
lemma identityAlgebrasOfIsIso_a [∀ f, IsIso (R.η.app f).right] (A : C) :
    R.identityAlgebrasOfIsIso.a A = (R.obj (Arrow.mk (𝟙 A))).toMkId ≫
      Arrow.homMk' (inv (R.η.app (Arrow.mk (𝟙 A))).right)
        (inv (R.η.app (Arrow.mk (𝟙 A))).right) := (rfl)

@[to_dual]
instance : Subsingleton R.IdentityAlgebras where
  allEq I J := by
    have (A : C) : I.a A = J.a A :=
      have := I.isIso_η_app_right (Arrow.mk (𝟙 A))
      hom_ext_of_η_comp ((I.unit A).trans (J.unit A).symm)
    cases I; cases J
    congr
    exact funext this

attribute [to_dual existing Functor.isoCopyObj_inv_app] Functor.isoCopyObj_hom_app

/-- If the unit of `R` is invertible at `f` on codomains, then `R f : E ⟶ B'` is isomorphic to its
composite with the inverse `B' ⟶ B` of the codomain component of the unit at `f : A ⟶ B`. -/
@[to_dual (attr := simps!) isoInvCompHom]
private noncomputable def isoHomCompInv (f : Arrow C) [IsIso (R.η.app f).right] :
    R.obj f ≅ Arrow.mk ((R.obj f).hom ≫ inv (R.η.app f).right) :=
  Arrow.isoMk (Iso.refl _) (asIso (R.η.app f).right).symm (by simp)

/-- A monad on the arrow category is isomorphic to a monad over the codomain exactly when its unit
is invertible on codomains. -/
@[to_dual exists_iso_isOverDomain_iff_forall_isIso /-- A comonad on the arrow category is isomorphic
to a comonad over the domain exactly when its counit is invertible on domains. -/]
theorem exists_iso_isOverCodomain_iff_forall_isIso :
    (∃ S : Monad (Arrow C), S.IsOverCodomain ∧ Nonempty (R ≅ S)) ↔
      ∀ f, IsIso (R.η.app f).right := by
  refine ⟨fun ⟨S, hS, ⟨e⟩⟩ f => ?_, fun _ =>
    ⟨R.transport (R.toFunctor.isoCopyObj _ fun f => R.isoHomCompInv f),
      ⟨fun _ => rfl, fun f => ?_⟩, ⟨R.isoTransport _⟩⟩⟩
  · have := hS.isIso_η_app_right f
    have he : (R.η.app f).right ≫ (e.hom.app f).right = (S.η.app f).right :=
      congr(($(e.hom.app_η f)).right)
    have : IsIso (e.hom.app f) := by
      simpa only [MonadIso.toNatIso_hom, monadToFunctor_map] using
        inferInstanceAs (IsIso ((MonadIso.toNatIso e).hom.app f))
    exact IsIso.of_isIso_fac_right he
  · have hη : (R.η.app f).right ≫ (R.isoHomCompInv f).hom.right = 𝟙 f.right := by simp
    rw [transport_η_app, Functor.isoCopyObj_hom_app]
    -- `copyObj` has the prescribed value at `f`, whose codomain is `f.right` by definition, so the
    -- `eqToHom` in the goal is the identity.
    exact hη

/-- A monad on the arrow category is isomorphic to a monad over the codomain exactly when the
identities of `C` are algebras, functorially in the object of `C`, and every algebra `g : A ⟶ B`
has the map of algebras `(g, 𝟙 B) : g ⟶ 𝟙 B`. These algebra structures on identities are then
unique. (Bourke–Garner, Proposition 5.) -/
@[to_dual exists_iso_isOverDomain_iff_nonempty_identityCoalgebras /-- A comonad on the arrow
category is isomorphic to a comonad over the domain exactly when the identities of `C` are
coalgebras, functorially in the object of `C`, and every coalgebra `g : A ⟶ B` has the map of
coalgebras `(𝟙 A, g) : 𝟙 A ⟶ g`. These coalgebra structures on identities are then unique. (Dual of
Bourke–Garner, Proposition 5.) -/]
theorem exists_iso_isOverCodomain_iff_nonempty_identityAlgebras :
    (∃ S : Monad (Arrow C), S.IsOverCodomain ∧ Nonempty (R ≅ S)) ↔ Nonempty R.IdentityAlgebras := by
  rw [exists_iso_isOverCodomain_iff_forall_isIso]
  exact ⟨fun _ => ⟨R.identityAlgebrasOfIsIso⟩, fun ⟨I⟩ => I.isIso_η_app_right⟩

end Monad

end CategoryTheory
