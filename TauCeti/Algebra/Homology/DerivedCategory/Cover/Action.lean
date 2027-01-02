/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Cover.Map

/-!
# Endomorphisms of a cover acting on derived hypercohomology

Let `P : C ⥤ D` be an exact functor between abelian categories, with an object `U` of `C` and an
isomorphism `ε : V ≅ P U`. The motivating case is the inverse image `p⁻¹` of sheaves of
`Λ`-modules along a morphism `p : Y → X`, with `U` and `V` the constant sheaves `Λ_X` and `Λ_Y`.
For a complex `M` in the derived category of `C`, the group
`ShiftedHom ((singleFunctor D 0).obj V) (P' M) n`, where `P'` is the derived functor of `P`,
is the hypercohomology `Hⁿ(Y, p⁻¹ M)`. An endomorphism `a : Y → Y` with `p ∘ a = p` gives an
exact inverse image `A = a⁻¹ : D ⥤ D` and an isomorphism `c : P ⋙ A ≅ P`.

From a pair `(A, c)` this file builds the induced map
`P.derivedCoverAction ε A c M n : Hⁿ(Y, P' M) →+ Hⁿ(Y, P' M)`, written `a^♮` in de Jong–van der
Put, §3.6. It is the case `Q = P` of the map `CategoryTheory.Functor.derivedCoverMap` of a morphism
of covers: the pullback along `A` with the comparison `V ⟶ A V` transported from `c`
through `ε`, followed by the derived comparison `P' ⋙ A' ≅ (P ⋙ A)' ≅ P'` induced by `c`, and
its laws are those of `derivedCoverMap`. It is the analogue for complexes of
`CategoryTheory.Sheaf.H.coverAction`, which acts on the cohomology of abelian sheaves, and it is
linear over any ring for which `A` is linear.

The map reverses composition: for a second pair `(B, d)`, the composite pair
`(A ⋙ B, P ⋙ A ⋙ B ≅ P ⋙ B ≅ P)` acts by the action of `(B, d)` after that of `(A, c)`.
It is natural in `M` for all shifted morphisms `M ⟶ M'⟦m⟧`, so in particular it commutes with
the connecting morphisms of distinguished triangles. It is also natural in `U`: for a second
isomorphism `V' ≅ P U'` and a morphism `U ⟶ U'`, it commutes with precomposition by the induced
morphism `V ⟶ V'`. For `U = U' = Λ_X` and `V = V' = Λ_Y` these include the right multiplications by
elements of `Λ`, so this is its compatibility with the coefficients for every ring `Λ`.

Morphisms of covers intertwine the actions: if `h ∘ a' = a ∘ h` compatibly with the coefficient
isomorphisms, then `a'^♮ ∘ h^♯ = h^♯ ∘ a^♮`, where `h^♯` is the map
`CategoryTheory.Functor.derivedCoverMap`.

## Main declarations

* `CategoryTheory.Functor.derivedCoverAction`: the map induced by `(A, c)`.
* `CategoryTheory.Functor.derivedCoverAction_eq_derivedCoverMap`: the action is the map of covers
  with `Q = P`.
* `CategoryTheory.Functor.derivedCoverAction_comp_apply`: the composite pair acts by the
  composite map.
* `CategoryTheory.Functor.derivedCoverAction_congr`: isomorphic pairs act in the same way.
* `CategoryTheory.Functor.derivedCoverAction_id`: the identity pair acts by the identity.
* `CategoryTheory.Functor.derivedCoverAction_naturality`: naturality for shifted morphisms of the
  coefficient complex.
* `CategoryTheory.Functor.derivedCoverAction_singleFunctor_map_comp`: compatibility with
  morphisms of the coefficient object.
* `CategoryTheory.Functor.derivedCoverAction_smul`: linearity over the scalars of `A`.
* `CategoryTheory.Functor.derivedCoverAction_derivedCoverMap`: morphisms of covers intertwine the
  actions.
* `CategoryTheory.Functor.derivedCoverAction_comp_mapDerivedCategoryCompIso_inv`: the action on
  `Hⁿ(Y', K' (G' M))` is the action through `G ⋙ K`.

## References

* A. J. de Jong and M. van der Put, *Étale cohomology of rigid analytic spaces*, Documenta Math.
  1 (1996), §3.6.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂ w₃

namespace CategoryTheory.Functor

section Action

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w₂} D]
  (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {U : C} {V : D} (ε : V ≅ P.obj U)

/-- The map `a^♮` on `Hⁿ(Y, P' M) = ShiftedHom V (P' M) n` induced by an exact functor
`A : D ⥤ D` and an isomorphism `c : P ⋙ A ≅ P`: the pullback along `A`, with the comparison
`V ⟶ A V` transported from `c` through `ε`, followed by the comparison
`P' ⋙ A' ≅ (P ⋙ A)' ≅ P'` induced by `c`. -/
noncomputable def derivedCoverAction (A : D ⥤ D) [A.Additive] [PreservesFiniteLimits A]
    [PreservesFiniteColimits A] (c : P ⋙ A ≅ P) (M : DerivedCategory C) (n : ℤ) :
    ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n →+
      ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n :=
  P.derivedCoverMap ε P ε A c M n

variable (A : D ⥤ D) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  (c : P ⋙ A ≅ P)

/-- **The action of an endomorphism of a cover is a map of covers**: the action of `(A, c)` is the
map of the square with `Q = P`, `Hf = A` and `e = c`. -/
lemma derivedCoverAction_eq_derivedCoverMap (M : DerivedCategory C) (n : ℤ) :
    P.derivedCoverAction ε A c M n = P.derivedCoverMap ε P ε A c M n :=
  (rfl)

/-- `a^♮ x` is the pullback of `x` along `A`, followed by the comparison `P' ⋙ A' ≅ P'`. -/
lemma derivedCoverAction_apply (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n x =
      A.mapShiftedHomSingle (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) (P.mapDerivedCategory.obj M) n x ≫
        ((mapDerivedCategoryCompIso P A).hom.app M ≫
          (NatTrans.mapDerivedCategory c.hom).app M)⟦n⟧' :=
  P.derivedCoverMap_apply ε P ε A c M x

/-- **The action reverses composition.** The composite pair `(A ⋙ B, P ⋙ A ⋙ B ≅ P)` acts by
the action of `(B, d)` after that of `(A, c)`. -/
lemma derivedCoverAction_comp_apply (B : D ⥤ D) [B.Additive] [PreservesFiniteLimits B]
    [PreservesFiniteColimits B] (d : P ⋙ B ≅ P) (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε (A ⋙ B) ((associator P A B).symm ≪≫ isoWhiskerRight c B ≪≫ d) M n x =
      P.derivedCoverAction ε B d M n (P.derivedCoverAction ε A c M n x) :=
  P.derivedCoverMap_comp_apply ε P ε A c P ε B d M x

/-- **Isomorphic pairs act in the same way**: transporting `c` along an isomorphism `φ : A ≅ A'`
of exact functors does not change the action. -/
lemma derivedCoverAction_congr {A' : D ⥤ D} [A'.Additive] [PreservesFiniteLimits A']
    [PreservesFiniteColimits A'] (φ : A ≅ A') (c' : P ⋙ A' ≅ P) (M : DerivedCategory C) (n : ℤ) :
    P.derivedCoverAction ε A (isoWhiskerLeft P φ ≪≫ c') M n = P.derivedCoverAction ε A' c' M n :=
  P.derivedCoverMap_congr ε P ε A φ c' M n

/-- The identity pair acts by the identity. -/
@[simp]
lemma derivedCoverAction_id (M : DerivedCategory C) (n : ℤ) :
    P.derivedCoverAction ε (𝟭 D) (rightUnitor P) M n = AddMonoidHom.id _ :=
  P.derivedCoverMap_id ε M n

/-- The action as a composite of shifted morphisms: the pullback along `A`, followed by the
derived comparison `P' ⋙ A' ≅ P'`. -/
lemma derivedCoverAction_apply_eq_comp (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n x =
      (A.mapShiftedHomSingle (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) (P.mapDerivedCategory.obj M) n
        x).comp (ShiftedHom.mk₀ (0 : ℤ) rfl
          (((mapDerivedCategoryCompIso P A).hom ≫ NatTrans.mapDerivedCategory c.hom).app M))
          (zero_add n) :=
  P.derivedCoverMap_apply_eq_comp ε P ε A c M x

/-- **Naturality in the coefficient complex.** The action commutes with composition by the image
under `P'` of any shifted morphism `f : M ⟶ M'⟦m⟧`, for instance a connecting morphism of a
distinguished triangle. -/
lemma derivedCoverAction_naturality {M M' : DerivedCategory C} {n m n' : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n)
    (f : ShiftedHom M M' m) (h : m + n = n') :
    P.derivedCoverAction ε A c M' n' (x.comp (f.map P.mapDerivedCategory) h) =
      (P.derivedCoverAction ε A c M n x).comp (f.map P.mapDerivedCategory) h :=
  P.derivedCoverMap_naturality ε P ε A c x f h

/-- **Compatibility with morphisms of the coefficient object.** For a second object `U'` with an
isomorphism `ε' : V' ≅ P U'` and a morphism `g : U ⟶ U'`, the actions commute with precomposition by
the morphism `ε ≫ P g ≫ ε'⁻¹ : V ⟶ V'`, placed in degree `0`. For `U' = U = Λ_X` and
`V' = V = Λ_Y`, taking `g` induced by a right multiplication of `Λ` gives the compatibility with
right multiplication by `Λ` on the constant sheaf, for every ring `Λ`. -/
lemma derivedCoverAction_singleFunctor_map_comp {U' : C} {V' : D} (ε' : V' ≅ P.obj U') (g : U ⟶ U')
    (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V') (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n ((singleFunctor D 0).map (ε.hom ≫ P.map g ≫ ε'.inv) ≫ x) =
      (singleFunctor D 0).map (ε.hom ≫ P.map g ≫ ε'.inv) ≫ P.derivedCoverAction ε' A c M n x :=
  P.derivedCoverMap_singleFunctor_map_comp ε P ε A c ε' ε' g M x

/-- The action is linear over every ring of scalars for which `A` is linear. -/
@[simp]
lemma derivedCoverAction_smul {R : Type*} [Ring R] [CategoryTheory.Linear R D] [A.Linear R]
    (M : DerivedCategory C) {n : ℤ} (r : R)
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    P.derivedCoverAction ε A c M n (r • x) = r • P.derivedCoverAction ε A c M n x :=
  P.derivedCoverMap_smul ε P ε A c M r x

section Intertwine

variable {D' : Type*} [Category* D'] [Abelian D'] [HasDerivedCategory.{w₃} D']
  (Q : C ⥤ D') [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  {V' : D'} (εQ : V' ≅ Q.obj U)
  (Hf : D ⥤ D') [Hf.Additive] [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf]
  (e : P ⋙ Hf ≅ Q)
  (A' : D' ⥤ D') [A'.Additive] [PreservesFiniteLimits A'] [PreservesFiniteColimits A']
  (c' : Q ⋙ A' ≅ Q)

/-- **Morphisms of covers intertwine the actions.** Let `(A, c)` and `(A', c')` be endomorphisms
of the covers `P` and `Q`, and `φ : A ⋙ Hf ≅ Hf ⋙ A'` a comparison, the inverse image of
`h ∘ a' = a ∘ h`, compatible with `c`, `c'` and `e` (`hφ`). Then `a'^♮ ∘ h^♯ = h^♯ ∘ a^♮` on
`Hⁿ(Y, P' M) →+ Hⁿ(Y', Q' M)`. -/
lemma derivedCoverAction_derivedCoverMap (φ : A ⋙ Hf ≅ Hf ⋙ A')
    (hφ : ∀ F, Hf.map (c.hom.app F) ≫ e.hom.app F =
      φ.hom.app (P.obj F) ≫ A'.map (e.hom.app F) ≫ c'.hom.app F)
    (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) n) :
    Q.derivedCoverAction εQ A' c' M n (P.derivedCoverMap ε Q εQ Hf e M n x) =
      P.derivedCoverMap ε Q εQ Hf e M n (P.derivedCoverAction ε A c M n x) := by
  have he : (associator P A Hf).symm ≪≫ isoWhiskerRight c Hf ≪≫ e =
      isoWhiskerLeft P φ ≪≫ (associator P Hf A').symm ≪≫ isoWhiskerRight e A' ≪≫ c' := by
    ext F
    simpa using hφ F
  rw [derivedCoverAction_eq_derivedCoverMap, derivedCoverAction_eq_derivedCoverMap,
    ← derivedCoverMap_comp_apply, ← derivedCoverMap_comp_apply, he, derivedCoverMap_congr]

end Intertwine

end Action

section CompLeft

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {C' : Type*} [Category* C'] [Abelian C'] [HasDerivedCategory.{w₂} C']
  {D' : Type*} [Category* D'] [Abelian D'] [HasDerivedCategory.{w₃} D']
  (G : C ⥤ C') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (K : C' ⥤ D') [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  {U : C} {U' : C'} {V' : D'} (εG : U' ≅ G.obj U) (εK : V' ≅ K.obj U')
  (A' : D' ⥤ D') [A'.Additive] [PreservesFiniteLimits A'] [PreservesFiniteColimits A']
  (c' : K ⋙ A' ≅ K)

/-- **The action on a composite cover.** For exact functors `G : C ⥤ C'` and `K : C' ⥤ D'`,
the action of an endomorphism `(A', c')` of the cover `K` on `Hⁿ(Y', K' (G' M))` corresponds,
under the identification `(G ⋙ K)' M ≅ K' (G' M)` of `mapDerivedCategoryCompIso`, to its action
on `Hⁿ(Y', (G ⋙ K)' M)` as an endomorphism of the cover `G ⋙ K`, with comparison
`(G ⋙ K) ⋙ A' ≅ G ⋙ K` induced by `c'`. -/
lemma derivedCoverAction_comp_mapDerivedCategoryCompIso_inv (M : DerivedCategory C) {n : ℤ}
    (x : ShiftedHom ((singleFunctor D' 0).obj V') ((G ⋙ K).mapDerivedCategory.obj M) n) :
    K.derivedCoverAction εK A' c' (G.mapDerivedCategory.obj M) n
        (x ≫ ((mapDerivedCategoryCompIso G K).inv.app M)⟦n⟧') =
      (G ⋙ K).derivedCoverAction (εK ≪≫ K.mapIso εG) A'
          (associator G K A' ≪≫ isoWhiskerLeft G c') M n x ≫
        ((mapDerivedCategoryCompIso G K).inv.app M)⟦n⟧' :=
  G.derivedCoverMap_comp_mapDerivedCategoryCompIso_inv K K εG εK εK A' c' M x

end CompLeft

end CategoryTheory.Functor
