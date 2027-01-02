/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Total

/-!
# Relative differentials in the total category of modules

A commutative square of schemes with sides `g' : X' ⟶ X`, `f' : X' ⟶ Y'`, `f : X ⟶ Y` and
`g : Y' ⟶ Y` gives the canonical morphism `g'^* Ω_{X/Y} ⟶ Ω_{X'/Y'}`, which we regard as a morphism
`(X, Ω_{X/Y}) ⟶ (X', Ω_{X'/Y'})` of the total category of modules
(`AlgebraicGeometry.Scheme.Modules.TotalCategory`). There, compatibility with composition of squares
is an equality of composites, without the coherence isomorphisms of pullbacks.

## Main declarations

* `CategoryTheory.CommSq.totalRelativeDifferentials`: the morphism of the total category given by a
  commutative square. It depends only on the upper side of the square
  (`CategoryTheory.CommSq.totalRelativeDifferentials_congr`) and is compatible with composition of
  squares (`CategoryTheory.CommSq.totalRelativeDifferentials_comp`).
* `CategoryTheory.IsPullback.totalRelativeDifferentials_cancel`: for a cartesian square, this
  morphism can be cancelled on the left of two composites with the same underlying morphism of
  schemes.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace CategoryTheory.CommSq

variable {X Y X' Y' X'' Y'' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''}

/-- The morphism `(X, Ω_{X/Y}) ⟶ (X', Ω_{X'/Y'})` of the total category of modules given by a
commutative square from `X' ⟶ Y'` to `X ⟶ Y`. -/
def totalRelativeDifferentials {g' : X' ⟶ X} {g : Y' ⟶ Y} (sq : CommSq g' f' f g) :
    Modules.totalObj X f.relativeDifferentials ⟶ Modules.totalObj X' f'.relativeDifferentials :=
  Modules.totalHom g' sq.relativeDifferentialsPullbackHom

/-- The defining formula of `CommSq.totalRelativeDifferentials`. -/
lemma totalRelativeDifferentials_def {g' : X' ⟶ X} {g : Y' ⟶ Y} (sq : CommSq g' f' f g) :
    sq.totalRelativeDifferentials = Modules.totalHom g' sq.relativeDifferentialsPullbackHom :=
  (rfl)

/-- The morphism of schemes underlying `CommSq.totalRelativeDifferentials` is the upper side. -/
@[simp]
lemma totalRelativeDifferentials_base {g' : X' ⟶ X} {g : Y' ⟶ Y} (sq : CommSq g' f' f g) :
    sq.totalRelativeDifferentials.base = g'.op := by
  rw [totalRelativeDifferentials_def, Modules.totalHom_base]

/-- `CommSq.totalRelativeDifferentials` depends only on the upper side of the square. -/
lemma totalRelativeDifferentials_congr {g₁' g₂' : X' ⟶ X} {g₁ g₂ : Y' ⟶ Y}
    (sq₁ : CommSq g₁' f' f g₁) (sq₂ : CommSq g₂' f' f g₂) (h : g₁' = g₂') :
    sq₁.totalRelativeDifferentials = sq₂.totalRelativeDifferentials := by
  rw [totalRelativeDifferentials_def, totalRelativeDifferentials_def,
    ← sq₁.relativeDifferentialsPullbackHom_congr sq₂ h, Modules.totalHom_congr]

/-- A square whose upper side is an identity gives the identity of `(X, Ω_{X/Y})`. -/
lemma totalRelativeDifferentials_eq_id {g' : X ⟶ X} {g : Y ⟶ Y} (sq : CommSq g' f f g)
    (h : g' = 𝟙 X) : sq.totalRelativeDifferentials = 𝟙 _ := by
  subst h
  rw [totalRelativeDifferentials_def, relativeDifferentialsPullbackHom_id, Modules.totalHom_id]

/-- `CommSq.totalRelativeDifferentials` is compatible with composition of squares. -/
@[reassoc]
lemma totalRelativeDifferentials_comp {g' : X' ⟶ X} {g : Y' ⟶ Y} {h' : X'' ⟶ X'} {h : Y'' ⟶ Y'}
    (sq₂ : CommSq g' f' f g) (sq₁ : CommSq h' f'' f' h) :
    sq₂.totalRelativeDifferentials ≫ sq₁.totalRelativeDifferentials =
      (sq₁.horiz_comp sq₂).totalRelativeDifferentials := by
  simp only [totalRelativeDifferentials_def, Modules.totalHom_comp_totalHom]
  exact congrArg _ (relativeDifferentialsPullbackHom_comp sq₁ sq₂).symm

end CategoryTheory.CommSq

/-- For a cartesian square, `CommSq.totalRelativeDifferentials` can be cancelled on the left of two
composites with the same underlying morphism of schemes. -/
lemma CategoryTheory.IsPullback.totalRelativeDifferentials_cancel {X Y X' Y' Z : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} {g : Y' ⟶ Y} (H : IsPullback g' f' f g)
    {K : Z.Modules} {a b : Modules.totalObj X' f'.relativeDifferentials ⟶ Modules.totalObj Z K}
    (hbase : a.base = b.base)
    (h : H.toCommSq.totalRelativeDifferentials ≫ a = H.toCommSq.totalRelativeDifferentials ≫ b) :
    a = b :=
  have := H.isIso_relativeDifferentialsPullbackHom
  Modules.totalHom_comp_cancel H.toCommSq.relativeDifferentialsPullbackHom hbase h
