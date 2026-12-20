/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Data.NNRat.Defs
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.WangSequence

/-!
# Compatible systems of roots on algebras with a twisting action of `ℕ`

Let `R` be a commutative ring and `ω : ℚ≥0 → R` a monoid map from `(ℚ≥0, +)` to `(R, ·)`. A
*compatible system of roots* (a *root system*) in an `R`-algebra `A` is a monoid map
`w : (ℚ≥0, +) → (A, ·)`: the values `w (1 / n)` are compatible `n`-th roots of `w 1`. The functor
`CategoryTheory.TimesBNat.compatibleRoots ω` on `CommAlgCat R × Bℕ` sends `A` to its root
systems, an algebra map `f` acting by composition and the generator of `ℕ` multiplying a root
system by `ω`. In the motivating case `R = O_C`, and `ω` is the character `a ↦ (ε ^ a)♯` of a
compatible system `ε` of roots of unity in the tilt.

When `ω 1 = 1`, the twist does not change the value at `1`. For a functor `ψ` from a category `C`
to `R`-algebras and a point `y ∈ ψ(A)`, the *root systems of* `y`
(`CategoryTheory.TimesBNat.compatibleRootsAt`) are then the functor on `C × Bℕ` sending `B` to
the pairs of a root system `w` in `ψ(B)` and a map `f : A ⟶ B` with `w 1 = ψ(f)(y)`. It maps to
the functor `Hom(A, -)` (`CategoryTheory.TimesBNat.compatibleRootsAtProj`), and the generator of
`ℕ` multiplies `w` by `ω` (`CategoryTheory.TimesBNat.compatibleRootsAt_actionOne_app_fst`).
These are the objects of the statement that, for a unit `y` of the ring of a `p`-adic test, the
root systems of `y` form a line over `Hom(A, -)`.

## Main definitions

* `CategoryTheory.TimesBNat.compatibleRoots`: the functor of root systems twisted by `ω`.
* `CategoryTheory.TimesBNat.compatibleRootsAt`: the root systems of a point `y ∈ ψ(A)`.
* `CategoryTheory.TimesBNat.compatibleRootsAtProj`: their projection to `Hom(A, -)`.

## References

* G. Faltings, *p-adic Hodge theory*, J. Amer. Math. Soc. 1 (1988); P. Scholze, *p-adic Hodge
  theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), Lemma 4.5: the perfectoid toric
  tower of compatible roots of a unit.
* `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/PadicComparison/ToricTower.lean`
  (`New.Variety.compatibleRoots`, `New.Variety.compatibleRoots.atOne`,
  `New.Variety.compatibleRootsAt`); Apache 2.0, Copyright 2026 Anthropic, PBC. There the base is
  `O_C` and the twist is the character of `ε`; here the base is any commutative ring and the twist
  any monoid map `ω`.
-/

public section

universe u

open CategoryTheory

namespace CategoryTheory.TimesBNat

variable {R : Type u} [CommRing R] (ω : Multiplicative ℚ≥0 →* R)

/-- The functor on `CommAlgCat R × Bℕ` sending an `R`-algebra `A` to its root systems, the monoid
maps `(ℚ≥0, +) → (A, ·)`. A morphism `(f, k)` sends `w` to `ω ^ k * (f ∘ w)`, with `ω` read in the
target. -/
@[expose]
def compatibleRoots : TimesBNat (CommAlgCat.{u} R) ⥤ Type u where
  obj A := Multiplicative ℚ≥0 →* A.1
  map {_ B} f := ↾fun w ↦
    (algebraMap R B.1 : R →* B.1).comp ω ^ Multiplicative.toAdd f.2 * f.1.hom.toMonoidHom.comp w
  map_id A := by
    ext w a
    simp [SingleObj.id_as_one]
  map_comp {_ _ D} f g := by
    ext w a
    -- Composition in `Bℕ` adds the exponents of `ω`, and `g` fixes `ω`.
    simp only [prod_comp, SingleObj.comp_as_mul, CommAlgCat.hom_comp, AlgHom.toRingHom_eq_coe,
      RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom, TypeCat.hom_ofHom,
      TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, MonoidHom.toAdditiveRight_apply_apply,
      MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
      Function.comp_apply, AlgHom.coe_comp, ofMul_mul, ofMul_pow, toMul_add, toMul_nsmul,
      toMul_ofMul, comp_apply, map_mul, map_pow, AlgHom.commutes]
    rw [toAdd_mul, pow_add]
    ring

@[simp]
theorem compatibleRoots_map_apply {A B : TimesBNat (CommAlgCat.{u} R)} (f : A ⟶ B)
    (w : Multiplicative ℚ≥0 →* A.1) (a : Multiplicative ℚ≥0) :
    DFunLike.coe (F := Multiplicative ℚ≥0 →* B.1) ((compatibleRoots ω).map f w) a =
      algebraMap R B.1 (ω a) ^ Multiplicative.toAdd f.2 * f.1 (w a) := by
  -- `map f` is multiplication of `f ∘ w` by a power of the twist, by definition.
  change ((algebraMap R B.1 : R →* B.1).comp ω ^ Multiplicative.toAdd f.2 * -- definition
    f.1.hom.toMonoidHom.comp w) a = _
  simp

/-- If `ω 1 = 1`, the twist does not change the value of a root system at `1`. -/
theorem compatibleRoots_map_apply_ofAdd_one (hω : ω (Multiplicative.ofAdd 1) = 1)
    {A B : TimesBNat (CommAlgCat.{u} R)} (f : A ⟶ B) (w : Multiplicative ℚ≥0 →* A.1) :
    DFunLike.coe (F := Multiplicative ℚ≥0 →* B.1) ((compatibleRoots ω).map f w)
      (Multiplicative.ofAdd 1) =
      f.1 (w (Multiplicative.ofAdd 1)) := by
  simp [hω]

variable {C : Type*} [Category.{u} C] (ψ : C ⥤ CommAlgCat.{u} R)
  (hω : ω (Multiplicative.ofAdd 1) = 1) {A : C} (y : ψ.obj A)

/-- The root systems of a point `y ∈ ψ(A)`: the functor on `C × Bℕ` sending `B` to the pairs of
a root system `w` in `ψ(B)` and a map `f : A ⟶ B` with `w 1 = ψ(f)(y)`. A morphism `(g, k)` sends
`(w, f)` to `(ω ^ k * (ψ(g) ∘ w), f ≫ g)`. -/
@[expose]
def compatibleRootsAt : TimesBNat C ⥤ Type u where
  obj B := { p : (Multiplicative ℚ≥0 →* ψ.obj B.1) × (A ⟶ B.1) //
    p.fst (Multiplicative.ofAdd 1) = ψ.map p.snd y }
  map {B B'} g := ↾fun p ↦
    ⟨((compatibleRoots ω).map ((ψ.prod (𝟭 _)).map g) p.val.fst, p.val.snd ≫ g.1), by
      rw [compatibleRoots_map_apply_ofAdd_one ω hω, p.property, ψ.map_comp]
      rfl⟩
  map_id B := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext <| Prod.ext
    (by
      -- The first component is the composite functor applied to `𝟙 B`.
      change (ψ.prod (𝟭 _) ⋙ compatibleRoots ω).map (𝟙 B) p.val.fst = p.val.fst -- composite
      rw [Functor.map_id]
      -- The identity of a type is the identity function.
      rfl)
    (Category.comp_id _)
  map_comp g g' := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext <| Prod.ext
    (by
      -- The first component is the composite functor applied to `g ≫ g'`.
      change (ψ.prod (𝟭 _) ⋙ compatibleRoots ω).map (g ≫ g') p.val.fst = -- composite
        (ψ.prod (𝟭 _) ⋙ compatibleRoots ω).map g'
          ((ψ.prod (𝟭 _) ⋙ compatibleRoots ω).map g p.val.fst)
      rw [Functor.map_comp]
      -- Composition of maps of types is composition of functions.
      rfl)
    (Category.assoc _ _ _).symm

@[simp]
theorem compatibleRootsAt_map_fst {B B' : TimesBNat C} (g : B ⟶ B')
    (p : (compatibleRootsAt ω ψ hω y).obj B) :
    ((compatibleRootsAt ω ψ hω y).map g p).val.fst =
      (algebraMap R (ψ.obj B'.1) : R →* ψ.obj B'.1).comp ω ^ Multiplicative.toAdd g.2 *
        (ψ.map g.1).hom.toMonoidHom.comp p.val.fst :=
  -- The root system part of `map g` is `compatibleRoots.map` by definition.
  rfl

@[simp]
theorem compatibleRootsAt_map_snd {B B' : TimesBNat C} (g : B ⟶ B')
    (p : (compatibleRootsAt ω ψ hω y).obj B) :
    ((compatibleRootsAt ω ψ hω y).map g p).val.snd = p.val.snd ≫ g.1 :=
  -- The map part of `map g` is composition with `g` by definition.
  rfl

/-- The generator of `ℕ` multiplies the root system of a point of `compatibleRootsAt` by `ω`. -/
theorem compatibleRootsAt_actionOne_app_fst (c : C) (p : (compatibleRootsAt ω ψ hω y).obj (c, _)) :
    ((actionOne (compatibleRootsAt ω ψ hω y)).app c p).val.fst =
      (algebraMap R (ψ.obj c) : R →* ψ.obj c).comp ω * p.val.fst := by
  ext a
  simp [shiftHom_fst, shiftHom_snd]

/-- The generator of `ℕ` does not change the map `A ⟶ B` of a point of `compatibleRootsAt`. -/
theorem compatibleRootsAt_actionOne_app_snd (c : C) (p : (compatibleRootsAt ω ψ hω y).obj (c, _)) :
    ((actionOne (compatibleRootsAt ω ψ hω y)).app c p).val.snd = p.val.snd := by
  simp [shiftHom_fst]

/-- The projection `(w, f) ↦ f` from the root systems of `y ∈ ψ(A)` to `Hom(A, -)`. -/
@[expose]
def compatibleRootsAtProj : compatibleRootsAt ω ψ hω y ⟶ proj C ⋙ coyoneda.obj (Opposite.op A) where
  app _ := ↾fun p ↦ p.val.snd

theorem compatibleRootsAtProj_app_apply (B : TimesBNat C) (p : (compatibleRootsAt ω ψ hω y).obj B) :
    (compatibleRootsAtProj ω ψ hω y).app B p = p.val.snd :=
  -- The projection forgets the root system by definition.
  rfl

end CategoryTheory.TimesBNat
