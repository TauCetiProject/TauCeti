/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Ell

/-!
# Change of the base scheme of `Ell/B`

A morphism of schemes `p : B' ⟶ B` relates the categories `Ell/B'` and `Ell/B` of elliptic curves
over schemes over `B'` and over `B`. Composing structure morphisms with `p` is a functor
`Ell/B' ⥤ Ell/B` (`EllObj.map`), and every object `(E/S)` of `Ell/B` has a base change
`(E ×_B B' / S ×_B B')` in `Ell/B'` (`EllObj.pullback`), which comes with an arrow to `(E/S)` in
`Ell/B` over the projection `S ×_B B' ⟶ S` (`EllObj.pullbackHom`). This projection is a base change
of `p`, so it is surjective, flat or quasi-compact when `p` is.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllObj.map p`: the functor `Ell/B' ⥤ Ell/B`.
* `TauCeti.AlgebraicGeometry.EllObj.pullback p X`: the base change of an object of `Ell/B`.
* `TauCeti.AlgebraicGeometry.EllObj.pullbackHom p X`: its projection onto `X`.
* `TauCeti.AlgebraicGeometry.EllObj.homOfMap`: arrows of `Ell/B` over `B'` are arrows of `Ell/B'`.
* `TauCeti.AlgebraicGeometry.EllObj.baseChangeFunctorCompMapIso`: `EllObj.map p` commutes with base
  change along `S`-schemes.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §4.13: moduli problems and
  extension of scalars.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {B B' : Scheme.{u}}

namespace EllObj

/-- **Change of the base scheme**: along `p : B' ⟶ B`, an elliptic curve over a `B'`-scheme `S` is
regarded as an elliptic curve over the `B`-scheme `S ⟶ B' ⟶ B`. The arrows are unchanged. -/
@[expose, simps obj_base obj_structureMap obj_curve map_base map_total]
def map (p : B' ⟶ B) : EllObj B' ⥤ EllObj B where
  obj X := ⟨X.base, X.structureMap ≫ p, X.curve⟩
  map f :=
    { base := f.base
      base_structureMap := by simp
      total := f.total
      isPullback := f.isPullback
      zero_total := f.zero_total }

variable (p : B' ⟶ B)

/-- The base change of an object `(E/S)` of `Ell/B` along `p : B' ⟶ B`: the pull-back of `E` to
`S ×_B B'`, as an object of `Ell/B'`. -/
@[expose, simps]
noncomputable def pullback (X : EllObj B) : EllObj B' where
  base := Limits.pullback X.structureMap p
  structureMap := pullback.snd X.structureMap p
  curve := X.curve.baseChange (pullback.fst X.structureMap p)

/-- The projection of the base change `(E ×_B B' / S ×_B B')` onto `(E/S)`, an arrow of `Ell/B` over
the first projection `S ×_B B' ⟶ S`. -/
noncomputable def pullbackHom (X : EllObj B) : (map p).obj (X.pullback p) ⟶ X :=
  X.baseChangeHom (T := Over.mk (pullback.snd X.structureMap p ≫ p))
    (Over.homMk (pullback.fst X.structureMap p) pullback.condition)

/-- The projection `X.pullbackHom p` lies over the first projection `S ×_B B' ⟶ S`. -/
@[simp]
theorem pullbackHom_base (X : EllObj B) :
    (X.pullbackHom p).base = pullback.fst X.structureMap p :=
  baseChangeHom_base X _

/-- On total spaces, the projection `X.pullbackHom p` is the first projection of the fibre
product `E ×_S (S ×_B B')`. -/
@[simp]
theorem pullbackHom_total (X : EllObj B) :
    (X.pullbackHom p).total =
      (X.curve.baseChangeIso (pullback.fst X.structureMap p)).hom ≫ pullback.fst _ _ :=
  baseChangeHom_total X _

/-- The projection of the base change along a surjective `p` is surjective on bases. -/
instance surjective_pullbackHom_base [Surjective p] (X : EllObj B) :
    Surjective (X.pullbackHom p).base := by
  rw [pullbackHom_base]
  exact inferInstanceAs (Surjective (pullback.fst X.structureMap p))

/-- The projection of the base change along a flat `p` is flat on bases. -/
instance flat_pullbackHom_base [Flat p] (X : EllObj B) : Flat (X.pullbackHom p).base := by
  rw [pullbackHom_base]
  exact inferInstanceAs (Flat (pullback.fst X.structureMap p))

/-- The projection of the base change along a quasi-compact `p` is quasi-compact on bases. -/
instance quasiCompact_pullbackHom_base [QuasiCompact p] (X : EllObj B) :
    QuasiCompact (X.pullbackHom p).base := by
  rw [pullbackHom_base]
  exact inferInstanceAs (QuasiCompact (pullback.fst X.structureMap p))

variable {p} in
/-- An arrow of `Ell/B` between two objects of `Ell/B'` is an arrow of `Ell/B'` as soon as it is
compatible with the structure morphisms to `B'`. -/
def homOfMap {X Y : EllObj B'} (k : (map p).obj X ⟶ (map p).obj Y)
    (h : k.base ≫ Y.structureMap = X.structureMap) : X ⟶ Y where
  base := k.base
  base_structureMap := h
  total := k.total
  isPullback := k.isPullback
  zero_total := k.zero_total

variable {p} in
/-- The arrow `homOfMap k h` has the same morphism of bases as `k`. -/
@[simp]
theorem homOfMap_base {X Y : EllObj B'} (k : (map p).obj X ⟶ (map p).obj Y)
    (h : k.base ≫ Y.structureMap = X.structureMap) : (homOfMap k h).base = k.base :=
  (rfl)

variable {p} in
/-- The arrow `homOfMap k h` has the same morphism of total spaces as `k`. -/
@[simp]
theorem homOfMap_total {X Y : EllObj B'} (k : (map p).obj X ⟶ (map p).obj Y)
    (h : k.base ≫ Y.structureMap = X.structureMap) : (homOfMap k h).total = k.total :=
  (rfl)

variable {p} in
/-- Regarded as an arrow of `Ell/B` again, `homOfMap k h` is `k`. -/
@[simp]
theorem map_map_homOfMap {X Y : EllObj B'} (k : (map p).obj X ⟶ (map p).obj Y)
    (h : k.base ≫ Y.structureMap = X.structureMap) : (map p).map (homOfMap k h) = k :=
  (rfl)

/-- The arrow of `Ell/B` given by the identities of a scheme `S` and of an elliptic curve over `S`,
between two equal structure morphisms `S ⟶ B`. -/
private def homOfStructureMapEq {S : Scheme.{u}} (E : EllipticCurveGeom S) {s s' : S ⟶ B}
    (h : s = s') : (⟨S, s, E⟩ : EllObj B) ⟶ ⟨S, s', E⟩ where
  base := 𝟙 S
  base_structureMap := (Category.id_comp s').trans h.symm
  total := 𝟙 E.carrier
  isPullback := .of_horiz_isIso ⟨by simp⟩
  zero_total := by simp

/-- Base change of an elliptic curve along the `S`-schemes `T ⟶ S` commutes with the change of the
base scheme along `p : B' ⟶ B`. -/
noncomputable def baseChangeFunctorCompMapIso (X : EllObj B') :
    X.baseChangeFunctor ⋙ map p ≅ ((map p).obj X).baseChangeFunctor :=
  NatIso.ofComponents
    (fun T ↦
      { hom := homOfStructureMapEq (X.curve.baseChange T.hom)
          (Category.assoc T.hom X.structureMap p)
        inv := homOfStructureMapEq (X.curve.baseChange T.hom)
          (Category.assoc T.hom X.structureMap p).symm
        hom_inv_id := hom_ext (Category.comp_id _)
        inv_hom_id := hom_ext (Category.comp_id _) })
    fun _ ↦ hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The components of `baseChangeFunctorCompMapIso` are the identity on bases. -/
@[simp]
theorem baseChangeFunctorCompMapIso_hom_app_base (X : EllObj B') (T : Over X.base) :
    ((X.baseChangeFunctorCompMapIso p).hom.app T).base = 𝟙 T.left :=
  (rfl)

/-- The components of `baseChangeFunctorCompMapIso` are the identity on total spaces. -/
@[simp]
theorem baseChangeFunctorCompMapIso_hom_app_total (X : EllObj B') (T : Over X.base) :
    ((X.baseChangeFunctorCompMapIso p).hom.app T).total =
      𝟙 (X.curve.baseChange T.hom).carrier :=
  (rfl)

/-- The components of the inverse of `baseChangeFunctorCompMapIso` are the identity on bases. -/
@[simp]
theorem baseChangeFunctorCompMapIso_inv_app_base (X : EllObj B') (T : Over X.base) :
    ((X.baseChangeFunctorCompMapIso p).inv.app T).base = 𝟙 T.left :=
  (rfl)

/-- The components of the inverse of `baseChangeFunctorCompMapIso` are the identity on total
spaces. -/
@[simp]
theorem baseChangeFunctorCompMapIso_inv_app_total (X : EllObj B') (T : Over X.base) :
    ((X.baseChangeFunctorCompMapIso p).inv.app T).total =
      𝟙 (X.curve.baseChange T.hom).carrier :=
  (rfl)

end EllObj

end TauCeti.AlgebraicGeometry
