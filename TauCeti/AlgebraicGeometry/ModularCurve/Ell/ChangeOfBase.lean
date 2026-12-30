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
* `TauCeti.AlgebraicGeometry.EllObj.pullbackHomEquiv`: the universal property of the base change.
* `TauCeti.AlgebraicGeometry.EllObj.mapPullbackAdj`: base change along `p`, as the functor
  `EllObj.pullbackFunctor p`, is right adjoint to `EllObj.map p`.
* `TauCeti.AlgebraicGeometry.EllObj.homOfMap`: arrows of `Ell/B` over `B'` are arrows of `Ell/B'`.
* `TauCeti.AlgebraicGeometry.EllObj.fullyFaithfulMap`: `EllObj.map p` is fully faithful when `p` is
  a monomorphism.
* `TauCeti.AlgebraicGeometry.EllObj.mapCompIso`: `EllObj.map` along a composite of two morphisms
  is the composite of the two functors.
* `TauCeti.AlgebraicGeometry.EllObj.baseChangeFunctorCompMapIso`: `EllObj.map p` commutes with base
  change along `S`-schemes.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.isPullback_pullbackHom_base`: the base of the base change is the
  fibre product `S ×_B B'`, through the projection.
* `TauCeti.AlgebraicGeometry.EllObj.essImage_map_iff`: an object `(E/S)` of `Ell/B` lies in the
  essential image of `EllObj.map p` exactly when `S ⟶ B` factors through `p`.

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

/-- Change of the base scheme along the identity does not change an object. -/
theorem map_id_obj (X : EllObj B) : (map (𝟙 B)).obj X = X :=
  congrArg (fun s ↦ (⟨X.base, s, X.curve⟩ : EllObj B)) (Category.comp_id X.structureMap)

/-- Change of the base scheme along a composite `q ≫ p` is change along `q` and then along `p`. -/
theorem map_comp_obj {B'' : Scheme.{u}} (q : B'' ⟶ B') (p : B' ⟶ B) (X : EllObj B'') :
    (map (q ≫ p)).obj X = (map p).obj ((map q).obj X) :=
  congrArg (fun s ↦ (⟨X.base, s, X.curve⟩ : EllObj B)) (Category.assoc X.structureMap q p).symm

variable (p : B' ⟶ B)

/-- Change of the base scheme is faithful, since it does not change the morphisms of total
spaces. -/
instance faithful_map : (map p).Faithful where
  map_injective {X Y f g} h := by
    have h' := congrArg Hom.total h
    rw [map_map_total, map_map_total] at h'
    -- `h'` is typed with the curves of the images under `map p`, which are those of `X` and `Y`
    exact hom_ext h'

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

/-- On bases, the projection `X.pullbackHom p` exhibits the base of `X.pullback p` as the fibre
product `S ×_B B'`. -/
theorem isPullback_pullbackHom_base (X : EllObj B) :
    IsPullback (X.pullbackHom p).base (X.pullback p).structureMap X.structureMap p := by
  rw [pullbackHom_base]
  -- `(X.pullback p).base` is the fibre product, by `pullback_base`
  exact .of_hasPullback X.structureMap p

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

/-- The projection of the base change along an open immersion `p` is an open immersion on bases. -/
instance isOpenImmersion_pullbackHom_base [IsOpenImmersion p] (X : EllObj B) :
    IsOpenImmersion (X.pullbackHom p).base := by
  rw [pullbackHom_base]
  -- the base of `(map p).obj (X.pullback p)` is the fibre product, by `map_obj_base` and
  -- `pullback_base`
  exact inferInstanceAs (IsOpenImmersion (pullback.fst X.structureMap p))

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

/-- The arrow to the base change of `Y` induced by an arrow `f` to `Y`. -/
private noncomputable def pullbackLift {X : EllObj B'} {Y : EllObj B} (f : (map p).obj X ⟶ Y) :
    X ⟶ Y.pullback p :=
  -- `Y.pullback p` lies over `B'` through the second projection of the fibre product, by
  -- `pullback_base` and `pullback_structureMap`, and `(map p).obj X` has base `X.base`, by
  -- `map_obj_base`
  homOfMap (Hom.lift (Y.pullbackHom p) f
      (pullback.lift (W := X.base) f.base X.structureMap f.base_structureMap)
      ((congrArg _ (pullbackHom_base p Y)).trans (pullback.lift_fst _ _ _)))
    ((congrArg (· ≫ pullback.snd Y.structureMap p) (Hom.lift_base _ _ _ _)).trans
      (pullback.lift_snd _ _ _))

private theorem map_pullbackLift_comp {X : EllObj B'} {Y : EllObj B} (f : (map p).obj X ⟶ Y) :
    (map p).map (pullbackLift p f) ≫ Y.pullbackHom p = f :=
  -- `(map p).map (pullbackLift p f)` is the cartesian factorisation itself, by `map_map_homOfMap`,
  -- which does not rewrite here because `pullbackLift` is typed with `X.base` for
  -- `((map p).obj X).base`
  Hom.lift_comp _ _ _ _

private theorem map_comp_pullbackHom_injective (X : EllObj B') (Y : EllObj B) :
    Function.Injective fun k : X ⟶ Y.pullback p ↦ (map p).map k ≫ Y.pullbackHom p := by
  intro k k' h
  have hb : k.base ≫ pullback.fst Y.structureMap p = k'.base ≫ pullback.fst Y.structureMap p := by
    have h' := congrArg Hom.base h
    simp only [comp_base, map_map_base, pullbackHom_base] at h'
    -- `h'` is typed with the base of `(map p).obj X`, which is that of `X` by definition
    exact h'
  have hb' : k.base = k'.base :=
    -- `(Y.pullback p).structureMap` is the second projection, by `pullback_structureMap`
    pullback.hom_ext hb (k.base_structureMap.trans k'.base_structureMap.symm)
  exact (map p).map_injective (hom_ext_of_comp (Y.pullbackHom p) h hb')

/-- **The universal property of the base change.** For an elliptic curve `X` over a `B'`-scheme and
an object `Y` of `Ell/B`, composing with the projection `Y.pullbackHom p` identifies the arrows of
`Ell/B'` from `X` to the base change of `Y` with the arrows of `Ell/B` from `X` to `Y`. -/
noncomputable def pullbackHomEquiv (X : EllObj B') (Y : EllObj B) :
    (X ⟶ Y.pullback p) ≃ ((map p).obj X ⟶ Y) where
  toFun k := (map p).map k ≫ Y.pullbackHom p
  invFun := pullbackLift p
  left_inv _ := map_comp_pullbackHom_injective p X Y (map_pullbackLift_comp p _)
  right_inv := map_pullbackLift_comp p

/-- The bijection `pullbackHomEquiv` composes an arrow to the base change with the projection. -/
@[simp]
theorem pullbackHomEquiv_apply {X : EllObj B'} {Y : EllObj B} (k : X ⟶ Y.pullback p) :
    pullbackHomEquiv p X Y k = (map p).map k ≫ Y.pullbackHom p :=
  (rfl)

/-- The arrow to the base change of `Y` corresponding to an arrow `f` to `Y` has composite `f` with
the projection. -/
@[reassoc (attr := simp)]
theorem map_pullbackHomEquiv_symm_comp_pullbackHom {X : EllObj B'} {Y : EllObj B}
    (f : (map p).obj X ⟶ Y) :
    (map p).map ((pullbackHomEquiv p X Y).symm f) ≫ Y.pullbackHom p = f :=
  (pullbackHomEquiv p X Y).apply_symm_apply f

/-- The arrow to the base change of `Y` corresponding to an arrow `f` to `Y` is given on bases by
the morphism of bases of `f` and the structure morphism of `X`. -/
@[simp]
theorem pullbackHomEquiv_symm_base {X : EllObj B'} {Y : EllObj B} (f : (map p).obj X ⟶ Y) :
    ((pullbackHomEquiv p X Y).symm f).base =
      pullback.lift (W := X.base) f.base X.structureMap f.base_structureMap :=
  -- the inverse of `pullbackHomEquiv` is a cartesian factorisation, by definition
  (homOfMap_base _ _).trans (Hom.lift_base _ _ _ _)

/-- **Base change along `p : B' ⟶ B`** as a functor `Ell/B ⥤ Ell/B'`, sending `Y` to
`Y.pullback p`. An arrow `f : Y ⟶ Y'` is sent to the arrow over `f` between the base changes
(`map_pullbackFunctor_map_comp_pullbackHom`). -/
@[expose, simps! obj]
noncomputable def pullbackFunctor : EllObj B ⥤ EllObj B' :=
  Adjunction.rightAdjointOfEquiv (F := map p) (G_obj := fun Y ↦ Y.pullback p)
    (fun X Y ↦ (pullbackHomEquiv p X Y).symm) fun X' X Y f g ↦
      (Equiv.symm_apply_eq _).mpr (by simp)

/-- The base change of an arrow `f` commutes with the projections. -/
@[simp, reassoc]
theorem map_pullbackFunctor_map_comp_pullbackHom {Y Y' : EllObj B} (f : Y ⟶ Y') :
    (map p).map ((pullbackFunctor p).map f) ≫ Y'.pullbackHom p = Y.pullbackHom p ≫ f := by
  simp [pullbackFunctor]

/-- On bases, the base change of an arrow `f` is the base change `S ×_B B' ⟶ S' ×_B B'` of the
morphism of bases of `f`. -/
@[simp]
theorem pullbackFunctor_map_base {Y Y' : EllObj B} (f : Y ⟶ Y') :
    ((pullbackFunctor p).map f).base =
      pullback.map Y.structureMap p Y'.structureMap p f.base (𝟙 B') (𝟙 B) (by simp) (by simp) := by
  -- `(pullbackFunctor p).obj Y` is `Y.pullback p` by `pullbackFunctor_obj`; its base is the fibre
  -- product and its structure morphism the second projection, by `pullback_base` and
  -- `pullback_structureMap`
  have h : ((pullbackFunctor p).map f).base ≫ pullback.fst Y'.structureMap p =
      pullback.fst Y.structureMap p ≫ f.base := by
    rw [← pullbackHom_base, ← pullbackHom_base]
    exact (comp_base _ _).symm.trans <|
      (congrArg Hom.base (map_pullbackFunctor_map_comp_pullbackHom p f)).trans (comp_base _ _)
  exact pullback.hom_ext (h.trans (pullback.lift_fst _ _ _).symm) <|
    ((pullbackFunctor p).map f).base_structureMap.trans <|
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm

/-- **Base change is right adjoint to change of the base scheme.** The bijections of the adjunction
are those of the universal property of the base change (`mapPullbackAdj_homEquiv`). -/
noncomputable def mapPullbackAdj : map p ⊣ pullbackFunctor p :=
  Adjunction.adjunctionOfEquivRight _ _

/-- The bijection of `mapPullbackAdj` is the inverse of `pullbackHomEquiv`. -/
@[simp]
theorem mapPullbackAdj_homEquiv (X : EllObj B') (Y : EllObj B) :
    (mapPullbackAdj p).homEquiv X Y = (pullbackHomEquiv p X Y).symm :=
  -- `adjunctionOfEquivRight` is an instance of `mkOfHomEquiv` by definition
  congrFun₂ (Adjunction.mkOfHomEquiv_homEquiv _) X Y

/-- The counit of `mapPullbackAdj` is the projection of the base change. -/
@[simp]
theorem mapPullbackAdj_counit_app (Y : EllObj B) :
    (mapPullbackAdj p).counit.app Y = Y.pullbackHom p := by
  rw [← Adjunction.homEquiv_symm_id, mapPullbackAdj_homEquiv]
  -- `(pullbackFunctor p).obj Y` is `Y.pullback p` by `pullbackFunctor_obj`
  exact (pullbackHomEquiv_apply p (𝟙 (Y.pullback p))).trans <| by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- The unit of `mapPullbackAdj` at `X` is the arrow to the base change of `X` which corresponds to
the identity of `X` in `Ell/B`. -/
@[simp]
theorem mapPullbackAdj_unit_app (X : EllObj B') :
    (mapPullbackAdj p).unit.app X = (pullbackHomEquiv p X ((map p).obj X)).symm (𝟙 _) :=
  ((mapPullbackAdj p).homEquiv_id X).symm.trans <|
    DFunLike.congr_fun (mapPullbackAdj_homEquiv p X _) _

/-- **`Ell/B'` is a full subcategory of `Ell/B` for a monomorphism `B' ⟶ B`**: every arrow of
`Ell/B` between elliptic curves over `B'`-schemes is compatible with the structure morphisms to
`B'`, since it is so after composing with `B' ⟶ B`. -/
def fullyFaithfulMap [Mono p] : (map p).FullyFaithful where
  -- the structure morphism of `(map p).obj Y` is `Y.structureMap ≫ p` by `map_obj_structureMap`
  preimage {X Y} k := homOfMap k <| (cancel_mono p).mp <|
    (Category.assoc _ _ _).trans k.base_structureMap
  map_preimage k := map_map_homOfMap k _

/-- Change of the base scheme along a monomorphism is full. -/
instance full_map [Mono p] : (map p).Full :=
  (fullyFaithfulMap p).full

/-- An elliptic curve over a `B`-scheme `S` comes from `Ell/B'` exactly when the structure
morphism `S ⟶ B` factors through `p : B' ⟶ B`. -/
theorem essImage_map_iff {X : EllObj B} :
    (map p).essImage X ↔ ∃ s : X.base ⟶ B', s ≫ p = X.structureMap := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    -- the structure morphism of `(map p).obj Y` is `Y.structureMap ≫ p` by `map_obj_structureMap`
    exact ⟨e.inv.base ≫ Y.structureMap, (Category.assoc _ _ _).trans e.inv.base_structureMap⟩
  · rintro ⟨s, hs⟩
    -- `EllObj.map p` sends `(E/S)`, over `B'` through `s`, to `(E/S)` over `B` through `s ≫ p`, by
    -- definition
    exact ⟨⟨X.base, s, X.curve⟩, ⟨eqToIso (congrArg (EllObj.mk X.base · X.curve) hs)⟩⟩

/-- The arrow of `Ell/B` given by the identities of a scheme `S` and of an elliptic curve over `S`,
between two equal structure morphisms `S ⟶ B`. -/
private def homOfStructureMapEq {S : Scheme.{u}} (E : EllipticCurveGeom S) {s s' : S ⟶ B}
    (h : s = s') : (⟨S, s, E⟩ : EllObj B) ⟶ ⟨S, s', E⟩ where
  base := 𝟙 S
  base_structureMap := (Category.id_comp s').trans h.symm
  total := 𝟙 E.carrier
  isPullback := .of_horiz_isIso ⟨by simp⟩
  zero_total := by simp

/-- Change of the base scheme along `q : B'' ⟶ B'` and then along `p : B' ⟶ B` is change along their
composite `r`. The components are the identities on bases and on total spaces. -/
def mapCompIso {B'' : Scheme.{u}} {q : B'' ⟶ B'} {p : B' ⟶ B} {r : B'' ⟶ B} (h : q ≫ p = r) :
    map q ⋙ map p ≅ map r :=
  NatIso.ofComponents
    (fun X ↦
      { hom := homOfStructureMapEq X.curve ((Category.assoc _ q p).trans (congrArg _ h))
        inv := homOfStructureMapEq X.curve ((Category.assoc _ q p).trans (congrArg _ h)).symm
        hom_inv_id := hom_ext (Category.comp_id _)
        inv_hom_id := hom_ext (Category.comp_id _) })
    fun _ ↦ hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)

section MapCompIso

variable {B'' : Scheme.{u}} {q : B'' ⟶ B'} {p : B' ⟶ B} {r : B'' ⟶ B} (h : q ≫ p = r)
  (X : EllObj B'')

/-- The components of `mapCompIso` are the identity on bases. -/
@[simp]
theorem mapCompIso_hom_app_base : ((mapCompIso h).hom.app X).base = 𝟙 X.base :=
  (rfl)

/-- The components of `mapCompIso` are the identity on total spaces. -/
@[simp]
theorem mapCompIso_hom_app_total : ((mapCompIso h).hom.app X).total = 𝟙 X.curve.carrier :=
  (rfl)

/-- The components of the inverse of `mapCompIso` are the identity on bases. -/
@[simp]
theorem mapCompIso_inv_app_base : ((mapCompIso h).inv.app X).base = 𝟙 X.base :=
  (rfl)

/-- The components of the inverse of `mapCompIso` are the identity on total spaces. -/
@[simp]
theorem mapCompIso_inv_app_total : ((mapCompIso h).inv.app X).total = 𝟙 X.curve.carrier :=
  (rfl)

end MapCompIso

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

/-- The components of `baseChangeFunctorCompMapIso` lie over the arrows to `X`. -/
@[reassoc (attr := simp)]
theorem baseChangeFunctorCompMapIso_hom_app_comp_baseChangeFunctorHom (X : EllObj B')
    (T : Over X.base) :
    (X.baseChangeFunctorCompMapIso p).hom.app T ≫ ((map p).obj X).baseChangeFunctorHom T =
      (map p).map (X.baseChangeFunctorHom T) :=
  -- `(map p).obj X` and `X` have the same curve, by `map_obj_curve`
  hom_ext <| (Category.id_comp _).trans <|
    (baseChangeFunctorHom_total (X := (map p).obj X) T).trans (baseChangeFunctorHom_total T).symm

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
