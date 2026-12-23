/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.BaseChange
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Ring
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing

/-!
# Geometric cohomology on test rings and its Galois action

For a ring `S` and a coefficient functor `Φ : TestRingCat ⥤ ModuleCat S` (for instance the
coefficient `ℤ_ℓ` on test rings), the cohomology of a functor on rings `Y` with coefficients in
`Φ` is the `S`-module `Extⁿ(ℤ[Y|_Test], Φ)`, contravariant in `Y`.

For a ring `R` and an `R`-algebra `Ω`, the *geometric points* of a scheme `X` over `Spec R` are the
points of the base change `X ×_R Ω`: pairs of a point `Spec B ⟶ X` and a ring map `Ω ⟶ B` that
induce the same map out of `R`. Their cohomology `Hⁿ(X_Ω, Φ)` is contravariant in `X`. A group `Γ`
acting on `Ω` by `R`-algebra automorphisms acts on it: `γ` pulls back along the map
`(x, φ) ↦ (x, φ ∘ γ)` of geometric points. This action commutes with pulling back along maps of
schemes over `Spec R`.

The coefficients of geometric cohomology live in a universe `max u w`, where `u` is the universe of
the rings. For `w = u + 1` the category `TestRingCat.{u}` is small relative to the coefficients, so
that the results of `TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete`, which need
coproducts indexed by the test rings, apply.

## Main definitions

* `TauCeti.TestRingCat.moduleCohomology Φ Y n`: the `S`-module `Hⁿ(Y, Φ) = Extⁿ(ℤ[Y|_Test], Φ)`.
* `TauCeti.TestRingCat.moduleCohomologyMap Φ f n`: pull-back `Hⁿ(Y, Φ) →ₗ[S] Hⁿ(X, Φ)` along
  `f : X ⟶ Y`, and `TauCeti.TestRingCat.moduleCohomologyFunctor Φ n`, the resulting functor.
* `TauCeti.geomPoints R`: the functor of points of `X ×_R Ω`, in `X` over `Spec R` and
  (contravariantly) in the `R`-algebra `Ω`.
* `TauCeti.geomPointsULift R`: the same functor with values lifted to a universe `max u w`.
* `TauCeti.geomCohomology Φ R Ω n`: the functor `X ↦ Hⁿ(X ×_R Ω, Φ)` on schemes over `Spec R`, for
  coefficients `Φ` in the universe `max u w`.
* `TauCeti.geomCohomology.galoisAction Φ R Ω Γ X n`: the action on `Hⁿ(X ×_R Ω, Φ)` of a group
  `Γ` acting on `Ω` by `R`-algebra automorphisms.

## Main statements

* `TauCeti.geomCohomology.map_galoisAction`: pulling back along a map of schemes over `Spec R`
  commutes with the action of `Γ`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/Cohomology/Etale/EllAdicCohomology.lean` (declarations `New.Variety.ellAdicPull`,
  `New.Variety.ellAdicPull.comp`, `New.Variety.geomPoints`, `New.Variety.ellAdicCohom`,
  `New.Variety.ellAdicCohom.galoisAction`, `New.Variety.ellAdicCohom.map_galoisAction`); Apache 2.0,
  Copyright 2026 Anthropic, PBC. The definitions there are for the coefficient `ℤ_ℓ` and are
  stated here for an arbitrary module-valued coefficient functor.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry Abelian TauCeti.Abelian

universe t u v w

namespace TauCeti

namespace TestRingCat

variable {S : Type*} [CommRing S] (Φ : TestRingCat.{u} ⥤ ModuleCat.{v} S)
  [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{v})]

/-- The cohomology `Hⁿ(Y, Φ) = Extⁿ(ℤ[Y|_Test], Φ)` of a functor on rings `Y` with coefficients in a
module-valued functor `Φ` on test rings, an `S`-module through the action of `S` on `Φ`. -/
abbrev moduleCohomology (Y : CommRingCat.{u} ⥤ Type v) (n : ℕ) : Type t :=
  ExtWithAction (Functor.moduleScalarAction Φ)
    ((CommRingCat.isTestRing.ι ⋙ Y) ⋙ AddCommGrpCat.free) n

variable {X Y Z : CommRingCat.{u} ⥤ Type v}

/-- The pull-back `f* : Hⁿ(Y, Φ) →ₗ[S] Hⁿ(X, Φ)` along a map `f : X ⟶ Y` of functors on rings:
precomposition with the map `ℤ[X|_Test] ⟶ ℤ[Y|_Test]` induced by `f`. -/
noncomputable def moduleCohomologyMap (f : X ⟶ Y) (n : ℕ) :
    moduleCohomology.{t} Φ Y n →ₗ[S] moduleCohomology.{t} Φ X n :=
  ExtWithAction.precompLinearMap _
    (Ext.mk₀ (Functor.whiskerRight (CommRingCat.isTestRing.ι.whiskerLeft f) AddCommGrpCat.free))
    (zero_add n)

/-- Pulling back along the identity is the identity. -/
@[simp]
lemma moduleCohomologyMap_id (Y : CommRingCat.{u} ⥤ Type v) (n : ℕ) :
    moduleCohomologyMap.{t} Φ (𝟙 Y) n = LinearMap.id := by
  rw [moduleCohomologyMap, Functor.whiskerLeft_id', Functor.whiskerRight_id',
    ExtWithAction.precompLinearMap_mk₀_id]

/-- Pulling back along `f ≫ g` is pulling back along `g`, then along `f`. -/
lemma moduleCohomologyMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    moduleCohomologyMap.{t} Φ (f ≫ g) n =
      (moduleCohomologyMap Φ f n).comp (moduleCohomologyMap Φ g n) := by
  rw [moduleCohomologyMap, Functor.whiskerLeft_comp, Functor.whiskerRight_comp,
    ExtWithAction.precompLinearMap_mk₀_comp]
  rfl

/-- Pulling back along `g`, then along `f`, is pulling back along `f ≫ g`. -/
lemma moduleCohomologyMap_moduleCohomologyMap (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (x : moduleCohomology.{t} Φ Z n) :
    moduleCohomologyMap Φ f n (moduleCohomologyMap Φ g n x) =
      moduleCohomologyMap Φ (f ≫ g) n x := by
  rw [moduleCohomologyMap_comp, LinearMap.comp_apply]

/-- The cohomology `Y ↦ Hⁿ(Y, Φ)` as a functor on the opposite category of functors on rings. -/
@[expose, simps]
noncomputable def moduleCohomologyFunctor (n : ℕ) :
    (CommRingCat.{u} ⥤ Type v)ᵒᵖ ⥤ ModuleCat.{t} S where
  obj Y := ModuleCat.of S (moduleCohomology.{t} Φ Y.unop n)
  map f := ModuleCat.ofHom (moduleCohomologyMap Φ f.unop n)
  map_id Y := by
    ext : 1
    exact moduleCohomologyMap_id Φ Y.unop n
  map_comp f g := by
    ext : 1
    exact moduleCohomologyMap_comp Φ g.unop f.unop n

end TestRingCat

/-! ### Geometric points -/

namespace geomPoints

variable {R : CommRingCat.{u}}

/-- The points of a scheme `X` over `Spec R` with values in rings, over the points of `Spec R`. -/
noncomputable abbrev baseChangeObj (X : Over (Spec R)) :
    (Under R)ᵒᵖ ⥤ CommRingCat.{u} ⥤ Type u :=
  Functor.baseChange.{0} X.left.ringPoints X.hom.ringPointsToBase

/-- The map `X_T ⟶ Y_T` of base changes induced by a morphism `f : X ⟶ Y` over `Spec R`:
`(x, φ) ↦ (x ≫ f, φ)`. -/
noncomputable def baseChangeMap {X Y : Over (Spec R)} (f : X ⟶ Y) (T : (Under R)ᵒᵖ) :
    (baseChangeObj X).obj T ⟶ (baseChangeObj Y).obj T :=
  (Functor.isPullback_baseChange _ _ T).lift
    (Functor.baseChangeFst _ _ T ≫ f.left.ringPointsMap) (Functor.baseChangeSnd _ _ T) <| by
      rw [Category.assoc, Scheme.Hom.ringPointsMap_ringPointsToBase, Over.w f,
        (Functor.isPullback_baseChange _ _ T).w]

@[reassoc (attr := simp)]
lemma baseChangeMap_baseChangeFst {X Y : Over (Spec R)} (f : X ⟶ Y) (T : (Under R)ᵒᵖ) :
    baseChangeMap f T ≫ Functor.baseChangeFst _ _ T =
      Functor.baseChangeFst _ _ T ≫ f.left.ringPointsMap :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
lemma baseChangeMap_baseChangeSnd {X Y : Over (Spec R)} (f : X ⟶ Y) (T : (Under R)ᵒᵖ) :
    baseChangeMap f T ≫ Functor.baseChangeSnd _ _ T = Functor.baseChangeSnd _ _ T :=
  IsPullback.lift_snd _ _ _ _

/-- The map of base changes induced by the identity is the identity. -/
lemma baseChangeMap_id (X : Over (Spec R)) (T : (Under R)ᵒᵖ) :
    baseChangeMap (𝟙 X) T = 𝟙 _ :=
  (Functor.isPullback_baseChange _ _ T).hom_ext
    (by
      rw [baseChangeMap_baseChangeFst, Over.id_left, Scheme.Hom.ringPointsMap_id,
        Category.id_comp]
      rfl)
    (by rw [baseChangeMap_baseChangeSnd, Category.id_comp])

/-- The map of base changes induced by a composite is the composite of the maps. -/
lemma baseChangeMap_comp {X Y Z : Over (Spec R)} (f : X ⟶ Y) (g : Y ⟶ Z) (T : (Under R)ᵒᵖ) :
    baseChangeMap (f ≫ g) T = baseChangeMap f T ≫ baseChangeMap g T :=
  (Functor.isPullback_baseChange _ _ T).hom_ext
    (by
      rw [baseChangeMap_baseChangeFst, Category.assoc, baseChangeMap_baseChangeFst,
        baseChangeMap_baseChangeFst_assoc, Over.comp_left, Scheme.Hom.ringPointsMap_comp])
    (by rw [baseChangeMap_baseChangeSnd, Category.assoc, baseChangeMap_baseChangeSnd,
      baseChangeMap_baseChangeSnd])

/-- The maps `X_T ⟶ Y_T` commute with the transition maps of base change. -/
@[reassoc]
lemma baseChange_map_baseChangeMap {X Y : Over (Spec R)} (f : X ⟶ Y) {T T' : (Under R)ᵒᵖ}
    (φ : T ⟶ T') :
    (baseChangeObj X).map φ ≫ baseChangeMap f T' = baseChangeMap f T ≫ (baseChangeObj Y).map φ :=
  (Functor.isPullback_baseChange _ _ T').hom_ext (by simp) (by simp)

end geomPoints

open geomPoints in
/-- The *geometric points* of schemes over `Spec R`: a scheme `X` over `Spec R` and an
`R`-algebra `Ω` (an object of `Under R`) go to the functor of points of the base change
`X ×_R Ω`, whose points with values in `B` are the pairs of a point `Spec B ⟶ X` and a ring map
`Ω ⟶ B` inducing the same map out of `R`. It is covariant in `X` and contravariant in `Ω`. -/
@[expose] noncomputable def geomPoints (R : CommRingCat.{u}) :
    Over (Spec R) ⥤ (Under R)ᵒᵖ ⥤ CommRingCat.{u} ⥤ Type u where
  obj X := baseChangeObj X
  map f :=
    { app T := baseChangeMap f T
      naturality _ _ φ := baseChange_map_baseChangeMap f φ }
  map_id X := by
    ext T : 2
    exact baseChangeMap_id X T
  map_comp f g := by
    ext T : 2
    exact baseChangeMap_comp f g T

/-- The geometric points `geomPoints R` with values lifted to the universe `max u w`, so that
their cohomology can be taken with coefficients in that universe. -/
@[expose] noncomputable def geomPointsULift (R : CommRingCat.{u}) :
    Over (Spec R) ⥤ (Under R)ᵒᵖ ⥤ CommRingCat.{u} ⥤ Type (max u w) :=
  geomPoints R ⋙ (Functor.whiskeringRight _ _ _).obj
    ((Functor.whiskeringRight _ _ _).obj uliftFunctor.{w, u})

/-! ### Geometric cohomology and the Galois action -/

variable {S : Type*} [CommRing S] (Φ : TestRingCat.{u} ⥤ ModuleCat.{max u w} S)
  [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max u w})]
  (R : CommRingCat.{u}) (Ω : Type u) [CommRing Ω] [Algebra R Ω]

/-- The *geometric cohomology* `X ↦ Hⁿ(X ×_R Ω, Φ)` of schemes over `Spec R`, with coefficients in
a module-valued functor `Φ` on test rings in the universe `max u w`: the cohomology of the
geometric points `(geomPoints R).obj X` at the `R`-algebra `Ω`, lifted to that universe. For
`w = u + 1` the category `TestRingCat.{u}` is small relative to the coefficients. -/
@[expose] noncomputable def geomCohomology (n : ℕ) : (Over (Spec R))ᵒᵖ ⥤ ModuleCat.{t} S :=
  ((geomPointsULift.{u, w} R).flip.obj (op (CommRingCat.mkUnder R Ω))).op ⋙
    TestRingCat.moduleCohomologyFunctor Φ n

namespace geomCohomology

/-- The pull-back on geometric cohomology along the automorphism `(x, φ) ↦ (x, φ ∘ g)` of the
geometric points of `X`, for an `R`-algebra automorphism `g` of `Ω`. -/
noncomputable def transition (X : Over (Spec R)) (n : ℕ) (g : Ω ≃ₐ[R] Ω) :
    TestRingCat.moduleCohomology.{t} Φ
        (((geomPointsULift.{u, w} R).obj X).obj (op (R.mkUnder Ω))) n →ₗ[S]
      TestRingCat.moduleCohomology Φ
        (((geomPointsULift.{u, w} R).obj X).obj (op (R.mkUnder Ω))) n :=
  TestRingCat.moduleCohomologyMap Φ
    (((geomPointsULift.{u, w} R).obj X).map g.toAlgHom.toUnder.op) n

lemma transition_one (X : Over (Spec R)) (n : ℕ) :
    transition.{t} Φ R Ω X n 1 = LinearMap.id := by
  unfold transition
  rw [show ((1 : Ω ≃ₐ[R] Ω) : Ω →ₐ[R] Ω).toUnder = 𝟙 _ from rfl, op_id,
    CategoryTheory.Functor.map_id, TestRingCat.moduleCohomologyMap_id]

lemma transition_mul (X : Over (Spec R)) (n : ℕ) (g g' : Ω ≃ₐ[R] Ω) :
    transition.{t} Φ R Ω X n (g * g') =
      (transition Φ R Ω X n g).comp (transition Φ R Ω X n g') := by
  unfold transition
  rw [← TestRingCat.moduleCohomologyMap_comp, ← Functor.map_comp, ← op_comp]
  rfl

variable (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]

/-- The *Galois action* on `Hⁿ(X ×_R Ω, Φ)` of a group `Γ` acting on `Ω` by `R`-algebra
automorphisms: `γ` acts by pulling back along the automorphism `(x, φ) ↦ (x, φ ∘ γ)` of the
geometric points of `X`. For `Γ = Ω ≃ₐ[R] Ω` this is the action of all `R`-automorphisms. -/
noncomputable def galoisAction (X : Over (Spec R)) (n : ℕ) :
    Representation S Γ ((geomCohomology.{t} Φ R Ω n).obj (op X)) where
  toFun γ := transition Φ R Ω X n (MulSemiringAction.toAlgAut Γ R Ω γ)
  map_one' := by rw [map_one, transition_one]; rfl
  map_mul' γ γ' := by rw [map_mul, transition_mul]; rfl

lemma galoisAction_apply (X : Over (Spec R)) (n : ℕ) (γ : Γ)
    (x : (geomCohomology.{t} Φ R Ω n).obj (op X)) :
    galoisAction Φ R Ω Γ X n γ x = transition Φ R Ω X n (MulSemiringAction.toAlgAut Γ R Ω γ) x :=
  (rfl)

/-- **Equivariance.** Pulling back along a map `f : X ⟶ Y` of schemes over `Spec R` commutes with
the Galois action of `Γ` on geometric cohomology. -/
theorem map_galoisAction {X Y : Over (Spec R)} (f : X ⟶ Y) (n : ℕ) (γ : Γ)
    (x : (geomCohomology.{t} Φ R Ω n).obj (op Y)) :
    (geomCohomology Φ R Ω n).map f.op (galoisAction Φ R Ω Γ Y n γ x) =
      galoisAction Φ R Ω Γ X n γ ((geomCohomology Φ R Ω n).map f.op x) := by
  set g := MulSemiringAction.toAlgAut Γ R Ω γ
  have h : (TestRingCat.moduleCohomologyMap.{t} Φ
        (((geomPointsULift.{u, w} R).map f).app (op (R.mkUnder Ω))) n).comp
          (transition Φ R Ω Y n g) =
      (transition Φ R Ω X n g).comp (TestRingCat.moduleCohomologyMap Φ
        (((geomPointsULift.{u, w} R).map f).app (op (R.mkUnder Ω))) n) := by
    unfold transition
    rw [← TestRingCat.moduleCohomologyMap_comp, ← TestRingCat.moduleCohomologyMap_comp,
      NatTrans.naturality]
  exact LinearMap.congr_fun h x

end geomCohomology

end TauCeti
