/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Ring
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing

/-!
# Cohomology of base changes of schemes on test rings and its Galois action

Let `S` be a ring and `Φ : TestRingCat ⥤ ModuleCat S` a coefficient functor (for instance the
coefficient `ℤ_ℓ` on test rings). For a ring `R` and an `R`-algebra `Ω`, the cohomology
`Hⁿ(X_Ω, Φ)` of the base change `X_Ω = X ×_R Ω` of a scheme `X` over `Spec R` is the cohomology
`TauCeti.TestRingCat.moduleCohomology` of its functor of points
(`AlgebraicGeometry.Scheme.baseChangeRingPoints`); it is contravariant in `X`. A group `Γ` acting
on `Ω` by `R`-algebra automorphisms acts on it: `γ` pulls back along the map `(x, φ) ↦ (x, φ ∘ γ)`
of points of `X_Ω`. This action commutes with pulling back along maps of schemes over `Spec R`.
For `Ω` a separable closure of a field `R`, this is the Galois action on geometric cohomology.

The coefficients live in a universe `max u w`, where `u` is the universe of the rings. For
`w = u + 1` the category `TestRingCat.{u}` is small relative to the coefficients, so that the
results of `TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete`, which need
coproducts indexed by the test rings, apply.

## Main definitions

* `TauCeti.baseChangeCohomology Φ R Ω n`: the functor `X ↦ Hⁿ(X_Ω, Φ)` on schemes over `Spec R`,
  for coefficients `Φ` in the universe `max u w`.
* `TauCeti.baseChangeCohomology.transition Φ R Ω X n g`: the pull-back along the automorphism
  `(x, φ) ↦ (x, φ ∘ g)` of `X_Ω`, for an `R`-algebra automorphism `g` of `Ω`.
* `TauCeti.baseChangeCohomology.galoisAction Φ R Ω Γ X n`: the action on `Hⁿ(X_Ω, Φ)` of a group
  `Γ` acting on `Ω` by `R`-algebra automorphisms.

## Main statements

* `TauCeti.baseChangeCohomology.map_galoisAction`: pulling back along a map of schemes over
  `Spec R` commutes with the action of `Γ`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/Cohomology/Etale/EllAdicCohomology.lean` (declarations `New.Variety.ellAdicPull`,
  `New.Variety.ellAdicPull.comp`, `New.Variety.ellAdicCohom`,
  `New.Variety.ellAdicCohom.galoisAction`, `New.Variety.ellAdicCohom.map_galoisAction`); Apache 2.0,
  Copyright 2026 Anthropic, PBC. The definitions there are for the coefficient `ℤ_ℓ` and are
  stated here for an arbitrary module-valued coefficient functor.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe t u w

namespace AlgEquiv

variable {R : CommRingCat.{u}} {Ω : Type u} [CommRing Ω] [Algebra R Ω]

/-- The identity automorphism gives the identity of `Ω` in `Under R`. -/
@[simp]
lemma toAlgHom_toUnder_one : (1 : Ω ≃ₐ[R] Ω).toAlgHom.toUnder = 𝟙 (R.mkUnder Ω) := by
  ext a
  simp

/-- A product `g * g'` of automorphisms, which applies `g'` first, gives the composite
`g' ≫ g` in `Under R`. -/
lemma toAlgHom_toUnder_mul (g g' : Ω ≃ₐ[R] Ω) :
    (g * g').toAlgHom.toUnder = g'.toAlgHom.toUnder ≫ g.toAlgHom.toUnder :=
  (congrArg AlgHom.toUnder (AlgHom.ext fun a ↦ AlgEquiv.mul_apply g g' a)).trans
    (AlgHom.toUnder_comp _ _)

end AlgEquiv

namespace TauCeti

section BaseChangeCohomology

variable {S : Type*} [Ring S] (Φ : TestRingCat.{u} ⥤ ModuleCat.{max u w} S)
  [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max u w})]
  (R : CommRingCat.{u}) (Ω : Type u) [CommRing Ω] [Algebra R Ω]

/-- The cohomology `X ↦ Hⁿ(X_Ω, Φ)` of the base changes `X_Ω = X ×_R Ω` of schemes over `Spec R`,
with coefficients in a module-valued functor `Φ` on test rings in the universe `max u w`: the
cohomology of the functor of points of `X_Ω`, lifted to that universe. For `w = u + 1` the
category `TestRingCat.{u}` is small relative to the coefficients. -/
@[expose] noncomputable def baseChangeCohomology (n : ℕ) : (Over (Spec R))ᵒᵖ ⥤ ModuleCat.{t} S :=
  ((baseChangeRingPointsULift.{w} R).flip.obj (op (CommRingCat.mkUnder R Ω))).op ⋙
    TestRingCat.moduleCohomologyFunctor Φ n

lemma baseChangeCohomology_obj (n : ℕ) (X : Over (Spec R)) :
    (baseChangeCohomology.{t} Φ R Ω n).obj (op X) =
      ModuleCat.of S (TestRingCat.moduleCohomology.{t} Φ
        (((baseChangeRingPointsULift.{w} R).obj X).obj (op (R.mkUnder Ω))) n) :=
  (rfl)

/-- Pulling back along `f : X ⟶ Y` is the pull-back along the induced map of points of
`X_Ω ⟶ Y_Ω`. -/
lemma baseChangeCohomology_map {X Y : Over (Spec R)} (f : X ⟶ Y) (n : ℕ) :
    (baseChangeCohomology.{t} Φ R Ω n).map f.op =
      ModuleCat.ofHom (TestRingCat.moduleCohomologyMap Φ
        (((baseChangeRingPointsULift.{w} R).map f).app (op (R.mkUnder Ω))) n) :=
  (rfl)

lemma baseChangeCohomology_map_apply {X Y : Over (Spec R)} (f : X ⟶ Y) (n : ℕ)
    (x : (baseChangeCohomology.{t} Φ R Ω n).obj (op Y)) :
    (baseChangeCohomology.{t} Φ R Ω n).map f.op x =
      TestRingCat.moduleCohomologyMap Φ
        (((baseChangeRingPointsULift.{w} R).map f).app (op (R.mkUnder Ω))) n x :=
  (rfl)

namespace baseChangeCohomology

/-- The pull-back on `Hⁿ(X_Ω, Φ)` along the automorphism `(x, φ) ↦ (x, φ ∘ g)` of the points of
`X_Ω`, for an `R`-algebra automorphism `g` of `Ω`. -/
noncomputable def transition (X : Over (Spec R)) (n : ℕ) (g : Ω ≃ₐ[R] Ω) :
    TestRingCat.moduleCohomology.{t} Φ
        (((baseChangeRingPointsULift.{w} R).obj X).obj (op (R.mkUnder Ω))) n →ₗ[S]
      TestRingCat.moduleCohomology Φ
        (((baseChangeRingPointsULift.{w} R).obj X).obj (op (R.mkUnder Ω))) n :=
  TestRingCat.moduleCohomologyMap Φ
    (((baseChangeRingPointsULift.{w} R).obj X).map g.toAlgHom.toUnder.op) n

lemma transition_def (X : Over (Spec R)) (n : ℕ) (g : Ω ≃ₐ[R] Ω) :
    transition.{t} Φ R Ω X n g = TestRingCat.moduleCohomologyMap Φ
      (((baseChangeRingPointsULift.{w} R).obj X).map g.toAlgHom.toUnder.op) n :=
  (rfl)

@[simp]
lemma transition_one (X : Over (Spec R)) (n : ℕ) :
    transition.{t} Φ R Ω X n 1 = LinearMap.id := by
  rw [transition_def, AlgEquiv.toAlgHom_toUnder_one, op_id, CategoryTheory.Functor.map_id,
    TestRingCat.moduleCohomologyMap_id]

lemma transition_mul (X : Over (Spec R)) (n : ℕ) (g g' : Ω ≃ₐ[R] Ω) :
    transition.{t} Φ R Ω X n (g * g') =
      (transition Φ R Ω X n g).comp (transition Φ R Ω X n g') := by
  rw [transition_def, transition_def, transition_def, AlgEquiv.toAlgHom_toUnder_mul, op_comp,
    Functor.map_comp, TestRingCat.moduleCohomologyMap_comp]

end baseChangeCohomology

end BaseChangeCohomology

namespace baseChangeCohomology

variable {S : Type*} [CommRing S] (Φ : TestRingCat.{u} ⥤ ModuleCat.{max u w} S)
  [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max u w})]
  (R : CommRingCat.{u}) (Ω : Type u) [CommRing Ω] [Algebra R Ω]
  (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]

/-- The *Galois action* on `Hⁿ(X_Ω, Φ)` of a group `Γ` acting on `Ω` by `R`-algebra
automorphisms: `γ` acts by pulling back along the automorphism `(x, φ) ↦ (x, φ ∘ γ)` of the
points of `X_Ω`. For `Γ = Ω ≃ₐ[R] Ω` this is the action of all `R`-automorphisms. -/
noncomputable def galoisAction (X : Over (Spec R)) (n : ℕ) :
    Representation S Γ ((baseChangeCohomology.{t} Φ R Ω n).obj (op X)) where
  toFun γ := transition Φ R Ω X n (MulSemiringAction.toAlgAut Γ R Ω γ)
  -- `(baseChangeCohomology Φ R Ω n).obj (op X)` unfolds to the `moduleCohomology` module on which
  -- `transition` is defined, so `LinearMap.id` and `.comp` there are `1` and `*` of `Module.End`.
  map_one' := by
    rw [map_one, transition_one]
    exact Module.End.one_eq_id.symm
  map_mul' γ γ' := by
    rw [map_mul, transition_mul]
    exact (Module.End.mul_eq_comp _ _).symm

lemma galoisAction_apply (X : Over (Spec R)) (n : ℕ) (γ : Γ)
    (x : (baseChangeCohomology.{t} Φ R Ω n).obj (op X)) :
    galoisAction Φ R Ω Γ X n γ x = transition Φ R Ω X n (MulSemiringAction.toAlgAut Γ R Ω γ) x :=
  (rfl)

/-- **Equivariance.** Pulling back along a map `f : X ⟶ Y` of schemes over `Spec R` commutes with
the Galois action of `Γ` on `Hⁿ(-_Ω, Φ)`. -/
theorem map_galoisAction {X Y : Over (Spec R)} (f : X ⟶ Y) (n : ℕ) (γ : Γ)
    (x : (baseChangeCohomology.{t} Φ R Ω n).obj (op Y)) :
    (baseChangeCohomology Φ R Ω n).map f.op (galoisAction Φ R Ω Γ Y n γ x) =
      galoisAction Φ R Ω Γ X n γ ((baseChangeCohomology Φ R Ω n).map f.op x) := by
  set g := MulSemiringAction.toAlgAut Γ R Ω γ
  set φ := ((baseChangeRingPointsULift.{w} R).map f).app (op (R.mkUnder Ω))
  have h : (TestRingCat.moduleCohomologyMap.{t} Φ φ n).comp (transition Φ R Ω Y n g) =
      (transition Φ R Ω X n g).comp (TestRingCat.moduleCohomologyMap Φ φ n) := by
    rw [transition_def, transition_def, ← TestRingCat.moduleCohomologyMap_comp,
      ← TestRingCat.moduleCohomologyMap_comp, NatTrans.naturality]
  rw [galoisAction_apply, galoisAction_apply, baseChangeCohomology_map_apply]
  -- `x` lies in `(baseChangeCohomology Φ R Ω n).obj (op Y)`, which unfolds to the
  -- `moduleCohomology` module on which `transition` is defined; `rw` with
  -- `baseChangeCohomology_map_apply` cannot see through this on the left side, so the pull-back
  -- there is unfolded by applying `h` to `x`.
  exact LinearMap.congr_fun h x

end baseChangeCohomology

end TauCeti
