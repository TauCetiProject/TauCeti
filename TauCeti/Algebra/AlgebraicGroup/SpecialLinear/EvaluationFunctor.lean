/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Involution
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.FiberFunctor
public import TauCeti.Algebra.TemperleyLieb.Category.Evaluation

/-!
# The evaluation functor from the Temperley–Lieb category to the representations of `SL₂`

Let `R` be a commutative ring and `V` the standard representation of `SL₂` over `R`. The
self-duality `TauCeti.SpecialLinear.standardPairing` of `V` has closed circle `-2`. By the universal
property of the Temperley–Lieb category it determines an `R`-linear strong monoidal functor from
`TLCat R (-2)` to the representations of `SL₂`, the *evaluation functor*. It sends `n` boundary
points to the `n`-th tensor power of `V`, the cap to the determinant form and the cup to the
invariant vector `e₁ ⊗ e₀ - e₀ ⊗ e₁`.

The parity `(-1) ^ n` of the Temperley–Lieb category is sent to the action of the central element
`-1` of `SL₂`. On underlying modules the functor is the one given by the self-duality of `R²` with
matrix `!![0, 1; -1, 0]`.

## Main definitions

* `TauCeti.SpecialLinear.evaluationFunctor`: the evaluation functor.
* `TauCeti.SpecialLinear.evaluationFunctorObjIso`: its value at one boundary point is `V`.

Its value at `n` boundary points is identified with the `n`-th tensor power of `V` by
`CategoryTheory.Functor.temperleyLiebObjIso`.

## Main results

* `TauCeti.SpecialLinear.evaluationFunctor_sendsSelfDuality`: it sends the self-duality of one
  boundary point to that of `V`.
* `TauCeti.SpecialLinear.evaluationFunctor_unique`: an additive `R`-linear strong monoidal functor
  with this property is monoidally isomorphic to it.
* `TauCeti.SpecialLinear.evaluationFunctor_map_parity_app`: the parity goes to the central
  involution.
* `TauCeti.SpecialLinear.exists_evaluationFunctor_comp_moduleFiberFunctor_iso`: the composite with
  the forgetful functor to `R`-modules is `Module.Basis.temperleyLiebFunctorNeg` at `A = 1`.

## References

* V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, Chapter XII.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] standardComodule standardPairing

/-- The standard representation of `SL₂`. -/
local notation "V₂" => FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R 2) (Fin 2 → R)

/-- **The evaluation functor** from the Temperley–Lieb category at loop value `-2` to the
representations of `SL₂`. It is the functor determined by the self-duality `standardPairing` of the
standard representation. -/
noncomputable def evaluationFunctor :
    TLCat R (-2 : R) ⥤ FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2) :=
  TLCat.lift R (-2) V₂ (standardPairing_circle R)

-- `evaluationFunctor R` is `TLCat.lift _ _ _ _` by definition. The instances, the value at one
-- boundary point, the self-duality and the uniqueness below are those of `TLCat.lift`.

noncomputable instance : (evaluationFunctor R).Monoidal :=
  inferInstanceAs (TLCat.lift R (-2) V₂ (standardPairing_circle R)).Monoidal

instance : (evaluationFunctor R).Additive :=
  inferInstanceAs (TLCat.lift R (-2) V₂ (standardPairing_circle R)).Additive

instance : (evaluationFunctor R).Linear R :=
  inferInstanceAs ((TLCat.lift R (-2) V₂ (standardPairing_circle R)).Linear R)

/-- The value of the evaluation functor at one boundary point is the standard representation. -/
noncomputable def evaluationFunctorObjIso : (evaluationFunctor R).obj (TLCat.of 1) ≅ V₂ :=
  TLCat.liftObjIso R (-2) V₂ (standardPairing_circle R)

/-- **The evaluation functor sends the self-duality of one boundary point**, by the cup and the cap,
to the self-duality of the standard representation. -/
theorem evaluationFunctor_sendsSelfDuality :
    SendsSelfDuality (evaluationFunctor R) V₂ (evaluationFunctorObjIso R) :=
  TLCat.lift_sendsSelfDuality R (-2) V₂ (standardPairing_circle R)

variable {R} in
/-- **Uniqueness of the evaluation functor**: an additive `R`-linear strong monoidal functor that
sends the self-duality of one boundary point to that of the standard representation is monoidally
isomorphic to the evaluation functor, compatibly with the identifications of the images of the
boundary point with the standard representation. -/
theorem evaluationFunctor_unique
    (G : TLCat R (-2 : R) ⥤ FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2))
    [G.Monoidal] [G.Additive] [G.Linear R] (e : G.obj (TLCat.of 1) ≅ V₂)
    (he : SendsSelfDuality G V₂ e) :
    ∃ i : G ≅ evaluationFunctor R, NatTrans.IsMonoidal i.hom ∧
      i.hom.app (TLCat.of 1) = e.hom ≫ (evaluationFunctorObjIso R).inv :=
  TLCat.lift_unique R (-2) V₂ (standardPairing_circle R) G e he

/-- **The evaluation functor sends the parity to the central involution**, the action of the element
`-1` of `SL₂`. -/
theorem evaluationFunctor_map_parity_app (X : TLCat R (-2 : R)) :
    (evaluationFunctor R).map ((TLCat.parity R (-2)).app X) =
      (centralInvolution R).hom.app ((evaluationFunctor R).obj X) := by
  obtain ⟨n⟩ := X
  let e := (evaluationFunctor R).temperleyLiebObjIso (evaluationFunctorObjIso R) n
  have h := (centralInvolution R).hom.naturality e.hom
  rw [centralInvolution_hom_app_tensorPow] at h
  rw [TLCat.map_parity_app, ← cancel_mono e.hom]
  simpa using h

/-! ### The underlying modules -/

/-- **The underlying modules of the evaluation functor**: its composite with the forgetful functor
to `R`-modules is monoidally isomorphic to the functor `Module.Basis.temperleyLiebFunctorNeg` for
the standard basis of `R²` and `A = 1`, compatibly with the identifications of the images of one
boundary point with `R²`. The latter is determined by the self-duality of `R²` with matrix
`!![0, 1; -1, 0]`. -/
theorem exists_evaluationFunctor_comp_moduleFiberFunctor_iso :
    ∃ i : evaluationFunctor R ⋙ FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2) ≅
        (Pi.basisFun R (Fin 2)).temperleyLiebFunctorNeg 1 (by
          rw [inv_one, Units.val_one, one_pow, ← neg_add', one_add_one_eq_two]),
      NatTrans.IsMonoidal i.hom ∧
        i.hom.app (TLCat.of 1) =
          ((FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2)).map
              (evaluationFunctorObjIso R).hom ≫ (standardModuleIso R).hom) ≫
            ((Pi.basisFun R (Fin 2)).temperleyLiebFunctorNegObjIso 1 _).inv :=
  -- `SendsSelfDuality.comp` is stated for the isomorphism `G.mapIso i ≪≫ j`, whose `hom` is
  -- `G.map i.hom ≫ j.hom` by definition.
  letI := (Pi.basisFun R (Fin 2)).finTwoPairingNeg 1
  (Pi.basisFun R (Fin 2)).temperleyLiebFunctorNeg_unique 1 _ _ _
    ((evaluationFunctor_sendsSelfDuality R).comp (moduleFiberFunctor_sendsSelfDuality R))

end TauCeti.SpecialLinear
