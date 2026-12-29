/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Involution
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.FiberFunctor
public import TauCeti.Algebra.TemperleyLieb.Category.Evaluation
public import TauCeti.Algebra.TemperleyLieb.Category.Lift
public import TauCeti.Algebra.TemperleyLieb.Category.TensorPow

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
* `TauCeti.SpecialLinear.evaluationFunctorObjOfIso`: its value at `n` boundary points is the `n`-th
  tensor power of `V`.

## Main results

* `TauCeti.SpecialLinear.evaluationFunctor_sendsSelfDuality`: it sends the self-duality of one
  boundary point to that of `V`.
* `TauCeti.SpecialLinear.evaluationFunctor_unique`: an additive `R`-linear strong monoidal functor
  with this property is monoidally isomorphic to it.
* `TauCeti.SpecialLinear.evaluationFunctor_map_parity_app`: the parity goes to the central
  involution.
* `TauCeti.SpecialLinear.exists_evaluationFunctor_comp_moduleFiberFunctor_iso`: the composite with
  the forgetful functor to `R`-modules.
* `TauCeti.SpecialLinear.exists_evaluationFunctor_comp_moduleFiberFunctor_iso_evaluationFunctorNeg`:
  this composite is the functor `TauCeti.TLCat.evaluationFunctorNeg` at `A = 1`.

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

/-- **The value of the evaluation functor at `n` boundary points** is the `n`-th tensor power of the
standard representation. -/
noncomputable def evaluationFunctorObjOfIso (n : ℕ) :
    (evaluationFunctor R).obj (TLCat.of n) ≅ tensorPow V₂ n :=
  TLCat.mapObjIso (evaluationFunctor R) n ≪≫ tensorPowMapIso (evaluationFunctorObjIso R) n

theorem evaluationFunctorObjOfIso_hom (n : ℕ) :
    (evaluationFunctorObjOfIso R n).hom =
      (TLCat.mapObjIso (evaluationFunctor R) n).hom ≫
        tensorPowMap (evaluationFunctorObjIso R).hom n := by
  rw [evaluationFunctorObjOfIso, Iso.trans_hom, tensorPowMapIso_hom]

theorem evaluationFunctorObjOfIso_inv (n : ℕ) :
    (evaluationFunctorObjOfIso R n).inv =
      tensorPowMap (evaluationFunctorObjIso R).inv n ≫
        (TLCat.mapObjIso (evaluationFunctor R) n).inv := by
  rw [evaluationFunctorObjOfIso, Iso.trans_inv, tensorPowMapIso_inv]

/-- **The evaluation functor sends the parity to the central involution**, the action of the element
`-1` of `SL₂`. -/
theorem evaluationFunctor_map_parity_app (X : TLCat R (-2 : R)) :
    (evaluationFunctor R).map ((TLCat.parity R (-2)).app X) =
      (centralInvolution R).hom.app ((evaluationFunctor R).obj X) := by
  obtain ⟨n⟩ := X
  have h := (centralInvolution R).hom.naturality (evaluationFunctorObjOfIso R n).hom
  rw [centralInvolution_hom_app_tensorPow] at h
  rw [TLCat.map_parity_app, ← cancel_mono (evaluationFunctorObjOfIso R n).hom]
  simpa using h

/-! ### The underlying modules -/

/-- The self-duality of the module `R²` with matrix `!![0, 1; -1, 0]`. -/
local notation "M₂" => Module.Basis.finTwoPairingNeg (Pi.basisFun R (Fin 2)) 1

/-- **The underlying modules of the evaluation functor**: its composite with the forgetful functor
to `R`-modules is monoidally isomorphic to the functor determined by the self-duality of `R²` with
matrix `!![0, 1; -1, 0]`, compatibly with the identifications of the images of one boundary point
with `R²`. -/
theorem exists_evaluationFunctor_comp_moduleFiberFunctor_iso :
    letI := M₂
    ∃ i : evaluationFunctor R ⋙ FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2) ≅
        TLCat.lift R (-2) (ModuleCat.of R (Fin 2 → R))
          (Module.Basis.finTwoPairingNeg_one_circle (Pi.basisFun R (Fin 2))),
      NatTrans.IsMonoidal i.hom ∧
        i.hom.app (TLCat.of 1) =
          ((FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2)).map
              (evaluationFunctorObjIso R).hom ≫ (standardModuleIso R).hom) ≫
            (TLCat.liftObjIso R (-2) (ModuleCat.of R (Fin 2 → R))
              (Module.Basis.finTwoPairingNeg_one_circle (Pi.basisFun R (Fin 2)))).inv :=
  letI := M₂
  TLCat.lift_unique R (-2) (ModuleCat.of R (Fin 2 → R))
    (Module.Basis.finTwoPairingNeg_one_circle (Pi.basisFun R (Fin 2))) _ _
    ((evaluationFunctor_sendsSelfDuality R).comp (moduleFiberFunctor_sendsSelfDuality R))

/-- **The underlying modules of the evaluation functor** are given by the functor
`TauCeti.TLCat.evaluationFunctorNeg` to `R`-modules for the standard basis of `R²` and `A = 1`: the
composite with the forgetful functor is monoidally isomorphic to it, compatibly with the
identifications of the images of one boundary point with `R²`. -/
theorem exists_evaluationFunctor_comp_moduleFiberFunctor_iso_evaluationFunctorNeg
    (h : (-2 : R) = -((1 : Rˣ) : R) ^ 2 - (((1 : Rˣ)⁻¹ : Rˣ) : R) ^ 2) :
    ∃ i : evaluationFunctor R ⋙ FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2) ≅
        TLCat.evaluationFunctorNeg (Pi.basisFun R (Fin 2)) 1 h,
      NatTrans.IsMonoidal i.hom ∧
        i.hom.app (TLCat.of 1) =
          ((FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2)).map
              (evaluationFunctorObjIso R).hom ≫ (standardModuleIso R).hom) ≫
            (TLCat.evaluationFunctorNegObjIso (Pi.basisFun R (Fin 2)) 1 h).inv :=
  letI := M₂
  TLCat.evaluationFunctorNeg_unique (Pi.basisFun R (Fin 2)) 1 h _ _
    ((evaluationFunctor_sendsSelfDuality R).comp (moduleFiberFunctor_sendsSelfDuality R))

end TauCeti.SpecialLinear
