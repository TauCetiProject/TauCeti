/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Involution
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Pairing
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.MatrixPairing
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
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

## References

* V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, Chapter XII.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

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
  have hp : @Eq (X ⟶ X) ((TLCat.parity R (-2)).app X) (((-1 : R) ^ X.as) • 𝟙 X) := by
    refine (TLCat.parity_app X).trans ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
    simp
  have h := (centralInvolution R).hom.naturality (evaluationFunctorObjOfIso R X.as).hom
  rw [centralInvolution_hom_app_tensorPow, Functor.id_map, Linear.comp_smul] at h
  rw [← cancel_mono (evaluationFunctorObjOfIso R X.as).hom]
  refine Eq.trans ?_ ((congrArg _ (Category.comp_id _)).symm.trans h)
  have hm : (evaluationFunctor R).map (((-1 : R) ^ X.as) • 𝟙 X) = ((-1 : R) ^ X.as) • 𝟙 _ := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  refine (congrArg (· ≫ _) ((congrArg (evaluationFunctor R).map hp).trans hm)).trans ?_
  exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (Category.id_comp _))

/-! ### The underlying modules -/

/-- The self-duality of the module `R²` with matrix `!![0, 1; -1, 0]`. -/
local notation "M₂" => Module.Basis.finTwoPairingNeg (Pi.basisFun R (Fin 2)) 1

/-- The closed circle of the self-duality of `R²` with matrix `!![0, 1; -1, 0]` is `-2`. -/
theorem finTwoPairingNeg_one_circle :
    @ExactPairing.coevaluation _ _ _ _ _ M₂ ≫ @ExactPairing.evaluation _ _ _ _ _ M₂ =
      (-2 : R) • 𝟙 (𝟙_ (ModuleCat.{u} R)) := by
  rw [Module.Basis.finTwoPairingNeg_coevaluation_comp_evaluation]
  congr 1
  rw [inv_one, Units.val_one]
  ring

/-- The underlying module of the standard representation of `SL₂` is `R²`. -/
noncomputable def standardModuleIso :
    (FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2)).obj V₂ ≅
      ModuleCat.of R (Fin 2 → R) :=
  LinearEquiv.toModuleIso (g₁ := Module.addCommMonoidToAddCommGroup R) (LinearEquiv.refl R _)

-- The two element lemmas below are not `@[simp]`: `Functor.comp_obj` rewrites the type of the
-- left-hand side.
/-- The identification `standardModuleIso` is the identity on elements. -/
theorem standardModuleIso_hom_apply (v : Fin 2 → R) : (standardModuleIso R).hom v = v := (rfl)

/-- The inverse of the identification `standardModuleIso` is the identity on elements. -/
theorem standardModuleIso_inv_apply (v : Fin 2 → R) : (standardModuleIso R).inv v = v := (rfl)

private theorem standardModuleIso_inv_tensorHom_inv_comp_μ_apply
    (t : (Fin 2 → R) ⊗[R] (Fin 2 → R)) :
    (((standardModuleIso R).inv ⊗ₘ (standardModuleIso R).inv) ≫ Functor.LaxMonoidal.μ
      (FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2)) V₂ V₂).hom t = t := by
  induction t with
  | tmul v w => rfl
  | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)

/-- The forgetful functor to `R`-modules sends the self-duality of the standard representation of
`SL₂` to the self-duality of `R²` with matrix `!![0, 1; -1, 0]`. -/
theorem moduleFiberFunctor_sendsSelfDuality :
    letI := M₂
    SendsSelfDuality (FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2))
      (ModuleCat.of R (Fin 2 → R)) (standardModuleIso R) :=
  letI := M₂
  { coevaluation := ModuleCat.hom_ext <| LinearMap.ext_ring <| by
      -- The comparison maps and `standardModuleIso` are the identity on elements.
      refine (standardPairing_coevaluation_apply R 1).trans ?_
      refine Eq.trans ?_ (standardModuleIso_inv_tensorHom_inv_comp_μ_apply R
        ((@ExactPairing.coevaluation _ _ _ _ _ M₂).hom 1)).symm
      refine Eq.trans ?_
        (Module.Basis.finTwoPairingNeg_coevaluation_apply (Pi.basisFun R (Fin 2)) 1 1).symm
      have h {M : Type u} [AddCommGroup M] [Module R M] (x y : M) : (1 : R) • (x - y) =
          (1 : R) • (-((1 : Rˣ) : R) • y + (((1 : Rˣ)⁻¹ : Rˣ) : R) • x) := by
        simp [neg_add_eq_sub]
      rw [Pi.basisFun_apply, Pi.basisFun_apply]
      exact h (M := (Fin 2 → R) ⊗[R] (Fin 2 → R)) _ _
    evaluation := ModuleCat.hom_ext <| TensorProduct.ext' fun v w ↦ by
      refine (standardPairing_evaluation_tmul R v w).trans ?_
      refine Eq.trans ?_ (Module.Basis.finTwoPairingNeg_evaluation_apply_tmul
        (Pi.basisFun R (Fin 2)) 1 v w).symm
      simp }

/-- **The underlying modules of the evaluation functor**: its composite with the forgetful functor
to `R`-modules is monoidally isomorphic to the functor determined by the self-duality of `R²` with
matrix `!![0, 1; -1, 0]`, compatibly with the identifications of the images of one boundary point
with `R²`. -/
theorem exists_evaluationFunctor_comp_moduleFiberFunctor_iso :
    letI := M₂
    ∃ i : evaluationFunctor R ⋙ FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2) ≅
        TLCat.lift R (-2) (ModuleCat.of R (Fin 2 → R)) (finTwoPairingNeg_one_circle R),
      NatTrans.IsMonoidal i.hom ∧
        i.hom.app (TLCat.of 1) =
          ((FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2)).map
              (evaluationFunctorObjIso R).hom ≫ (standardModuleIso R).hom) ≫
            (TLCat.liftObjIso R (-2) (ModuleCat.of R (Fin 2 → R))
              (finTwoPairingNeg_one_circle R)).inv :=
  letI := M₂
  TLCat.lift_unique R (-2) (ModuleCat.of R (Fin 2 → R)) (finTwoPairingNeg_one_circle R) _ _
    ((evaluationFunctor_sendsSelfDuality R).comp (moduleFiberFunctor_sendsSelfDuality R))

end TauCeti.SpecialLinear
