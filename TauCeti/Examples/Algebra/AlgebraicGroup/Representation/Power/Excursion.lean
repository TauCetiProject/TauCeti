/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Projection
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.PointAction
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SumOfUnits

/-!
# Excursion operators of crossed cocycles and of a finite constant group

Let a finite group `Q` act on an affine group `N`, and let `η : Γ → Q` be a homomorphism. A crossed
cocycle `z` of `Γ` with values in `N(R)` gives the homomorphism `γ ↦ (z γ, η γ)` from `Γ` to the
points of `N ⋊ Q`. An `example` gives the values of its excursion operators.

Now let `Q` be a finite group, and let `q : Γ → Q` be a homomorphism. The constant group of `Q` is a
split extension of itself by the trivial group, so the coherent action of `q` on the modules
(`TauCeti.PowerRepAction.pointAction`) has excursion operators. This file computes the operator of a
coefficient of the regular representation: it tests whether `q γ = x`.

## Main results

* `TauCeti.ExcursionExample.isSplitExtension_trivialInclusion`: a finite constant group is a split
  extension of itself by the trivial group.
* `TauCeti.ExcursionExample.excursionOperator_coefficientDatum`: the operator is `1` if `q γ = x`,
  and `0` if not.
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat Opposite WithConv
open scoped TensorProduct MonoidAlgebra

universe u v

namespace TauCeti.ExcursionExample

open FGComoduleCat ConstantGroup PowerRepAction

variable {R : Type u} [CommRing R] {Q : Type u} [Group Q] [Finite Q] {Γ : Type v} [Monoid Γ]

/-- The excursion operators of a crossed cocycle `z` with values in the points of an affine group,
for an action `c` of a finite group `Q` and a homomorphism `η : Γ → Q`. The parameter `φ` is the
homomorphism `γ ↦ (z γ, η γ)` to the points of the semidirect product, and `ρ` is the action `c` as
a representation on the coordinate ring. -/
example {H : CommHopfAlgCat.{u} R} (c : Q →* Aut H) (ρ : Representation R Q H)
    (hρ : ∀ y x, ρ y x = (c y).asIso.hom.hom x) (η : Γ →* Q)
    (z : CrossedCocycle ((TauCeti.CommHopfAlgCat.pointsAction c R).comp η))
    (A : ExcursionDatum (action c).coordinateInl Γ) (r : R) :
    let φ := (semidirectPoint c R).comp z.toSemidirectHom
    ((pointLinear φ (action c).coordinateRightHom).excursionOperator
      (isSplitExtension_semidirectProduct c ρ hρ) (restrictMulRight_coordinateRightHom c)
        A).asHom.hom r = A.β.hom.hom.toLinearMap (pointEnd φ A.V A.γ (A.α.hom.hom.toLinearMap r)) :=
  excursionOperator_pointLinear_apply _ _ _ A r

variable (R Q) in
/-- The counit is the coordinate map of the inclusion of the trivial group. -/
noncomputable def trivialInclusion : .of R (coordinateRing R Q) ⟶ _root_.CommHopfAlgCat.of R R :=
  ofHom (Bialgebra.counitBialgHom R (coordinateRing R Q))

/-- The restriction of a function on the constant group to the translate of the trivial group by an
element is the value at this element. -/
theorem restrictMulRight_trivialInclusion (y : Q) (x : coordinateRing R Q) :
    (trivialInclusion R Q).hom.restrictMulRight (toPoints R Q y) x = eval R Q y x :=
  (CommSemiring.counit_apply R _).symm.trans
    ((BialgHom.counit_restrictMulRight (trivialInclusion R Q).hom (toPoints R Q y) x).trans
      (DFunLike.congr_fun (toPoints_apply R Q y) x))

variable (R Q) in
/-- A finite constant group is a split extension of itself by the trivial group. -/
theorem isSplitExtension_trivialInclusion :
    IsSplitExtension (trivialInclusion R Q).hom (toPoints R Q) (Representation.trivial R Q R) where
  bijective := by
    convert (functionAlgEquiv R Q).bijective using 1
    ext x y
    exact (restrictMulRight_trivialInclusion y x).trans (eval_apply R Q y x)
  restrictMulRight_eq y x := by
    rw [Representation.trivial_apply, restrictMulRight_trivialInclusion, ← toPoints_apply,
      ← BialgHom.counit_restrictMulLeft (trivialInclusion R Q).hom]
    exact CommSemiring.counit_apply R _

variable (q : Γ →* Q)

/-- An element of `Γ` moves an element `y` of `Q` in the regular representation to `q γ * y`. -/
theorem pointEnd_regularRep (γ : Unit → Γ) (y : Q) :
    pointEnd ((toPoints R Q).comp q) (regularRep R Q) γ (regularRepSingle R Q y) =
      regularRepSingle R Q (q (γ ()) * y) :=
  (LinearMap.congr_fun (pointEnd_def _ _ _) _).trans <|
    basePointsRepresentation_regularRepSingle (mapDomain_includeFactor_pointPower _ γ ()) y

private noncomputable def ofLinearMap
    {V W : (FGComoduleCat.isProjective.{u, u, u} R (_root_.CommHopfAlgCat.of R R)).FullSubcategory}
    (a : V.obj →ₗ[R] W.obj) : V ⟶ W :=
  ObjectProperty.homMk <| FGComoduleCat.ofFixed (Comodule.fixedSubcomodule_self_eq_top R _) a
    fun _ ↦ Comodule.mem_fixedSubcomodule.mpr <|
      Comodule.fixedSubcomodule_eq_top_iff.mp (Comodule.fixedSubcomodule_self_eq_top R _) _

private theorem ofLinearMap_hom
    {V W : (FGComoduleCat.isProjective.{u, u, u} R (_root_.CommHopfAlgCat.of R R)).FullSubcategory}
    (a : V.obj →ₗ[R] W.obj) : (ofLinearMap a).hom.hom.toLinearMap = a :=
  FGComoduleCat.ofFixed_hom_toLinearMap _ _ _

/-- The excursion datum of the regular representation of `Q`, of the element `1`, of the coefficient
at an element `x` of `Q`, and of an element of `Γ`. -/
noncomputable def coefficientDatum (x : Q) (γ : Γ) : ExcursionDatum (trivialInclusion R Q) Γ where
  I := Unit
  V := regularRep R Q
  α := ofLinearMap (V := 𝟙_ _)
    (W := (repDiagonalRestrictProjective (trivialInclusion R Q) Unit).obj (regularRep R Q))
    (LinearMap.toSpanSingleton R (regularRep R Q).obj (regularRepSingle R Q 1))
  β := ofLinearMap (W := 𝟙_ _)
    (V := (repDiagonalRestrictProjective (trivialInclusion R Q) Unit).obj (regularRep R Q))
    ((MonoidAlgebra.basis Q R).coord x)
  γ _ := γ

/-- **The operator of this datum tests whether `q γ = x`**: it is `1` if this holds, and `0` if it
does not hold. -/
theorem excursionOperator_coefficientDatum [DecidableEq Q] (x : Q) (γ : Γ) :
    (pointLinear ((toPoints R Q).comp q) (𝟙 _)).excursionOperator
      (isSplitExtension_trivialInclusion R Q) restrictMulRight_trivialInclusion
        (coefficientDatum x γ) = if q γ = x then 1 else 0 := by
  refine End.ext <| ModuleCat.hom_ext <| LinearMap.ext_ring ?_
  refine (excursionOperator_pointLinear_apply _ _ _ _ _).trans ?_
  have h1 : (coefficientDatum (R := R) x γ).α.hom.hom.toLinearMap (1 : R) =
      regularRepSingle R Q 1 :=
    (LinearMap.congr_fun (ofLinearMap_hom _) _).trans
      (LinearMap.toSpanSingleton_apply_one R (regularRep R Q).obj _)
  refine (LinearMap.congr_fun (ofLinearMap_hom _) _).trans ?_
  refine (congrArg (fun v ↦ (MonoidAlgebra.basis Q R).coord x
    (pointEnd ((toPoints R Q).comp q) (regularRep R Q) (fun _ ↦ γ) v)) h1).trans ?_
  refine (congrArg ((MonoidAlgebra.basis Q R).coord x)
    ((pointEnd_regularRep q (fun _ ↦ γ) 1).trans (regularRepSingle_def R Q _))).trans ?_
  have h2 : (MonoidAlgebra.basis Q R).coord x (MonoidAlgebra.single (q γ) 1) =
      if q γ = x then 1 else 0 := by
    rw [← MonoidAlgebra.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
    exact Finsupp.single_apply.trans (if_congr eq_comm rfl rfl)
  rw [mul_one]
  refine h2.trans ?_
  -- By definition the identity and the zero map in `End (𝟙_ _)` have the values `1` and `0` at `1`.
  split_ifs <;> rfl

/-- For the symmetric group on three letters over `ZMod 3`, with `Γ = Q`, the operator of a
transposition is `1` for the coefficient at this transposition, and `0` for the coefficient at the
identity. -/
-- Not over `ℤ`: there Lean finds `Linear.preadditiveIntLinear`, not the linear structure of
-- `ModuleCat ℤ`.
example :
    let T := pointLinear ((toPoints (ZMod 3) (Equiv.Perm (Fin 3))).comp (MonoidHom.id _)) (𝟙 _)
    let W := T.excursionOperator (isSplitExtension_trivialInclusion _ _)
      restrictMulRight_trivialInclusion
    let t := Equiv.swap (0 : Fin 3) 1
    W (coefficientDatum t t) = 1 ∧ W (coefficientDatum 1 t) = 0 :=
  ⟨(excursionOperator_coefficientDatum _ _ _).trans (ite_eq_left rfl),
    (excursionOperator_coefficientDatum _ _ _).trans (ite_eq_right (by decide))⟩

end TauCeti.ExcursionExample
