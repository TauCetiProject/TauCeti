/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.Root.Subgroup.Even
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Even

/-!
# The diagonal torus of `SO(q_{2n})` over every ring

Let `q_{2n}` be the standard split form of even rank `2n ≥ 2` over a commutative ring `R`, with no
assumption on `2`. Its special orthogonal group scheme is the kernel of the Dickson invariant
(`TauCeti.QuadraticOrthogonal.splitDicksonKernelGroupScheme`), which in characteristic two is
smaller than `ker(det) ⊆ O(q_{2n})`. The diagonal torus `diag(t₁, …, tₙ, tₙ⁻¹, …, t₁⁻¹)` of
`ker(det) ⊆ O(q_{2n})` (`TauCeti.AntidiagonalSpecialOrthogonal.splitFormDiagonalTorus`) is upper
triangular, and the upper triangular subgroup lies in `SO(q_{2n})`
(`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular.evenInclusion`). So the torus
factors through `SO(q_{2n})`, as a closed immersion over every `R`. It acts on the root subgroups
`TauCeti.AntidiagonalSpecialOrthogonal.splitEvenRootSubgroup` of `SO(q_{2n})` through the roots.

The torus is indexed by `Fin (2 * n / 2)`, as the torus of `ker(det) ⊆ O(q_l)` is by `Fin (l / 2)`.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `splitEvenDiagonalTorusCoordinateMap` and `splitEvenDiagonalTorus`: the coordinate morphism and
  the closed immersion of the diagonal torus into `SO(q_{2n})`.
* `splitEvenDiagonalTorus_comp_splitDicksonKernelInclusion`: the diagonal tori of `SO(q_{2n})` and
  of `ker(det)` agree in `O(q_{2n})`.
* `splitEvenDetKernelRestriction_comp_splitEvenDiagonalTorusCoordinateMap` and
  `splitEvenDetKernelRestriction_comp_splitEvenRootSubgroupCoordinateMap`: the diagonal tori and the
  root subgroups of `SO(q_{2n})` and of `ker(det)` agree in `ker(det)`.
* `splitEvenDiagonalTorusPoints`: the torus as a homomorphism of groups of Hopf points.
* `pointsMulEquiv_quotientPointsHom_splitEvenDiagonalTorusPoints`: on points, `t` goes to
  `diag(t₁, …, tₙ, tₙ⁻¹, …, t₁⁻¹)`.
* `SplitFormUpperTriangular.diagonalTorus_comp_evenInclusion`: the torus factors through the upper
  triangular subgroup.
* `splitEvenDiagonalTorusPoints_mul_splitEvenRootSubgroupPoints_mul_inv`: conjugation by the torus
  scales the root subgroup `x_α` by the root `α`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Definition C.2.10 (p. 317), for
  `SO(q) = ker D_q` in even rank.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the diagonal maximal tori of the
  orthogonal groups.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u w

variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]

/-! ### The closed immersion -/

/-- **The coordinate morphism of the diagonal torus of `SO(q_{2n})`**, over every commutative ring:
restriction of functions to the upper triangular subgroup, and then to its diagonal torus. Its
direction is opposite to the represented group-scheme morphism. -/
noncomputable def splitEvenDiagonalTorusCoordinateMap :
    QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n ⟶
      (DiagonalizableGroup.coordinateRing R
        (SplitTorus.characterGroup (ULift.{u} (Fin (2 * n / 2))))).obj :=
  SplitFormUpperTriangular.evenCoordinateMap R n ≫
    SplitFormUpperTriangular.diagonalTorusCoordinateMap R (2 * n)

/-- Restriction to the diagonal torus of `SO(q_{2n})` factors through the upper triangular
subgroup. -/
theorem splitEvenDiagonalTorusCoordinateMap_def :
    splitEvenDiagonalTorusCoordinateMap R n =
      SplitFormUpperTriangular.evenCoordinateMap R n ≫
        SplitFormUpperTriangular.diagonalTorusCoordinateMap R (2 * n) :=
  (rfl)

/-- Restricting functions from `O(q_{2n})` to `SO(q_{2n})` and then to the diagonal torus agrees
with restricting them to `ker(det)` and then to the diagonal torus. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_splitEvenDiagonalTorusCoordinateMap :
    CommHopfAlgCat.mkQuotient
        (QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
        (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n) ≫
        splitEvenDiagonalTorusCoordinateMap R n =
      CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
          (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n)
            (splitForm R (2 * n))) ≫
        splitFormDiagonalTorusCoordinateMap R (2 * n) := by
  rw [splitEvenDiagonalTorusCoordinateMap_def,
    SplitFormUpperTriangular.mkQuotient_comp_evenCoordinateMap_assoc,
    SplitFormUpperTriangular.coordinateMap_comp_diagonalTorusCoordinateMap]

/-- Restricting functions from `ker(det) ⊆ O(q_{2n})` to `SO(q_{2n})` and then to the diagonal torus
is restricting them to the diagonal torus. -/
@[reassoc (attr := simp)]
theorem splitEvenDetKernelRestriction_comp_splitEvenDiagonalTorusCoordinateMap :
    QuadraticOrthogonal.splitEvenDetKernelRestriction R n ≫
        splitEvenDiagonalTorusCoordinateMap R n =
      splitFormDiagonalTorusCoordinateMap R (2 * n) :=
  QuadraticOrthogonal.splitEvenDetKernelRestriction_comp
    (mkQuotient_comp_splitEvenDiagonalTorusCoordinateMap R n)

variable {n} in
/-- Restricting functions from `ker(det) ⊆ O(q_{2n})` to `SO(q_{2n})` and then to a root subgroup is
restricting them to the root subgroup. -/
@[reassoc (attr := simp)]
theorem splitEvenDetKernelRestriction_comp_splitEvenRootSubgroupCoordinateMap
    (α : SplitFormRootIndex (2 * n)) :
    QuadraticOrthogonal.splitEvenDetKernelRestriction R n ≫ splitEvenRootSubgroupCoordinateMap α R =
      splitFormRootSubgroupCoordinateMap α R :=
  QuadraticOrthogonal.splitEvenDetKernelRestriction_comp
    (mkQuotient_comp_splitEvenRootSubgroupCoordinateMap α R)

/-- The coordinate morphism of the diagonal torus of `SO(q_{2n})` is surjective. -/
theorem splitEvenDiagonalTorusCoordinateMap_surjective :
    Function.Surjective (splitEvenDiagonalTorusCoordinateMap R n).hom := by
  rw [splitEvenDiagonalTorusCoordinateMap_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact (SplitFormUpperTriangular.diagonalTorusCoordinateMap_surjective R (2 * n)).comp
    (SplitFormUpperTriangular.evenCoordinateMap_surjective R n)

/-- **The diagonal torus of `SO(q_{2n})`**, as a group-scheme morphism from the split torus of rank
`2n / 2 = n`, over every commutative ring. -/
noncomputable def splitEvenDiagonalTorus :
    SplitTorus.groupScheme R (ULift.{u} (Fin (2 * n / 2))) ⟶
      QuadraticOrthogonal.splitDicksonKernelGroupScheme R n :=
  eqToHom
      (DiagonalizableGroup.groupScheme_def R
        (SplitTorus.characterGroup (ULift.{u} (Fin (2 * n / 2))))) ≫
    (hopfSpec (CommRingCat.of R)).map (splitEvenDiagonalTorusCoordinateMap R n).op

/-- The diagonal torus of `SO(q_{2n})` is relative spectrum applied contravariantly to its
coordinate morphism. -/
theorem splitEvenDiagonalTorus_def :
    splitEvenDiagonalTorus R n =
      eqToHom
          (DiagonalizableGroup.groupScheme_def R
            (SplitTorus.characterGroup (ULift.{u} (Fin (2 * n / 2))))) ≫
        (hopfSpec (CommRingCat.of R)).map (splitEvenDiagonalTorusCoordinateMap R n).op :=
  (rfl)

/-- **The diagonal torus is a closed subgroup scheme of `SO(q_{2n})`.** -/
instance isClosedImmersion_splitEvenDiagonalTorus :
    IsClosedImmersion (splitEvenDiagonalTorus R n).hom.hom.left := by
  rw [splitEvenDiagonalTorus_def]
  exact (CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_iff
    (DiagonalizableGroup.groupScheme_def R
      (SplitTorus.characterGroup (ULift.{u} (Fin (2 * n / 2))))) _).mpr
    (splitEvenDiagonalTorusCoordinateMap_surjective R n)

/-- **The diagonal tori of `SO(q_{2n})` and of `ker(det)` agree in `O(q_{2n})`.** -/
@[reassoc (attr := simp)]
theorem splitEvenDiagonalTorus_comp_splitDicksonKernelInclusion :
    splitEvenDiagonalTorus R n ≫ QuadraticOrthogonal.splitDicksonKernelInclusion R n =
      splitFormDiagonalTorus R (2 * n) ≫
        CommHopfAlgCat.quotientSpecMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
          (QuadraticOrthogonal.definingHopfIdeal_le_detKernelHopfIdeal R (2 * n)
            (splitForm R (2 * n))) := by
  simpa only [splitEvenDiagonalTorus_def, splitFormDiagonalTorus_def,
    QuadraticOrthogonal.splitDicksonKernelInclusion_def, CommHopfAlgCat.kernelSpecι_def,
    CommHopfAlgCat.quotientSpecι_def, CommHopfAlgCat.quotientSpecMapOfLe_def, op_comp,
    Functor.map_comp, Category.assoc] using
    congrArg (fun f ↦ eqToHom (DiagonalizableGroup.groupScheme_def R _) ≫
        (hopfSpec (CommRingCat.of R)).map f.op)
      (mkQuotient_comp_splitEvenDiagonalTorusCoordinateMap R n)

/-- **The diagonal torus of `SO(q_{2n})` factors through its upper triangular subgroup.** -/
@[reassoc (attr := simp)]
theorem SplitFormUpperTriangular.diagonalTorus_comp_evenInclusion :
    SplitFormUpperTriangular.diagonalTorus R (2 * n) ≫
        SplitFormUpperTriangular.evenInclusion R n = splitEvenDiagonalTorus R n := by
  simp only [SplitFormUpperTriangular.diagonalTorus_def, SplitFormUpperTriangular.evenInclusion_def,
    splitEvenDiagonalTorus_def, splitEvenDiagonalTorusCoordinateMap_def, op_comp, Functor.map_comp,
    Category.assoc]

/-! ### Points and the action on the root subgroups -/

section Points

variable {R n} {A : Type w} [CommRing A] [Algebra R A]

variable (R n A) in
/-- The diagonal-torus homomorphism of `SO(q_{2n})` on `A`-points. -/
noncomputable def splitEvenDiagonalTorusPoints :
    WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (2 * n / 2)) →₀ ℤ)) →ₐ[R] A) →*
      WithConv (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n →ₐ[R] A) :=
  ((CommHopfAlgCat.Hom.mapPointsFunctor (splitEvenDiagonalTorusCoordinateMap R n)).app
    (CommAlgCat.of R A)).hom

/-- `splitEvenDiagonalTorusPoints` is the component of the point map of
`splitEvenDiagonalTorusCoordinateMap`. -/
theorem splitEvenDiagonalTorusPoints_apply
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (2 * n / 2)) →₀ ℤ)) →ₐ[R] A)) :
    splitEvenDiagonalTorusPoints R n A t =
      (CommHopfAlgCat.Hom.mapPointsFunctor (splitEvenDiagonalTorusCoordinateMap R n)).app
        (CommAlgCat.of R A) t :=
  (rfl)

variable (R n A) in
/-- Pre-composition with the coordinate morphism of the diagonal torus of `SO(q_{2n})` is the
homomorphism `splitEvenDiagonalTorusPoints`. -/
theorem mapDomain_splitEvenDiagonalTorusCoordinateMap :
    BialgHom.mapDomain (A := A) (splitEvenDiagonalTorusCoordinateMap R n).hom =
      splitEvenDiagonalTorusPoints R n A :=
  -- The components of `mapPointsFunctor` are the maps `BialgHom.mapDomain` by definition.
  MonoidHom.ext fun p ↦ (splitEvenDiagonalTorusPoints_apply p).symm

/-- **The matrix of a point of the diagonal torus of `SO(q_{2n})`**: under the inclusion of
`SO(q_{2n})` into `O(q_{2n})`, the point `splitEvenDiagonalTorusPoints R n A t` has matrix
`diag(t₁, …, tₙ, tₙ⁻¹, …, t₁⁻¹)`. -/
@[simp↓]
theorem pointsMulEquiv_quotientPointsHom_splitEvenDiagonalTorusPoints
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (2 * n / 2)) →₀ ℤ)) →ₐ[R] A)) :
    (QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A
        (CommHopfAlgCat.quotientPointsHom _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A) (splitEvenDiagonalTorusPoints R n A t)) : GL (Fin (2 * n)) A) =
      GeneralLinearGroup.diagonal fun i ↦
        torusCharacter (SplitTorus.pointsMulEquiv t) (diagonalTorusWeight.{u} (2 * n) i) := by
  rw [splitEvenDiagonalTorusPoints_apply,
    QuadraticOrthogonal.coe_pointsMulEquiv_quotientPointsHom_of_mkQuotient_comp _ _ _
      (mkQuotient_comp_splitEvenDiagonalTorusCoordinateMap R n),
    ← splitFormDiagonalTorusPoints_apply, detKernelPointsMulEquiv_splitFormDiagonalTorusPoints]

/-- **The diagonal torus acts on each root subgroup of `SO(q_{2n})` through its root**: conjugation
by a point `t` of the diagonal torus scales the parameter of `x_α` by the value at `t` of the
character `α`. -/
theorem splitEvenDiagonalTorusPoints_mul_splitEvenRootSubgroupPoints_mul_inv
    (α : SplitFormRootIndex (2 * n))
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (2 * n / 2)) →₀ ℤ)) →ₐ[R] A))
    (c : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    splitEvenDiagonalTorusPoints R n A t * splitEvenRootSubgroupPoints α R c *
        (splitEvenDiagonalTorusPoints R n A t)⁻¹ =
      splitEvenRootSubgroupPoints α R
        ((AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).symm <|
          Multiplicative.ofAdd
            (((DiagonalizableGroup.charOfPoint t.ofConv
                (SplitTorus.weightCharacter α.root.{u}) : Aˣ) : A) *
              Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv c))) := by
  -- The matrix of a point of `SO(q_{2n})`, as an injective group homomorphism.
  let m : WithConv (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n →ₐ[R] A) →*
      GL (Fin (2 * n)) A :=
    (QuadraticOrthogonal.pointsSubgroup R (2 * n) (splitForm R (2 * n)) A).subtype.comp
      ((QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).toMonoidHom.comp
        (CommHopfAlgCat.quotientPointsHom _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A)).hom)
  have hm : Function.Injective m :=
    Subtype.val_injective.comp
      ((QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).injective.comp
        (CommHopfAlgCat.quotientPointsHom_injective _ _ _))
  -- The matrix of a point of `ker(det)`.
  let m' := (QuadraticOrthogonal.detKernelPointsSubgroup R (2 * n) (splitForm R (2 * n))
    A).subtype.comp
      (QuadraticOrthogonal.detKernelPointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).toMonoidHom
  have ht : m (splitEvenDiagonalTorusPoints R n A t) =
      m' (splitFormDiagonalTorusPoints R (2 * n) A t) := by
    rw [splitEvenDiagonalTorusPoints_apply, splitFormDiagonalTorusPoints_apply]
    exact QuadraticOrthogonal.coe_pointsMulEquiv_quotientPointsHom_of_mkQuotient_comp _ _ _
      (mkQuotient_comp_splitEvenDiagonalTorusCoordinateMap R n) t
  have hc (p : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
      m (splitEvenRootSubgroupPoints α R p) = m' (splitFormRootSubgroupPoints α R p) := by
    have h := QuadraticOrthogonal.coe_pointsMulEquiv_quotientPointsHom_of_mkQuotient_comp _ _ _
      (mkQuotient_comp_splitEvenRootSubgroupCoordinateMap α R) (A := A) p
    rwa [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply (splitEvenRootSubgroupCoordinateMap α R),
      ← splitEvenRootSubgroupPoints_apply,
      mapPointsFunctor_splitFormRootSubgroupCoordinateMap_app] at h
  apply hm
  rw [map_mul, map_mul, map_inv, ht, hc, hc, ← map_inv, ← map_mul, ← map_mul,
    splitFormDiagonalTorusPoints_mul_splitFormRootSubgroupPoints_mul_inv]

end Points

end TauCeti.AntidiagonalSpecialOrthogonal
