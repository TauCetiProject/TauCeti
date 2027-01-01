/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Even
public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.BaseChange.Split
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.RingTheory.Localization.UnitLifting

/-!
# Smoothness and connectedness of the upper triangular subgroup of `ker(det) ⊆ O(q_l)`

Let `q_l` be the standard split form on `Rˡ` over a commutative ring `R`, with no assumption on `2`,
and `B` the upper triangular subgroup scheme of `ker(det) ⊆ O(q_l)`
(`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular.groupScheme`). This file proves
that `B` commutes with every base change, is smooth over `R`, and is geometrically connected when
`R` is a field. So over every field, including characteristic two, it is a smooth, connected,
solvable closed subgroup (`TauCeti.HopfIdeal.IsBorelCandidate`). It is maximal among them, that is,
a Borel subgroup, by
`TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Borel`.

Both properties come from the lifting of points of `B` along surjective ring homomorphisms along
which units lift
(`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular.mapValue_surjective`).

* Units lift along the quotient by a square-zero ideal, so the coordinate algebra is formally
  smooth.
* Let `H` be the coordinate algebra over a field `K`. The polynomial ring `K[X_h : h ∈ H]`,
  localized at the polynomials whose value in `H` is a unit, is a domain that maps onto `H`, and
  units lift along this map. The universal point of `B` lifts to it, which embeds `H` in a domain.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular`:

* `coordinateHopfAlgebraBaseChangeIso`: base change of the upper triangular subgroup.
* `map_baseChangeHopfIdeal_orthogonalHopfIdeal` and `map_baseChangeHopfIdeal_evenHopfIdeal`: base
  change of its Hopf ideals in the coordinate Hopf algebras of `ker(det) ⊆ O(q_l)` and, for
  `l = 2n`, of `SO(q_{2n})`.
* `instSmoothCoordinateHopfAlgebra`: the upper triangular subgroup is smooth over every commutative
  ring.
* `isDomain_coordinateHopfAlgebra` and
  `geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra`: over a field it is integral
  and geometrically connected.
* `isBorelCandidate_orthogonalHopfIdeal` and `isBorelCandidate_evenHopfIdeal`: over a field the
  upper triangular subgroups of `ker(det) ⊆ O(q_l)` and of `SO(q_{2n})` are smooth, geometrically
  connected and geometrically solvable.
* `smoothCommHopfAlgProperty_quotient_of_comapOfSurjective_eq` and
  `isBorelCandidate_of_comapOfSurjective_eq`: the general forms, for a closed subgroup of any
  quotient of `O(GL_l)` with the same inverse image in `O(GL_l)`.

## References

* The Stacks Project, Tags 00TH and 00TN, for formal smoothness and smooth algebras.
-/

public section

open CategoryTheory WithConv
open TauCeti.QuadraticForm (splitForm coefficientMatrix_splitForm_map)

namespace TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular

open scoped TensorProduct

universe u v

/-! ### Base change -/

section BaseChange

variable (R : Type u) [CommRing R] (l : ℕ) (K : Type max u v) [CommRing K] [Algebra R K]

/-- The general-linear base-change isomorphism carries the base-changed defining Hopf ideal of the
upper triangular subgroup of `ker(det) ⊆ O(q_l)` onto its defining Hopf ideal over the new base. -/
theorem map_baseChangeHopfIdeal_definingHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (definingHopfIdeal R l)).map
        (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K l).hom.hom =
      definingHopfIdeal K l := by
  rw [definingHopfIdeal_def, definingHopfIdeal_def, CommHopfAlgCat.baseChangeHopfIdeal_sup,
    HopfIdeal.map_sup, QuadraticOrthogonal.map_baseChangeHopfIdeal_detKernelHopfIdeal
      (coefficientMatrix_splitForm_map R l K),
    GeneralLinear.UpperTriangular.map_baseChangeHopfIdeal_definingHopfIdeal]

/-- **Base change of the upper triangular subgroup of `ker(det) ⊆ O(q_l)`**: scalar extension of its
coordinate Hopf algebra along `R → K` is canonically its coordinate Hopf algebra over `K`. -/
noncomputable def coordinateHopfAlgebraBaseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R l) ≅ coordinateHopfAlgebra K l :=
  CommHopfAlgCat.quotientBaseChangeIsoOfMapEq (definingHopfIdeal R l) (definingHopfIdeal K l)
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K l)
    (map_baseChangeHopfIdeal_definingHopfIdeal R l K)

/-- The base-change isomorphism commutes with the quotient maps from the coordinate Hopf algebras
of `GL_l` over `R` and over `K`. -/
@[reassoc (attr := simp)]
theorem baseChangeMap_mkQuotient_comp_coordinateHopfAlgebraBaseChangeIso_hom :
    CommHopfAlgCat.baseChangeMap (K := K)
          (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
            (definingHopfIdeal R l)) ≫
        (coordinateHopfAlgebraBaseChangeIso R l K).hom =
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K l).hom ≫
        CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K l)
          (definingHopfIdeal K l) :=
  CommHopfAlgCat.baseChangeMap_mkQuotient_comp_quotientBaseChangeIsoOfMapEq_hom
    (definingHopfIdeal R l) (definingHopfIdeal K l)
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso R K l)
    (map_baseChangeHopfIdeal_definingHopfIdeal R l K)

/-- The base-change isomorphism of `ker(det) ⊆ O(q_l)` carries the scalar extension of the Hopf
ideal of the upper triangular subgroup to the corresponding Hopf ideal over the new base. -/
@[simp]
theorem map_baseChangeHopfIdeal_orthogonalHopfIdeal :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) (orthogonalHopfIdeal R l)).map
        (QuadraticOrthogonal.detKernelCoordinateHopfAlgebraBaseChangeIso
          (coefficientMatrix_splitForm_map R l K)).hom.hom =
      orthogonalHopfIdeal K l := by
  -- The generators are the restrictions of the base-changed generators of the upper triangular
  -- Hopf ideal of `GL_l`.
  refine CommHopfAlgCat.map_baseChangeHopfIdeal_of_toIdeal_eq_span
    (orthogonalHopfIdeal R l) (orthogonalHopfIdeal K l) _
    (orthogonalHopfIdeal_toIdeal R l) (orthogonalHopfIdeal_toIdeal K l) ?_
  rw [Set.image_image, ← GeneralLinear.UpperTriangular.image_definingRelationSet_baseChange R K,
    Set.image_image]
  exact Set.image_congr fun x _ ↦
    QuadraticOrthogonal.detKernelCoordinateHopfAlgebraBaseChangeIso_hom_tmul_mkQuotient
      (coefficientMatrix_splitForm_map R l K) 1 x

/-- The base-change isomorphism of `SO(q_{2n})` carries the scalar extension of the Hopf ideal of
the upper triangular subgroup to the corresponding Hopf ideal over the new base. -/
@[simp]
theorem map_baseChangeHopfIdeal_evenHopfIdeal (n : ℕ) [NeZero n] (S : Type max u v) [CommRing S]
    [Algebra R S] :
    (CommHopfAlgCat.baseChangeHopfIdeal (K := S) (evenHopfIdeal R n)).map
        (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso R n S).hom.hom =
      evenHopfIdeal S n := by
  refine CommHopfAlgCat.map_baseChangeHopfIdeal_of_toIdeal_eq_span
    (evenHopfIdeal R n) (evenHopfIdeal S n) _
    (evenHopfIdeal_toIdeal R n) (evenHopfIdeal_toIdeal S n) ?_
  rw [Set.image_image, ← GeneralLinear.UpperTriangular.image_definingRelationSet_baseChange R S,
    Set.image_image]
  refine Set.image_congr fun x _ ↦ ?_
  rw [QuadraticOrthogonal.splitDicksonKernelRestriction_def,
    QuadraticOrthogonal.splitDicksonKernelRestriction_def,
    _root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply]
  exact
    QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebraBaseChangeIso_hom_tmul_mkQuotient
      R n S 1 x

end BaseChange

/-! ### Smoothness -/

section Smooth

variable (R : Type u) [CommRing R] (l : ℕ)

/-- The coordinate algebra of the upper triangular subgroup of `ker(det) ⊆ O(q_l)` is formally
smooth over every commutative ring. -/
private instance instFormallySmoothCoordinateHopfAlgebra :
    Algebra.FormallySmooth R (coordinateHopfAlgebra R l) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  -- Units lift across a square-zero quotient.
  have hu := IsLocalRing.surjective_units_map_of_local_ringHom (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective ⟨fun _ ↦ (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).mp⟩
  obtain ⟨g, hg⟩ := mapValue_surjective R l (Ideal.Quotient.mkₐ R I)
    (Ideal.Quotient.mkₐ_surjective R I) hu (toConv f)
  exact ⟨g.ofConv, toConv_injective ((AlgHom.mapValue_apply _ _).symm.trans hg)⟩

/-- **The upper triangular subgroup of `ker(det) ⊆ O(q_l)` is smooth** over every commutative
ring. -/
instance instSmoothCoordinateHopfAlgebra : Algebra.Smooth R (coordinateHopfAlgebra R l) := by
  let _ : Algebra.FinitePresentation R (coordinateHopfAlgebra R l) :=
    Algebra.FinitePresentation.quotient (definingHopfIdeal_toIdeal_fg R l)
  exact ⟨inferInstance, inferInstance⟩

/-- The coordinate Hopf algebra of the upper triangular subgroup of `ker(det) ⊆ O(q_l)` satisfies
the smoothness object property. -/
theorem smoothCommHopfAlgProperty_coordinateHopfAlgebra :
    smoothCommHopfAlgProperty R (coordinateHopfAlgebra R l) := by
  rw [smoothCommHopfAlgProperty_iff]
  infer_instance

variable {R l} in
/-- **Smoothness in a quotient of `O(GL_l)`**: let `f : O(GL_l) → H` be a surjection of commutative
Hopf algebras over any commutative ring. A closed subgroup of the group of `H` whose inverse image
in `O(GL_l)` is the defining Hopf ideal of the upper triangular subgroup of `ker(det) ⊆ O(q_l)` is
smooth. -/
theorem smoothCommHopfAlgProperty_quotient_of_comapOfSurjective_eq {H : CommHopfAlgCat.{u} R}
    (f : GeneralLinear.coordinateHopfAlgebra R l ⟶ H) (hf : Function.Surjective f.hom)
    (I : HopfIdeal R H) (hI : I.comapOfSurjective f.hom hf = definingHopfIdeal R l) :
    smoothCommHopfAlgProperty R (CommHopfAlgCat.quotient H I) := by
  refine (smoothCommHopfAlgProperty R).prop_of_iso (f.quotientIsoOfSurjective hf I) ?_
  rw [hI]
  exact smoothCommHopfAlgProperty_coordinateHopfAlgebra R l

end Smooth

/-! ### Connectedness -/

section Connected

variable (l : ℕ)

/-- **The coordinate algebra of the upper triangular subgroup of `ker(det) ⊆ O(q_l)` is a domain**
over every domain. -/
instance isDomain_coordinateHopfAlgebra (K : Type u) [CommRing K] [IsDomain K] :
    IsDomain (coordinateHopfAlgebra K l) := by
  obtain ⟨D, _, _, f, _, hf, hu⟩ :=
    exists_isDomain_algHom_surjective_units K (coordinateHopfAlgebra K l)
  -- The universal point lifts to a point with values in `D`, which splits `D → O(B)`.
  obtain ⟨g, hg⟩ := mapValue_surjective K l f hf hu (toConv (AlgHom.id K _))
  rw [AlgHom.mapValue_apply] at hg
  have hinj : Function.Injective g.ofConv :=
    Function.LeftInverse.injective (g := f) fun x ↦ DFunLike.congr_fun (toConv_injective hg) x
  exact hinj.isDomain g.ofConv.toRingHom

/-- **The upper triangular subgroup of `ker(det) ⊆ O(q_l)` is geometrically connected** over every
field. -/
theorem geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra (k : Type u) [Field k] :
    geometricallyConnectedCommHopfAlgProperty k (coordinateHopfAlgebra k l) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro K _ _
  let e := (Algebra.TensorProduct.comm k (coordinateHopfAlgebra k l) K).toRingEquiv.trans
    (CommHopfAlgCat.ofIso (coordinateHopfAlgebraBaseChangeIso k l K)).toAlgEquiv.toRingEquiv
  exact (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff.mpr inferInstance

variable {l} in
/-- **Borel candidates in a quotient of `O(GL_l)`**: let `f : O(GL_l) → H` be a surjection of finite
type commutative Hopf algebras over a field. A closed subgroup of the group of `H` whose inverse
image in `O(GL_l)` is the defining Hopf ideal of the upper triangular subgroup of
`ker(det) ⊆ O(q_l)` is smooth, geometrically connected and geometrically solvable. -/
theorem isBorelCandidate_of_comapOfSurjective_eq {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (f : FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k l) ⟶ H)
    (hf : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom f)) (I : HopfIdeal k H.obj)
    (hI : I.comapOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom f) hf =
      definingHopfIdeal k l) :
    HopfIdeal.IsBorelCandidate k H I := by
  refine (HopfIdeal.isBorelCandidate_comapOfSurjective_iff f hf I).mp ?_
  rw [hI]
  exact HopfIdeal.IsBorelCandidate.mk (smoothCommHopfAlgProperty_coordinateHopfAlgebra k l)
    (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra l k)
    ((geometricallySolvablePointsCommHopfAlgProperty_iff _ _).mpr (isSolvable_points k l))

/-- **The upper triangular subgroup of `ker(det) ⊆ O(q_l)` is a Borel candidate** over every field:
it is smooth, geometrically connected and geometrically solvable. -/
theorem isBorelCandidate_orthogonalHopfIdeal (k : Type u) [Field k] :
    HopfIdeal.IsBorelCandidate k
      (FiniteTypeCommHopfAlgCat.of k
        (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra k l (splitForm k l)))
      (orthogonalHopfIdeal k l) := by
  refine isBorelCandidate_of_comapOfSurjective_eq
    (FiniteTypeCommHopfAlgCat.ofHom (CommHopfAlgCat.mkQuotient _
      (QuadraticOrthogonal.detKernelHopfIdeal k l (splitForm k l))).hom)
    (CommHopfAlgCat.mkQuotient_surjective _ _) _ ?_
  simp only [FiniteTypeCommHopfAlgCat.toBialgHom_ofHom]
  exact comapOfSurjective_orthogonalHopfIdeal k l

/-- **The upper triangular subgroup of `SO(q_{2n})` is a Borel candidate** over every field: it is
smooth, geometrically connected and geometrically solvable. -/
theorem isBorelCandidate_evenHopfIdeal (k : Type u) [Field k] (n : ℕ) [NeZero n] :
    HopfIdeal.IsBorelCandidate k
      (FiniteTypeCommHopfAlgCat.of k
        (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra k n))
      (evenHopfIdeal k n) := by
  refine isBorelCandidate_of_comapOfSurjective_eq
    (FiniteTypeCommHopfAlgCat.ofHom (QuadraticOrthogonal.splitDicksonKernelRestriction k n).hom)
    (QuadraticOrthogonal.splitDicksonKernelRestriction_surjective k n) _ ?_
  simp only [FiniteTypeCommHopfAlgCat.toBialgHom_ofHom]
  exact comapOfSurjective_evenHopfIdeal k n

end Connected

end TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular
