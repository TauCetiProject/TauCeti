/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.Root.Matrix
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.Torus

/-!
# Integral root subgroups of `ker(det) ⊆ O(q_l)`

Let `q_l` be the standard split form on `Rˡ` (`TauCeti.QuadraticForm.splitForm`), over any
commutative ring `R`, with no assumption on `2`. For each root index `α`
(`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormRootIndex`) the root matrices `x_α(a)`
(`TauCeti.AntidiagonalSpecialOrthogonal.splitFormRootMatrix`) give a homomorphism
`x_α : 𝔾ₐ → ker(det) ⊆ O(q_l)` of affine group schemes over `R`. For odd `l` its target is the
special orthogonal group scheme `SO(q_l)`. Each `x_α` is a closed immersion, and the diagonal torus
(`TauCeti.AntidiagonalSpecialOrthogonal.splitFormDiagonalTorus`) scales its parameter through the
root `w_i - w_j`: for `n = l / 2` these are the roots `±ε_i ± ε_j` and, for odd `l`, the short roots
`±ε_i`.

The construction of the group-scheme morphism follows the long root subgroups of `SO_l^J`
(`TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.RootSubgroup`): the homomorphism on
algebra-valued points determines the coordinate morphism, whose values on the matrix coordinates are
read off at the generic point, and one matrix entry shows that it is surjective.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `splitFormRootPoints`: the homomorphism `a ↦ x_α(a)` on points.
* `splitFormRootSubgroupCoordinateMap` and `splitFormRootSubgroup`: the coordinate morphism and the
  closed immersion `𝔾ₐ → ker(det) ⊆ O(q_l)`.
* `splitFormDiagonalTorusPoints_mul_splitFormRootSubgroupPoints_mul_inv`: the torus acts through
  the root `SplitFormRootIndex.root`.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the root subgroups of the
  orthogonal groups in the antidiagonal model.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u v w

variable {l : ℕ} (α : SplitFormRootIndex l)

/-! ### The homomorphism on points -/

section Points

variable (A : Type w) [CommRing A]

/-- The root subgroup `a ↦ x_α(a)` as a homomorphism into `GL_l(A)`. -/
def splitFormRootHom : Multiplicative A →* GL (Fin l) A where
  toFun a :=
    ⟨splitFormRootMatrix α a.toAdd, splitFormRootMatrix α (-a.toAdd),
      by rw [← splitFormRootMatrix_add, add_neg_cancel, splitFormRootMatrix_zero],
      by rw [← splitFormRootMatrix_add, neg_add_cancel, splitFormRootMatrix_zero]⟩
  map_one' := Units.ext (splitFormRootMatrix_zero α)
  map_mul' a b := Units.ext (splitFormRootMatrix_add α a.toAdd b.toAdd)

variable {A}

/-- The matrix of `splitFormRootHom` at `a` is `x_α(a)`. -/
@[simp]
theorem coe_splitFormRootHom (a : Multiplicative A) :
    (splitFormRootHom α A a : Matrix (Fin l) (Fin l) A) = splitFormRootMatrix α a.toAdd :=
  (rfl)

variable (R : Type u) [CommRing R] [Algebra R A]

/-- The root subgroup lands in the points of `ker(det) ⊆ O(q_l)`. -/
theorem splitFormRootHom_mem_detKernelPointsSubgroup (a : Multiplicative A) :
    splitFormRootHom α A a ∈
      QuadraticOrthogonal.detKernelPointsSubgroup R l (splitForm R l) A := by
  refine (QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff _).mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [coe_splitFormRootHom, splitForm_splitFormRootMatrix_mulVec]
  · rw [coe_splitFormRootHom, det_splitFormRootMatrix]

/-- **The root subgroup on points**, `a ↦ x_α(a)`, as a homomorphism into the points of
`ker(det) ⊆ O(q_l)`. -/
noncomputable def splitFormRootPoints :
    Multiplicative A →* QuadraticOrthogonal.detKernelPointsSubgroup R l (splitForm R l) A :=
  (splitFormRootHom α A).codRestrict _ (splitFormRootHom_mem_detKernelPointsSubgroup α R)

/-- The invertible matrix of `splitFormRootPoints` at `a` is `splitFormRootHom` at `a`. -/
@[simp]
theorem coe_splitFormRootPoints (a : Multiplicative A) :
    (splitFormRootPoints α R a : GL (Fin l) A) = splitFormRootHom α A a :=
  (rfl)

end Points

/-! ### Hopf points and the group-scheme morphism -/

section HopfPoints

variable (R : Type u) [CommRing R] {A : Type w} [CommRing A] [Algebra R A]
variable {B : Type v} [CommRing B] [Algebra R B]

/-- The root subgroup on Hopf points: an `A`-point of `𝔾ₐ` goes to the `A`-point of
`ker(det) ⊆ O(q_l)` given by its root matrix. -/
noncomputable def splitFormRootSubgroupPoints :
    WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A) →*
      WithConv (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l) →ₐ[R] A) :=
  (QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A).symm.toMonoidHom.comp
    ((splitFormRootPoints α R).comp
      (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).toMonoidHom)

/-- Under the point equivalence of `ker(det) ⊆ O(q_l)`, a root point is the root matrix of its
additive parameter. -/
@[simp↓]
theorem detKernelPointsMulEquiv_splitFormRootSubgroupPoints
    (p : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A
        (splitFormRootSubgroupPoints α R p) =
      splitFormRootPoints α R (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) p) :=
  MulEquiv.apply_symm_apply _ _

/-- The root subgroup on Hopf points is natural in the value algebra. -/
theorem mapValue_splitFormRootSubgroupPoints (φ : A →ₐ[R] B)
    (p : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AlgHom.mapValue (H := QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l)) φ
        (splitFormRootSubgroupPoints α R p) =
      splitFormRootSubgroupPoints α R
        (AlgHom.mapValue (H := AdditiveGroup.coordinateHopfAlgebra R) φ p) := by
  apply (QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) B).injective
  apply Subtype.ext
  rw [QuadraticOrthogonal.coe_detKernelPointsMulEquiv_mapValue,
    detKernelPointsMulEquiv_splitFormRootSubgroupPoints,
    detKernelPointsMulEquiv_splitFormRootSubgroupPoints]
  apply Units.ext
  ext a b
  rw [Matrix.GeneralLinearGroup.map_apply, coe_splitFormRootPoints, coe_splitFormRootPoints,
    coe_splitFormRootHom, coe_splitFormRootHom, AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue]
  exact congrFun₂ (map_splitFormRootMatrix α (φ : A →+* B) _) a b

/-- The natural transformation of group-valued points given by the root subgroup. -/
noncomputable def splitFormRootSubgroupPointsMap :
    HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
      HopfAlgebra.pointsFunctor (R := R)
        (H := QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l)) where
  app A := GrpCat.ofHom (splitFormRootSubgroupPoints α R (A := A))
  naturality _ _ φ := by
    ext p
    exact (mapValue_splitFormRootSubgroupPoints α R φ.hom p).symm

/-- A component of the natural root points map is the root point homomorphism. -/
@[simp]
theorem splitFormRootSubgroupPointsMap_app (A : CommAlgCat.{w} R) :
    (splitFormRootSubgroupPointsMap α R).app A = GrpCat.ofHom (splitFormRootSubgroupPoints α R) :=
  (rfl)

end HopfPoints

section Scheme

variable (R : Type u) [CommRing R]

/-- **The coordinate morphism of the root subgroup** `x_α : 𝔾ₐ → ker(det) ⊆ O(q_l)`, recovered from
its natural action on points. -/
noncomputable def splitFormRootSubgroupCoordinateMap :
    QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l) ⟶
      AdditiveGroup.coordinateHopfAlgebra R :=
  CommHopfAlgCat.homOfPointsMap (splitFormRootSubgroupPointsMap.{u, u} α R)

/-- Over any value-algebra universe, the root coordinate morphism induces the root point
homomorphism. -/
@[simp↓]
theorem mapPointsFunctor_splitFormRootSubgroupCoordinateMap_app (A : CommAlgCat.{w} R)
    (p : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor (splitFormRootSubgroupCoordinateMap α R)).app A p =
      splitFormRootSubgroupPoints α R p := by
  rw [splitFormRootSubgroupCoordinateMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app,
    splitFormRootSubgroupPointsMap_app]
  -- Applying `GrpCat.ofHom (splitFormRootSubgroupPoints α R)` is applying
  -- `splitFormRootSubgroupPoints α R`; `GrpCat.ofHom_apply` does not fire because the source is
  -- spelled `pointsFunctor.obj`.
  refine (mapValue_splitFormRootSubgroupPoints α R p.ofConv _).trans ?_
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- Pre-composition with the coordinate morphism of a root subgroup of `ker(det) ⊆ O(q_l)` is the
homomorphism `splitFormRootSubgroupPoints`. -/
theorem mapDomain_splitFormRootSubgroupCoordinateMap {A : Type w} [CommRing A] [Algebra R A]
    (p : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    (splitFormRootSubgroupCoordinateMap α R).hom.mapDomain p = splitFormRootSubgroupPoints α R p :=
  ((BialgHom.mapDomain_apply _ p).trans
    (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ (CommAlgCat.of R A) p).symm).trans
      (mapPointsFunctor_splitFormRootSubgroupCoordinateMap_app α R (CommAlgCat.of R A) p)

/-- **The generic point of the root subgroup**: restricting functions from `GL_l` to
`ker(det) ⊆ O(q_l)` and then to the root subgroup gives the point of `GL_l` whose matrix is the root
matrix of the coordinate of `𝔾ₐ`. -/
theorem pointToGeneralLinear_mkQuotient_comp_splitFormRootSubgroupCoordinateMap :
    GeneralLinear.pointToGeneralLinear l
        (toConv (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
          (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l)) ≫
            splitFormRootSubgroupCoordinateMap α R).hom.toAlgHom) =
      splitFormRootHom α (AdditiveGroup.coordinateHopfAlgebra R)
        (Multiplicative.ofAdd (SymmetricAlgebra.ι R R 1)) := by
  -- Evaluate the point map of the composite at the identity point.
  have hquot := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))
    (splitFormRootSubgroupCoordinateMap α R) _ rfl
    (CommAlgCat.of R (AdditiveGroup.coordinateHopfAlgebra R)) (toConv (AlgHom.id R _))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, AlgHom.id_comp,
    mapPointsFunctor_splitFormRootSubgroupCoordinateMap_app] at hquot
  rw [← GeneralLinear.pointsMulEquiv_apply, hquot, QuadraticOrthogonal.detKernelPointsMulEquiv_coe,
    detKernelPointsMulEquiv_splitFormRootSubgroupPoints, coe_splitFormRootPoints,
    AdditiveGroup.gaPointsMulEquiv_toConv_id]

/-- The root coordinate morphism sends the coordinate at `(a, b)` to the `(a, b)` entry of the root
matrix of the coordinate of `𝔾ₐ`. -/
@[simp↓]
theorem splitFormRootSubgroupCoordinateMap_mkQuotient_genericMatrix (a b : Fin l) :
    (splitFormRootSubgroupCoordinateMap α R).hom
        ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
          (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))).hom
            (GeneralLinear.genericMatrix R l a b)) =
      splitFormRootMatrix α (SymmetricAlgebra.ι R R 1) a b := by
  have h := congrFun₂ (GeneralLinear.map_genericMatrix_eq_coe_pointToGeneralLinear l
    (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
      (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l)) ≫
        splitFormRootSubgroupCoordinateMap α R).hom.toAlgHom) a b
  rw [pointToGeneralLinear_mkQuotient_comp_splitFormRootSubgroupCoordinateMap] at h
  simpa only [Matrix.map_apply, CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom,
    AlgHom.comp_apply, BialgHom.coe_toAlgHom, coe_splitFormRootHom, toAdd_ofAdd] using h

/-- The root coordinate morphism is surjective: the entry at `(j', i')` restricts to the negative of
the coordinate of `𝔾ₐ`. -/
theorem splitFormRootSubgroupCoordinateMap_surjective :
    Function.Surjective (splitFormRootSubgroupCoordinateMap α R).hom := by
  apply (splitFormRootSubgroupCoordinateMap α R).hom.toAlgHom.surjective_of_ι_one_mem_range
  refine ⟨-(CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
    (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))).hom
      (GeneralLinear.genericMatrix R l α.j.rev α.i.rev), ?_⟩
  refine (map_neg _ _).trans ?_
  refine (congrArg Neg.neg
    (splitFormRootSubgroupCoordinateMap_mkQuotient_genericMatrix α R _ _)).trans ?_
  rw [splitFormRootMatrix_apply_rev_rev, neg_neg]

/-- **The root subgroup** `x_α : 𝔾ₐ → ker(det) ⊆ O(q_l)`, as a morphism of affine group schemes over
the base ring. For odd `l` its target is `SO(q_l)`. -/
noncomputable def splitFormRootSubgroup :
    AdditiveGroup.groupScheme R ⟶ QuadraticOrthogonal.detKernelGroupScheme R l (splitForm R l) :=
  eqToHom (AdditiveGroup.groupScheme_def R) ≫
    (hopfSpec (CommRingCat.of R)).map (splitFormRootSubgroupCoordinateMap α R).op

/-- The root subgroup is relative spectrum applied contravariantly to its coordinate morphism. -/
theorem splitFormRootSubgroup_def :
    splitFormRootSubgroup α R =
      eqToHom (AdditiveGroup.groupScheme_def R) ≫
        (hopfSpec (CommRingCat.of R)).map (splitFormRootSubgroupCoordinateMap α R).op :=
  (rfl)

/-- **Each root subgroup is a closed subgroup scheme** of `ker(det) ⊆ O(q_l)`. -/
instance isClosedImmersion_splitFormRootSubgroup :
    IsClosedImmersion (splitFormRootSubgroup α R).hom.hom.left := by
  rw [splitFormRootSubgroup_def]
  exact (CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_iff
    (AdditiveGroup.groupScheme_def R) _).mpr (splitFormRootSubgroupCoordinateMap_surjective α R)

end Scheme

/-! ### The action of the diagonal torus -/

/-- **The root of a root subgroup** of `ker(det) ⊆ O(q_l)`: the difference `w_i - w_j` of the
weights of the diagonal torus at its two indices. For a short root `(i, m)` it is `w_i`. -/
def SplitFormRootIndex.root : ULift.{u} (Fin (l / 2)) → ℤ :=
  diagonalTorusWeight.{u} l α.i - diagonalTorusWeight.{u} l α.j

/-- The root of `α` is `w_i - w_j`. -/
theorem SplitFormRootIndex.root_def :
    α.root.{u} = diagonalTorusWeight.{u} l α.i - diagonalTorusWeight.{u} l α.j :=
  (rfl)

/-- The root of a long root index is its root as an index of `SO_l^J`. -/
@[simp]
theorem SplitFormRootIndex.root_long (r : RootSubgroupIndex l) :
    (SplitFormRootIndex.long r).root.{u} = r.root.{u} := by
  rw [root_def, i_long, j_long, RootSubgroupIndex.root_def]

/-- The root of a short root index is the weight `w_i`. -/
@[simp]
theorem SplitFormRootIndex.root_short (s : ShortRootIndex l) :
    (SplitFormRootIndex.short s).root.{u} = diagonalTorusWeight.{u} l s.i := by
  rw [root_def, j_short, i_short, diagonalTorusWeight_eq_zero_of_rev_eq s.rev_m, sub_zero]

section Torus

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]

/-- **The diagonal torus acts on each root subgroup through its root**: conjugation by a point `t`
of the diagonal torus of `ker(det) ⊆ O(q_l)` scales the parameter of `x_α` by the value at `t` of
the character `w_i - w_j`. -/
theorem splitFormDiagonalTorusPoints_mul_splitFormRootSubgroupPoints_mul_inv
    (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin (l / 2)) →₀ ℤ)) →ₐ[R] A))
    (c : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    splitFormDiagonalTorusPoints R l A t * splitFormRootSubgroupPoints α R c *
        (splitFormDiagonalTorusPoints R l A t)⁻¹ =
      splitFormRootSubgroupPoints α R
        ((AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).symm <|
          Multiplicative.ofAdd
            (((DiagonalizableGroup.charOfPoint t.ofConv
                (SplitTorus.weightCharacter α.root.{u}) : Aˣ) : A) *
              Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv c))) := by
  let d : Fin l → Aˣ := fun k ↦
    torusCharacter (SplitTorus.pointsMulEquiv t) (diagonalTorusWeight.{u} l k)
  -- The matrices of the torus point, of its inverse and of a root point.
  have ht : (QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A
      (splitFormDiagonalTorusPoints R l A t) : GL (Fin l) A) = GeneralLinearGroup.diagonal d :=
    detKernelPointsMulEquiv_splitFormDiagonalTorusPoints R l A t
  have hinv : (((GeneralLinearGroup.diagonal d)⁻¹ : GL (Fin l) A) : Matrix (Fin l) (Fin l) A) =
      diagonal fun k ↦ (((d k)⁻¹ : Aˣ) : A) := by
    simp only [← map_inv, GeneralLinearGroup.coe_diagonal_apply, Pi.inv_apply]
  have hroot (p : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
      ((QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A
        (splitFormRootSubgroupPoints α R p) : GL (Fin l) A) : Matrix (Fin l) (Fin l) A) =
        splitFormRootMatrix α (AdditiveGroup.gaPointsMulEquiv p).toAdd := by
    rw [detKernelPointsMulEquiv_splitFormRootSubgroupPoints, coe_splitFormRootPoints,
      coe_splitFormRootHom]
  have hchar : DiagonalizableGroup.charOfPoint t.ofConv (SplitTorus.weightCharacter α.root.{u}) =
      d α.i * (d α.j)⁻¹ := by
    rw [SplitTorus.charOfPoint_weightCharacter, SplitFormRootIndex.root_def, torusCharacter_sub,
      div_eq_mul_inv]
  apply (QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A).injective
  apply Subtype.ext
  apply Units.ext
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, ht, hinv, hroot,
    hchar, GeneralLinearGroup.coe_diagonal_apply, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  exact diagonal_mul_splitFormRootMatrix_mul_diagonal_inv α d
    (fun k ↦ by simp only [d, diagonalTorusWeight_rev, torusCharacter_neg]) _

end Torus

end TauCeti.AntidiagonalSpecialOrthogonal
