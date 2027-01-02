/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.Coalgebra.Comodule.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.ChangeBasis
import TauCeti.Algebra.Coalgebra.Comodule.Character
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# The standard representation of the general linear group

The generic matrix defines a coaction of the coordinate Hopf algebra `O(GLₙ)` on the column
space `Rⁿ`: the `j`-th standard basis vector goes to the `j`-th column of the generic matrix.
This is the standard representation of `GLₙ`, and this file constructs it and establishes the
properties of it that the structure theory uses.

It is **faithful**: its coefficient matrix is the generic matrix, so its coordinate morphism
`O(GLₙ) ⟶ O(GLₙ)` is the identity, hence surjective, and the associated morphism of group
schemes is a closed immersion.

Over a field and for `n ≠ 0` it is **simple**: the only subcomodules of `kⁿ` are `0` and `kⁿ`.
Contracting the coaction of a vector of a subcomodule against the linear functional given by a
point of `GLₙ` valued in `k` shows that a subcomodule is stable under the action of every
invertible matrix, and `GL(n, k)` is transitive on nonzero vectors.

## Main declarations

* `TauCeti.GeneralLinear.standardComodule`: the standard comodule of `O(GLₙ)` on `Rⁿ`.
* `TauCeti.GeneralLinear.piStandardComodule`: the direct sum of finitely many copies of the
  standard comodule.
* `TauCeti.GeneralLinear.isFaithful_standardComodule`: the standard comodule is faithful.
* `TauCeti.GeneralLinear.piScalarRight_comp_endOfPoint`: a point acts on the standard comodule
  by the invertible matrix it names; `TauCeti.GeneralLinear.piScalarRight_endOfPoint` is the
  pointwise form.
* `TauCeti.GeneralLinear.corestrictStandardComodule_coact`,
  `TauCeti.GeneralLinear.corestrictStandardComodule_coact_single`,
  `TauCeti.GeneralLinear.corestrictStandardComodule_coact_apply` and
  `TauCeti.GeneralLinear.basePointsRepresentation_corestrictStandardComodule`: the coaction of the
  standard comodule corestricted along `f` is followed by `f`, and a base-valued point `g` acts
  on it by the matrix of `g ∘ f`.
* `TauCeti.GeneralLinear.coefficientMatrix_basisFun_corestrictStandardComodule`: its coefficient
  matrix is the image of the generic matrix.
* `TauCeti.GeneralLinear.corestrict_corestrictStandardComodule_eq_ofWeights`: a further
  corestriction to a group algebra which makes that matrix diagonal is the comodule with the
  diagonal weights.
* `TauCeti.GeneralLinear.piScalarRight_comp_endOfPoint_corestrictStandardComodule`: a point `g`
  acts on the standard comodule corestricted along `f` by the invertible matrix of `g ∘ f`;
  `TauCeti.GeneralLinear.piScalarRight_endOfPoint_corestrictStandardComodule` is the pointwise form.
* `TauCeti.GeneralLinear.charpoly_endOfPoint_standardComodule`: the characteristic polynomial of a
  point on the standard comodule is that of its matrix.
* `TauCeti.GeneralLinear.toMatrix_baseChange_basisFun_endOfPoint_standardComodule`: in the base
  change of the standard basis, a point acts on the standard comodule by the matrix it names.
* `TauCeti.GeneralLinear.isSemisimple_endOfPoint_standardComodule_iff`: a point acts semisimply
  on the standard comodule exactly when its matrix is semisimple.
* `TauCeti.GeneralLinear.exists_basePointsRepresentation_eq`: over a field, the rational points
  of `GLₙ` carry every nonzero vector of the standard comodule to every other.
* `TauCeti.GeneralLinear.mulVec_mem`: a subcomodule of the standard comodule is stable under
  every invertible matrix.
* `TauCeti.GeneralLinear.pointToGeneralLinear_mul_map_toMatrix`: change of basis conjugates the
  matrix of a point into the coefficient matrix of the corestricted standard comodule.
* `TauCeti.GeneralLinear.instIsSimpleOrderSubcomodule`: over a field and in
  positive size, the standard comodule is simple.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.a and §5.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.

Faithfulness and simplicity of the standard representation are the two representation-theoretic
inputs to the statement that `GLₙ` is reductive. The remaining input is that the invariants of a
normal closed subgroup form a subrepresentation.

Corestriction along the coordinate morphism `O(GLₙ) → O(Uₙ)` gives the standard
upper-unitriangular comodule in `TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Unipotent`.
-/

public section

open Module WithConv
open scoped Matrix TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The standard coaction of `O(GLₙ)` on column vectors. On the `j`-th basis vector it is the
`j`-th column of the generic matrix. -/
noncomputable def standardCoact :
    (Fin n → R) →ₗ[R] (Fin n → R) ⊗[R] coordinateHopfAlgebra R n :=
  Comodule.matrixCoact R (genericMatrix R n)

/-- The standard coaction on a basis vector is the corresponding column of the generic
matrix. -/
@[simp]
theorem standardCoact_apply_basisFun (j : Fin n) :
    standardCoact R n (Pi.single j 1) =
      ∑ i, (Pi.single i (1 : R) : Fin n → R) ⊗ₜ[R]
        coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (i, j))) := by
  simpa only [← Pi.basisFun_apply, standardCoact, genericMatrix_apply] using
    Comodule.matrixCoact_apply_basisFun R (genericMatrix R n) j

/-- The standard right comodule of the general linear coordinate Hopf algebra. -/
@[instance_reducible]
noncomputable def standardComodule :
    Comodule R (coordinateHopfAlgebra R n) (Fin n → R) :=
  Comodule.matrixComodule R (genericMatrix R n) (map_comul_genericMatrix R n)
    (Comodule.counit_basisFun_of_map_counit R (genericMatrix R n)
      (map_counit_genericMatrix R n))

/-- The coaction of the standard comodule is `standardCoact`. -/
theorem standardComodule_coact :
    (standardComodule R n).coact = standardCoact R n := by
  simpa only [standardComodule, standardCoact] using
    Comodule.matrixComodule_coact R (genericMatrix R n) (map_comul_genericMatrix R n)
      (Comodule.counit_basisFun_of_map_counit R (genericMatrix R n)
        (map_counit_genericMatrix R n))

/-- The direct sum of copies of the standard comodule indexed by a finite type `ι`, as a comodule
structure on `ι → Fin n → R`. It is an abbreviation for `Comodule.pi`, so the inclusions, the
projections and the other lemmas on `Comodule.pi` apply to it. -/
noncomputable abbrev piStandardComodule (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Comodule R (coordinateHopfAlgebra R n) (ι → Fin n → R) :=
  Comodule.pi (R := R) (C := coordinateHopfAlgebra R n) (fun _ : ι ↦ Fin n → R) fun _ ↦
    standardComodule R n

/-- The coaction of `piStandardComodule` sends the `j`-th basis vector of the `i`-th copy to the
`j`-th column of the generic matrix, placed in the `i`-th copy. As a simp lemma it is applied before
the subterms are simplified, since `Comodule.pi_coact` rewrites the coaction on its left-hand
side. -/
@[simp↓ high]
theorem piStandardComodule_coact_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (j : Fin n) :
    (piStandardComodule R n ι).coact (Pi.single i (Pi.single j 1)) =
      ∑ k, (Pi.single i (Pi.single k 1) : ι → Fin n → R) ⊗ₜ[R]
        coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (MvPolynomial.X (k, j))) := by
  rw [Comodule.pi_coact]
  refine (Comodule.piCoact_single (fun _ : ι ↦ Fin n → R) (fun _ ↦ standardComodule R n) i
    (Pi.single j 1)).trans ?_
  rw [standardComodule_coact, standardCoact_apply_basisFun]
  simp

attribute [local instance] standardComodule

/-- The coefficient matrix of the standard comodule is the generic matrix. -/
theorem coefficientMatrix_basisFun :
    Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n)
        (Pi.basisFun R (Fin n)) = genericMatrix R n := by
  simpa only [standardComodule] using
    Comodule.coefficientMatrix_matrixComodule R (genericMatrix R n)
      (map_comul_genericMatrix R n)
      (Comodule.counit_basisFun_of_map_counit R (genericMatrix R n)
        (map_counit_genericMatrix R n))

/-- An entry of the generic matrix is the matrix coefficient of the standard comodule at the
corresponding basis vector and coordinate. -/
theorem genericMatrix_eq_matrixCoefficient (i j : Fin n) :
    genericMatrix R n i j = Comodule.matrixCoefficient (R := R) (C := coordinateHopfAlgebra R n)
      ((Pi.basisFun R (Fin n)).coord i) (Pi.basisFun R (Fin n) j) := by
  rw [← coefficientMatrix_basisFun, Comodule.coefficientMatrix_apply]

/-- The coordinate morphism of the standard comodule is the identity of `O(GLₙ)`. -/
@[simp]
theorem coordinateBialgHom_basisFun :
    Comodule.coordinateBialgHom (H := coordinateHopfAlgebra R n)
        (Pi.basisFun R (Fin n)) = BialgHom.id R (coordinateHopfAlgebra R n) := by
  apply BialgHom.ext
  intro x
  have hAlg :
      (Comodule.coordinateBialgHom (H := coordinateHopfAlgebra R n)
          (Pi.basisFun R (Fin n))).toAlgHom =
        (BialgHom.id R (coordinateHopfAlgebra R n)).toAlgHom := by
    apply coordinateHopfAlgebra_algHom_ext
    intro i j
    calc
      _ = Comodule.coefficientMatrix (C := coordinateHopfAlgebra R n)
            (Pi.basisFun R (Fin n)) i j :=
        Comodule.coordinateBialgHom_X (Pi.basisFun R (Fin n)) i j
      _ = _ := by
        rw [coefficientMatrix_basisFun, genericMatrix_apply]
        exact (_root_.BialgHom.id_apply R _ _).symm
  exact DFunLike.congr_fun hAlg x

/-- **The standard comodule of `GLₙ` is faithful.** -/
theorem isFaithful_standardComodule :
    Comodule.IsFaithful (k := R) (H := coordinateHopfAlgebra R n) (V := Fin n → R) := by
  rw [Comodule.isFaithful_iff_isClosedImmersion_coordinateGroupSchemeHom
      (b := Pi.basisFun R (Fin n)),
    Comodule.isClosedImmersion_coordinateGroupSchemeHom_iff,
    coordinateBialgHom_basisFun]
  exact Function.surjective_id

/-- Contracting the standard coaction against a linear functional on `O(GLₙ)` multiplies by the
matrix of the functional's values on the generic entries. -/
theorem rid_lTensor_comp_standardCoact (f : coordinateHopfAlgebra R n →ₗ[R] R) :
    (TensorProduct.rid R (Fin n → R)).toLinearMap ∘ₗ
        LinearMap.lTensor (Fin n → R) f ∘ₗ standardCoact R n =
      Matrix.mulVecLin (Matrix.of fun i j ↦
        f (coordinateHopfAlgebraAlgEquiv R n
          (coordinateRingMap R n (MvPolynomial.X (i, j))))) := by
  apply (Pi.basisFun R (Fin n)).ext
  intro j
  simp only [LinearMap.coe_comp, Function.comp_apply, Pi.basisFun_apply,
    standardCoact_apply_basisFun, map_sum, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']

/-- A base-valued point acts on the standard comodule by multiplication with its matrix. -/
@[simp]
theorem basePointsRepresentation_eq_mulVec
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] R)) (w : Fin n → R) :
    Comodule.basePointsRepresentation (H := coordinateHopfAlgebra R n) (Fin n → R) g w =
      (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) R) *ᵥ w := by
  rw [Comodule.basePointsRepresentation_apply, Comodule.endOfPoint_tmul, one_smul,
    TensorProduct.lid_comm]
  rw [standardComodule_coact R n]
  have h := DFunLike.congr_fun
    (rid_lTensor_comp_standardCoact R n g.ofConv.toLinearMap) w
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap] at h
  rw [h, Matrix.mulVecLin_apply]
  congr 1
  ext i j
  simp [pointToGeneralLinear_apply]

/-- **A subcomodule of the standard comodule of `GLₙ` is stable under every invertible
matrix.** -/
theorem mulVec_mem (N : Subcomodule R (coordinateHopfAlgebra R n) (Fin n → R))
    (g : Matrix.GeneralLinearGroup (Fin n) R) {w : Fin n → R} (hw : w ∈ N) :
    (g : Matrix (Fin n) (Fin n) R) *ᵥ w ∈ N := by
  have h := Comodule.basePointsRepresentation_mem N
    (generalLinearToPoint (R := R) n g) hw
  simpa only [basePointsRepresentation_eq_mulVec, pointToGeneralLinear_generalLinearToPoint]
    using h

variable {n} in
/-- **`GLₙ` acts transitively on nonzero vectors.** For nonzero vectors `w` and `v` of `kⁿ`
over a field `k`, some rational point of `GLₙ` carries `w` to `v`. -/
theorem exists_basePointsRepresentation_eq {k : Type u} [Field k] {w v : Fin n → k}
    (hw : w ≠ 0) (hv : v ≠ 0) :
    ∃ g : WithConv (coordinateHopfAlgebra k n →ₐ[k] k),
      Comodule.basePointsRepresentation (Fin n → k) g w = v := by
  obtain ⟨g, hg⟩ := TauCeti.exists_smul_eq_of_ne_zero hw hv
  refine ⟨generalLinearToPoint (R := k) n g, ?_⟩
  rw [basePointsRepresentation_eq_mulVec, pointToGeneralLinear_generalLinearToPoint]
  simpa [Units.smul_def, Matrix.smul_eq_mulVec] using hg

/-! ## Standard comodules induced by coordinate morphisms -/

/-- The standard comodule corestricted along a coordinate Hopf-algebra morphism. -/
@[expose, instance_reducible]
noncomputable def corestrictStandardComodule {H : Type*} [CommRing H] [HopfAlgebra R H]
    (f : coordinateHopfAlgebra R n →ₐc[R] H) : Comodule R H (Fin n → R) :=
  let _ := standardComodule R n
  Comodule.Corestrict f.toCoalgHom

/-- The corestricted standard coaction is the standard coaction followed by the coordinate
morphism. -/
theorem corestrictStandardComodule_coact {H : Type*} [CommRing H] [HopfAlgebra R H]
    (f : coordinateHopfAlgebra R n →ₐc[R] H) :
    (corestrictStandardComodule R n f).coact =
      TensorProduct.map LinearMap.id f.toLinearMap ∘ₗ standardCoact R n := by
  rw [corestrictStandardComodule, Comodule.corestrict_coact, ← standardComodule_coact]
  exact LinearMap.ext fun v ↦ Comodule.corestrictCoact_apply _ v

/-- The corestricted standard coaction sends the `j`-th basis vector to the image of the `j`-th
column of the generic matrix: `δ(e_j) = ∑ᵢ eᵢ ⊗ f(x_{ij})`. -/
theorem corestrictStandardComodule_coact_single {H : Type*} [CommRing H] [HopfAlgebra R H]
    (f : coordinateHopfAlgebra R n →ₐc[R] H) (j : Fin n) :
    (corestrictStandardComodule R n f).coact (Pi.single j 1) =
      ∑ i, (Pi.single i (1 : R) : Fin n → R) ⊗ₜ[R] f (genericMatrix R n i j) := by
  rw [corestrictStandardComodule_coact, LinearMap.comp_apply, standardCoact_apply_basisFun,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply, genericMatrix_apply, CoalgHom.coe_toLinearMap,
    BialgHom.coe_toCoalgHom]

/-- The corestricted standard coaction of a vector `v` is `∑ᵢ eᵢ ⊗ ∑ⱼ vⱼ f(x_{ij})`. -/
theorem corestrictStandardComodule_coact_apply {H : Type*} [CommRing H] [HopfAlgebra R H]
    (f : coordinateHopfAlgebra R n →ₐc[R] H) (v : Fin n → R) :
    (corestrictStandardComodule R n f).coact v =
      ∑ i, (Pi.single i (1 : R) : Fin n → R) ⊗ₜ[R] ∑ j, v j • f (genericMatrix R n i j) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, corestrictStandardComodule_coact_single, Finset.smul_sum,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  exact Finset.sum_comm

/-- The coefficient matrix of the corestricted standard comodule is the image of the generic
matrix. -/
theorem coefficientMatrix_basisFun_corestrictStandardComodule {H : Type*} [CommRing H]
    [HopfAlgebra R H] (f : coordinateHopfAlgebra R n →ₐc[R] H) :
    let _ := corestrictStandardComodule R n f
    Comodule.coefficientMatrix (C := H) (Pi.basisFun R (Fin n)) = (genericMatrix R n).map f := by
  let _ := standardComodule R n
  rw [← coefficientMatrix_basisFun, ← BialgHom.coe_toCoalgHom]
  exact Comodule.coefficientMatrix_corestrict (Pi.basisFun R (Fin n)) f.toCoalgHom

/-- **Weights of a corestricted standard representation.** If `g : H → R[X]` sends the matrix
`f(x_{ij})` to the diagonal matrix of the characters `wt j`, then the standard comodule
corestricted along `f` and then along `g` is diagonal in the standard basis, and the `j`-th basis
vector has weight `wt j`. -/
theorem corestrict_corestrictStandardComodule_eq_ofWeights {H X : Type*} [CommRing H]
    [HopfAlgebra R H] (f : coordinateHopfAlgebra R n →ₐc[R] H) (g : H →ₗc[R] MonoidAlgebra R X)
    (wt : Fin n → X)
    (h : (genericMatrix R n).map (fun x ↦ g (f x)) =
      Matrix.diagonal fun j ↦ MonoidAlgebra.single (wt j) 1) :
    let _ := corestrictStandardComodule R n f
    Comodule.Corestrict g = Comodule.ofWeights (Pi.basisFun R (Fin n)) wt := by
  let _ := corestrictStandardComodule R n f
  refine Comodule.corestrict_eq_ofWeights _ g wt ?_
  rw [coefficientMatrix_basisFun_corestrictStandardComodule, Matrix.map_map, Function.comp_def, h]

/-- A base-valued point `g` acts on the corestricted standard representation by multiplication
with the matrix of its image in `GLₙ`. -/
theorem basePointsRepresentation_corestrictStandardComodule {H : Type*} [CommRing H]
    [HopfAlgebra R H] (f : coordinateHopfAlgebra R n →ₐc[R] H) (g : WithConv (H →ₐ[R] R))
    (v : Fin n → R) :
    let _ := corestrictStandardComodule R n f
    Comodule.basePointsRepresentation (R := R) (H := H) (Fin n → R) g v =
      (pointToGeneralLinear n (BialgHom.mapDomain f g) : Matrix (Fin n) (Fin n) R) *ᵥ v := by
  let _ := corestrictStandardComodule R n f
  dsimp only
  rw [Comodule.basePointsRepresentation_corestrict f g, basePointsRepresentation_eq_mulVec]

/-- A surjective coordinate morphism gives a faithful corestricted standard representation. -/
theorem isFaithful_corestrictStandardComodule {H : Type u} [CommRing H] [HopfAlgebra R H]
    (f : coordinateHopfAlgebra R n →ₐc[R] H) (hf : Function.Surjective f) :
    let _ := corestrictStandardComodule R n f
    Comodule.IsFaithful (k := R) (H := H) (V := Fin n → R) :=
  Comodule.isFaithful_corestrict_of_surjective f hf (isFaithful_standardComodule R n)

/-- A subcomodule of the corestricted standard representation is stable under base-valued points,
acting through their ambient invertible matrices. -/
theorem corestrictStandardComodule_mulVec_mem {H : Type*} [CommRing H] [HopfAlgebra R H]
    (f : coordinateHopfAlgebra R n →ₐc[R] H) :
    let _ := corestrictStandardComodule R n f
    ∀ (N : Subcomodule R H (Fin n → R)) (g : WithConv (H →ₐ[R] R))
      {w : Fin n → R}, w ∈ N →
      (pointToGeneralLinear n (BialgHom.mapDomain f g) : Matrix (Fin n) (Fin n) R) *ᵥ w ∈ N := by
  let _ := corestrictStandardComodule R n f
  dsimp only
  intro N g w hw
  have h := Comodule.basePointsRepresentation_mem N g hw
  rwa [Comodule.basePointsRepresentation_corestrict f g, basePointsRepresentation_eq_mulVec] at h

/-- **Change of basis for the corestricted standard representation.** Let `P` be the matrix whose
columns are the vectors of a basis `b` of `Rⁿ`. An `H`-valued point `f` of `GLₙ` satisfies
`f P = P C`, where `C` is the coefficient matrix of `b` in the standard comodule corestricted
along `f`. -/
theorem pointToGeneralLinear_mul_map_toMatrix {H : Type*} [CommRing H] [HopfAlgebra R H]
    (f : coordinateHopfAlgebra R n →ₐc[R] H) (b : Basis (Fin n) R (Fin n → R)) :
    let _ := corestrictStandardComodule R n f
    (pointToGeneralLinear n (toConv (f : coordinateHopfAlgebra R n →ₐ[R] H)) :
        Matrix (Fin n) (Fin n) H) * ((Pi.basisFun R (Fin n)).toMatrix b).map (algebraMap R H) =
      ((Pi.basisFun R (Fin n)).toMatrix b).map (algebraMap R H) *
        Comodule.coefficientMatrix (C := H) b := by
  let _ := corestrictStandardComodule R n f
  dsimp only
  have h := Module.Basis.coefficientMatrix_mul_toMatrix (C := H) (Pi.basisFun R (Fin n)) b
  rw [coefficientMatrix_basisFun_corestrictStandardComodule] at h
  rw [← map_genericMatrix_eq_coe_pointToGeneralLinear]
  exact h

section PointAction

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Under the canonical scalar-extension identification `A ⊗[R] Rⁿ ≃ Aⁿ`, a point of `GLₙ` acts
on the standard comodule by multiplication with the invertible matrix it names. -/
theorem piScalarRight_comp_endOfPoint (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    (TensorProduct.piScalarRight R A A (Fin n)).toLinearMap.comp
        (Comodule.endOfPoint (Fin n → R) g.ofConv) =
      (Matrix.GeneralLinearGroup.toLin (pointToGeneralLinear n g) :
          (Fin n → A) →ₗ[A] Fin n → A).comp
        (TensorProduct.piScalarRight R A A (Fin n)).toLinearMap := by
  apply ((Pi.basisFun R (Fin n)).baseChange A).ext
  intro j
  simp only [LinearMap.comp_apply, Module.Basis.baseChange_apply]
  rw [Comodule.endOfPoint_tmul, standardComodule_coact, Pi.basisFun_apply,
    standardCoact_apply_basisFun]
  simp only [map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
    TensorProduct.comm_tmul, one_smul, Matrix.GeneralLinearGroup.toLin_apply,
    Matrix.mulVecLin_apply]
  ext i
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
  simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Pi.single_apply, pointToGeneralLinear_apply]

/-- Pointwise form of `TauCeti.GeneralLinear.piScalarRight_comp_endOfPoint`: in coordinates, a point
of `GLₙ` acts on a vector of `A ⊗[R] Rⁿ ≃ Aⁿ` by the invertible matrix it names. -/
theorem piScalarRight_endOfPoint (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A))
    (x : A ⊗[R] (Fin n → R)) :
    TensorProduct.piScalarRight R A A (Fin n) (Comodule.endOfPoint (Fin n → R) g.ofConv x) =
      (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) A) *ᵥ
        TensorProduct.piScalarRight R A A (Fin n) x := by
  have h := LinearMap.congr_fun (piScalarRight_comp_endOfPoint R n g) x
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.GeneralLinearGroup.toLin_apply,
    Matrix.mulVecLin_apply] at h

/-- Under the canonical scalar-extension identification `A ⊗[R] Rⁿ ≃ Aⁿ`, a point `g` of `H` acts
on the standard comodule corestricted along `f` by the invertible matrix named by the point
`g ∘ f` of `GLₙ`. -/
theorem piScalarRight_comp_endOfPoint_corestrictStandardComodule {H : Type*} [CommRing H]
    [HopfAlgebra R H] (f : coordinateHopfAlgebra R n →ₐc[R] H) (g : H →ₐ[R] A) :
    letI := corestrictStandardComodule R n f
    (TensorProduct.piScalarRight R A A (Fin n)).toLinearMap.comp
        (Comodule.endOfPoint (Fin n → R) g) =
      (Matrix.GeneralLinearGroup.toLin
          (pointToGeneralLinear n (toConv (g.comp (f : coordinateHopfAlgebra R n →ₐ[R] H)))) :
          (Fin n → A) →ₗ[A] Fin n → A).comp
        (TensorProduct.piScalarRight R A A (Fin n)).toLinearMap := by
  let _ := standardComodule R n
  rw [← piScalarRight_comp_endOfPoint, ofConv_toConv, ← Comodule.endOfPoint_corestrict]

/-- Pointwise form of
`TauCeti.GeneralLinear.piScalarRight_comp_endOfPoint_corestrictStandardComodule`: in coordinates, a
point `g` of `H` acts on a vector of `A ⊗[R] Rⁿ ≃ Aⁿ`, for the standard comodule corestricted along
`f`, by the invertible matrix named by the point `g ∘ f` of `GLₙ`. -/
theorem piScalarRight_endOfPoint_corestrictStandardComodule {H : Type*} [CommRing H]
    [HopfAlgebra R H] (f : coordinateHopfAlgebra R n →ₐc[R] H) (g : H →ₐ[R] A)
    (x : A ⊗[R] (Fin n → R)) :
    letI := corestrictStandardComodule R n f
    TensorProduct.piScalarRight R A A (Fin n) (Comodule.endOfPoint (Fin n → R) g x) =
      (pointToGeneralLinear n (toConv (g.comp (f : coordinateHopfAlgebra R n →ₐ[R] H))) :
        Matrix (Fin n) (Fin n) A) *ᵥ TensorProduct.piScalarRight R A A (Fin n) x := by
  let _ := corestrictStandardComodule R n f
  have h := LinearMap.congr_fun
    (piScalarRight_comp_endOfPoint_corestrictStandardComodule R n f g) x
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.GeneralLinearGroup.toLin_apply,
    Matrix.mulVecLin_apply] at h

/-- A point of `GLₙ` acts on the standard representation with the characteristic polynomial of
the invertible matrix it names. -/
theorem charpoly_endOfPoint_standardComodule (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    letI := standardComodule R n
    (Comodule.endOfPoint (Fin n → R) g.ofConv).charpoly =
      (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) A).charpoly := by
  let _ := standardComodule R n
  rw [← Comodule.map_charpoly, Comodule.charpoly_eq_charpoly_coefficientMatrix (Pi.basisFun R _),
    coefficientMatrix_basisFun, ← Matrix.charpoly_map,
    ← map_genericMatrix_eq_coe_pointToGeneralLinear, AlgHom.coe_toRingHom]

/-- A point of `GLₙ` acts on the standard representation, in the base change of the standard
basis, by the invertible matrix it names. -/
theorem toMatrix_baseChange_basisFun_endOfPoint_standardComodule
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    letI := standardComodule R n
    LinearMap.toMatrix ((Pi.basisFun R (Fin n)).baseChange A) ((Pi.basisFun R (Fin n)).baseChange A)
        (Comodule.endOfPoint (Fin n → R) g.ofConv) =
      (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) A) := by
  let _ := standardComodule R n
  rw [Comodule.toMatrix_endOfPoint, coefficientMatrix_basisFun,
    map_genericMatrix_eq_coe_pointToGeneralLinear, toConv_ofConv]

/-- A point of `GLₙ` acts semisimply on the standard representation exactly when the invertible
matrix it names is semisimple. -/
theorem isSemisimple_endOfPoint_standardComodule_iff
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) :
    letI := standardComodule R n
    Module.End.IsSemisimple (Comodule.endOfPoint (Fin n → R) g.ofConv) ↔
      Module.End.IsSemisimple (pointToGeneralLinear n g : Matrix (Fin n) (Fin n) A).toLin' := by
  let _ := standardComodule R n
  refine LinearEquiv.isSemisimple_iff _ _ (TensorProduct.piScalarRight R A A (Fin n)) ?_
  rw [piScalarRight_comp_endOfPoint, Matrix.GeneralLinearGroup.coe_toLin, Matrix.toLin'_apply']

end PointAction

section Simple

variable (k : Type u) [Field k] (m : ℕ) [NeZero m]

omit [NeZero m] in
/-- Every nonzero vector of `kᵐ` is the image of every other one under an invertible matrix. -/
private theorem exists_generalLinearGroup_mulVec {v w : Fin m → k} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : Matrix.GeneralLinearGroup (Fin m) k, (g : Matrix (Fin m) (Fin m) k) *ᵥ w = v := by
  let e : (k ∙ w) ≃ₗ[k] (k ∙ v) :=
    (LinearEquiv.toSpanNonzeroSingleton k (Fin m → k) w hw).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton k (Fin m → k) v hv)
  obtain ⟨φ, hφ⟩ := Submodule.exists_linearEquiv_restrict_eq e
  have hφw : φ w = v := by
    have hone := hφ ⟨w, Submodule.mem_span_singleton_self w⟩
    have he : e ⟨w, Submodule.mem_span_singleton_self w⟩ =
        ⟨v, Submodule.mem_span_singleton_self v⟩ := by
      simp only [e, LinearEquiv.trans_apply]
      have hw_coord :
          (LinearEquiv.toSpanNonzeroSingleton k (Fin m → k) w hw).symm
              ⟨w, Submodule.mem_span_singleton_self w⟩ = 1 :=
        LinearEquiv.coord_self k (Fin m → k) w hw
      rw [hw_coord]
      exact LinearEquiv.toSpanNonzeroSingleton_one k (Fin m → k) v hv
    rw [he] at hone
    exact hone.symm
  refine ⟨⟨LinearMap.toMatrix' (φ : (Fin m → k) →ₗ[k] Fin m → k),
    LinearMap.toMatrix' (φ.symm : (Fin m → k) →ₗ[k] Fin m → k), ?_, ?_⟩, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
    exact hφw

/-- **The standard comodule of `GLₘ` over a field is simple** for `m ≠ 0`: its only subcomodules
are the zero comodule and the whole column space. -/
instance instIsSimpleOrderSubcomodule :
    IsSimpleOrder (Subcomodule k (coordinateHopfAlgebra k m) (Fin m → k)) := by
  refine Subcomodule.isSimpleOrder_of_transitive
    (Pi.single (0 : Fin m) (1 : k) : Fin m → k) ?_
    (fun (g : Matrix.GeneralLinearGroup (Fin m) k) w ↦
      (g : Matrix (Fin m) (Fin m) k) *ᵥ w) ?_ ?_
  · intro h
    simpa using congrFun h (0 : Fin m)
  · exact fun hv hw ↦ exists_generalLinearGroup_mulVec k m hv hw
  · exact fun N g _ hw ↦ mulVec_mem k m N g hw

end Simple

end TauCeti.GeneralLinear
