/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Induced.DualWeylModule
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Character

/-!
# The formal character of the lower-Borel induced module of GLₙ

Over any commutative ring, each standard bideterminant in the lower-Borel induced basis has
diagonal-torus weight given by its tableau content shifted by the determinant exponent
(`lowerInducedStandardBasis_mem_weightSpace`).

Over any field, the formal character is the sum of the resulting Laurent monomials
(`formalCharacter_lowerInduced_eq_sum`). It is the Schur polynomial of the normalized shape,
evaluated at the coordinate characters, times the determinant character to the determinant
exponent (`formalCharacter_lowerInduced_eq_aeval_diagramSchurPoly`). This gives the formal
character of the costandard module even over finite fields, where distinct algebraic
characters can agree on all rational points.
-/

public section

open scoped TensorProduct
open Matrix MvPolynomial

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "H" => coordinateHopfAlgebra R n
private abbrev TorusCharacter (n : ℕ) := Multiplicative (ULift.{u} (Fin n) →₀ ℤ)

local notation "G" => TorusCharacter n
local notation "K" => MonoidAlgebra R G

private noncomputable def torusCoaction :
    H →ₐ[R] H ⊗[R] MonoidAlgebra R (TorusCharacter.{u} n) :=
  (Algebra.TensorProduct.map (AlgHom.id R H)
    (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toAlgHom).comp
      (Bialgebra.comulAlgHom R H)

private noncomputable def entryCharacter (i : Fin n) : G :=
  Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)

private theorem torusCoaction_X (i j : Fin n) :
    torusCoaction (R := R)
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (X (i, j)))) =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (X (i, j))) ⊗ₜ[R]
        MonoidAlgebra.of R G (entryCharacter j) := by
  classical
  rw [torusCoaction, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    map_comul_coordinateRingMap, aeval_X]
  simp only [AlgHom.coe_id, Matrix.map_id, BialgHom.coe_toAlgHom]
  rw [map_genericMatrix_diagonalTorusCoordinateMap, Matrix.diagonal_map (map_zero _),
    Matrix.mul_diagonal, Matrix.map_apply, genericMatrix_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, MonoidAlgebra.of_apply, entryCharacter]

private theorem transpose_bideterminant_mem_rightWeightSubcomodule {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin n) :
    let p := transposeCoordinateAlgEquiv R n
      (coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n (DualWeylModule.bideterminant R μ hμ T)))
    p ∈ (TauCeti.MonoidAlgebra.groupLikeOf R G
      (∏ i, entryCharacter i ^ DualWeylModule.fillingWeight T i)).rightWeightSubcomodule
        (diagonalTorusCoordinateMap (R := R) (N := n)).hom := by
  classical
  intro p
  rw [_root_.GroupLike.mem_rightWeightSubcomodule_iff_map_comul,
    TauCeti.MonoidAlgebra.val_groupLikeOf,
    ← Bialgebra.comulAlgHom_apply, ← AlgHom.comp_apply, ← torusCoaction]
  let transposePolynomial := (transposeCoordinateAlgEquiv R n).toAlgHom.comp
    ((coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp (coordinateRingMap R n))
  let A := H ⊗[R] K
  let x : Fin n × Fin n → A := fun i ↦ transposePolynomial (X i) ⊗ₜ[R] (1 : K)
  let t : Fin n → A := fun i ↦ (1 : H) ⊗ₜ[R] MonoidAlgebra.of R G (entryCharacter i)
  have hcoact : (torusCoaction (R := R)).comp transposePolynomial =
      aeval (fun i ↦ t i.1 * x i) := by
    ext ⟨i, j⟩
    simp only [AlgHom.comp_apply, aeval_X, transposePolynomial, x, t, AlgEquiv.coe_toAlgHom,
      transposeCoordinateAlgEquiv_X, torusCoaction_X]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have heval : aeval (R := R) x =
      (Algebra.TensorProduct.includeLeft (R := R) (B := K)).comp transposePolynomial := by
    apply AlgHom.ext
    intro q
    simpa only [Matrix.map_apply, genericMatrix_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.includeLeft_apply, x, transposePolynomial] using
      aeval_map_genericMatrix R n
        ((Algebra.TensorProduct.includeLeft (R := R) (B := K)).comp
          (transposeCoordinateAlgEquiv R n).toAlgHom) q
  let bideterminant := DualWeylModule.bideterminant R μ hμ T
  have hbaseChange : MvPolynomial.map (algebraMap R A) bideterminant =
      DualWeylModule.bideterminant A μ hμ T :=
    DualWeylModule.map_bideterminant R (algebraMap R A) μ hμ T
  let Y : Matrix (Fin n) (Fin n) A := Matrix.of fun i j ↦ x (i, j)
  have hentries : (fun i : Fin n × Fin n ↦ ((diagonal t).map (algebraMap A A) * Y) i.1 i.2) =
      fun i ↦ t i.1 * x i := by
    funext i
    simp [Y, Matrix.diagonal_mul]
  have hp : transposePolynomial bideterminant = p := by
    simp only [p, bideterminant, transposePolynomial, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [← hp, ← AlgHom.comp_apply, hcoact, ← MvPolynomial.aeval_map_algebraMap A,
    hbaseChange, ← hentries, ← Matrix.aeval_mvPolynomialMulLeft,
    DualWeylModule.mvPolynomialMulLeft_diagonal_bideterminant_filling, map_smul, smul_eq_mul,
    ← hbaseChange]
  simp only [Y, Matrix.of_apply, Prod.mk.eta, MvPolynomial.aeval_map_algebraMap, heval,
    AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
  let e : K →ₐ[R] A := Algebra.TensorProduct.includeRight
  have ht : ∀ i, t i = e (MonoidAlgebra.of R G (entryCharacter i)) :=
    fun i ↦ (Algebra.TensorProduct.includeRight_apply _).symm
  simp only [ht, ← map_pow, ← map_prod]
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one]

private theorem prod_entryCharacter_pow_mul_det (c : Fin n → ℕ) (m : ℤ) :
    (∏ i, entryCharacter.{u} i ^ c i) * (∏ i, entryCharacter.{u} i) ^ m =
      SplitTorus.weightCharacter (fun i : ULift.{u} (Fin n) ↦ (c i.down : ℤ) + m) := by
  apply Multiplicative.toAdd.injective
  ext ⟨i⟩
  classical
  simp [entryCharacter, Finsupp.single_apply]

variable {α : Type*} [LinearOrder α] {w : Fin n → α}

/-- The diagonal torus weight of a standard bideterminant in the lower-Borel induced
module is the content of the tableau plus the determinant shift in each coordinate. -/
theorem lowerInducedStandardBasis_mem_weightSpace (hw : StrictMono w) (l : DominantWeight n)
    (T : BoundedSSYT n l.detShiftShape) :
    lowerInducedStandardBasis R hw l T ∈ DiagonalizableGroup.weightSpace _
      (diagonalTorusCoordinateMap (R := R) (N := n)).hom.toCoalgHom
      (SplitTorus.weightCharacter (fun i : ULift.{u} (Fin n) ↦ (T.weight i.down : ℤ) +
        l.detShift)) := by
  classical
  let q := (diagonalTorusCoordinateMap (R := R) (N := n)).hom
  have hdet : q.mapGroupLike (determinantGroupLike R n) =
      TauCeti.MonoidAlgebra.groupLikeOf R G (∏ i, entryCharacter i) := by
    apply _root_.GroupLike.val_injective
    rw [val_mapGroupLike_determinantGroupLike, map_genericMatrix_diagonalTorusCoordinateMap,
      det_diagonal, TauCeti.MonoidAlgebra.val_groupLikeOf, map_prod]
    simp only [entryCharacter, MonoidAlgebra.of_apply]
  have h := _root_.GroupLike.mul_mem_rightWeightSubcomodule
    (transpose_bideterminant_mem_rightWeightSubcomodule
      (R := R) (DominantWeight.colLen_zero_detShiftShape_le l) (DualWeylModule.ssytFilling T))
    (_root_.GroupLike.val_mem_rightWeightSubcomodule_mapGroupLike
      (determinantGroupLike R n ^ l.detShift) q)
  rw [map_zpow, hdet, ← map_zpow, ← map_mul, prod_entryCharacter_pow_mul_det,
    _root_.GroupLike.mem_rightWeightSubcomodule, LinearMap.lTensor_def,
    TauCeti.MonoidAlgebra.val_groupLikeOf,
    MonoidAlgebra.of_apply] at h
  rw [DiagonalizableGroup.weightSpace_subcomodule, Submodule.mem_comap,
    SMulMemClass.subtype_apply, DiagonalizableGroup.mem_weightSpace, Comodule.instSelf_coact,
    coe_lowerInducedStandardBasis, CoalgHom.toLinearMap_eq_ofClass]
  simpa only [DualWeylModule.fillingWeight_ssytFilling_apply, BoundedSSYT.weight_apply] using h

/-- The formal character of the module induced from a dominant weight of the lower Borel is the
sum over semistandard tableaux of shape `l.detShiftShape` with entries in `Fin n`. Each summand
is the Laurent monomial of the tableau content shifted by `l.detShift`. -/
theorem formalCharacter_lowerInduced_eq_sum {k : Type u} [Field k] (hw : StrictMono w)
    (l : DominantWeight n) :
    let V := (weightParabolicWeightGroupLike k hw.injective l.val).leftWeightSubcomodule
      (weightParabolicCoordinateMap k w).hom.toCoalgHom
    letI : Module.Finite k V :=
      finite_leftWeightSubcomodule_weightParabolicWeightGroupLike k hw l.val
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) V :=
      Comodule.Corestrict (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) V =
      ∑ T : BoundedSSYT n l.detShiftShape, MonoidAlgebra.single
        (SplitTorus.weightCharacter
          (fun i : ULift.{u} (Fin n) ↦ (T.weight i.down : ℤ) + l.detShift)) 1 := by
  classical
  dsimp only
  let _ : Comodule k (MonoidAlgebra k (TorusCharacter.{u} n))
      ((weightParabolicWeightGroupLike k hw.injective l.val).leftWeightSubcomodule
        (weightParabolicCoordinateMap k w).hom.toCoalgHom) :=
    Comodule.Corestrict (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
  let b := lowerInducedStandardBasis k hw l
  let _ := finite_leftWeightSubcomodule_weightParabolicWeightGroupLike k hw l.val
  refine b.comoduleFormalCharacter_eq_sum _ fun T ↦ ?_
  rw [← DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace]
  exact lowerInducedStandardBasis_mem_weightSpace hw l T

/-- **The formal character of the lower-Borel induced module is a Schur polynomial times a
determinant character.** The Schur polynomial of the normalized shape is evaluated at the
coordinate characters of the diagonal torus, and the prefactor shifts every weight by
`l.detShift`. This is an identity with integer coefficients over any coefficient field. -/
theorem formalCharacter_lowerInduced_eq_aeval_diagramSchurPoly {k : Type u} [Field k]
    (hw : StrictMono w) (l : DominantWeight n) :
    let V := (weightParabolicWeightGroupLike k hw.injective l.val).leftWeightSubcomodule
      (weightParabolicCoordinateMap k w).hom.toCoalgHom
    letI : Module.Finite k V :=
      finite_leftWeightSubcomodule_weightParabolicWeightGroupLike k hw l.val
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) V :=
      Comodule.Corestrict (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) V =
      MonoidAlgebra.single (SplitTorus.weightCharacter (fun _ : ULift.{u} (Fin n) ↦ l.detShift)) 1 *
      aeval (fun i : Fin n ↦ MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (ULift.up i) (1 : ℤ))) 1)
        (diagramSchurPoly n ℤ l.detShiftShape) := by
  classical
  dsimp only
  rw [formalCharacter_lowerInduced_eq_sum (k := k) hw l, diagramSchurPoly_eq_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have ht : (∏ i, entryCharacter.{u} i) ^ l.detShift =
      SplitTorus.weightCharacter (fun _ : ULift.{u} (Fin n) ↦ l.detShift) := by
    simpa only [pow_zero, Finset.prod_const_one, one_mul, Nat.cast_zero, zero_add]
      using prod_entryCharacter_pow_mul_det (fun _ : Fin n ↦ 0) l.detShift
  have hentry (i : Fin n) :
      Multiplicative.ofAdd (Finsupp.single (ULift.up i) (1 : ℤ)) = entryCharacter.{u} i := rfl
  simp only [← MonoidAlgebra.of_apply, hentry, ← ht, ← map_pow, ← map_prod, ← map_mul,
    mul_comm (_ ^ l.detShift), prod_entryCharacter_pow_mul_det]

end TauCeti.GeneralLinear
