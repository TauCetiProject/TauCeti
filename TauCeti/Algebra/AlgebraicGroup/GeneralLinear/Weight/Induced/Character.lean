/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Induced.DualWeylModule
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Character

/-!
# The formal character of the lower-Borel induced module of GLₙ

The standard bideterminant basis of the induced module is a weight basis for restriction to the
diagonal torus. Each basis vector has the content of its tableau, shifted in every coordinate by
the determinant exponent of the dominant weight. The formal character is consequently the sum
of the corresponding Laurent monomials with integer coefficients.

The weight calculation uses the coaction of the coordinate algebra. In particular it also holds
over finite fields, where distinct algebraic characters can agree on all rational points.
On the polynomial factors it uses
`TauCeti.DualWeylModule.mvPolynomialMulLeft_diagonal_bideterminant_filling`, applied to the
universal diagonal entries of the torus.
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
  simp only [torusCoaction, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    coordinateHopfAlgebra_comul_X, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    BialgHom.coe_toAlgHom, MonoidAlgebra.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [diagonalTorusCoordinateMap_X, ite_eq_left rfl, entryCharacter]
  · intro k _ hk
    rw [diagonalTorusCoordinateMap_X, ite_eq_right hk, TensorProduct.tmul_zero]
  · simp

private theorem torusCoaction_transpose_bideterminant {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin n) :
    let p := transposeCoordinateAlgEquiv R n
      (coordinateHopfAlgebraAlgEquiv R n
        (coordinateRingMap R n (DualWeylModule.bideterminant R μ hμ T)))
    torusCoaction (R := R) p = p ⊗ₜ[R] MonoidAlgebra.of R G
      (∏ i, entryCharacter i ^ DualWeylModule.fillingWeight T i) := by
  classical
  let transposePolynomial := (transposeCoordinateAlgEquiv R n).toAlgHom.comp
    ((coordinateHopfAlgebraAlgEquiv R n).toAlgHom.comp (coordinateRingMap R n))
  let A := H ⊗[R] K
  let x : Fin n × Fin n → A := fun i ↦ transposePolynomial (X i) ⊗ₜ[R] (1 : K)
  let t : Fin n → A := fun i ↦ (1 : H) ⊗ₜ[R] MonoidAlgebra.of R G (entryCharacter i)
  let extendCoeffs : MvPolynomial (Fin n × Fin n) R →ₐ[R] MvPolynomial (Fin n × Fin n) A :=
    MvPolynomial.mapAlgHom (Algebra.ofId R A)
  let evalEntries := ((aeval (R := A) x).restrictScalars R).comp extendCoeffs
  have hcoact : (torusCoaction (R := R)).comp transposePolynomial =
      aeval (fun i ↦ t i.1 * x i) := by
    ext ⟨i, j⟩
    simp only [AlgHom.comp_apply, aeval_X, transposePolynomial, x, t, AlgEquiv.coe_toAlgHom,
      transposeCoordinateAlgEquiv_X, torusCoaction_X]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have heval : evalEntries =
      (Algebra.TensorProduct.includeLeft (R := R) (B := K)).comp transposePolynomial := by
    ext i
    simp [evalEntries, extendCoeffs, x]
  let bideterminant := DualWeylModule.bideterminant R μ hμ T
  have hbaseChange : extendCoeffs bideterminant = DualWeylModule.bideterminant A μ hμ T :=
    DualWeylModule.map_bideterminant R (algebraMap R A) μ hμ T
  have hscale : aeval (fun i ↦ t i.1 * x i) (R := R) =
      (((aeval (R := A) x).comp (Matrix.mvPolynomialMulLeft (diagonal t))).restrictScalars R).comp
        extendCoeffs := by
    ext ⟨i, j⟩
    simp [extendCoeffs, Matrix.mvPolynomialMulLeft_diagonal, MvPolynomial.rescale_eq_aeval]
  -- The composites above describe the same substitution on the polynomial generators.
  suffices heq : ((torusCoaction (R := R)).comp transposePolynomial) bideterminant =
      transposePolynomial bideterminant ⊗ₜ[R] MonoidAlgebra.of R G
        (∏ i, entryCharacter i ^ DualWeylModule.fillingWeight T i) from heq
  rw [hcoact, hscale]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  rw [hbaseChange, DualWeylModule.mvPolynomialMulLeft_diagonal_bideterminant_filling,
    map_smul, smul_eq_mul, ← hbaseChange]
  have hEvalBideterminant := DFunLike.congr_fun heval bideterminant
  simp only [evalEntries, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeLeft_apply] at hEvalBideterminant
  rw [hEvalBideterminant]
  let e : K →ₐ[R] A := Algebra.TensorProduct.includeRight
  have ht : ∀ i, t i = e (MonoidAlgebra.of R G (entryCharacter i)) :=
    fun i ↦ (Algebra.TensorProduct.includeRight_apply _).symm
  simp only [ht, ← map_pow, ← map_prod]
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one]

private theorem torusCoaction_det_zpow (m : ℤ) :
    torusCoaction (R := R) (n := n) (↑(determinantGroupLike R n ^ m) : H) =
      (↑(determinantGroupLike R n ^ m) : H) ⊗ₜ[R]
        MonoidAlgebra.of R G ((∏ i, entryCharacter i) ^ m) := by
  classical
  let π := (diagonalTorusCoordinateMap (R := R) (N := n)).hom
  have hdet : π.mapGroupLike (determinantGroupLike R n) =
      TauCeti.MonoidAlgebra.groupLikeOf R G (∏ i, entryCharacter i) := by
    apply _root_.GroupLike.val_injective
    rw [val_mapGroupLike_determinantGroupLike, TauCeti.MonoidAlgebra.val_groupLikeOf, map_prod]
    have hdiag : (genericMatrix R n).map π =
        diagonal (fun i ↦ MonoidAlgebra.of R G (entryCharacter i)) := by
      ext i j
      rw [Matrix.map_apply, genericMatrix_apply, diagonalTorusCoordinateMap_X, diagonal_apply]
      split_ifs with h
      · subst j
        rfl
      · rfl
    rw [hdiag, det_diagonal]
  have hm := congrArg _root_.GroupLike.val
    (show π.mapGroupLike (determinantGroupLike R n ^ m) =
        TauCeti.MonoidAlgebra.groupLikeOf R G ((∏ i, entryCharacter i) ^ m) by
      rw [map_zpow, hdet, map_zpow])
  simp only [BialgHom.val_mapGroupLike, TauCeti.MonoidAlgebra.val_groupLikeOf] at hm
  rw [torusCoaction, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    (_root_.GroupLike.isGroupLikeElem_val _).comul_eq_tmul_self,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, BialgHom.coe_toAlgHom, hm]

private theorem prod_entryCharacter_pow_mul_det (c : Fin n → ℕ) (m : ℤ) :
    (∏ i, entryCharacter.{u} i ^ c i) * (∏ i, entryCharacter.{u} i) ^ m =
      Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm
        (fun i : ULift.{u} (Fin n) ↦ (c i.down : ℤ) + m)) := by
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
      (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm
        (fun i : ULift.{u} (Fin n) ↦ (T.weight i.down : ℤ) + l.detShift))) := by
  rw [DiagonalizableGroup.weightSpace_subcomodule, Submodule.mem_comap,
    DiagonalizableGroup.mem_weightSpace, Comodule.instSelf_coact]
  -- Restrict the regular coaction and use the two factors of the basis polynomial.
  suffices heq : torusCoaction (R := R)
      (lowerInducedStandardBasis R hw l T : H) =
        (lowerInducedStandardBasis R hw l T : H) ⊗ₜ[R] MonoidAlgebra.of R G
          (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm
            (fun i : ULift.{u} (Fin n) ↦ (T.weight i.down : ℤ) + l.detShift))) from heq
  rw [coe_lowerInducedStandardBasis, map_mul, torusCoaction_transpose_bideterminant,
    torusCoaction_det_zpow, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul]
  rw [prod_entryCharacter_pow_mul_det]
  simp only [DualWeylModule.fillingWeight_ssytFilling_apply, BoundedSSYT.weight_apply]

/-- The formal character of the module induced from a dominant weight of the lower Borel
is the sum of its standard tableaux's weights, with their determinant shift. -/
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
        (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm
          (fun i : ULift.{u} (Fin n) ↦ (T.weight i.down : ℤ) + l.detShift))) 1 := by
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
theorem formalCharacter_lowerInduced_eq_schur {k : Type u} [Field k] (hw : StrictMono w)
    (l : DominantWeight n) :
    let V := (weightParabolicWeightGroupLike k hw.injective l.val).leftWeightSubcomodule
      (weightParabolicCoordinateMap k w).hom.toCoalgHom
    letI : Module.Finite k V :=
      finite_leftWeightSubcomodule_weightParabolicWeightGroupLike k hw l.val
    letI : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) V :=
      Comodule.Corestrict (diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom
    Comodule.formalCharacter k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) V =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm
        (fun _ : ULift.{u} (Fin n) ↦ l.detShift))) 1 *
      aeval (fun i : Fin n ↦ MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (ULift.up i) (1 : ℤ))) 1)
        (diagramSchurPoly n ℤ l.detShiftShape) := by
  classical
  dsimp only
  rw [formalCharacter_lowerInduced_eq_sum (k := k) hw l, diagramSchurPoly_eq_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  let E := MonoidAlgebra.of ℤ (TorusCharacter.{u} n)
  have ht : (∏ i, entryCharacter.{u} i) ^ l.detShift =
      Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm
        (fun _ : ULift.{u} (Fin n) ↦ l.detShift)) := by
    simpa only [pow_zero, Finset.prod_const_one, one_mul, Nat.cast_zero, zero_add]
      using prod_entryCharacter_pow_mul_det (fun _ : Fin n ↦ 0) l.detShift
  -- Multiplication in the character ring adds the exponent vectors.
  suffices heq : E (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm
      (fun i : ULift.{u} (Fin n) ↦ (T.weight i.down : ℤ) + l.detShift))) =
      E (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm
        (fun _ : ULift.{u} (Fin n) ↦ l.detShift))) *
      ∏ i, E (entryCharacter i) ^ T.weight i from heq
  simp only [← ht, ← map_pow, ← map_prod, ← map_mul, mul_comm (_ ^ l.detShift),
    prod_entryCharacter_pow_mul_det]

end TauCeti.GeneralLinear
