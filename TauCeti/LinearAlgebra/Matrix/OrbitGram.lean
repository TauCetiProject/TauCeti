/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.OfMulAction
public import TauCeti.RepresentationTheory.OfMulAction.OrbitBasis
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Gram geometry of orbit averages

An invariant matrix over a commutative ring `R` induces an `R`-bilinear form on the permutation
representation `R[I]`. Whenever every orbit size is a unit in `R`, its restriction to the
invariant subspace has an explicit Gram matrix in the basis of normalized orbit sums, and the
orbit projection preserves pairing against invariant vectors and moves between the two arguments.
Moreover, over any partially ordered star-ring `R` in which every orbit size is a unit,
Hermitianness, positive semidefiniteness, and positive definiteness descend to the normalized
orbit column-sum matrix.

## Main declarations

* `Matrix.orbitColumnSum`: the sum of one column over a row orbit at a column-orbit
  representative.
* `Matrix.toBilin_ofMulActionOrbitBasis`: Gram entry of two normalized orbit-average basis
  vectors.
* `Matrix.toMatrix_restrict_ofMulActionOrbitBasis`: the matrix of the restricted bilinear form in
  the orbit-average basis.
* `Matrix.toBilin_ofMulActionOrbitProjection`, `Matrix.toBilin_ofMulActionOrbitProjection_eq`:
  interaction of the bilinear form with the orbit projection.
* `Matrix.isHermitian_orbitColumnSum`, `Matrix.posSemidef_orbitColumnSum`,
  `Matrix.posDef_orbitColumnSum`: descent of Hermitianness, positive semidefiniteness, and
  positive definiteness to the normalized orbit column-sum matrix.
-/

public noncomputable section

open MonoidAlgebra MulAction Module Representation TauCeti

namespace Matrix

section OrbitColumnSum

variable {Γ I J M : Type*} [Group Γ] [MulAction Γ I] [MulAction Γ J] [Fintype I] [AddCommMonoid M]

open Classical in
/-- The sum of one column over a row orbit, evaluated at a representative of the column orbit. -/
def orbitColumnSum (A : Matrix I J M) (O : orbitRel.Quotient Γ I) (P : orbitRel.Quotient Γ J) :
    M :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O), A i P.out

/-- The orbit column sum is the filtered row sum at the chosen column representative. -/
theorem orbitColumnSum_def (A : Matrix I J M) (O : orbitRel.Quotient Γ I)
    (P : orbitRel.Quotient Γ J) [DecidablePred fun i ↦ Quotient.mk (orbitRel Γ I) i = O] :
    orbitColumnSum A O P =
      ∑ i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O), A i P.out := by
  classical
  exact Finset.sum_congr (Finset.filter_congr_decidable ..) fun _ _ ↦ rfl

/-- Invariance of the column at `j` makes the orbit column sum independent of the chosen
representative of the column orbit. -/
theorem orbitColumnSum_eq_sum (A : Matrix I J M)
    (O : orbitRel.Quotient Γ I) (P : orbitRel.Quotient Γ J)
    (j : J) (hj : Quotient.mk (orbitRel Γ J) j = P)
    (hact : ∀ (g : Γ) (i : I), A (g • i) (g • j) = A i j)
    [DecidablePred fun i ↦ Quotient.mk (orbitRel Γ I) i = O] :
    orbitColumnSum A O P =
      ∑ i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O), A i j := by
  obtain ⟨g, hg⟩ : ∃ g : Γ, g • j = (Quotient.mk (orbitRel Γ J) j).out :=
    Quotient.mk_out (s := orbitRel Γ J) j
  rw [hj] at hg
  rw [orbitColumnSum_def, ← hg]
  symm
  apply Finset.sum_bij (fun i _ ↦ g • i)
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      orbitRel.Quotient.quotient_smul_eq] using hi
  · intro i _ k _ h
    exact MulAction.injective g h
  · intro i hi
    refine ⟨g⁻¹ • i, ?_, by simp⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      orbitRel.Quotient.quotient_smul_eq] using hi
  · intro i _
    exact (hact g i).symm

end OrbitColumnSum

section BilinForm

variable {R Γ I : Type*} [CommRing R] [Group Γ] [MulAction Γ I] [Fintype I]

/-- Pairing an orbit-average basis vector with a standard basis vector gives the normalized
orbit column sum. -/
theorem toBilin_ofMulActionOrbitBasis_single [DecidableEq I]
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)}
    (A : Matrix I I R) (O : orbitRel.Quotient Γ I) (j : I)
    (hact : ∀ (g : Γ) (i : I), A (g • i) (g • j) = A i j) :
    toBilin (MonoidAlgebra.basis I R) A
        (ofMulActionOrbitBasis R Γ I hcard O).val (MonoidAlgebra.single j 1) =
      Ring.inverse (Nat.card O.orbit : R) *
        orbitColumnSum A O (Quotient.mk (orbitRel Γ I) j) := by
  classical
  have hs (i : I) :
      toBilin (MonoidAlgebra.basis I R) A
          (MonoidAlgebra.single i 1) (MonoidAlgebra.single j 1) = A i j := by
    rw [← MonoidAlgebra.basis_apply, ← MonoidAlgebra.basis_apply,
      ← LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_toBilin]
  rw [ofMulActionOrbitBasis_eq_sum]
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, hs]
  rw [← orbitColumnSum_eq_sum A O _ j rfl hact]

/-- The Gram entry of two orbit averages is the orbit column sum scaled by the ring inverse
of the size of the row orbit. This formula does not require symmetry or positive definiteness. -/
theorem toBilin_ofMulActionOrbitBasis [DecidableEq I]
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)}
    (A : Matrix I I R)
    (hact : ∀ (g : Γ) i j, A (g • i) (g • j) = A i j)
    (O P : orbitRel.Quotient Γ I) :
    toBilin (MonoidAlgebra.basis I R) A
        (ofMulActionOrbitBasis R Γ I hcard O).val (ofMulActionOrbitBasis R Γ I hcard P).val =
      Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P := by
  classical
  rw [ofMulActionOrbitBasis_eq_sum (O := P), map_smul, map_sum]
  simp only [smul_eq_mul]
  calc
    _ = Ring.inverse (Nat.card P.orbit : R) *
        ∑ _j ∈ Finset.univ.filter (fun j ↦ Quotient.mk (orbitRel Γ I) j = P),
          Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P := by
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [toBilin_ofMulActionOrbitBasis_single A O j (fun g i ↦ hact g i j),
        (Finset.mem_filter.mp hj).2]
    _ = _ := by
      rw [Finset.sum_const, P.card_filter_quotient_mk, nsmul_eq_mul, ← mul_assoc,
        Ring.inverse_mul_cancel _ (hcard P), one_mul]

/-- The matrix of the restricted bilinear form in the orbit-average basis is the
normalized orbit column-sum matrix. -/
theorem toMatrix_restrict_ofMulActionOrbitBasis [DecidableEq I]
    [Fintype (orbitRel.Quotient Γ I)] [DecidableEq (orbitRel.Quotient Γ I)]
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)}
    (A : Matrix I I R)
    (hact : ∀ (g : Γ) i j, A (g • i) (g • j) = A i j) :
    ((toBilin (MonoidAlgebra.basis I R) A).restrict
      (ofMulAction R Γ I).invariants).toMatrix (ofMulActionOrbitBasis R Γ I hcard) =
      Matrix.of fun O P ↦ Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P := by
  ext O P
  rw [LinearMap.BilinForm.toMatrix_apply, of_apply]
  exact toBilin_ofMulActionOrbitBasis A hact O P

/-- Orbit projection preserves the pairing against every invariant vector whenever every orbit
size is a unit in `R`. Neither symmetry nor positive definiteness of the matrix is required. -/
theorem toBilin_ofMulActionOrbitProjection [DecidableEq I]
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (A : Matrix I I R)
    (hact : ∀ (g : Γ) i j, A (g • i) (g • j) = A i j)
    (x : R[I]) (w : (ofMulAction R Γ I).invariants) :
    toBilin (MonoidAlgebra.basis I R) A
        (ofMulActionOrbitProjection R Γ I x).val w.val =
      toBilin (MonoidAlgebra.basis I R) A x w.val :=
  map_ofMulActionOrbitProjection hcard ((toBilin (MonoidAlgebra.basis I R) A).flip w.val)
    (fun g i ↦ by
      simpa only [LinearMap.BilinForm.flip_apply, ofMulAction_single, w.property g] using
        toBilin_ofMulAction A (hact g) (MonoidAlgebra.single i 1) w.val)
    x

/-- Orbit projection can be moved between the two arguments of an invariant bilinear form
whenever every orbit size is a unit in `R`. No symmetry or nondegeneracy hypothesis on the
matrix is required. -/
theorem toBilin_ofMulActionOrbitProjection_eq [DecidableEq I]
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (A : Matrix I I R)
    (hact : ∀ (g : Γ) i j, A (g • i) (g • j) = A i j)
    (x y : R[I]) :
    toBilin (MonoidAlgebra.basis I R) A
        (ofMulActionOrbitProjection R Γ I x).val y =
      toBilin (MonoidAlgebra.basis I R) A
        x (ofMulActionOrbitProjection R Γ I y).val := by
  let B := toBilin (MonoidAlgebra.basis I R) A
  have hright :
      B (ofMulActionOrbitProjection R Γ I x).val (ofMulActionOrbitProjection R Γ I y).val =
        B (ofMulActionOrbitProjection R Γ I x).val y :=
    map_ofMulActionOrbitProjection hcard (B (ofMulActionOrbitProjection R Γ I x).val)
      (fun g j ↦ by
        simpa only [B, ofMulAction_single, (ofMulActionOrbitProjection R Γ I x).property g] using
          toBilin_ofMulAction A (hact g) (ofMulActionOrbitProjection R Γ I x).val
            (MonoidAlgebra.single j 1))
      y
  exact hright.symm.trans
    (toBilin_ofMulActionOrbitProjection hcard A hact x (ofMulActionOrbitProjection R Γ I y))

end BilinForm

section Descent

variable {Γ I : Type*} [Group Γ] [MulAction Γ I] [Fintype I]

/-- The matrix whose columns are the normalized orbit indicators conjugates any invariant matrix
into the normalized orbit column-sum matrix. -/
private theorem conjTranspose_orbitAvgMatrix_mul_mul {R : Type*} [Semiring R] [StarRing R]
    [DecidableEq (orbitRel.Quotient Γ I)]
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (A : Matrix I I R) (hact : ∀ (g : Γ) i j, A (g • i) (g • j) = A i j) :
    let B : Matrix I (orbitRel.Quotient Γ I) R := Matrix.of fun i O ↦
      if Quotient.mk (orbitRel Γ I) i = O then Ring.inverse (Nat.card O.orbit : R) else 0
    Bᴴ * A * B =
      Matrix.of fun O P ↦ Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P := by
  intro B
  ext O P
  simp only [Matrix.mul_apply, conjTranspose_apply, B, of_apply, apply_ite, star_zero,
    ← Ring.inverse_star, star_natCast, ite_mul, zero_mul, mul_zero, Finset.sum_mul]
  have hinner (j : I) (hj : Quotient.mk (orbitRel Γ I) j = P) :
      ∑ i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O),
          Ring.inverse (Nat.card O.orbit : R) * A i j * Ring.inverse (Nat.card P.orbit : R) =
        Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P *
          Ring.inverse (Nat.card P.orbit : R) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, orbitColumnSum_eq_sum A O P j hj (fun g i ↦ hact g i j)]
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j ↦ Quotient.mk (orbitRel Γ I) j = P),
        ∑ i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O),
          Ring.inverse (Nat.card O.orbit : R) * A i j * Ring.inverse (Nat.card P.orbit : R) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
    _ = ∑ _j ∈ Finset.univ.filter (fun j ↦ Quotient.mk (orbitRel Γ I) j = P),
        Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P *
          Ring.inverse (Nat.card P.orbit : R) :=
      Finset.sum_congr rfl fun j hj ↦ hinner j (Finset.mem_filter.mp hj).2
    _ = _ := by
      rw [Finset.sum_const, P.card_filter_quotient_mk, nsmul_eq_mul,
        ← mul_assoc, (Nat.cast_commute (Nat.card P.orbit) _).eq, mul_assoc,
        Ring.mul_inverse_cancel _ (hcard P), mul_one]

/-- Hermitianness of an invariant matrix descends to the normalized orbit column-sum matrix
whenever every orbit size is a unit in `R`. -/
theorem isHermitian_orbitColumnSum {R : Type*} [Semiring R] [StarRing R]
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (A : Matrix I I R)
    (hact : ∀ (g : Γ) i j, A (g • i) (g • j) = A i j)
    (hA : A.IsHermitian) :
    Matrix.IsHermitian (Matrix.of fun O P : orbitRel.Quotient Γ I ↦
      Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P) := by
  classical
  have h := conjTranspose_orbitAvgMatrix_mul_mul hcard A hact
  rw [← h]
  exact isHermitian_conjTranspose_mul_mul _ hA

/-- Positive semidefiniteness of an invariant matrix descends to the normalized orbit column-sum
matrix whenever every orbit size is a unit in `R`. -/
theorem posSemidef_orbitColumnSum {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (A : Matrix I I R)
    (hact : ∀ (g : Γ) i j, A (g • i) (g • j) = A i j)
    (hA : A.PosSemidef) :
    Matrix.PosSemidef (Matrix.of fun O P : orbitRel.Quotient Γ I ↦
      Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P) := by
  classical
  have := Fintype.ofFinite (orbitRel.Quotient Γ I)
  have h := conjTranspose_orbitAvgMatrix_mul_mul hcard A hact
  rw [← h]
  exact hA.conjTranspose_mul_mul_same _

/-- Positive definiteness of an invariant matrix descends to the normalized orbit column-sum
matrix whenever every orbit size is a unit in `R`. -/
theorem posDef_orbitColumnSum {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (A : Matrix I I R)
    (hact : ∀ (g : Γ) i j, A (g • i) (g • j) = A i j)
    (hA : A.PosDef) :
    Matrix.PosDef (Matrix.of fun O P : orbitRel.Quotient Γ I ↦
      Ring.inverse (Nat.card O.orbit : R) * orbitColumnSum A O P) := by
  classical
  have := Fintype.ofFinite (orbitRel.Quotient Γ I)
  let B : Matrix I (orbitRel.Quotient Γ I) R := Matrix.of fun i O ↦
    if Quotient.mk (orbitRel Γ I) i = O then Ring.inverse (Nat.card O.orbit : R) else 0
  have hB : Function.Injective B.mulVec := by
    intro x y hxy
    funext O
    have hO := congr_fun hxy O.out
    simp only [mulVec, dotProduct, B, of_apply, Quotient.out_eq, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hO
    exact (hcard O).ringInverse.mul_left_cancel hO
  have h := conjTranspose_orbitAvgMatrix_mul_mul hcard A hact
  rw [← h]
  exact hA.conjTranspose_mul_mul_same hB

end Descent

end Matrix
