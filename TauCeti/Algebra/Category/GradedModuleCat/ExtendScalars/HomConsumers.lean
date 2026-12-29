/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.HomFree
public import TauCeti.Algebra.Module.GradedModule.Polynomial
public import TauCeti.Algebra.Module.GradedModule.Trivial
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

/-!
# Ordinary consumers of whole graded Hom base change

These examples exercise empty finite coordinates, mixed shifts, unsigned odd tensor products,
and the specializations `ℤ[e] → ℤ` and `ℤ → ℤ[t]`.
-/

public section

noncomputable section

open CategoryTheory Module Polynomial TensorProduct
open scoped DirectSum Kronecker

namespace TauCeti.GradedModuleCat

/-- Doubling the ordinary polynomial degree, so that the variable has degree two. -/
def doubleDegree : ℤ →+ ℤ where
  toFun n := 2 * n
  map_zero' := by omega
  map_add' _ _ := by omega

/-- The polynomial grading in which `X` has degree two. -/
abbrev evenPolynomialGrading : ℤ → Submodule ℤ ℤ[X] :=
  coarsenGrading (Polynomial.degreeGrade ℤ) doubleDegree

/-! ### The specialization `ℤ[e] → ℤ`, `e ↦ 0` -/

def evalZeroRingHom : ℤ[X] →+* ℤ := Polynomial.evalRingHom 0

local instance : Algebra ℤ[X] ℤ := evalZeroRingHom.toAlgebra

local instance : IsScalarTower ℤ ℤ[X] ℤ :=
  IsScalarTower.of_algebraMap_eq' <| by
    ext n
    simp [evalZeroRingHom, RingHom.algebraMap_toAlgebra]

/-- Evaluation at zero sends ordinary degree `i` to doubled degree `2i`. -/
theorem evalZero_mem {i : ℤ} {a : ℤ[X]} (ha : a ∈ Polynomial.degreeGrade ℤ i) :
    algebraMap ℤ[X] ℤ a ∈ trivialGrading ℤ ℤ (doubleDegree i) := by
  rw [mem_trivialGrading_iff]
  by_cases hi : i = 0
  · left
    simp [hi, doubleDegree]
  · right
    rw [RingHom.algebraMap_toAlgebra]
    change a.eval 0 = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    by_contra hcoeff
    exact hi ((Polynomial.mem_degreeGrade_iff.mp ha 0 hcoeff).symm)

/-- Evaluation at zero is graded from the degree-two polynomial grading to the trivial grading. -/
theorem evalZero_even_mem {i : ℤ} {a : ℤ[X]} (ha : a ∈ evenPolynomialGrading i) :
    algebraMap ℤ[X] ℤ a ∈ trivialGrading ℤ ℤ i := by
  refine coarsenGrading_induction ha (fun n hn a ha ↦ ?_)
    (by simp) fun _ _ hx hy ↦ by
      simpa using add_mem hx hy
  exact hn ▸ evalZero_mem ha

abbrev polyRegular : GradedModuleCat evenPolynomialGrading := regular

noncomputable abbrev evalZeroRegular :
    GradedModuleCat (trivialGrading ℤ ℤ) :=
  extendScalarsObj (A := ℤ[X]) (B := ℤ) (𝒜 := evenPolynomialGrading)
    (ℬ := trivialGrading ℤ ℤ)
      (fun {i a} ha ↦ evalZero_even_mem (i := i) (a := a) ha) polyRegular

/-- Under `ℤ[e] → ℤ`, the unit endomorphism survives. -/
theorem evalZero_wholeHom_identity_survives :
    gradedHomBaseChangeLinearEquiv (k := ℤ) (A := ℤ[X]) (B := ℤ)
        (𝒜 := evenPolynomialGrading) (ℬ := trivialGrading ℤ ℤ)
        (fun {i a} ha ↦ evalZero_even_mem (i := i) (a := a) ha)
        polyRegular polyRegular
        ((1 : ℤ) ⊗ₜ[ℤ[X]] (LinearMap.id : ℤ[X] →ₗ[ℤ[X]] ℤ[X])) =
      (LinearMap.id : evalZeroRegular →ₗ[ℤ] evalZeroRegular) :=
  gradedHomBaseChangeLinearEquiv_id (k := ℤ) (A := ℤ[X]) (B := ℤ)
    (𝒜 := evenPolynomialGrading) (ℬ := trivialGrading ℤ ℤ)
      (fun {i a} ha ↦ evalZero_even_mem (i := i) (a := a) ha) _

/-- Under `ℤ[e] → ℤ`, multiplication by the positive-degree generator disappears. -/
theorem evalZero_wholeHom_generator_disappears :
    gradedHomBaseChangeLinearEquiv (k := ℤ) (A := ℤ[X]) (B := ℤ)
        (𝒜 := evenPolynomialGrading) (ℬ := trivialGrading ℤ ℤ)
        (fun {i a} ha ↦ evalZero_even_mem (i := i) (a := a) ha)
        polyRegular polyRegular
        ((1 : ℤ) ⊗ₜ[ℤ[X]] LinearMap.lsmul ℤ[X] ℤ[X] X) = 0 := by
  let dB : DistribMulAction ℤ[X] ℤ :=
    (inferInstance : Module ℤ[X] ℤ).toDistribMulAction
  let dP : DistribMulAction ℤ[X] polyRegular :=
    polyRegular.isModule.toDistribMulAction
  let _ : DistribMulAction ℤ[X] ℤ := dB
  let _ : DistribMulAction ℤ[X] polyRegular := dP
  rw [gradedHomBaseChangeLinearEquiv_tmul, one_smul]
  have hX : algebraMap ℤ[X] ℤ X = 0 := by
    rw [RingHom.algebraMap_toAlgebra]
    simp [evalZeroRingHom]
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b a =>
    rw [LinearMap.baseChange_tmul, LinearMap.zero_apply]
    change b ⊗ₜ[ℤ[X]] (X * a) = 0
    rw [show (X : ℤ[X]) * a = (X : ℤ[X]) • a by
      have hModule : polyRegular.isModule = Semiring.toModule := rfl
      change X * a = polyRegular.isModule.smul X a
      rw [hModule]
      rfl]
    rw [TensorProduct.tmul_smul (r := (X : ℤ[X]))]
    change dB.smul X b ⊗ₜ[ℤ[X]] a = 0
    dsimp only [dB]
    change (algebraMap ℤ[X] ℤ X * b) ⊗ₜ[ℤ[X]] a = 0
    rw [hX, zero_mul, zero_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### The extension `ℤ → ℤ[t]` -/

/-- The canonical inclusion of trivially graded integers preserves degree for the degree-two
polynomial grading. -/
theorem intCast_mem {i : ℤ} {a : ℤ} (ha : a ∈ trivialGrading ℤ ℤ i) :
    algebraMap ℤ ℤ[X] a ∈ evenPolynomialGrading i := by
  rw [mem_trivialGrading_iff] at ha
  rcases ha with rfl | rfl
  · have hC : (Polynomial.C a : ℤ[X]) ∈ Polynomial.degreeGrade ℤ 0 := by
      rw [Polynomial.mem_degreeGrade_iff]
      intro n hn
      change (Polynomial.C a).coeff n ≠ 0 at hn
      by_contra hn0
      have hn0' : n ≠ 0 := by omega
      exact hn (Polynomial.coeff_C_of_ne_zero hn0')
    convert mem_coarsenGrading_of_mem doubleDegree hC using 1 <;>
      simp [evenPolynomialGrading, doubleDegree]
  · simp

noncomputable abbrev intPolynomialShift (n : ℤ) :
    GradedModuleCat evenPolynomialGrading :=
  extendScalarsObj (A := ℤ) (B := ℤ[X]) (𝒜 := trivialGrading ℤ ℤ)
    (ℬ := evenPolynomialGrading)
      (fun {i a} ha ↦ intCast_mem (i := i) (a := a) ha)
      ((regular (𝒜 := trivialGrading ℤ ℤ)).shiftObj n)

abbrev intShift (n : ℤ) : GradedModuleCat (trivialGrading ℤ ℤ) :=
  (regular (𝒜 := trivialGrading ℤ ℤ)).shiftObj n

/-- The whole-Hom comparison for `ℤ → ℤ[t]` is unchanged on a mixed pair of shifts. The grading
still records the shifted source and target degrees. -/
theorem intToPolynomial_mixed_shift_comparison :
    gradedHomBaseChangeLinearEquiv
        (fun {i a} ha ↦ intCast_mem (i := i) (a := a) ha)
        (intShift 2) (intShift 0) =
      gradedHomBaseChangeLinearEquiv
        (fun {i a} ha ↦ intCast_mem (i := i) (a := a) ha)
        (regular (𝒜 := trivialGrading ℤ ℤ))
        (regular (𝒜 := trivialGrading ℤ ℤ)) :=
  gradedHomBaseChangeLinearEquiv_shiftObj
    (B := ℤ[X]) (𝒜 := trivialGrading ℤ ℤ) (ℬ := evenPolynomialGrading)
    (fun {i a} ha ↦ intCast_mem (i := i) (a := a) ha)
    (regular (𝒜 := trivialGrading ℤ ℤ))
    (regular (𝒜 := trivialGrading ℤ ℤ)) 2 0

/-! ### Finite shifted-free matrix checks -/

def unitDegree (n : ℤ) : Unit → ℤ := fun _ ↦ n

/-- The variable belongs to degree two in the doubled polynomial grading. -/
theorem X_mem_evenPolynomialGrading : (X : ℤ[X]) ∈ evenPolynomialGrading 2 := by
  have hX := mem_coarsenGrading_of_mem doubleDegree
    (Polynomial.X_pow_mem_degreeGrade (k := ℤ) 1)
  simpa [evenPolynomialGrading, doubleDegree] using hX

/-- Before extending `ℤ → ℤ[t]`, the degree-zero Hom from `ℤ{2}` to `ℤ` is zero. -/
theorem int_degreeZero_shift_two_eq_zero
    (f : free (trivialGrading ℤ ℤ) (unitDegree 2) →ₗ[ℤ]
      free (trivialGrading ℤ ℤ) (unitDegree 0))
    (hf : f ∈ (gradedHom (free (trivialGrading ℤ ℤ) (unitDegree 2))
      (free (trivialGrading ℤ ℤ) (unitDegree 0))).grading.piece 0) : f = 0 := by
  apply (freeHomMatrixEquiv (unitDegree 2) (unitDegree 0)).injective
  apply Matrix.ext
  intro j i
  have hij := (mem_gradedHom_free_piece_iff (unitDegree 2) (unitDegree 0) 0 f).mp hf j i
  rw [mem_trivialGrading_iff] at hij
  rcases hij with hdegree | hzero
  · simp [unitDegree] at hdegree
  · simpa using hzero

/-- The map represented by the one-by-one matrix `(t)` after extending to `ℤ[t]`. -/
noncomputable def polynomialNewDegreeZeroMap :
    free evenPolynomialGrading (unitDegree 2) →ₗ[ℤ[X]]
      free evenPolynomialGrading (unitDegree 0) :=
  (freeHomMatrixEquiv (unitDegree 2) (unitDegree 0)).symm (Matrix.of fun _ _ ↦ X)

/-- The new map with matrix `(t)` is homogeneous of degree zero. -/
theorem polynomialNewDegreeZeroMap_mem :
    polynomialNewDegreeZeroMap ∈
      (gradedHom (free evenPolynomialGrading (unitDegree 2))
        (free evenPolynomialGrading (unitDegree 0))).grading.piece 0 := by
  rw [mem_gradedHom_free_piece_iff]
  intro j i
  rw [polynomialNewDegreeZeroMap]
  rw [freeHomMatrixEquiv_apply_symm_apply]
  simpa [unitDegree] using X_mem_evenPolynomialGrading

/-- The new degree-zero map is nonzero. -/
theorem polynomialNewDegreeZeroMap_ne_zero : polynomialNewDegreeZeroMap ≠ 0 := by
  intro h
  have hentry := congrFun (congrFun
    (congrArg (freeHomMatrixEquiv (unitDegree 2) (unitDegree 0)) h) ()) ()
  rw [polynomialNewDegreeZeroMap, freeHomMatrixEquiv_apply_symm_apply] at hentry
  simp at hentry

def foamSourceDegree : Bool → ℤ
  | false => 1
  | true => -1

noncomputable def foamDegreeOneMap :
    free evenPolynomialGrading foamSourceDegree →ₗ[ℤ[X]]
      free evenPolynomialGrading (unitDegree 0) :=
  (freeHomMatrixEquiv foamSourceDegree (unitDegree 0)).symm
    (Matrix.of fun _ i ↦ if i then 1 else X)

/-- The two entries `(e, 1)` define a nonzero degree-one map. -/
theorem foamDegreeOneMap_mem :
    foamDegreeOneMap ∈
      (gradedHom (free evenPolynomialGrading foamSourceDegree)
        (free evenPolynomialGrading (unitDegree 0))).grading.piece 1 := by
  rw [mem_gradedHom_free_piece_iff]
  intro j i
  rw [foamDegreeOneMap]
  rw [freeHomMatrixEquiv_apply_symm_apply]
  cases i <;> simp [foamSourceDegree, unitDegree, X_mem_evenPolynomialGrading,
    SetLike.one_mem_graded]

/-- Under `e ↦ 0`, the `e` entry disappears while the unit entry survives. -/
theorem evalZero_foamDegreeOneMap_entries :
    evalZeroRingHom
        (freeHomMatrixEquiv foamSourceDegree (unitDegree 0) foamDegreeOneMap () false) = 0 ∧
      evalZeroRingHom
        (freeHomMatrixEquiv foamSourceDegree (unitDegree 0) foamDegreeOneMap () true) = 1 := by
  rw [foamDegreeOneMap, freeHomMatrixEquiv_apply_symm_apply]
  simp [evalZeroRingHom]

/-- A finite free Hom with empty source coordinates is zero. -/
theorem freeHom_empty_eq_zero {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
    (d : Fin 0 → ℤ) {J : Type} [Finite J] (e : J → ℤ)
    (f : free 𝒜 d →ₗ[A] free 𝒜 e) : f = 0 := by
  apply (freeHomMatrixEquiv (𝒜 := 𝒜) d e).injective
  apply Matrix.ext
  intro j i
  exact Fin.elim0 i

/-- Every finite matrix occurs in the whole (all-degree) finite free Hom carrier. -/
theorem freeHom_full_matrix {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
    {I J : Type} [Finite I] [Finite J] (d : I → ℤ) (e : J → ℤ) (X : Matrix J I A) :
    freeHomMatrixEquiv (𝒜 := 𝒜) d e ((freeHomMatrixEquiv (𝒜 := 𝒜) d e).symm X) = X :=
  freeHomMatrixEquiv_apply_symm_apply (𝒜 := 𝒜) d e X

/-- Composition in an ordinary finite shifted-free consumer is matrix multiplication. -/
theorem freeHom_composition_matrix {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
    {I J K : Type} [Finite I] [Finite J] [Finite K] [Fintype J]
    (d : I → ℤ) (e : J → ℤ) (c : K → ℤ)
    (f : free 𝒜 d →ₗ[A] free 𝒜 e) (g : free 𝒜 e →ₗ[A] free 𝒜 c) :
    freeHomMatrixEquiv d c (g ∘ₗ f) =
      freeHomMatrixEquiv e c g * freeHomMatrixEquiv d e f :=
  freeHomMatrixEquiv_comp d e c f g

/-- A concrete rank-one map of odd degree. -/
noncomputable def oddUnitMap :
    free (trivialGrading ℤ ℤ) (unitDegree 0) →ₗ[ℤ]
      free (trivialGrading ℤ ℤ) (unitDegree 1) :=
  (freeHomMatrixEquiv (unitDegree 0) (unitDegree 1)).symm (1 : Matrix Unit Unit ℤ)

theorem oddUnitMap_mem :
    oddUnitMap ∈
      (gradedHom (free (trivialGrading ℤ ℤ) (unitDegree 0))
        (free (trivialGrading ℤ ℤ) (unitDegree 1))).grading.piece 1 := by
  rw [mem_gradedHom_free_piece_iff]
  intro j i
  rw [oddUnitMap, freeHomMatrixEquiv_apply_symm_apply]
  simp [unitDegree]

/-- Tensoring two odd maps uses the unsigned Kronecker product, with no minus sign. -/
theorem odd_tensor_matrix_unsigned :
    LinearMap.toMatrix
        ((freeBasis (𝒜 := trivialGrading ℤ ℤ) (unitDegree 0)).tensorProduct
          (freeBasis (𝒜 := trivialGrading ℤ ℤ) (unitDegree 0)))
        ((freeBasis (𝒜 := trivialGrading ℤ ℤ) (unitDegree 1)).tensorProduct
          (freeBasis (𝒜 := trivialGrading ℤ ℤ) (unitDegree 1)))
        (TensorProduct.map oddUnitMap oddUnitMap) =
      LinearMap.toMatrix
          (freeBasis (𝒜 := trivialGrading ℤ ℤ) (unitDegree 0))
          (freeBasis (𝒜 := trivialGrading ℤ ℤ) (unitDegree 1)) oddUnitMap ⊗ₖ
        LinearMap.toMatrix
          (freeBasis (𝒜 := trivialGrading ℤ ℤ) (unitDegree 0))
          (freeBasis (𝒜 := trivialGrading ℤ ℤ) (unitDegree 1)) oddUnitMap :=
  freeHomMatrix_tensor (𝒜 := trivialGrading ℤ ℤ)
    (unitDegree 0) (unitDegree 1) (unitDegree 0) (unitDegree 1) oddUnitMap oddUnitMap

end TauCeti.GradedModuleCat
