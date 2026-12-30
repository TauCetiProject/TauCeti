/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.DFinsupp.Module

/-!
# Graded exponentials and the torus conformal vector

These are the two building blocks of Zhu's square-bracket coordinate change. The graded
exponential follows the construction in *Lean_VOA* by Fedor K. Popov and Leonardo Rastelli.
The torus shift is Gannon's equation (5.3.16a), following Zhu, JAMS 9 (1996), Section 4.
-/

public section

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable (A : TauCeti.VertexOperatorAlgebraAxioms K V)

noncomputable section

/-- The family of maps which multiplies the weight-`k` block by `f k`. -/
private def gradedScalarFamily (f : ℤ → K) (k : ℤ) : A.grading k →ₗ[K] V :=
  (f k) • (A.grading k).subtype

/-- The block-scalar endomorphism which acts by `f k` on the weight-`k` subspace. -/
def gradedScalar (f : ℤ → K) : Module.End K V :=
  let _ := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
  (DFinsupp.lsum K (A.gradedScalarFamily f)).comp
    (DirectSum.decomposeLinearEquiv A.grading).toLinearMap

/-- A block-scalar endomorphism has the prescribed value on every homogeneous state. -/
theorem gradedScalar_apply_of_mem (f : ℤ → K) {k : ℤ} {v : V} (hv : v ∈ A.grading k) :
    A.gradedScalar f v = f k • v := by
  let _ := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
  change (DFinsupp.lsum K (A.gradedScalarFamily f)) (DirectSum.decompose A.grading v) = _
  rw [DirectSum.decompose_of_mem A.grading hv]
  change (DFinsupp.lsum K (A.gradedScalarFamily f)) (DFinsupp.single k ⟨v, hv⟩) = _
  rw [DFinsupp.lsum_single K (A.gradedScalarFamily f)]
  simp only [gradedScalarFamily, LinearMap.smul_apply, Submodule.coe_subtype]

/-- The constant-one block-scalar endomorphism is the identity. -/
theorem gradedScalar_one : A.gradedScalar (fun _ ↦ 1) = LinearMap.id := by
  let _ := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
  apply DirectSum.decompose_lhom_ext A.grading
  intro k
  ext v
  simp [A.gradedScalar_apply_of_mem _ v.property]

/-- Pointwise multiplication of scalar families becomes composition of block operators. -/
theorem gradedScalar_mul (f g : ℤ → K) :
    A.gradedScalar (f * g) = (A.gradedScalar f).comp (A.gradedScalar g) := by
  let _ := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
  apply DirectSum.decompose_lhom_ext A.grading
  intro k
  ext v
  simp [A.gradedScalar_apply_of_mem _ v.property, smul_smul, mul_comm]

/-- Block-scalar endomorphisms commute under composition. -/
theorem gradedScalar_comp_comm (f g : ℤ → K) :
    (A.gradedScalar f).comp (A.gradedScalar g) =
      (A.gradedScalar g).comp (A.gradedScalar f) := by
  rw [← A.gradedScalar_mul, ← A.gradedScalar_mul]
  congr 1
  exact mul_comm f g

/-- A nowhere-zero scalar family gives a linear equivalence, with pointwise inverse. -/
@[expose]
def gradedScalarEquiv (f : ℤ → K) (hf : ∀ k, f k ≠ 0) : V ≃ₗ[K] V where
  toLinearMap := A.gradedScalar f
  invFun := A.gradedScalar (fun k ↦ (f k)⁻¹)
  left_inv v := by
    have hfam : (fun k ↦ (f k)⁻¹) * f = fun _ ↦ 1 := by
      ext k
      exact inv_mul_cancel₀ (hf k)
    have hmap : (A.gradedScalar fun k ↦ (f k)⁻¹).comp (A.gradedScalar f) =
        LinearMap.id := by
      rw [← A.gradedScalar_mul, hfam, A.gradedScalar_one]
    change ((A.gradedScalar fun k ↦ (f k)⁻¹).comp (A.gradedScalar f)) v = v
    rw [hmap, LinearMap.id_apply]
  right_inv v := by
    have hfam : f * (fun k ↦ (f k)⁻¹) = fun _ ↦ 1 := by
      ext k
      exact mul_inv_cancel₀ (hf k)
    have hmap : (A.gradedScalar f).comp (A.gradedScalar fun k ↦ (f k)⁻¹) =
        LinearMap.id := by
      rw [← A.gradedScalar_mul, hfam, A.gradedScalar_one]
    change ((A.gradedScalar f).comp (A.gradedScalar fun k ↦ (f k)⁻¹)) v = v
    rw [hmap, LinearMap.id_apply]

/-- The equivalence acts through its underlying block-scalar endomorphism. -/
theorem gradedScalarEquiv_apply (f : ℤ → K) (hf : ∀ k, f k ≠ 0) (v : V) :
    A.gradedScalarEquiv f hf v = A.gradedScalar f v := rfl

section Complex

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
variable (B : TauCeti.VertexOperatorAlgebraAxioms ℂ W)

/-- The graded exponential `e^{zL₀}` acts on weight `k` by `exp (zk)`. -/
def gradedExpL0 (z : ℂ) : Module.End ℂ W :=
  B.gradedScalar fun k ↦ Complex.exp (z * (k : ℂ))

/-- On a homogeneous state, `e^{zL₀}` is multiplication by `exp (zk)`. -/
theorem gradedExpL0_apply_of_mem (z : ℂ) {k : ℤ} {v : W} (hv : v ∈ B.grading k) :
    B.gradedExpL0 z v = Complex.exp (z * (k : ℂ)) • v :=
  B.gradedScalar_apply_of_mem _ hv

/-- The graded exponential at zero is the identity. -/
theorem gradedExpL0_zero : B.gradedExpL0 0 = LinearMap.id := by
  rw [gradedExpL0]
  convert B.gradedScalar_one using 1
  ext k
  simp

/-- The graded exponentials form a one-parameter group under composition. -/
theorem gradedExpL0_add (z w : ℂ) :
    B.gradedExpL0 (z + w) = (B.gradedExpL0 z).comp (B.gradedExpL0 w) := by
  rw [gradedExpL0, gradedExpL0, gradedExpL0, ← B.gradedScalar_mul]
  congr 1
  ext k
  rw [Pi.mul_apply, ← Complex.exp_add]
  congr 1
  ring

/-- The homogeneous evaluation records simultaneously the exponential and the `L₀` eigenvalue. -/
theorem gradedExpL0_and_L_zero_apply (z : ℂ) {k : ℤ} {v : W} (hv : v ∈ B.grading k) :
    B.gradedExpL0 z v = Complex.exp (z * (k : ℂ)) • v ∧
      B.L 0 v = (k : ℂ) • v :=
  ⟨B.gradedExpL0_apply_of_mem z hv, B.L_zero_apply hv⟩

end Complex

/-- The `c/24`-shifted conformal vector in the torus coordinate. -/
def torusConformalVector : V :=
  A.conformalVector - (A.centralCharge / 24) • A.vacuum

/-- The weight-two component of the torus conformal vector. -/
def torusConformalVectorWeightTwo : V := A.conformalVector

/-- The weight-zero component of the torus conformal vector. -/
def torusConformalVectorWeightZero : V := -(A.centralCharge / 24) • A.vacuum

/-- The torus conformal vector is the sum of its weight-two and weight-zero components. -/
theorem torusConformalVector_eq_components :
    A.torusConformalVector =
      A.torusConformalVectorWeightTwo + A.torusConformalVectorWeightZero := by
  simp [torusConformalVector, torusConformalVectorWeightTwo,
    torusConformalVectorWeightZero, sub_eq_add_neg]

/-- The first component of the torus conformal vector has weight two. -/
theorem torusConformalVectorWeightTwo_mem :
    A.torusConformalVectorWeightTwo ∈ A.grading 2 := by
  simp [torusConformalVectorWeightTwo]

/-- The second component of the torus conformal vector has weight zero. -/
theorem torusConformalVectorWeightZero_mem :
    A.torusConformalVectorWeightZero ∈ A.grading 0 := by
  exact (A.grading 0).smul_mem _ A.vacuum_mem_grading_zero

/-- The torus conformal vector equals the original conformal vector exactly at zero
central charge. -/
theorem torusConformalVector_eq_conformalVector_iff :
    A.torusConformalVector = A.conformalVector ↔ A.centralCharge = 0 := by
  constructor
  · intro h
    by_cases hV : Subsingleton V
    · exact A.centralCharge_eq_zero_of_subsingleton hV
    · let _ : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
      have hvac : A.vacuum ≠ 0 := by
        intro hv
        have hone : (1 : Module.End K V) = 0 := by
          simpa [hv] using A.ncoeff_neg_one_field_vacuum
        exact one_ne_zero hone
      have hs : (A.centralCharge / 24) • A.vacuum = 0 := by
        exact sub_eq_self.mp h
      have hc : A.centralCharge / 24 = 0 := (smul_eq_zero.mp hs).resolve_right hvac
      rcases div_eq_zero_iff.mp hc with hc | h24
      · exact hc
      · norm_num at h24
  · intro h
    simp [torusConformalVector, h]

/-- The torus conformal vector is homogeneous of weight two exactly when the central charge
vanishes; otherwise its vacuum component makes it genuinely inhomogeneous. -/
theorem torusConformalVector_mem_grading_two_iff :
    A.torusConformalVector ∈ A.grading 2 ↔ A.centralCharge = 0 := by
  constructor
  · intro ht
    let _ := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
    have hz2 : A.torusConformalVectorWeightZero ∈ A.grading 2 := by
      have heq : A.torusConformalVectorWeightZero =
          A.torusConformalVector - A.torusConformalVectorWeightTwo := by
        rw [A.torusConformalVector_eq_components]
        abel
      rw [heq]
      exact (A.grading 2).sub_mem ht A.torusConformalVectorWeightTwo_mem
    have hz : A.torusConformalVectorWeightZero = 0 := by
      by_contra hn
      have hk := DirectSum.degree_eq_of_mem_mem A.grading
        A.torusConformalVectorWeightZero_mem hz2 hn
      omega
    apply A.torusConformalVector_eq_conformalVector_iff.mp
    rw [A.torusConformalVector_eq_components, hz, add_zero,
      torusConformalVectorWeightTwo]
  · intro h
    rw [A.torusConformalVector_eq_conformalVector_iff.mpr h]
    exact A.conformalVector_mem_grading_two

/-- `L₀` kills the vacuum shift and acts on the torus conformal vector through its
weight-two component. -/
theorem L_zero_torusConformalVector :
    A.L 0 A.torusConformalVector = (2 : K) • A.conformalVector := by
  rw [torusConformalVector, map_sub, map_smul, A.L_zero_apply
    A.conformalVector_mem_grading_two, A.L_zero_apply A.vacuum_mem_grading_zero]
  simp

end

end TauCeti.VertexOperatorAlgebraAxioms
