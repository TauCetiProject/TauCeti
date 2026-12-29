/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AddChar.Int
public import TauCeti.Algebra.Homology.DG.Algebra.KoszulTwist
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor products of nonunital differential graded algebras

For internally ℤ-graded nonunital DG algebras over a commutative ring,
`IsNonUnitalDGAlgebra.braidedTensorProduct` equips the braided tensor product
for `TauCeti.koszulBichar` with the differential `d(a ⊗ b) = da ⊗ b + (-1)^|a| a ⊗ db`
for homogeneous `a`. This applies, for example, to augmentation ideals without units.

Only the left module needs a decomposition for `BraidedTensorProduct.differential`.
The sign rule needs additive inverses on the left.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, §3.1, for the sign convention.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A B : Type*} [CommRing R]

namespace BraidedTensorProduct

variable [AddCommMonoid A] [AddCommMonoid B] [Module R A] [Module R B]
  (𝒜 : ℤ → Submodule R A) (ℬ : ℤ → Submodule R B) [DirectSum.Decomposition 𝒜]
  (dA : A →ₗ[R] A) (dB : B →ₗ[R] B)

/-- The tensor differential, with the Koszul twist on the left factor in the second summand. -/
noncomputable def differential : Module.End R (BraidedTensorProduct R 𝒜 ℬ (koszulBichar R)) :=
  (ofLinearEquiv 𝒜 ℬ (koszulBichar R)).conj (dA.rTensor B +
    TensorProduct.map ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1) dB)

/-- Two zero differentials induce the zero differential on the tensor product. -/
@[simp] theorem differential_zero_zero : differential 𝒜 ℬ 0 0 = 0 := by
  simp [differential]

/-- The underlying linear operator on the ordinary tensor product. -/
@[simp] theorem differential_of (x : A ⊗[R] B) :
    differential 𝒜 ℬ dA dB (of 𝒜 ℬ (koszulBichar R) x) = of 𝒜 ℬ (koszulBichar R) ((dA.rTensor B +
      TensorProduct.map ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1) dB) x) := by
  rw [differential, LinearEquiv.conj_apply_apply, ofLinearEquiv_symm_apply,
    toTensorProduct_of, ofLinearEquiv_apply]

variable {𝒜 ℬ dA dB}

/-- Evaluation on arbitrary pure tensors. -/
@[simp] theorem differential_tmul (a : A) (b : B) :
    differential 𝒜 ℬ dA dB (tmul 𝒜 ℬ (koszulBichar R) a b) =
      tmul 𝒜 ℬ (koszulBichar R) (dA a) b +
        tmul 𝒜 ℬ (koszulBichar R) ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 a) (dB b) := by
  rw [← of_tmul, differential_of, LinearMap.add_apply, LinearMap.rTensor_tmul,
    TensorProduct.map_tmul, of_add, of_tmul, of_tmul]

end BraidedTensorProduct

open BraidedTensorProduct

/-- For homogeneous `a ∈ 𝒜 p`, `d (a ⊗ b) = dA a ⊗ b + (-1)^p • (a ⊗ dB b)`.
The element `b` need not be homogeneous. -/
theorem BraidedTensorProduct.differential_tmul_of_mem
    [AddCommGroup A] [AddCommMonoid B] [Module R A] [Module R B]
    {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [DirectSum.Decomposition 𝒜]
    {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (b : B) :
    differential 𝒜 ℬ dA dB (tmul 𝒜 ℬ (koszulBichar R) a b) =
      tmul 𝒜 ℬ (koszulBichar R) (dA a) b + p.negOnePow • tmul 𝒜 ℬ (koszulBichar R) a (dB b) := by
  rw [differential_tmul, InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ ha,
    one_mul, smul_tmul, Units.smul_def, Int.cast_smul_eq_zsmul]

variable [NonUnitalRing A] [NonUnitalRing B] [Module R A] [Module R B]
  [IsScalarTower R A A] [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
  [SetLike.GradedMul 𝒜] [SetLike.GradedMul ℬ] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- The signed tensor product of nonunital differential graded algebras is a nonunital
differential graded algebra for the total grading. -/
theorem IsNonUnitalDGAlgebra.braidedTensorProduct (hA : IsNonUnitalDGAlgebra 𝒜 dA)
    (hB : IsNonUnitalDGAlgebra ℬ dB) :
    IsNonUnitalDGAlgebra (grading 𝒜 ℬ (koszulBichar R)) (differential 𝒜 ℬ dA dB) where
  map_mem {n x} hx := by
    rw [← of_toTensorProduct x, differential_of, of_mem_grading_iff]
    rw [← toTensorProduct_mem_iff] at hx
    simpa only [zero_add] using ((hA.isHomogeneous.rTensor _).add
      (((InternalGrading.ofDecomposition 𝒜).isHomogeneous_koszulTwist 1).tensorProduct
        hB.isHomogeneous)).map_mem hx
  sq_zero x := by
    rw [← of_toTensorProduct x, differential_of, differential_of]
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_add_lTensor_comp_rTensor_comp_self _ _ _
        (by ext a; simp [hA.koszulTwist_one_map])]
    simp [hA.comp_self_eq_zero, hB.comp_self_eq_zero]
  leibniz {n x} hx y := by
    let D := differential 𝒜 ℬ dA dB
    let m := mulHom 𝒜 ℬ (koszulBichar R)
    have h : D ∘ₗ m x = m (D x) + negOnePowCast R n • (m x ∘ₗ D) := by
      refine linearMap_ext_of_mem 𝒜 ℬ _ fun r _ c hc d _ ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, m, mulHom_apply]
      refine grading_induction hx (fun p q hp a ha b hb ↦ ?_) (by simp) fun _ _ h k ↦ by
        simp only [add_mul, map_add, h, k, smul_add]
        abel
      rw [← hp, tmul_mul_tmul_of_mem 𝒜 ℬ _ a hb hc d, map_smul,
        differential_tmul_of_mem (SetLike.mul_mem_graded ha hc),
        differential_tmul_of_mem ha, differential_tmul_of_mem hc, hA.leibniz ha, hB.leibniz hb]
      simp only [negOnePow_smul_eq_negOnePowCast_smul (R := R), add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, tmul_mul_tmul_of_mem 𝒜 ℬ _ _ hb hc,
        tmul_mul_tmul_of_mem 𝒜 ℬ _ _ (hB.map_mem hb) hc,
        tmul_mul_tmul_of_mem 𝒜 ℬ _ _ hb (hA.map_mem hc)]
      simp only [koszulBichar_apply, ← Int.negOnePow_def, ← negOnePowCast_eq_intCast, add_tmul,
        tmul_add, smul_tmul, tmul_smul, add_mul, mul_add, one_mul, mul_one, negOnePowCast_add]
      -- In the term with dA c the Leibniz sign and the crossing each contribute one extra q.
      match_scalars <;> first
        | ring1
        | linear_combination -negOnePowCast R p * negOnePowCast R (q * r) *
            negOnePowCast_mul_self (R := R) q
    simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, m, mulHom_apply,
      ← negOnePow_smul_eq_negOnePowCast_smul] using LinearMap.congr_fun h y

end TauCeti
