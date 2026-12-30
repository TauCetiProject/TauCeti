/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.WeakBialgebra.CounitalSubalgebra
public import TauCeti.RingTheory.SeparabilityIdempotent
import Mathlib.Algebra.Module.BigOperators

/-!
# The counit pairing between the bases of a weak bialgebra

Write the coproduct of the unit as a sum of tensors `sᵢ ⊗ tᵢ` with `sᵢ` in the source base
and `tᵢ` in the target base. The pairing `ε(s t)` recovers each base from this expansion.
Contracting in the opposite order gives the inverse of each restricted counital map.
For example, the inverse of `ε_t` on the source base sends `a` to `∑ᵢ ε(tᵢ a) sᵢ`.
These formulas let us work inside the tensor squares of the bases without any flatness assumption.
Their products are one by multiplicativity of the coproduct, so both bases are separable
already for a weak bialgebra.

See G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
C*-structure*, §2.2, Theorem 2.10 and Proposition 2.11.
-/

public section

open Coalgebra TensorProduct

namespace TauCeti.WeakBialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [WeakBialgebra R A]

variable (R A) in
/-- The coproduct of the unit admits an expansion with the two legs in their respective
bases, even when the ambient algebra is not free. -/
theorem exists_sum_tmul_eq_comul_one :
    ∃ (I : Finset (A × A)) (s : A × A → sourceSubalgebra R A) (t : A × A → targetSubalgebra R A),
      ∑ i ∈ I, (s i : A) ⊗ₜ[R] (t i : A) = comul 1 := by
  let d := ℛ R (1 : A)
  refine ⟨d.index, fun i ↦ sourceProjection R A (d.left i),
    fun i ↦ targetProjection R A (d.right i), ?_⟩
  have h : (targetCounit R).lTensor A ((sourceCounit R).rTensor A (comul (R := R) (1 : A))) =
      comul 1 := by rw [rTensor_sourceCounit_comul_one, lTensor_targetCounit_comul_one]
  simpa [← d.eq] using h

section Pairing

variable {ι : Type*} {I : Finset ι} {s : ι → sourceSubalgebra R A} {t : ι → targetSubalgebra R A}
  (hd : ∑ i ∈ I, (s i : A) ⊗ₜ[R] (t i : A) = comul 1)

include hd

/-- Contract the first leg of the unit tensor to compute the target projection. -/
theorem sum_counit_mul_smul_eq_targetProjection (a : A) :
    ∑ i ∈ I, counit (R := R) ((s i : A) * a) • t i = targetProjection R A a := by
  apply Subtype.ext
  simp [targetCounit_apply, ← hd, Finset.sum_mul]

/-- Contract the second leg of the unit tensor to compute the source projection. -/
theorem sum_counit_mul_smul_eq_sourceProjection (a : A) :
    ∑ i ∈ I, counit (R := R) (a * (t i : A)) • s i = sourceProjection R A a := by
  apply Subtype.ext
  simp [sourceCounit_apply, ← hd, Finset.mul_sum]

/-- Expansion of the counit pairing with the source leg on the right of the first factor. -/
private theorem sum_counit_mul_counit_eq (a b : A) :
    ∑ i ∈ I, counit (R := R) (a * (s i : A)) * counit ((t i : A) * b) =
      counit (a * b) := by
  simpa [← hd] using (counit_mul_mul (R := R) a 1 b).symm

/-- The second contraction of the target tensor recovers the target projection. -/
theorem sum_counit_mul_smul_targetProjection (a : A) :
    ∑ i ∈ I, counit (R := R) ((t i : A) * a) • targetProjection R A (s i) =
      targetProjection R A a := by
  simp_rw [← sum_counit_mul_smul_eq_targetProjection hd, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_smul, mul_comm (counit (R := R) ((t _ : A) * a)), ← Finset.sum_smul,
    sum_counit_mul_counit_eq hd]

/-- The first contraction of the source tensor recovers the source projection. -/
theorem sum_counit_mul_smul_sourceProjection (a : A) :
    ∑ i ∈ I, counit (R := R) (a * (s i : A)) • sourceProjection R A (t i) =
      sourceProjection R A a := by
  simp_rw [← sum_counit_mul_smul_eq_sourceProjection hd, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [smul_smul, ← Finset.sum_smul, sum_counit_mul_counit_eq hd]

/-- The contraction inverse to the target projection on the source base. -/
theorem sum_counit_mul_targetCounit_smul (a : sourceSubalgebra R A) :
    ∑ i ∈ I, counit (R := R) ((t i : A) * targetCounit R (a : A)) • s i = a := by
  have hc (i : ι) := (commute_of_mem_sourceSubalgebra_of_mem_targetSubalgebra
    a.property (t i).property).eq
  simp only [counit_mul_targetCounit, ← hc, sum_counit_mul_smul_eq_sourceProjection hd,
    sourceProjection_coe]

/-- The contraction inverse to the source projection on the target base. -/
theorem sum_counit_sourceCounit_mul_smul (a : targetSubalgebra R A) :
    ∑ i ∈ I, counit (R := R) (sourceCounit R (a : A) * (s i : A)) • t i = a := by
  have hc (i : ι) := (commute_of_mem_sourceSubalgebra_of_mem_targetSubalgebra
    (s i).property a.property).eq
  simp only [counit_sourceCounit_mul, ← hc, sum_counit_mul_smul_eq_targetProjection hd,
    targetProjection_coe]

end Pairing

/-- The target counital map restricts to a bijection from the source base to the target. -/
theorem bijOn_targetCounit :
    Set.BijOn (targetCounit R) (↑(sourceSubalgebra R A) : Set A)
      (↑(targetSubalgebra R A) : Set A) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  let g (a : A) := ∑ i ∈ I, counit (R := R) ((t i : A) * a) • s i
  refine Set.InvOn.bijOn (f' := fun a ↦ (g a : A)) ⟨?_, ?_⟩
    (fun _ _ ↦ mem_targetSubalgebra_iff.mpr (by simp)) (fun a _ ↦ (g a).property)
  · exact fun a ha ↦ congrArg Subtype.val (sum_counit_mul_targetCounit_smul hd ⟨a, ha⟩)
  · intro a ha
    simpa [g, mem_targetSubalgebra_iff.mp ha] using
      congrArg Subtype.val (sum_counit_mul_smul_targetProjection hd a)

/-- The source counital map restricts to a bijection from the target base to the source. -/
theorem bijOn_sourceCounit :
    Set.BijOn (sourceCounit R) (↑(targetSubalgebra R A) : Set A)
      (↑(sourceSubalgebra R A) : Set A) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  let g (a : A) := ∑ i ∈ I, counit (R := R) (a * (s i : A)) • t i
  refine Set.InvOn.bijOn (f' := fun a ↦ (g a : A)) ⟨?_, ?_⟩
    (fun _ _ ↦ mem_sourceSubalgebra_iff.mpr (by simp)) (fun a _ ↦ (g a).property)
  · exact fun a ha ↦ congrArg Subtype.val (sum_counit_sourceCounit_mul_smul hd ⟨a, ha⟩)
  · intro a ha
    simpa [g, mem_sourceSubalgebra_iff.mp ha] using
      congrArg Subtype.val (sum_counit_mul_smul_sourceProjection hd a)

variable (R A) in
/-- The dual tensor of the counit pairing on the target base. -/
def targetTensor : targetSubalgebra R A ⊗[R] targetSubalgebra R A :=
  map (targetProjection R A) (targetProjection R A) (comul 1)

variable (R A) in
/-- The dual tensor of the counit pairing on the source base. -/
def sourceTensor : sourceSubalgebra R A ⊗[R] sourceSubalgebra R A :=
  map (sourceProjection R A) (sourceProjection R A) (comul 1)

theorem targetTensor_def :
    targetTensor R A = map (targetProjection R A) (targetProjection R A) (comul 1) := (rfl)

theorem sourceTensor_def :
    sourceTensor R A = map (sourceProjection R A) (sourceProjection R A) (comul 1) := (rfl)

section Expansion

variable {ι : Type*} {I : Finset ι} {s : ι → sourceSubalgebra R A} {t : ι → targetSubalgebra R A}
  (hd : ∑ i ∈ I, (s i : A) ⊗ₜ[R] (t i : A) = comul 1)

include hd

/-- A source–target expansion of the coproduct gives the target tensor. -/
theorem targetTensor_eq_sum :
    targetTensor R A = ∑ i ∈ I, targetProjection R A (s i) ⊗ₜ[R] t i := by
  simp [targetTensor_def, ← hd]

/-- A source–target expansion of the coproduct gives the source tensor. -/
theorem sourceTensor_eq_sum :
    sourceTensor R A = ∑ i ∈ I, s i ⊗ₜ[R] sourceProjection R A (t i) := by
  simp [sourceTensor_def, ← hd]

end Expansion

-- Both bases use the same two reconstructions for the restriction of the counit.
private theorem tmul_one_mul_sum_of_counit {B : Subalgebra R A} {ι : Type*}
    (I : Finset ι) (x y : ι → B)
    (hx : ∀ b : B, ∑ i ∈ I, counit (R := R) ((y i : A) * b) • x i = b)
    (hy : ∀ b : B, ∑ i ∈ I, counit (R := R) ((b : A) * x i) • y i = b) (a : B) :
    (a ⊗ₜ[R] 1) * (∑ i ∈ I, x i ⊗ₜ[R] y i) =
      (∑ i ∈ I, x i ⊗ₜ[R] y i) * (1 ⊗ₜ[R] a) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  conv_lhs => arg 2; ext i; rw [← hx (a * x i), sum_tmul]
  conv_rhs => arg 2; ext i; rw [← hy (y i * a), tmul_sum]
  rw [Finset.sum_comm]
  simp only [smul_tmul, Subalgebra.coe_mul, mul_assoc]

/-- The target tensor commutes with the target base in the bimodule sense. -/
theorem tmul_one_mul_targetTensor (a : targetSubalgebra R A) :
    (a ⊗ₜ[R] 1) * targetTensor R A = targetTensor R A * (1 ⊗ₜ[R] a) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  rw [targetTensor_eq_sum hd]
  apply tmul_one_mul_sum_of_counit
  · intro b
    rw [sum_counit_mul_smul_targetProjection hd, targetProjection_coe]
  · intro b
    simpa using sum_counit_sourceCounit_mul_smul hd b

/-- The source tensor commutes with the source base in the bimodule sense. -/
theorem tmul_one_mul_sourceTensor (a : sourceSubalgebra R A) :
    (a ⊗ₜ[R] 1) * sourceTensor R A = sourceTensor R A * (1 ⊗ₜ[R] a) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  rw [sourceTensor_eq_sum hd]
  apply tmul_one_mul_sum_of_counit
  · intro b
    simpa using sum_counit_mul_targetCounit_smul hd b
  · intro b
    rw [sum_counit_mul_smul_sourceProjection hd, sourceProjection_coe]

/-- The target base is separable with the dual tensor of its counit pairing. -/
theorem isSeparabilityIdempotent_targetTensor :
    IsSeparabilityIdempotent R (targetSubalgebra R A) (targetTensor R A) where
  mul'_eq_one := by
    obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
    apply Subtype.ext
    have h := congrArg (TensorProduct.lid R A) (rTensor_counit_comul (R := R) ((1 : A) * 1))
    rw [comul_mul, mul_one, ← hd, Finset.mul_sum] at h
    simpa [targetTensor_eq_sum hd, ← sum_counit_mul_smul_eq_targetProjection hd,
      Finset.sum_mul, smul_mul_assoc] using h
  tmul_one_mul_eq_mul_one_tmul := tmul_one_mul_targetTensor

/-- The source base is separable with the dual tensor of its counit pairing. -/
theorem isSeparabilityIdempotent_sourceTensor :
    IsSeparabilityIdempotent R (sourceSubalgebra R A) (sourceTensor R A) where
  mul'_eq_one := by
    obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
    apply Subtype.ext
    have h := congrArg (TensorProduct.rid R A) (lTensor_counit_comul (R := R) ((1 : A) * 1))
    rw [comul_mul, mul_one, ← hd, Finset.sum_mul] at h
    simpa [sourceTensor_eq_sum hd, ← sum_counit_mul_smul_eq_sourceProjection hd,
      Finset.mul_sum, mul_smul_comm] using h
  tmul_one_mul_eq_mul_one_tmul := tmul_one_mul_sourceTensor

end TauCeti.WeakBialgebra
