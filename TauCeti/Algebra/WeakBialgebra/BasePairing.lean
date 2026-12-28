/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.WeakBialgebra.CounitalSubalgebra
import Mathlib.Algebra.Module.BigOperators

/-!
# The counit pairing between the bases of a weak bialgebra

Write the coproduct of the unit as a sum of tensors `sᵢ ⊗ tᵢ` with `sᵢ` in the source base
and `tᵢ` in the target base. The pairing `ε(s t)` recovers each base from this expansion.
Contracting in the opposite order gives the inverse of each restricted counital map.
For example, the inverse of `ε_t` on the source base sends `a` to `∑ᵢ ε(tᵢ a) sᵢ`.
These formulas let us work inside the tensor squares of the bases without any flatness assumption.

See G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
C*-structure*, §2.2 and Theorem 2.10.
-/

public section

open Coalgebra TensorProduct

namespace TauCeti.WeakBialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [WeakBialgebra R A]

/-- A target projection at the right end of a product disappears under the counit. -/
@[simp]
theorem counit_mul_targetCounit (a b : A) :
    counit (R := R) (a * targetCounit R b) = counit (a * b) := by
  simpa [targetCounit_apply, ← (ℛ R (1 : A)).eq, map_sum, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm] using (counit_mul_mul_swap (R := R) a 1 b).symm

/-- A source projection at the left end of a product disappears under the counit. -/
@[simp]
theorem counit_sourceCounit_mul (a b : A) :
    counit (R := R) (sourceCounit R a * b) = counit (a * b) := by
  simpa [sourceCounit_apply, ← (ℛ R (1 : A)).eq, map_sum, Finset.mul_sum, Finset.sum_mul,
    smul_mul_assoc, mul_comm] using (counit_mul_mul_swap (R := R) a 1 b).symm

/-- The target projection defines the action on the target base. -/
@[simp]
theorem targetCounit_mul_targetCounit (a b : A) :
    targetCounit R (a * targetCounit R b) = targetCounit R (a * b) := by
  rw [targetCounit_apply, targetCounit_apply (a * b)]
  simp [← (ℛ R (1 : A)).eq, Finset.sum_mul, ← mul_assoc]

/-- The source projection defines the right action on the source base. -/
@[simp]
theorem sourceCounit_sourceCounit_mul (a b : A) :
    sourceCounit R (sourceCounit R a * b) = sourceCounit R (a * b) := by
  rw [sourceCounit_apply, sourceCounit_apply (a * b)]
  simp [← (ℛ R (1 : A)).eq, Finset.mul_sum, mul_assoc]

/-- The target projection is linear for left multiplication by the target base. -/
@[simp]
theorem targetCounit_targetCounit_mul (a b : A) :
    targetCounit R (targetCounit R a * b) = targetCounit R a * targetCounit R b := by
  rw [← targetCounit_mul_targetCounit]
  exact mem_targetSubalgebra_iff.mp ((targetSubalgebra R A).mul_mem (by simp) (by simp))

/-- The source projection is linear for right multiplication by the source base. -/
@[simp]
theorem sourceCounit_mul_sourceCounit (a b : A) :
    sourceCounit R (a * sourceCounit R b) = sourceCounit R a * sourceCounit R b := by
  rw [← sourceCounit_sourceCounit_mul]
  exact mem_sourceSubalgebra_iff.mp ((sourceSubalgebra R A).mul_mem (by simp) (by simp))

variable (R A) in
/-- The target projection with codomain restricted to the target base. -/
def targetProjection : A →ₗ[R] targetSubalgebra R A :=
  (targetCounit R).codRestrict (targetSubalgebra R A).toSubmodule fun x ↦
    mem_targetSubalgebra_iff.mpr (targetCounit_targetCounit x)

variable (R A) in
/-- The source projection with codomain restricted to the source base. -/
def sourceProjection : A →ₗ[R] sourceSubalgebra R A :=
  (sourceCounit R).codRestrict (sourceSubalgebra R A).toSubmodule fun x ↦
    mem_sourceSubalgebra_iff.mpr (sourceCounit_sourceCounit x)

@[simp]
theorem coe_targetProjection (a : A) : (targetProjection R A a : A) = targetCounit R a := (rfl)

@[simp]
theorem coe_sourceProjection (a : A) : (sourceProjection R A a : A) = sourceCounit R a := (rfl)

@[simp]
theorem targetProjection_coe (a : targetSubalgebra R A) : targetProjection R A a = a :=
  Subtype.ext (targetCounit_coe a)

@[simp]
theorem sourceProjection_coe (a : sourceSubalgebra R A) : sourceProjection R A a = a :=
  Subtype.ext (sourceCounit_coe a)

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
  refine ⟨fun a _ ↦ mem_targetSubalgebra_iff.mpr (by simp), ?_, ?_⟩
  · intro a ha b hb h
    have e := sum_counit_mul_targetCounit_smul hd ⟨a, ha⟩
    rw [h, sum_counit_mul_targetCounit_smul hd ⟨b, hb⟩] at e
    exact (congrArg Subtype.val e).symm
  · intro a ha
    let b := ∑ i ∈ I, counit (R := R) ((t i : A) * a) • s i
    refine ⟨b, b.property, ?_⟩
    have e : targetProjection R A b = targetProjection R A a := by
      simp [b, sum_counit_mul_smul_targetProjection hd]
    simpa only [coe_targetProjection, mem_targetSubalgebra_iff.mp ha] using congrArg Subtype.val e

/-- The source counital map restricts to a bijection from the target base to the source. -/
theorem bijOn_sourceCounit :
    Set.BijOn (sourceCounit R) (↑(targetSubalgebra R A) : Set A)
      (↑(sourceSubalgebra R A) : Set A) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  refine ⟨fun a _ ↦ mem_sourceSubalgebra_iff.mpr (by simp), ?_, ?_⟩
  · intro a ha b hb h
    have e := sum_counit_sourceCounit_mul_smul hd ⟨a, ha⟩
    rw [h, sum_counit_sourceCounit_mul_smul hd ⟨b, hb⟩] at e
    exact (congrArg Subtype.val e).symm
  · intro a ha
    let b := ∑ i ∈ I, counit (R := R) (a * (s i : A)) • t i
    refine ⟨b, b.property, ?_⟩
    have e : sourceProjection R A b = sourceProjection R A a := by
      simp [b, sum_counit_mul_smul_sourceProjection hd]
    simpa only [coe_sourceProjection, mem_sourceSubalgebra_iff.mp ha] using congrArg Subtype.val e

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

/-- The target tensor commutes with the target base in the bimodule sense. -/
theorem tmul_one_mul_targetTensor (a : targetSubalgebra R A) :
    (a ⊗ₜ[R] 1) * targetTensor R A = targetTensor R A * (1 ⊗ₜ[R] a) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  rw [targetTensor_eq_sum hd, Finset.mul_sum, Finset.sum_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  -- Expand the first leg on the left and the second leg on the right.
  have hx (b : targetSubalgebra R A) := (sum_counit_mul_smul_targetProjection hd (b : A)).trans
    (targetProjection_coe b)
  conv_lhs => arg 2; ext i; rw [← hx (a * _), sum_tmul]
  conv_rhs => arg 2; ext j; rw [← sum_counit_sourceCounit_mul_smul hd (t j * a), tmul_sum]
  rw [Finset.sum_comm]
  simp only [smul_tmul, Subalgebra.coe_mul, coe_targetProjection, ← mul_assoc,
    counit_mul_targetCounit, counit_sourceCounit_mul]

/-- The source tensor commutes with the source base in the bimodule sense. -/
theorem tmul_one_mul_sourceTensor (a : sourceSubalgebra R A) :
    (a ⊗ₜ[R] 1) * sourceTensor R A = sourceTensor R A * (1 ⊗ₜ[R] a) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  rw [sourceTensor_eq_sum hd, Finset.mul_sum, Finset.sum_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hy (b : sourceSubalgebra R A) := (sum_counit_mul_smul_sourceProjection hd (b : A)).trans
    (sourceProjection_coe b)
  conv_lhs => arg 2; ext i; rw [← sum_counit_mul_targetCounit_smul hd (a * s i), sum_tmul]
  conv_rhs => arg 2; ext j; rw [← hy (_ * a), tmul_sum]
  rw [Finset.sum_comm]
  simp only [smul_tmul, Subalgebra.coe_mul, coe_sourceProjection, mul_assoc,
    counit_mul_targetCounit, counit_sourceCounit_mul]

end TauCeti.WeakBialgebra
