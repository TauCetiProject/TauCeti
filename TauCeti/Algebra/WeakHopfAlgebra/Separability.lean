/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.WeakBialgebra.BasePairing
public import TauCeti.Algebra.WeakHopfAlgebra.Basic
public import TauCeti.RingTheory.SeparabilityIdempotent
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Separability of the bases of a weak Hopf algebra

The antipode restricts to anti-isomorphisms between the source and target subalgebras.
On each base it agrees with the projection to the other base. Applying it to one leg
of the coproduct of the unit gives the separability tensors `S(1₁) ⊗ 1₂` for the target
and `1₁ ⊗ S(1₂)` for the source. The tensors live in the tensor squares of the bases
themselves, so they can act on modules over the bases.

See G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
C*-structure*, Theorem 2.10 and Proposition 2.11.
-/

public section

open Coalgebra TensorProduct

namespace TauCeti.WeakHopfAlgebra

open WeakBialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

open WithConv in
/-- The third antipode axiom in the form `S(a₁) ε_t(a₂) = S(a)`. -/
theorem mul_map_antipode_targetCounit_comul_apply (a : A) :
    LinearMap.mul' R A (map (antipode R) (targetCounit R) (comul a)) = antipode R a := by
  have h := mul_assoc (toConv (antipode R (A := A))) (toConv LinearMap.id)
    (toConv (antipode R))
  rw [LinearMap.convMul_def (toConv (antipode R (A := A))) (toConv LinearMap.id),
    LinearMap.convMul_def (toConv LinearMap.id)] at h
  simp only [← LinearMap.lTensor_def, ← LinearMap.rTensor_def,
    mul_antipode_rTensor_comul, mul_antipode_lTensor_comul] at h
  simpa only [LinearMap.convMul_apply, ofConv_toConv, mul_map_sourceCounit_antipode_comul_apply]
    using (congr($h a)).symm

/-- On the source base the antipode is the target counital map. -/
@[simp]
theorem antipode_sourceCounit (a : A) :
    antipode R (sourceCounit R a) = targetCounit R (sourceCounit R a) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  have ht (i : _) (b : A) : targetCounit R ((t i : A) * b) = (t i : A) * targetCounit R b := by
    simpa only [targetCounit_coe] using targetCounit_targetCounit_mul (R := R) (t i : A) b
  rw [← mul_map_antipode_targetCounit_comul_apply, comul_sourceCounit, ← hd, Finset.sum_mul]
  have h := mul_antipode_rTensor_comul_apply (R := R) (1 : A)
  simp only [← hd, map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply, sourceCounit_one] at h
  simp [ht, ← mul_assoc, ← Finset.sum_mul, h]

/-- On the target base the antipode is the source counital map. -/
@[simp]
theorem antipode_targetCounit (a : A) :
    antipode R (targetCounit R a) = sourceCounit R (targetCounit R a) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  have hs (i : _) (b : A) : sourceCounit R (b * (s i : A)) = sourceCounit R b * (s i : A) := by
    simpa only [sourceCounit_coe] using sourceCounit_mul_sourceCounit (R := R) b (s i : A)
  rw [← mul_map_sourceCounit_antipode_comul_apply, comul_targetCounit, ← hd, Finset.mul_sum]
  have h := mul_antipode_lTensor_comul_apply (R := R) (1 : A)
  simp only [← hd, map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply, targetCounit_one] at h
  simp [hs, mul_assoc, ← Finset.mul_sum, h]

/-- The antipode fixes the common unit of the two bases. -/
@[simp]
theorem antipode_one : antipode R (1 : A) = 1 := by
  simpa only [sourceCounit_one, targetCounit_one] using antipode_sourceCounit (R := R) (1 : A)

@[simp]
theorem antipode_coe_sourceSubalgebra (a : sourceSubalgebra R A) :
    antipode R (a : A) = targetCounit R (a : A) := by
  simpa only [sourceCounit_coe] using antipode_sourceCounit (R := R) (a : A)

@[simp]
theorem antipode_coe_targetSubalgebra (a : targetSubalgebra R A) :
    antipode R (a : A) = sourceCounit R (a : A) := by
  simpa only [targetCounit_coe] using antipode_targetCounit (R := R) (a : A)

/-- The antipode maps the source base bijectively onto the target base. -/
theorem bijOn_antipode_sourceSubalgebra :
    Set.BijOn (antipode R) (↑(sourceSubalgebra R A) : Set A) (↑(targetSubalgebra R A) : Set A) :=
  bijOn_targetCounit.congr fun a ha ↦ (antipode_coe_sourceSubalgebra ⟨a, ha⟩).symm

/-- The antipode maps the target base bijectively onto the source base. -/
theorem bijOn_antipode_targetSubalgebra :
    Set.BijOn (antipode R) (↑(targetSubalgebra R A) : Set A) (↑(sourceSubalgebra R A) : Set A) :=
  bijOn_sourceCounit.congr fun a ha ↦ (antipode_coe_targetSubalgebra ⟨a, ha⟩).symm

/-- The antipode reverses multiplication on the source base. -/
theorem antipode_mul_of_mem_sourceSubalgebra {a b : A}
    (ha : a ∈ sourceSubalgebra R A) (hb : b ∈ sourceSubalgebra R A) :
    antipode R (a * b) = antipode R b * antipode R a := by
  have hc := commute_of_mem_sourceSubalgebra_of_mem_targetSubalgebra ha
    (show targetCounit R b ∈ targetSubalgebra R A by simp)
  rw [antipode_coe_sourceSubalgebra ⟨a * b, (sourceSubalgebra R A).mul_mem ha hb⟩,
    antipode_coe_sourceSubalgebra ⟨a, ha⟩, antipode_coe_sourceSubalgebra ⟨b, hb⟩]
  rw [← targetCounit_mul_targetCounit, hc.eq, targetCounit_targetCounit_mul]

/-- The antipode reverses multiplication on the target base. -/
theorem antipode_mul_of_mem_targetSubalgebra {a b : A}
    (ha : a ∈ targetSubalgebra R A) (hb : b ∈ targetSubalgebra R A) :
    antipode R (a * b) = antipode R b * antipode R a := by
  have hc := commute_of_mem_sourceSubalgebra_of_mem_targetSubalgebra
    (show sourceCounit R a ∈ sourceSubalgebra R A by simp) hb
  rw [antipode_coe_targetSubalgebra ⟨a * b, (targetSubalgebra R A).mul_mem ha hb⟩,
    antipode_coe_targetSubalgebra ⟨a, ha⟩, antipode_coe_targetSubalgebra ⟨b, hb⟩]
  rw [← sourceCounit_sourceCounit_mul, hc.eq, sourceCounit_mul_sourceCounit]

/-- In the ambient tensor square the target tensor is `S(1₁) ⊗ 1₂`. -/
@[simp]
theorem map_val_targetTensor :
    map (targetSubalgebra R A).val.toLinearMap (targetSubalgebra R A).val.toLinearMap
      (targetTensor R A) = (antipode R).rTensor A (comul (R := R) (1 : A)) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  simp [targetTensor_eq_sum hd, ← hd]

/-- In the ambient tensor square the source tensor is `1₁ ⊗ S(1₂)`. -/
@[simp]
theorem map_val_sourceTensor :
    map (sourceSubalgebra R A).val.toLinearMap (sourceSubalgebra R A).val.toLinearMap
      (sourceTensor R A) = (antipode R).lTensor A (comul (R := R) (1 : A)) := by
  obtain ⟨I, s, t, hd⟩ := exists_sum_tmul_eq_comul_one R A
  simp [sourceTensor_eq_sum hd, ← hd]

/-- The target base is separable, with separability tensor `S(1₁) ⊗ 1₂`. -/
theorem isSeparabilityIdempotent_targetTensor :
    IsSeparabilityIdempotent R (targetSubalgebra R A) (targetTensor R A) where
  mul'_eq_one := by
    apply Subtype.ext
    simpa using LinearMap.congr_fun (targetSubalgebra R A).val.comp_mul' (targetTensor R A)
  tmul_one_mul_eq_mul_one_tmul := tmul_one_mul_targetTensor

/-- The source base is separable, with separability tensor `1₁ ⊗ S(1₂)`. -/
theorem isSeparabilityIdempotent_sourceTensor :
    IsSeparabilityIdempotent R (sourceSubalgebra R A) (sourceTensor R A) where
  mul'_eq_one := by
    apply Subtype.ext
    simpa using LinearMap.congr_fun (sourceSubalgebra R A).val.comp_mul' (sourceTensor R A)
  tmul_one_mul_eq_mul_one_tmul := tmul_one_mul_sourceTensor

end TauCeti.WeakHopfAlgebra
