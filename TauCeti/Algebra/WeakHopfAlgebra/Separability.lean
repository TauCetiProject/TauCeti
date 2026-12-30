/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.WeakBialgebra.BasePairing
public import TauCeti.Algebra.WeakHopfAlgebra.Basic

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
  rw [antipode_coe_sourceSubalgebra ⟨a * b, (sourceSubalgebra R A).mul_mem ha hb⟩,
    antipode_coe_sourceSubalgebra ⟨a, ha⟩, antipode_coe_sourceSubalgebra ⟨b, hb⟩,
    targetCounit_mul_of_mem_sourceSubalgebra ha]

/-- The antipode reverses multiplication on the target base. -/
theorem antipode_mul_of_mem_targetSubalgebra {a b : A}
    (ha : a ∈ targetSubalgebra R A) (hb : b ∈ targetSubalgebra R A) :
    antipode R (a * b) = antipode R b * antipode R a := by
  rw [antipode_coe_targetSubalgebra ⟨a * b, (targetSubalgebra R A).mul_mem ha hb⟩,
    antipode_coe_targetSubalgebra ⟨a, ha⟩, antipode_coe_targetSubalgebra ⟨b, hb⟩,
    sourceCounit_mul_of_mem_targetSubalgebra hb]

open MulOpposite

private noncomputable def antipodeRestrict (B C : Subalgebra R A)
    (h : Set.BijOn (antipode R) (↑B : Set A) (↑C : Set A))
    (hmul : ∀ {a b : A}, a ∈ B → b ∈ B → antipode R (a * b) = antipode R b * antipode R a) :
    B ≃ₐ[R] Cᵐᵒᵖ :=
  let f : B →ₗ[R] C := (antipode R).restrict (p := B.toSubmodule) (q := C.toSubmodule)
    fun _ ha ↦ h.mapsTo ha
  AlgEquiv.ofLinearEquiv ((LinearEquiv.ofBijective f h.bijective).trans (opLinearEquiv R))
    fun a b ↦ congrArg op (Subtype.ext (hmul a.property b.property))

variable (R A) in
/-- The antipode as an anti-isomorphism from the source base to the target base. -/
noncomputable def antipodeSourceAlgEquiv :
    sourceSubalgebra R A ≃ₐ[R] (↥(targetSubalgebra R A))ᵐᵒᵖ :=
  antipodeRestrict _ _ bijOn_antipode_sourceSubalgebra antipode_mul_of_mem_sourceSubalgebra

@[simp]
theorem coe_unop_antipodeSourceAlgEquiv_apply (a : sourceSubalgebra R A) :
    (↑(unop (antipodeSourceAlgEquiv R A a)) : A) = antipode R (a : A) := (rfl)

variable (R A) in
/-- The antipode as an anti-isomorphism from the target base to the source base. -/
noncomputable def antipodeTargetAlgEquiv :
    targetSubalgebra R A ≃ₐ[R] (↥(sourceSubalgebra R A))ᵐᵒᵖ :=
  antipodeRestrict _ _ bijOn_antipode_targetSubalgebra antipode_mul_of_mem_targetSubalgebra

@[simp]
theorem coe_unop_antipodeTargetAlgEquiv_apply (a : targetSubalgebra R A) :
    (↑(unop (antipodeTargetAlgEquiv R A a)) : A) = antipode R (a : A) := (rfl)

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

end TauCeti.WeakHopfAlgebra
