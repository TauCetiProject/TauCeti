/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.WeakBialgebra.BasePairing
public import TauCeti.Algebra.WeakHopfAlgebra.Antipode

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

variable (R A) in
/-- The antipode as an anti-isomorphism from the source base to the target base. -/
noncomputable def antipodeSourceAlgEquiv :
    sourceSubalgebra R A ≃ₐ[R] (targetSubalgebra R A).op :=
  AlgEquiv.ofBijective (antipodeSourceAlgHomOp R A) <| by
    convert (targetSubalgebra R A).linearEquivOp.bijective.comp
      (bijOn_antipode_sourceSubalgebra (R := R) (A := A)).bijective using 1
    exact funext fun a ↦ Subtype.ext (coe_antipodeSourceAlgHomOp_apply a)

@[simp]
theorem coe_antipodeSourceAlgEquiv_apply (a : sourceSubalgebra R A) :
    (antipodeSourceAlgEquiv R A a : Aᵐᵒᵖ) = MulOpposite.op (antipode R (a : A)) :=
  coe_antipodeSourceAlgHomOp_apply a

variable (R A) in
/-- The antipode as an anti-isomorphism from the target base to the source base. -/
noncomputable def antipodeTargetAlgEquiv :
    targetSubalgebra R A ≃ₐ[R] (sourceSubalgebra R A).op :=
  AlgEquiv.ofBijective (antipodeTargetAlgHomOp R A) <| by
    convert (sourceSubalgebra R A).linearEquivOp.bijective.comp
      (bijOn_antipode_targetSubalgebra (R := R) (A := A)).bijective using 1
    exact funext fun a ↦ Subtype.ext (coe_antipodeTargetAlgHomOp_apply a)

@[simp]
theorem coe_antipodeTargetAlgEquiv_apply (a : targetSubalgebra R A) :
    (antipodeTargetAlgEquiv R A a : Aᵐᵒᵖ) = MulOpposite.op (antipode R (a : A)) :=
  coe_antipodeTargetAlgHomOp_apply a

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
