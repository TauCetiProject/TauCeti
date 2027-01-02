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

@[simp]
theorem antipodeSourceAlgEquiv_toAlgHom :
    (antipodeSourceAlgEquiv R A : sourceSubalgebra R A →ₐ[R] (targetSubalgebra R A).op) =
      antipodeSourceAlgHomOp R A := (rfl)

@[simp]
theorem antipodeTargetAlgEquiv_toAlgHom :
    (antipodeTargetAlgEquiv R A : targetSubalgebra R A →ₐ[R] (sourceSubalgebra R A).op) =
      antipodeTargetAlgHomOp R A := (rfl)

@[simp]
theorem targetCounit_antipodeSourceAlgEquiv_symm_apply (y : (targetSubalgebra R A).op) :
    targetCounit R ((antipodeSourceAlgEquiv R A).symm y : A) = (y : Aᵐᵒᵖ).unop := by
  rw [← antipode_coe_sourceSubalgebra, ← MulOpposite.op_inj,
    ← coe_antipodeSourceAlgEquiv_apply, AlgEquiv.apply_symm_apply, MulOpposite.op_unop]

@[simp]
theorem sourceCounit_antipodeTargetAlgEquiv_symm_apply (y : (sourceSubalgebra R A).op) :
    sourceCounit R ((antipodeTargetAlgEquiv R A).symm y : A) = (y : Aᵐᵒᵖ).unop := by
  rw [← antipode_coe_targetSubalgebra, ← MulOpposite.op_inj,
    ← coe_antipodeTargetAlgEquiv_apply, AlgEquiv.apply_symm_apply, MulOpposite.op_unop]

section Expansion

variable {ι : Type*} {I : Finset ι} {s : ι → sourceSubalgebra R A} {t : ι → targetSubalgebra R A}
  (hd : ∑ i ∈ I, (s i : A) ⊗ₜ[R] (t i : A) = comul 1)

include hd

/-- Contract the target leg of the unit coproduct to invert the antipode on the source base. -/
theorem antipodeSourceAlgEquiv_symm_apply_eq_sum (y : (targetSubalgebra R A).op) :
    (antipodeSourceAlgEquiv R A).symm y =
      ∑ i ∈ I, counit (R := R) ((t i : A) * (y : Aᵐᵒᵖ).unop) • s i := by
  rw [← targetCounit_antipodeSourceAlgEquiv_symm_apply, sum_counit_mul_targetCounit_smul hd]

/-- Contract the source leg of the unit coproduct to invert the antipode on the target base. -/
theorem antipodeTargetAlgEquiv_symm_apply_eq_sum (y : (sourceSubalgebra R A).op) :
    (antipodeTargetAlgEquiv R A).symm y =
      ∑ i ∈ I, counit (R := R) ((y : Aᵐᵒᵖ).unop * (s i : A)) • t i := by
  rw [← sourceCounit_antipodeTargetAlgEquiv_symm_apply, sum_counit_sourceCounit_mul_smul hd]

end Expansion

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
