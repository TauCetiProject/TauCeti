/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Algebra.Module.Involution.WittGroup.BilinearForm
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

/-!
# The signature on the symmetric Witt group

Let `S` be a commutative ring with the identity involution and let `K` be an `S`-algebra which is a
linearly ordered field. The **signature** of a nonsingular symmetric form over `S` with respect to
`K` is the difference of the positive and the negative index of inertia of its extension of scalars
to `K`. It is additive under orthogonal sums, and it vanishes on metabolic forms, since the
extension of a Lagrangian is a totally isotropic subspace of half the dimension. So it defines a
homomorphism from the symmetric Witt group of `S` to `ℤ`. This homomorphism is surjective, because
the form `⟨1⟩` has signature one.

## Main definitions

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.signature`: the signature of a form.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.signature`: the signature as a homomorphism on
  the symmetric Witt group.

## Main results

* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.IsMetabolic.signature_eq_zero`: metabolic
  forms have signature zero.
* `TauCeti.ModuleWithInvolution.NonsingularSymmetricForm.signature_unit`: the form `⟨1⟩` has
  signature one.
* `TauCeti.ModuleWithInvolution.SymmetricWittGroup.signature_surjective`: the signature is
  surjective.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter III.
-/

public section

noncomputable section

universe u

open scoped TensorProduct

namespace TauCeti.ModuleWithInvolution

variable {S : Type u} [CommRing S] (K : Type*) [Field K] [LinearOrder K] [Algebra S K]

namespace NonsingularSymmetricForm

variable (X Y : (trivial S S).NonsingularSymmetricForm)

/-- The **signature** of a nonsingular symmetric form with respect to an algebra `K` over the base
ring which is a linearly ordered field: the difference of the positive and the negative index of
inertia of the extension of scalars to `K`. -/
def signature : ℤ :=
  sigPos ((X.toBilin LinearMap.id).baseChange K).toQuadraticMap -
    sigNeg ((X.toBilin LinearMap.id).baseChange K).toQuadraticMap

/-- The definition of the signature. -/
theorem signature_def : X.signature K =
    sigPos ((X.toBilin LinearMap.id).baseChange K).toQuadraticMap -
      sigNeg ((X.toBilin LinearMap.id).baseChange K).toQuadraticMap :=
  (rfl)

/-- The signature of the negative of a form is the negative of the signature. -/
@[simp]
theorem signature_neg : (-X).signature K = -X.signature K := by
  rw [signature_def, signature_def, toBilin_neg, LinearMap.BilinForm.baseChange_neg,
    LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg, sigNeg_neg, neg_sub]

variable {X Y} in
/-- Isometric forms have the same signature. -/
theorem IsIsometric.signature_eq (h : IsIsometric X Y) : X.signature K = Y.signature K := by
  obtain ⟨g⟩ := (isIsometric_iff_equivalent_toBilin (i := LinearMap.id) Function.injective_id).1 h
  have e := LinearMap.BilinForm.Equivalent.toQuadraticMap ⟨g.baseChange K⟩
  rw [signature_def, signature_def, e.sigPos_eq, e.sigNeg_eq]

variable [IsStrictOrderedRing K]

/-- The signature is additive under orthogonal sums. -/
@[simp]
theorem signature_orthogonalSum :
    (X.orthogonalSum Y).signature K = X.signature K + Y.signature K := by
  have e := (LinearMap.BilinForm.Equivalent.toQuadraticMap
    ⟨bilinFormBaseChangeProdIsometry K (X.toBilin LinearMap.id) (Y.toBilin LinearMap.id)⟩)
  rw [signature_def, signature_def, signature_def, toBilin_orthogonalSum, e.sigPos_eq,
    e.sigNeg_eq, LinearMap.BilinForm.toQuadraticMap_prod, QuadraticForm.sigPos_prod,
    QuadraticForm.sigNeg_prod]
  push_cast
  ring

variable {X Y} in
/-- **Metabolic forms have signature zero.** -/
theorem IsMetabolic.signature_eq_zero (h : IsMetabolic X) : X.signature K = 0 := by
  obtain ⟨L, hL⟩ := (isMetabolic_iff_exists_isLagrangian_toBilin
    (i := LinearMap.id) Function.injective_id).1 h
  have hL' := hL.baseChange K
  let B := (X.toBilin LinearMap.id).baseChange K
  have hB : B.IsSymm := LinearMap.BilinForm.isSymm_baseChange K (X.isSymm_toBilin _)
  have hB' : B.Nondegenerate := LinearMap.IsPerfPair.nondegenerate inferInstance
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [signature_def, sub_eq_zero, Nat.cast_inj]
  refine QuadraticForm.sigPos_eq_sigNeg_of_isTotallyIsotropic
    ((LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff hB).2 hB') (W := L.baseChange K) ?_
    ((LinearMap.BilinForm.eq_orthogonal_iff_two_mul_finrank_eq hB' hL'.orthogonal_eq.ge).1
      hL'.orthogonal_eq.symm)
  exact QuadraticMap.isTotallyIsotropic_iff.2 fun x hx ↦ hL'.apply_eq_zero hx hx

variable (S) in
/-- The form `⟨1⟩` has signature one. -/
@[simp]
theorem signature_unit : (unit S).signature K = 1 := by
  have h : (LinearMap.BilinForm.baseChange K (LinearMap.mul S S)).toQuadraticMap.PosDef := by
    intro x hx
    obtain ⟨x, rfl⟩ := (TensorProduct.AlgebraTensorModule.rid S K K).symm.surjective x
    have hx' : x ≠ 0 := by rintro rfl; simp at hx
    simpa using mul_self_pos.2 hx'
  rw [signature_def, toBilin_unit, QuadraticForm.sigPos_eq_finrank_of_posDef h,
    QuadraticForm.sigNeg_eq_zero_of_posDef h,
    (TensorProduct.AlgebraTensorModule.rid S K K).finrank_eq]
  simp

end NonsingularSymmetricForm

open NonsingularSymmetricForm

namespace SymmetricWittGroup

variable [IsStrictOrderedRing K]

variable (S) in
/-- The **signature** homomorphism from the symmetric Witt group of a commutative ring to `ℤ`, with
respect to an algebra `K` which is a linearly ordered field. -/
def signature : (trivial S S).SymmetricWittGroup →+ ℤ :=
  lift (fun X ↦ X.signature K) (fun X Y ↦ X.signature_orthogonalSum K Y)
    fun _ h ↦ h.signature_eq_zero K

/-- The signature of the class of a form is the signature of the form. -/
@[simp]
theorem signature_mk (X : (trivial S S).NonsingularSymmetricForm) :
    signature S K (mk X) = X.signature K :=
  lift_mk ..

variable (S) in
/-- The signature is surjective: the form `⟨1⟩` has signature one. -/
theorem signature_surjective : Function.Surjective (signature S K) := fun n ↦
  ⟨n • mk (unit S), by simp⟩

end SymmetricWittGroup

end TauCeti.ModuleWithInvolution
