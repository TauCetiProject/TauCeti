/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Basic
public import Mathlib.Algebra.Algebra.Opposite

/-!
# Same-parameter involutions of U_q(sl₂)

The Chevalley involution exchanges `E` and `F` and inverts `K`. The Cartan
anti-involution fixes `E` and `F` and inverts `K`, with values in the opposite algebra.
Both arise from the native presentation, without a nonzero or genericity hypothesis
on `q`. In particular the latter is distinct from the Hopf antipode.

J. C. Jantzen, *Lectures on Quantum Groups*, GSM 6, AMS, 1996, §1.2, pp. 9–10,
checks these assignments under the usual nondegenerate presentation assumptions.
The native quotient permits the same identities at all parameters.
-/

public section

namespace TauCeti.UqSl2

open MulOpposite

variable (q : ℂ)

private def chevalleyAlgHom : UqSl2 q →ₐ[ℂ] UqSl2 q :=
  lift
    { e := f q
      f := e q
      k := kInv q
      kInv := k q
      k_mul_kInv := kInv_mul_k
      kInv_mul_k := k_mul_kInv
      k_mul_e := kInv_mul_f
      k_mul_f := kInv_mul_e
      e_mul_f_sub_f_mul_e := by
        simpa only [neg_sub, ← smul_neg] using
          congrArg Neg.neg (e_mul_f_sub_f_mul_e (q := q)) }

@[simp] private theorem chevalleyAlgHom_e :
    chevalleyAlgHom q (e q) = f q := by
  unfold chevalleyAlgHom
  rw [← liftEquiv_symm_apply, ← liftEquiv_apply_e]
  exact congrArg GeneratorTuple.e (liftEquiv.apply_symm_apply _)

@[simp] private theorem chevalleyAlgHom_f :
    chevalleyAlgHom q (f q) = e q := by
  unfold chevalleyAlgHom
  rw [← liftEquiv_symm_apply, ← liftEquiv_apply_f]
  exact congrArg GeneratorTuple.f (liftEquiv.apply_symm_apply _)

@[simp] private theorem chevalleyAlgHom_k :
    chevalleyAlgHom q (k q) = kInv q := by
  unfold chevalleyAlgHom
  rw [← liftEquiv_symm_apply, ← liftEquiv_apply_k]
  exact congrArg GeneratorTuple.k (liftEquiv.apply_symm_apply _)

@[simp] private theorem chevalleyAlgHom_kInv :
    chevalleyAlgHom q (kInv q) = k q := by
  unfold chevalleyAlgHom
  rw [← liftEquiv_symm_apply, ← liftEquiv_apply_kInv]
  exact congrArg GeneratorTuple.kInv (liftEquiv.apply_symm_apply _)

private theorem chevalleyAlgHom_comp_self :
    (chevalleyAlgHom q).comp (chevalleyAlgHom q) = AlgHom.id ℂ (UqSl2 q) := by
  apply hom_ext <;> simp

/-- The involutive complex-algebra automorphism exchanging `E` and `F` and inverting `K`. -/
def chevalleyInvolution : UqSl2 q ≃ₐ[ℂ] UqSl2 q :=
  AlgEquiv.ofAlgHom (chevalleyAlgHom q) (chevalleyAlgHom q)
    (chevalleyAlgHom_comp_self q) (chevalleyAlgHom_comp_self q)

/-- The Chevalley involution acts on the `e` generator. -/
@[simp] theorem chevalleyInvolution_e :
    chevalleyInvolution q (e q) = f q := chevalleyAlgHom_e q

/-- The Chevalley involution acts on the `f` generator. -/
@[simp] theorem chevalleyInvolution_f :
    chevalleyInvolution q (f q) = e q := chevalleyAlgHom_f q

/-- The Chevalley involution acts on the `k` generator. -/
@[simp] theorem chevalleyInvolution_k :
    chevalleyInvolution q (k q) = kInv q := chevalleyAlgHom_k q

/-- The Chevalley involution acts on the `kInv` generator. -/
@[simp] theorem chevalleyInvolution_kInv :
    chevalleyInvolution q (kInv q) = k q := chevalleyAlgHom_kInv q

/-- The Chevalley involution is its own inverse. -/
@[simp] theorem chevalleyInvolution_symm :
    (chevalleyInvolution q).symm = chevalleyInvolution q := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply hom_ext <;> rfl

/-- Applying the Chevalley involution twice fixes every element. -/
@[simp] theorem chevalleyInvolution_chevalleyInvolution (a : UqSl2 q) :
    chevalleyInvolution q (chevalleyInvolution q a) = a :=
  (chevalleyInvolution q).symm_apply_apply a

private def reverseAlgHom : UqSl2 q →ₐ[ℂ] (UqSl2 q)ᵐᵒᵖ :=
  lift
    { e := op (e q)
      f := op (f q)
      k := op (kInv q)
      kInv := op (k q)
      k_mul_kInv := unop_injective <| by simp
      kInv_mul_k := unop_injective <| by simp
      k_mul_e := unop_injective <| by simpa using e_mul_kInv (q := q)
      k_mul_f := unop_injective <| by simpa using f_mul_kInv (q := q)
      e_mul_f_sub_f_mul_e := unop_injective <| by
        simpa only [unop_sub, unop_mul, unop_op, unop_smul, neg_sub, ← smul_neg] using
          congrArg Neg.neg (e_mul_f_sub_f_mul_e (q := q)) }

@[simp] private theorem reverseAlgHom_e :
    reverseAlgHom q (e q) = op (e q) := by
  unfold reverseAlgHom
  rw [← liftEquiv_symm_apply, ← liftEquiv_apply_e]
  exact congrArg GeneratorTuple.e (liftEquiv.apply_symm_apply _)

@[simp] private theorem reverseAlgHom_f :
    reverseAlgHom q (f q) = op (f q) := by
  unfold reverseAlgHom
  rw [← liftEquiv_symm_apply, ← liftEquiv_apply_f]
  exact congrArg GeneratorTuple.f (liftEquiv.apply_symm_apply _)

@[simp] private theorem reverseAlgHom_k :
    reverseAlgHom q (k q) = op (kInv q) := by
  unfold reverseAlgHom
  rw [← liftEquiv_symm_apply, ← liftEquiv_apply_k]
  exact congrArg GeneratorTuple.k (liftEquiv.apply_symm_apply _)

@[simp] private theorem reverseAlgHom_kInv :
    reverseAlgHom q (kInv q) = op (k q) := by
  unfold reverseAlgHom
  rw [← liftEquiv_symm_apply, ← liftEquiv_apply_kInv]
  exact congrArg GeneratorTuple.kInv (liftEquiv.apply_symm_apply _)

private theorem reverseAlgHom_comp_self :
    (AlgHom.opComm (reverseAlgHom q)).comp (reverseAlgHom q) =
      AlgHom.id ℂ (UqSl2 q) := by
  apply hom_ext <;> simp [AlgHom.opComm_apply_apply]

/-- The Cartan anti-involution, fixing `E` and `F` and inverting `K`, as an equivalence
with the opposite algebra at the same parameter. -/
def reverseOpEquiv : UqSl2 q ≃ₐ[ℂ] (UqSl2 q)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (reverseAlgHom q) (AlgHom.opComm (reverseAlgHom q))
    (AlgHom.ext fun a => unop_injective <| by
      simpa [AlgHom.opComm_apply_apply] using
        AlgHom.congr_fun (reverseAlgHom_comp_self q) (unop a))
    (reverseAlgHom_comp_self q)

/-- The Cartan anti-involution acts on the `e` generator in the opposite algebra. -/
@[simp] theorem reverseOpEquiv_e :
    reverseOpEquiv q (e q) = op (e q) := reverseAlgHom_e q

/-- The Cartan anti-involution acts on the `f` generator in the opposite algebra. -/
@[simp] theorem reverseOpEquiv_f :
    reverseOpEquiv q (f q) = op (f q) := reverseAlgHom_f q

/-- The Cartan anti-involution acts on the `k` generator in the opposite algebra. -/
@[simp] theorem reverseOpEquiv_k :
    reverseOpEquiv q (k q) = op (kInv q) := reverseAlgHom_k q

/-- The Cartan anti-involution acts on the `kInv` generator in the opposite algebra. -/
@[simp] theorem reverseOpEquiv_kInv :
    reverseOpEquiv q (kInv q) = op (k q) := reverseAlgHom_kInv q

/-- The inverse anti-equivalence is the same assignment after forgetting the opposite tag. -/
@[simp] theorem reverseOpEquiv_symm_apply (a : (UqSl2 q)ᵐᵒᵖ) :
    (reverseOpEquiv q).symm a = unop (reverseOpEquiv q (unop a)) := by
  simp [reverseOpEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply,
    AlgHom.opComm_apply_apply]

/-- Applying the anti-involution twice, with the intermediate opposite tag removed,
returns the original element in the opposite algebra. -/
@[simp] theorem reverseOpEquiv_unop_reverseOpEquiv (a : UqSl2 q) :
    reverseOpEquiv q (unop (reverseOpEquiv q a)) = op a := by
  simpa only [reverseOpEquiv_symm_apply, unop_op] using
    (reverseOpEquiv q).apply_symm_apply (op a)

end TauCeti.UqSl2
