/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.LinearAlgebra.RootSystem.WeightAction

/-!
# The unitary automorphism of the root datum of the general linear group

The diagonal root datum of `GL_n` has the automorphism which acts on the characters `ℤ^n` of the
diagonal torus by `(a_1, …, a_n) ↦ (-a_n, …, -a_1)`. It carries the root `e_i - e_j` to
`e_{n + 1 - j} - e_{n + 1 - i}`, so it preserves the standard base and reverses the Dynkin diagram.
For a quasi-split unitary group in `n` variables, split by a separable quadratic extension, the
absolute root datum is that of `GL_n`, and the Galois automorphisms which are nontrivial on the
quadratic extension act by this automorphism.

## Main definitions

* `TauCeti.GeneralLinear.unitaryAut`: the automorphism `(a_1, …, a_n) ↦ (-a_n, …, -a_1)`.

## Main results

* `TauCeti.GeneralLinear.unitaryAut_mul_self`: it is an involution.
* `TauCeti.GeneralLinear.unitaryAut_mem_basedAut`: it preserves the standard base.

## References

* B. Conrad, *Reductive group schemes*, Example 7.1.10.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations* (arXiv:1009.0785).
-/

public section

open RootPairing

namespace TauCeti.GeneralLinear

universe u

/-- Reversal of the coordinates of `ℤ^n`. -/
private def revEquiv (n : ℕ) : ULift.{u} (Fin n) ≃ ULift.{u} (Fin n) :=
  Equiv.ulift.trans (Fin.revPerm.trans Equiv.ulift.symm)

private theorem revEquiv_apply {n : ℕ} (a : ULift.{u} (Fin n)) : revEquiv n a = ⟨a.down.rev⟩ :=
  rfl

private theorem revEquiv_symm (n : ℕ) : (revEquiv.{u} n).symm = revEquiv n :=
  rfl

/-- The action on characters, `(a_1, …, a_n) ↦ (-a_n, …, -a_1)`. -/
private noncomputable def unitaryWeightEquiv (n : ℕ) :
    (ULift.{u} (Fin n) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin n) →₀ ℤ) :=
  (Finsupp.domLCongr (revEquiv n)).trans (LinearEquiv.neg ℤ)

private theorem unitaryWeightEquiv_apply {n : ℕ} (x : ULift.{u} (Fin n) →₀ ℤ)
    (a : ULift.{u} (Fin n)) : unitaryWeightEquiv n x a = -x ⟨a.down.rev⟩ := by
  simp [unitaryWeightEquiv, revEquiv_symm, revEquiv_apply, Finsupp.domLCongr_apply]

/-- The action on root indices, `(i, j) ↦ (n + 1 - j, n + 1 - i)`. -/
private def unitaryIndexEquiv (n : ℕ) : DiagonalRootIndex.{u} n ≃ DiagonalRootIndex.{u} n :=
  ((Equiv.prodComm _ _).trans ((revEquiv n).prodCongr (revEquiv n))).subtypeEquiv fun p ↦ by
    simpa using ne_comm

private theorem unitaryIndexEquiv_fst {n : ℕ} (p : DiagonalRootIndex.{u} n) :
    (unitaryIndexEquiv n p).val.1 = ⟨p.val.2.down.rev⟩ :=
  rfl

private theorem unitaryIndexEquiv_snd {n : ℕ} (p : DiagonalRootIndex.{u} n) :
    (unitaryIndexEquiv n p).val.2 = ⟨p.val.1.down.rev⟩ :=
  rfl

/-- **The unitary automorphism** of the diagonal root datum of `GL_n`: it acts on the characters of
the diagonal torus by `(a_1, …, a_n) ↦ (-a_n, …, -a_1)`. -/
noncomputable def unitaryAut (n : ℕ) : (diagonalRootDatum.{u} n).Aut :=
  .ofWeightEquiv _ _ (unitaryWeightEquiv n) (unitaryIndexEquiv n)
    (fun p ↦ by
      ext a
      rw [unitaryWeightEquiv_apply, diagonalRootDatum_root, diagonalRootDatum_root,
        unitaryIndexEquiv_fst, unitaryIndexEquiv_snd, diagonalRoot_apply, diagonalRoot_apply]
      simp only [ULift.ext_iff, Fin.rev_eq_iff]
      ring)
    (fun p x ↦ by
      rw [diagonalRootDatum_coroot'_apply, diagonalRootDatum_coroot'_apply,
        unitaryWeightEquiv_apply, unitaryWeightEquiv_apply, unitaryIndexEquiv_fst,
        unitaryIndexEquiv_snd, Fin.rev_rev, Fin.rev_rev]
      ring)

/-- The unitary automorphism acts on characters by `(a_1, …, a_n) ↦ (-a_n, …, -a_1)`. -/
@[simp]
theorem unitaryAut_smul_apply {n : ℕ} (x : ULift.{u} (Fin n) →₀ ℤ) (a : ULift.{u} (Fin n)) :
    (unitaryAut n • x) a = -x ⟨a.down.rev⟩  :=
  (DFunLike.congr_fun (LinearEquiv.congr_fun (Equiv.weightEquiv_ofWeightEquiv ..) x) a).trans
    (unitaryWeightEquiv_apply x a)

/-- The unitary automorphism carries the root `e_i - e_j` to `e_{n + 1 - j} - e_{n + 1 - i}`. -/
@[simp]
theorem coe_indexEquiv_unitaryAut {n : ℕ} (p : DiagonalRootIndex.{u} n) :
    ((unitaryAut n).indexEquiv p).val = (⟨p.val.2.down.rev⟩, ⟨p.val.1.down.rev⟩) := by
  rw [unitaryAut, Equiv.indexEquiv_ofWeightEquiv]
  exact Prod.ext (unitaryIndexEquiv_fst p) (unitaryIndexEquiv_snd p)

/-- The unitary automorphism is an involution. -/
theorem unitaryAut_mul_self (n : ℕ) : unitaryAut.{u} n * unitaryAut n = 1 := by
  refine Equiv.weightHom_injective _ (LinearEquiv.ext fun x ↦ ?_)
  have h : (unitaryAut n * unitaryAut n) • x = x := by
    ext a
    rw [mul_smul, unitaryAut_smul_apply, unitaryAut_smul_apply, neg_neg, Fin.rev_rev]
  exact h

/-- **The unitary automorphism preserves the standard base**: it carries `e_i - e_{i+1}` to
`e_{n+1-i} - e_{n+2-i}` on `GL_{n+1}`. -/
theorem unitaryAut_mem_basedAut (n : ℕ) :
    unitaryAut (n + 1) ∈ (diagonalRootBase.{u} n).basedAut := by
  refine Base.mem_basedAut_iff_forall_mem_support.mpr fun p hp ↦ ?_
  obtain ⟨i, rfl⟩ := (mem_diagonalRootBase_support n p).mp hp
  refine (mem_diagonalRootBase_support n _).mpr ⟨i.rev, Subtype.ext ?_⟩
  simp [coe_indexEquiv_unitaryAut, Prod.ext_iff, Fin.rev_succ, Fin.rev_castSucc]

end TauCeti.GeneralLinear
