/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import TauCeti.RepresentationTheory.ArthurParameter.DeterminantSignKernel

/-!
# Central signs for unitary Arthur parameters

Index the orthogonal factors of the centralizer by `I`, with multiplicity spaces of dimensions
`m i`. In determinant coordinates the central scalar `-1` has sign `(-1) ^ m i` on each factor.
Thus its image in the additive sign group is the multiplicity vector modulo two. We compute
the order of the quotient and characterize the linear characters that descend to it.

This treats the finite group calculation after the centralizer decomposition in
Gan–Gross–Prasad, *Symplectic local root numbers, central critical L-values, and restriction
problems in the representation theory of classical groups*, Theorem 8.1.
-/

namespace TauCeti

open Submodule

variable {I : Type*}

/-- The reduced sign group for a unitary parameter, in coordinates indexed by the orthogonal
factors. The central relation vanishes when every multiplicity is even. -/
public abbrev UnitarySignQuotient (m : I → ℕ) :=
  (I → ZMod 2) ⧸ span (ZMod 2) {(fun i ↦ (m i : ZMod 2))}

variable [Fintype I]

/-- The central quotient removes one binary coordinate exactly when some multiplicity is odd.
In particular a single constituent of multiplicity two gives a group of order two. -/
public theorem card_unitarySignQuotient (m : I → ℕ) :
    Nat.card (UnitarySignQuotient m) =
      2 ^ (Fintype.card I - if ∀ i, Even (m i) then 0 else 1) := by
  let z : I → ZMod 2 := fun i ↦ m i
  have hz : z = 0 ↔ ∀ i, Even (m i) := by
    simp [funext_iff, z, ZMod.natCast_eq_zero_iff_even]
  have h := (span (ZMod 2) {z}).finrank_quotient_add_finrank
  rw [Module.finrank_pi] at h
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, ← h]
  split
  next he =>
    have hr : Module.finrank (ZMod 2) (span (ZMod 2) {z}) = 0 := by simp [hz.mpr he]
    rw [hr, Nat.add_zero, Nat.sub_zero]
  next he => rw [finrank_span_singleton (mt hz.mp he), Nat.add_sub_cancel]

/-- Binary characters of the central quotient correspond to sign vectors satisfying
the determinant constraint weighted by the multiplicities. -/
public noncomputable def unitarySignCharacterEquiv (m : I → ℕ) :
    determinantSignKernel m ≃+ Module.Dual (ZMod 2) (UnitarySignQuotient m) := by
  classical
  let W := span (ZMod 2) {fun i ↦ (m i : ZMod 2)}
  let e := dotProductEquiv (ZMod 2) I
  have h : determinantSignKernel m = (W.dualAnnihilator.comap e.toLinearMap).toAddSubgroup := by
    ext s
    rw [mem_determinantSignKernel_iff, mem_toAddSubgroup, mem_comap, ← SetLike.mem_coe,
      coe_dualAnnihilator_span]
    simp [e, dotProduct, mul_comm]
  exact (AddEquiv.addSubgroupCongr h).trans
    ((e.ofSubmodule' W.dualAnnihilator).trans W.dualQuotEquivDualAnnihilator.symm).toAddEquiv

/-- Evaluate the character on a representative by pairing its coordinates with the signs. -/
@[simp] public theorem unitarySignCharacterEquiv_apply_mk (m : I → ℕ)
    (s : determinantSignKernel m) (x : I → ZMod 2) :
    unitarySignCharacterEquiv m s (Submodule.Quotient.mk x) = ∑ i, x i * s.val i := by
  classical
  simp only [unitarySignCharacterEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk,
    AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_toLinearMap,
    LinearEquiv.invFun_eq_symm, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    Equiv.coe_fn_mk, LinearEquiv.trans_apply, dualQuotEquivDualAnnihilator_symm_apply_mk]
  -- Subgroup transport and restriction preserve the underlying vector.
  change dotProductEquiv (ZMod 2) I s.val x = _
  rw [dotProductEquiv_apply_apply, dotProduct_comm]
  rfl

end TauCeti
