/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.LieTheorem
import TauCeti.Algebra.Lie.BaseChange.Radical
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Nilpotent action of the commutator with the solvable radical

Over an algebraically closed field, a common weight space for a solvable
ideal is a submodule of the full Lie algebra. The bracket with the ideal
kills the weight space. Induction on the dimension then gives nilpotence.
Extension of scalars gives the same result over the reals.
-/

public section

open LieAlgebra LieModule Module
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieIdeal

universe u v w

variable {k : Type u} [Field k] [CharZero k] {L : Type v} [LieRing L] [LieAlgebra k L]
  (I : LieIdeal k L) [IsSolvable I]
  (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  [FiniteDimensional k V]

private theorem kills_weightSpace [IsAlgClosed k] [Nontrivial V] :
    ∃ W : LieSubmodule k L V, Nontrivial W ∧
      ∀ x ∈ ⁅(⊤ : LieIdeal k L), I⁆, ∀ w ∈ W, ⁅x, w⁆ = 0 := by
  obtain ⟨χ, hn⟩ := exists_nontrivial_weightSpace_of_isSolvable k I V
  let W : LieSubmodule k L V := weightSpaceOfIsLieTower k V χ
  have hw (v : V) (hv : v ∈ W) (a : L) (ha : a ∈ I) :
      ⁅a, v⁆ = χ ⟨a, ha⟩ • v :=
    (mem_weightSpace χ v).mp hv ⟨a, ha⟩
  have hle : ⁅(⊤ : LieIdeal k L), I⁆ ≤ (toEnd k L W).ker := by
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    intro x _ a ha
    apply LieHom.mem_ker.mpr
    ext ⟨v, hv⟩
    change ⁅⁅x, a⁆, v⁆ = 0
    rw [lie_lie, hw v hv a ha, hw ⁅x, v⁆ (W.lie_mem hv) a ha, lie_smul, sub_self]
  refine ⟨W, hn, ?_⟩
  intro x hx v hv
  have he := LieHom.mem_ker.mp (hle hx)
  exact congrArg Subtype.val (show toEnd k L W x ⟨v, hv⟩ = 0 from by rw [he]; rfl)

private theorem isNilpotent_commutator_of_isAlgClosed [IsAlgClosed k]
    (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
    [FiniteDimensional k V] {x : L}
    (hx : x ∈ ⁅(⊤ : LieIdeal k L), I⁆) : _root_.IsNilpotent (toEnd k L V x) := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨1, Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨W, _hn, hw⟩ := kills_weightSpace I V
    obtain ⟨n, he⟩ := isNilpotent_commutator_of_isAlgClosed (V ⧸ W) hx
    refine ⟨n + 1, ?_⟩
    ext v
    rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
    apply hw x hx
    rw [← LieSubmodule.Quotient.mk_eq_zero]
    have hp (m : ℕ) : LieSubmodule.Quotient.mk' W ((toEnd k L V x ^ m) v) =
        (toEnd k L (V ⧸ W) x ^ m) (LieSubmodule.Quotient.mk' W v) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          toEnd_apply_apply, toEnd_apply_apply, LieModuleHom.map_lie, ih]
    rw [hp, he]
    rfl
termination_by finrank k V
decreasing_by
  have hd : finrank k (V ⧸ W) + finrank k W = finrank k V :=
    W.toSubmodule.finrank_quotient_add_finrank
  exact hd ▸ Nat.lt_add_of_pos_right (finrank_pos (R := k) (M := W))

/-- The bracket of a Lie algebra with a solvable ideal acts nilpotently
in every finite-dimensional representation over a field of characteristic zero. -/
theorem isNilpotent_toEnd_of_mem_lie_solvable {x : L}
    (hx : x ∈ ⁅(⊤ : LieIdeal k L), I⁆) : _root_.IsNilpotent (toEnd k L V x) := by
  let K := AlgebraicClosure k
  have := LieIdeal.isSolvable_baseChange K I
  have ht := LieSubmodule.tmul_mem_baseChange_of_mem (1 : K) hx
  rw [LieSubmodule.lie_baseChange, LieSubmodule.baseChange_top] at ht
  obtain ⟨n, hn⟩ := isNilpotent_commutator_of_isAlgClosed (I.baseChange K) (K ⊗[k] V) ht
  rw [toEnd_baseChange, ← LinearMap.baseChange_pow] at hn
  refine ⟨n, ?_⟩
  ext v
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff k V (A := K) _).mp
  exact DFunLike.congr_fun hn (1 ⊗ₜ[k] v)

/-- In a Lie subalgebra of a finite-dimensional associative algebra,
the bracket with a solvable ideal consists of nilpotent elements. -/
theorem isNilpotent_of_mem_lie_solvable {A : Type*} [Ring A] [Algebra k A]
    [FiniteDimensional k A] (P : LieSubalgebra k A) (J : LieIdeal k P) [IsSolvable J]
    {x : P} (hx : x ∈ ⁅(⊤ : LieIdeal k P), J⁆) : _root_.IsNilpotent x.val := by
  let ρ := (Algebra.lmul k A).toLieHom.comp P.incl
  let := LieRingModule.compLieHom A ρ
  let := LieModule.compLieHom A ρ
  have h : _root_.IsNilpotent (Algebra.lmul k A x.val) :=
    isNilpotent_toEnd_of_mem_lie_solvable J A hx
  obtain ⟨n, hn⟩ := h
  rw [← map_pow] at hn
  refine ⟨n, ?_⟩
  simpa using DFunLike.congr_fun hn (1 : A)

end LieIdeal
