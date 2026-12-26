/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Lie.LieTheorem
import TauCeti.Algebra.Lie.BaseChange.Radical
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Nilpotent action of the bracket with a solvable ideal

In characteristic zero every element of `⁅L, I⁆` for a solvable ideal `I` of `L` acts
nilpotently on every finite-dimensional module. Over an algebraically closed field,
the full Lie algebra preserves a common weight space for the ideal. The bracket
annihilates this space. Nilpotence descends along the injective scalar extension map
on endomorphisms, as in Mathlib's
`LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero`.

## References

* N. Jacobson, *Lie Algebras*, Interscience (1962), Chapter II, Lie's theorem and its corollaries.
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
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    apply Subtype.ext
    rw [toEnd_apply_apply, LieSubmodule.coe_bracket, LinearMap.zero_apply, LieSubmodule.coe_zero]
    rw [lie_lie, hw v hv a ha, hw ⁅x, v⁆ (W.lie_mem hv) a ha, lie_smul, sub_self]
  refine ⟨W, hn, ?_⟩
  intro x hx v hv
  have he := LieHom.mem_ker.mp (hle hx)
  have h := DFunLike.congr_fun he (⟨v, hv⟩ : W)
  rw [toEnd_apply_apply, LinearMap.zero_apply] at h
  exact congrArg Subtype.val h

private theorem isNilpotent_commutator_of_isAlgClosed [IsAlgClosed k]
    {x : L}
    (hx : x ∈ ⁅(⊤ : LieIdeal k L), I⁆) : _root_.IsNilpotent (toEnd k L V x) := by
  induction hd : finrank k V using Nat.strong_induction_on generalizing V with
  | _ d ih =>
    cases subsingleton_or_nontrivial V with
    | inl h => exact ⟨1, Subsingleton.elim _ _⟩
    | inr h =>
      obtain ⟨W, _hn, hw⟩ := kills_weightSpace I V
      have hlt : finrank k (V ⧸ W) < d := by
        rw [← hd, ← W.toSubmodule.finrank_quotient_add_finrank]
        exact Nat.lt_add_of_pos_right (finrank_pos (R := k) (M := W))
      obtain ⟨n, he⟩ := ih _ hlt (V ⧸ W) rfl
      refine ⟨n + 1, ?_⟩
      ext v
      rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
      apply hw x hx
      rw [← LieSubmodule.Quotient.mk_eq_zero]
      rw [← LieModule.toEnd_pow_apply_map (LieSubmodule.Quotient.mk' W) n x v, he,
        LinearMap.zero_apply]

/-- The bracket of a Lie algebra with a solvable ideal acts nilpotently
in every finite-dimensional representation over a field of characteristic zero. -/
theorem isNilpotent_toEnd_of_mem_lie_solvable {x : L}
    (hx : x ∈ ⁅(⊤ : LieIdeal k L), I⁆) : _root_.IsNilpotent (toEnd k L V x) := by
  let K := AlgebraicClosure k
  have := LieIdeal.isSolvable_baseChange K I
  have ht := LieSubmodule.tmul_mem_baseChange_of_mem (1 : K) hx
  rw [LieSubmodule.lie_baseChange, LieSubmodule.baseChange_top] at ht
  have h := isNilpotent_commutator_of_isAlgClosed (I.baseChange K) (K ⊗[k] V) ht
  rw [toEnd_baseChange] at h
  have hinj : Function.Injective (Module.End.baseChangeHom k K V) :=
    LinearMap.baseChangeHom_injective k V K
  -- The algebra homomorphism uses the linear base change map as its underlying function.
  -- Its simps lemma evaluates on tensors and cannot rewrite the endomorphism itself.
  have hbase (f : Module.End k V) :
      Module.End.baseChangeHom k K V f = LinearMap.baseChange K f := rfl
  rw [← hbase] at h
  exact (IsNilpotent.map_iff hinj).mp h

end LieIdeal

namespace LieSubalgebra

variable {k : Type*} [Field k] [CharZero k]

/-- In a Lie subalgebra of a finite-dimensional associative algebra,
the bracket with a solvable ideal consists of nilpotent elements. -/
theorem isNilpotent_of_mem_lie_solvable {A : Type*} [Ring A] [Algebra k A]
    [FiniteDimensional k A] (P : LieSubalgebra k A) (J : LieIdeal k P) [IsSolvable J]
    {x : P} (hx : x ∈ ⁅(⊤ : LieIdeal k P), J⁆) : _root_.IsNilpotent x.val := by
  let ρ := (Algebra.lmul k A).toLieHom.comp P.incl
  let := LieRingModule.compLieHom A ρ
  let := LieModule.compLieHom A ρ
  -- Restriction along ρ acts by left multiplication by the underlying element.
  have haction : toEnd k P A x = Algebra.lmul k A x.val := by
    ext y
    rfl
  have h := J.isNilpotent_toEnd_of_mem_lie_solvable A hx
  rw [haction] at h
  exact (IsNilpotent.map_iff (Algebra.lmul_injective (R := k) (A := A))).mp h

end LieSubalgebra
