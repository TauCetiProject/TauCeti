/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Geometry.Group.WordMetric.Basic
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Word lengths in free groups and free abelian groups

For a free basis of a group, the word length is the length of the reduced word. For a `ℤ`-basis of
an abelian group, it is the `ℓ¹` norm `∑ |cᵢ|` of the coordinates. In particular the word length on
`ℤⁿ` for the standard basis is the `ℓ¹` norm. The bases may be infinite.

## Main definitions

* `Module.Basis.addGenerators`: a `ℤ`-basis as a generating family of the additive group.

## Main results

* `Group.Generators.wordLength_lift_of_injective`: word length for a free basis.
* `Module.Basis.wordLength_addGenerators`: word length for a `ℤ`-basis.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §7.9.
-/

public section

/-- If the elements of `P` form a free basis of the group, that is if `P.lift` is injective, then
the word length of an element is the length of its reduced word. -/
theorem Group.Generators.wordLength_lift_of_injective {G ι : Type*} [Group G] [DecidableEq ι]
    (P : Group.Generators G ι) (hP : Function.Injective P.lift) (w : FreeGroup ι) :
    P.wordLength (P.lift w) = w.norm := by
  apply le_antisymm
  · have := P.wordLength_wordProd_le w.toWord
    rwa [wordProd, FreeGroup.mk_toWord] at this
  · obtain ⟨l, hl, he⟩ := P.exists_isGeodesic (P.lift w)
    rw [← he, hl.eq, ← hP he]
    exact FreeGroup.norm_mk_le

namespace Module.Basis

variable {M ι : Type*} [AddCommGroup M] (b : Basis ι ℤ M)

/-- A `ℤ`-basis of an abelian group, as a generating family. -/
noncomputable def addGenerators : AddGroup.Generators M ι where
  val := b
  closure_eq_top := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, b.span_eq, Submodule.top_toAddSubgroup]

@[simp]
theorem addGenerators_val : b.addGenerators.val = b :=
  (rfl)

/-- The word length for a `ℤ`-basis is the sum of the absolute values of the coordinates. -/
theorem wordLength_addGenerators (x : M) :
    b.addGenerators.wordLength x = (b.repr x).sum fun _ n ↦ n.natAbs := by
  apply le_antisymm
  · conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine (Finset.le_sum_of_subadditive _ (by simp)
      b.addGenerators.wordLength_add_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (b.addGenerators.wordLength_zsmul_le _ _).trans (mul_le_of_le_one_right' ?_)
    simpa using b.addGenerators.wordLength_val_le_one i
  · -- The homomorphism `f` sends `b i` to the sign of the `i`-th coordinate of `x`.
    let f : M →+ ℤ := (b.constr ℤ fun i ↦ (b.repr x i).sign).toAddMonoidHom
    have hf : f x = ((b.repr x).sum fun _ n ↦ n.natAbs : ℕ) := by
      simp [f, Basis.constr_apply, Finsupp.sum, Int.mul_sign_self]
    have h := b.addGenerators.norm_map_le_mul_wordLength f (M := 1) (fun i ↦ by
      simp only [f, addGenerators_val, LinearMap.toAddMonoidHom_coe, constr_basis]
      rcases (b.repr x i).sign_trichotomy with h | h | h <;> simp [h, Int.norm_eq_abs]) x
    rw [hf, one_mul, Int.norm_natCast] at h
    exact_mod_cast h

/-- For distinct elements `b i` and `b j` of a `ℤ`-basis, `m • b i + n • b j` has word length
`|m| + |n|`. -/
theorem wordLength_addGenerators_smul_add_smul {i j : ι} (hij : i ≠ j) (m n : ℤ) :
    b.addGenerators.wordLength (m • b i + n • b j) = m.natAbs + n.natAbs := by
  classical
  rw [wordLength_addGenerators, Finsupp.sum_of_support_subset _ (s := {i, j}) _ _ (by simp),
    Finset.sum_pair hij]
  · simp [hij, hij.symm]
  · intro k
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    contrapose!
    rintro ⟨hki, hkj⟩
    simp [hki.symm, hkj.symm]

/-- If the basis consists of `b i` alone, the word length is the absolute value of the
coordinate. -/
theorem wordLength_addGenerators_of_subsingleton [Subsingleton ι] (i : ι) (x : M) :
    b.addGenerators.wordLength x = (b.repr x i).natAbs := by
  rw [wordLength_addGenerators, Finsupp.sum_of_support_subset _ (s := {i})
    (fun j _ ↦ by simp [Subsingleton.elim j i]) _ (by simp), Finset.sum_singleton]

end Module.Basis
