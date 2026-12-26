/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Finsupp
public import TauCeti.Algebra.Order.Group.End
public import TauCeti.GroupTheory.SpecificGroups.ThompsonF.Halves
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.Pi
import TauCeti.Algebra.Group.FreeAbelianCharacter

/-!
# Free abelian subgroups of Thompson's group `F`

Thompson's group `F` contains a free abelian group of countably infinite rank, and so free abelian
groups of every finite rank. The generators are the copies of `x 0` rescaled to the intervals
`[1 - 2⁻ⁿ, 1 - 2⁻ⁿ⁻¹]`. They commute, as their supports are disjoint, and they are independent, as
`F × F` embeds in `F` and `F` is torsion-free. The last fact holds for every subgroup of the group
of order automorphisms of a linear order (`OrderIso.instIsMulTorsionFree`).

## Main results

* `TauCeti.ThompsonF.exists_injective_finsupp_int_hom`: the free abelian group on a countable type
  embeds in `F`.
* `TauCeti.ThompsonF.exists_injective_pi_int_hom`: `ℤ ^ ι` embeds in `F` for `ι` finite.

## References

* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), Exercises 5 and 6.
-/

public section

noncomputable section

namespace TauCeti

namespace ThompsonF

/-- The copy of `x 0` rescaled to `[1 - 2⁻ⁿ, 1 - 2⁻ⁿ⁻¹]`. -/
private def bump : ℕ → ThompsonF
  | 0 => leftShift (x 0)
  | n + 1 => shift (bump n)

private theorem commute_bump (m n : ℕ) : Commute (bump m) (bump n) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact .refl _
    | succ n => exact commute_leftShift_shift _ _
  | succ m ih =>
    cases n with
    | zero => exact (commute_leftShift_shift _ _).symm
    | succ n => exact (ih n).map shift

/-- The homomorphism from the free abelian group on `ℕ` sending the `n`-th generator to `bump n`. -/
private def bumpHom : Multiplicative (ℕ →₀ ℤ) →* ThompsonF :=
  freeAbelianLift bump commute_bump

/-- `bumpHom v` is `x 0 ^ v 0` on `[0, 1/2]` and the image of the tail of `v` on `[1/2, 1]`. -/
private theorem bumpHom_ofAdd (v : ℕ →₀ ℤ) :
    bumpHom (.ofAdd v) = join (x 0 ^ v 0,
      bumpHom (.ofAdd (v.comapDomain Nat.succ Nat.succ_injective.injOn))) := by
  have h : bumpHom = join.comp
      (((zpowersHom _ (x 0)).comp (FunLike.evalAddMonoidHom (ℕ →₀ ℤ) 0).toMultiplicative).prod
        (bumpHom.comp
          (Finsupp.comapDomain.addMonoidHom Nat.succ_injective).toMultiplicative)) := by
    refine MonoidHom.ext_finsupp_mint fun n ↦ ?_
    cases n with
    | zero =>
      have h0 : (Finsupp.single 0 (1 : ℤ)).comapDomain Nat.succ Nat.succ_injective.injOn = 0 :=
        Finsupp.comapDomain_single_of_notMem_range (by simp) 1 _
      simp [bumpHom, h0, join_apply, bump]
    | succ n =>
      have h1 : (Finsupp.single (n + 1) (1 : ℤ)).comapDomain Nat.succ
          Nat.succ_injective.injOn = Finsupp.single n 1 :=
        Finsupp.comapDomain_single Nat.succ n 1 _
      simp [bumpHom, h1, join_apply, bump]
  exact congr($h (.ofAdd v))

private theorem bumpHom_injective : Function.Injective bumpHom := by
  refine (injective_iff_map_eq_one _).2 fun v hv ↦ ?_
  have key (n : ℕ) (v : ℕ →₀ ℤ) (hv : bumpHom (.ofAdd v) = 1) : v n = 0 := by
    induction n generalizing v with
    | zero =>
      have hx : x 0 ≠ 1 := fun h ↦ x_zero_notMem_range_shift (h ▸ one_mem _)
      rw [bumpHom_ofAdd, ← map_one join, join_injective.eq_iff, Prod.mk_eq_one] at hv
      simpa [hx] using hv.1
    | succ n ih =>
      rw [bumpHom_ofAdd, ← map_one join, join_injective.eq_iff, Prod.mk_eq_one] at hv
      simpa using ih _ hv.2
  exact Multiplicative.toAdd.injective (Finsupp.ext fun n ↦ key n v.toAdd hv)

/-- The free abelian group on a countable type embeds in Thompson's group `F`. -/
theorem exists_injective_finsupp_int_hom (ι : Type*) [Countable ι] :
    ∃ φ : Multiplicative (ι →₀ ℤ) →* ThompsonF, Function.Injective φ := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  exact ⟨bumpHom.comp (Finsupp.mapDomain.addMonoidHom e).toMultiplicative,
    bumpHom_injective.comp (Finsupp.mapDomain_injective he)⟩

/-- Thompson's group `F` contains free abelian groups of every finite rank. -/
theorem exists_injective_pi_int_hom (ι : Type*) [Finite ι] :
    ∃ φ : Multiplicative (ι → ℤ) →* ThompsonF, Function.Injective φ := by
  obtain ⟨φ, hφ⟩ := exists_injective_finsupp_int_hom ι
  let e := (Finsupp.linearEquivFunOnFinite ℤ ℤ ι).symm.toAddEquiv.toMultiplicative
  exact ⟨φ.comp e.toMonoidHom, hφ.comp e.injective⟩

end ThompsonF

end TauCeti
