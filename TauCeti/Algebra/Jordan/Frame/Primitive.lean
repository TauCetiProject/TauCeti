/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.Frame.Basic
import Mathlib.Algebra.Module.Torsion.Prod
import TauCeti.Algebra.Algebra.Unitization
import TauCeti.Algebra.Jordan.Unitization

/-!
# Decomposing idempotents without a unit

In a commutative Jordan algebra that is finitely generated and torsion-free as a module over a
domain with `2 ≠ 0`, every idempotent is a finite sum of pairwise orthogonal primitive idempotents
(`TauCeti.Jordan.exists_sum_isPrimitiveIdempotent_of_isIdempotentElem`). The algebra need not have a
unit. The proof adjoins one: the idempotent `c` is then a partial sum of a Jordan frame
(`TauCeti.Jordan.exists_isJordanFrame_sum_of_isIdempotentElem`), and the members of that sum are
fixed by `c`, so they lie in the original algebra.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Proposition IV.1.1.
-/

public section

namespace TauCeti.Jordan

/-- Let `J` be a commutative Jordan algebra, finitely generated and torsion-free as a module over
an integral domain with `2 ≠ 0`. Every idempotent is a finite sum of pairwise orthogonal primitive
idempotents in its `1`-Peirce space, even without a unit. -/
theorem exists_sum_isPrimitiveIdempotent_of_isIdempotentElem (K : Type*) [CommRing K] [IsDomain K]
    [NeZero (2 : K)] {J : Type*} [NonUnitalNonAssocCommSemiring J] [IsCommJordan J] [Module K J]
    [SMulCommClass K J J] [Module.IsTorsionFree K J] [Module.Finite K J] {c : J}
    (hc : IsIdempotentElem c) :
    ∃ (n : ℕ) (p : Fin n → J),
      (∀ i, IsPrimitiveIdempotent (p i)) ∧ (Pairwise fun i j ↦ p i * p j = 0) ∧
        (∀ i, c * p i = p i) ∧ ∑ i, p i = c := by
  have : Module.IsTorsionFree K (Unitization K J) :=
    Unitization.toProd_injective.moduleIsTorsionFree _ Unitization.toProd_smul
  let ι : J →ₙ+* Unitization K J :=
    { toFun := (↑)
      map_mul' := Unitization.inr_mul K
      map_zero' := Unitization.inr_zero K
      map_add' := Unitization.inr_add K }
  have hι : Function.Injective ι := Unitization.inr_injective
  obtain ⟨n, m, q, hq, hsum⟩ := exists_isJordanFrame_sum_of_isIdempotentElem K (hc.map ι)
  have hfix (i : Fin n) : ι c * q (Fin.castAdd m i) = q (Fin.castAdd m i) := by
    rw [← hsum, Finset.sum_mul, Finset.sum_eq_single i, (hq.isIdempotentElem _).eq]
    · exact fun j _ hj ↦ hq.orthogonal ((Fin.castAdd_injective n m).ne hj)
    · simp
  -- An element fixed by `ι c` has no scalar component, so it comes from `J`.
  choose p hp using fun i ↦ show ∃ x, ι x = q (Fin.castAdd m i) from by
    refine ⟨(q (Fin.castAdd m i)).snd, Unitization.ext ?_ (Unitization.snd_inr K _)⟩
    have h : (ι c * q (Fin.castAdd m i)).fst = (q (Fin.castAdd m i)).fst := by rw [hfix i]
    rw [Unitization.fst_mul] at h
    exact (Unitization.fst_inr K _).trans ((zero_mul _).symm.trans h)
  refine ⟨n, p, fun i ↦ .of_map ι hι ((hp i).symm ▸ hq.isPrimitive _), fun i j hij ↦ hι ?_,
    fun i ↦ hι ?_, hι ?_⟩
  · rw [map_mul, hp, hp, map_zero]
    exact hq.orthogonal ((Fin.castAdd_injective n m).ne hij)
  · rw [map_mul, hp, hfix]
  · rw [map_sum, ← hsum]
    exact Finset.sum_congr rfl fun i _ ↦ hp i

end TauCeti.Jordan
