/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance.Rational
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.RootSystem.Dominance.Coweight
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Rational dominance is well founded on the dominant weights

Let `P` be a root datum with finitely many roots and base `b`. Only finitely many dominant weights
lie below a given weight in the rational dominance order `μ ≤_ℚ λ` (`RootPairing.Base.RatLE`): the
pairing with the sum of the positive coroots is monotone, and it bounds the pairings of a dominant
weight with the simple coroots. Hence the strict form of the order is well founded on the dominant
weights. The datum need not be semisimple.

## Main results

* `RootPairing.Base.finite_setOf_ratLE_mem_dominantChamber`: only finitely many dominant weights lie
  below a given weight.
* `RootPairing.Base.wellFounded_ratLE_ne_dominantChamber`: the strict order is well founded on the
  dominant weights.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  (b : P.Base)

/-- **Only finitely many dominant weights lie below a given weight** in the rational dominance order
of a root datum with finitely many roots. The given weight need not be dominant, and the root datum
need not be semisimple. -/
theorem finite_setOf_ratLE_mem_dominantChamber (lam : M) :
    {x ∈ dominantChamber P b | b.RatLE x lam}.Finite := by
  classical
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have : P.IsReduced := b.isReduced
  have : P.flip.IsReduced := P.instFlipIsReduced
  -- The pairing with the sum of the positive coroots is monotone.
  let ρ := twoWeylVector P.flip b.flip
  have hle {x : M} (hx : b.RatLE x lam) : P.toLinearMap x ρ ≤ P.toLinearMap lam ρ := by
    refine b.ratLE_iff_forall_toLinearMap_apply_le.mp hx ρ fun i hi ↦ ?_
    rw [← P.flip_coroot' i, coroot'_twoWeylVector P.flip b.flip (by rwa [Base.flip_support])]
    exact zero_le_two
  -- It bounds the pairings with the simple coroots, and these determine a weight below `lam`.
  refine Set.Finite.of_finite_image (f := fun x (i : b.support) ↦ P.coroot' i x)
    ((Set.finite_Icc 0 fun _ : b.support ↦ P.toLinearMap lam ρ).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx, hxl⟩, rfl⟩
    refine ⟨fun i ↦ (mem_dominantChamber P b x).mp hx i i.property, fun i ↦ le_trans ?_ (hle hxl)⟩
    simp only [ρ, twoWeylVector_flip, map_sum]
    exact Finset.single_le_sum (f := fun j ↦ P.toLinearMap x (P.coroot j))
      (fun j hj ↦ coroot'_nonneg_of_mem_posRoots P b hx ((mem_posRootsFinset P b j).mp hj))
      ((mem_posRootsFinset P b i).mpr (support_subset_posRoots P b i.property))
  · intro x hx y hy hxy
    obtain ⟨m, hm, hx⟩ := b.ratLE_iff.mp hx.2
    obtain ⟨n, hn, hy⟩ := b.ratLE_iff.mp hy.2
    have hspan : (m * n) • (x - y) ∈ P.rootSpan ℤ := by
      have h {z : M} (hz : z ∈ posRootCone P b) : z ∈ P.rootSpan ℤ := by
        simpa using P.sub_mem_rootSpan_of_rootLE (S := ℤ) b ((P.rootLE_zero_left_iff b z).mpr hz)
      have := sub_mem (nsmul_mem (h hy) m) (nsmul_mem (h hx) n)
      convert this using 1
      module
    have h0 := P.eq_zero_of_mem_rootSpan_of_forall_coroot'_eq_zero hspan
      (P.coroot'_eq_zero_of_forall_mem_support b fun i hi ↦ by
        rw [map_nsmul, map_sub, sub_eq_zero.mpr (congrFun hxy ⟨i, hi⟩), smul_zero])
    rwa [← Nat.cast_smul_eq_nsmul ℤ, smul_eq_zero_iff_right
      (Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'), sub_eq_zero] at h0

/-- **The strict rational dominance order is well founded on the dominant weights** of a root datum
with finitely many roots. -/
theorem wellFounded_ratLE_ne_dominantChamber :
    WellFounded fun x y : dominantChamber P b ↦ b.RatLE (x : M) y ∧ x ≠ y := by
  have : IsStrictOrder (dominantChamber P b) fun x y ↦ b.RatLE (x : M) y ∧ x ≠ y :=
    { irrefl := fun x h ↦ h.2 rfl
      trans := fun x y z h h' ↦ ⟨h.1.trans h'.1, fun hxz ↦
        h'.2 (Subtype.ext (h'.1.antisymm (hxz ▸ h.1)))⟩ }
  refine ⟨fun y ↦ (Set.WellFoundedOn.acc_iff_wellFoundedOn.out 1 3).mpr
    (Set.Finite.wellFoundedOn ?_)⟩
  rw [Relation.transGen_eq_self]
  exact ((b.finite_setOf_ratLE_mem_dominantChamber (y : M)).preimage
    Subtype.val_injective.injOn).subset fun x hx ↦ ⟨x.property, hx.1⟩

end RootPairing.Base
