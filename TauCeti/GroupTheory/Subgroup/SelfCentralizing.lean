/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
import Mathlib.Data.Finite.Perm

/-!
# The order of a group with a self-centralizing finite normal subgroup

Conjugation by an element of a group `G` restricts to an automorphism of a normal subgroup `A`,
and the elements acting trivially are those of the centralizer of `A`. When that centralizer lies
in `A`, the kernel of the conjugation action is a subgroup of `A`, while its image consists of
permutations of `A` fixing `1`. If `A` is finite with `n` elements, this bounds `G` by
`n * (n - 1)! = n!`.

This is the `N/C` argument used to bound finite subgroups of `PGL₂` that normalize a Klein four
group: the Klein four group is self-centralizing there, so the group has order dividing `4! = 24`.

## Main statements

* `Subgroup.natCard_dvd_factorial_of_centralizer_le`: if a finite normal subgroup `A` of `G`
  contains its own centralizer, then the order of `G` divides `|A|!`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- **The `N/C` bound.** If a finite normal subgroup `A` of a group `G` contains its own
centralizer, then `G` is finite of order dividing `|A|!`: conjugation maps `G` to the
permutations of `A` fixing `1`, with kernel the centralizer of `A`. -/
theorem natCard_dvd_factorial_of_centralizer_le (A : Subgroup G) [A.Normal] [Finite A]
    (hA : centralizer (A : Set G) ≤ A) : Nat.card G ∣ (Nat.card A).factorial := by
  -- Conjugation on `A`, as a permutation of the underlying set.
  let φ : G →* Equiv.Perm A := (MulAut.toPerm A).comp MulAut.conjNormal
  have hφ (g : G) (a : A) : (φ g a : G) = g * a * g⁻¹ := by
    rw [MonoidHom.comp_apply]
    -- `MulAut.toPerm` is `MulEquiv.toEquiv`, so the permutation applies as the automorphism
    -- itself; Mathlib has no `MulAut.toPerm_apply` lemma for this definitional step.
    exact MulAut.conjNormal_apply g a
  -- An element acting trivially centralizes `A`, hence lies in `A`.
  have hker : φ.ker ≤ A := fun g hg ↦ hA <| mem_centralizer_iff.2 fun a ha ↦ by
    have h := hφ g ⟨a, ha⟩
    rw [(MonoidHom.mem_ker).1 hg, Equiv.Perm.one_apply, eq_mul_inv_iff_mul_eq] at h
    exact h
  -- Every permutation in the image fixes `1`.
  have hrange : φ.range ≤ MulAction.stabilizer (Equiv.Perm A) (1 : A) := by
    rintro _ ⟨g, rfl⟩
    rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
    exact Subtype.ext (by rw [hφ]; simp)
  calc Nat.card G = Nat.card φ.ker * Nat.card φ.range := by
        rw [← index_ker, card_mul_index]
    _ ∣ Nat.card A * Nat.card (MulAction.stabilizer (Equiv.Perm A) (1 : A)) :=
        mul_dvd_mul (card_dvd_of_le hker) (card_dvd_of_le hrange)
    _ = (Nat.card A).factorial := by
        rw [← Nat.card_perm, ← card_mul_index (MulAction.stabilizer (Equiv.Perm A) (1 : A)),
          MulAction.index_stabilizer_of_transitive, mul_comm]

end Subgroup
