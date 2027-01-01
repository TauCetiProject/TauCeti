/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The cocycle of inversion sums

Let `P` be a root pairing with a base. For an element `w` of the Weyl group, the sum
`∑_{β > 0, w⁻¹ β < 0} β` of the inversions of `w⁻¹` is `ρ - w ρ`, where `ρ` is the Weyl vector. So
`w ↦ ∑_{β > 0, w⁻¹ β < 0} β` is a cocycle of the Weyl group. The Weyl vector need not lie in the
weight space, for example for the root datum of `PGL₂`, but the inversion sums and the cocycle
identity make sense over every commutative ring of characteristic zero, and the identity is proved
here in that generality.

## Main results

* `RootPairing.sum_root_inversionsFinset_mul`: the cocycle identity
  `ρ - v w ρ = (ρ - v ρ) + v (ρ - w ρ)`, written with inversion sums.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Ch. VI, §1, no. 10.
-/

public section

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base)

/-- **The cocycle identity for inversion sums**: `ρ - v w ρ = (ρ - v ρ) + v (ρ - w ρ)`, where
`ρ - w ρ` is the sum of the positive roots `β` with `w⁻¹ β` negative. Neither the Weyl vector `ρ`
nor an inverse of `2` is needed. -/
theorem sum_root_inversionsFinset_mul (v w : P.weylGroup) :
    ∑ i ∈ inversionsFinset P b (v * w)⁻¹, P.root i =
      ∑ i ∈ inversionsFinset P b v⁻¹, P.root i +
        v • ∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by
  -- Twice the identity follows from `2ρ - w (2ρ) = 2 (ρ - w ρ)`. Both sides lie in the `ℤ`-span of
  -- the roots, which is free over `ℤ`, so `2` can be cancelled.
  have h (u : P.weylGroup) : (2 : R) • ∑ i ∈ inversionsFinset P b u⁻¹, P.root i =
      twoWeylVector P b - u • twoWeylVector P b := by
    rw [← neg_sub, smul_twoWeylVector_sub_twoWeylVector, neg_smul, neg_neg]
  have hmem (u : P.weylGroup) : ∑ i ∈ inversionsFinset P b u⁻¹, P.root i ∈ P.rootSpan ℤ :=
    sum_mem fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
  have hsmul : v • ∑ i ∈ inversionsFinset P b w⁻¹, P.root i ∈ P.rootSpan ℤ := by
    rw [Finset.smul_sum]
    exact sum_mem fun i _ ↦ Submodule.subset_span ⟨_, (P.weylGroup_apply_root v i).symm⟩
  have : Module.IsTorsionFree ℤ (P.rootSpan ℤ) := b.toWeightBasisInt.isTorsionFree
  have h2 : (2 : ℤ) •
      (⟨_, sub_mem (hmem (v * w)) (add_mem (hmem v) hsmul)⟩ : P.rootSpan ℤ) = 0 := by
    refine Subtype.ext ?_
    rw [Submodule.coe_smul, Submodule.coe_zero, two_smul, ← two_smul R, smul_sub, smul_add,
      ← smul_comm v (2 : R), h, h, h, mul_smul, smul_sub]
    abel
  exact sub_eq_zero.mp
    (congrArg Subtype.val ((smul_eq_zero_iff_right (two_ne_zero : (2 : ℤ) ≠ 0)).mp h2))

end RootPairing
