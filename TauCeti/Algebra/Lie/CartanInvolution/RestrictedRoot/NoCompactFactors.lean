/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Algebra.Lie.Killing.CompactIdeal.NoCompactFactors
import TauCeti.Algebra.Lie.CartanInvolution.Ideal
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.CompactRealForm.Commute
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Submodule.Decomposition

/-!
# The real rank and the compact factors

Let `L` be a real Lie algebra with nondegenerate Killing form, that is, a finite-dimensional real
semisimple Lie algebra. A simple ideal of `L` is compact exactly when its real rank is `0`
(`LieAlgebra.realRank_eq_zero_iff`). So `L` has no compact factors
(`LieAlgebra.HasNoCompactFactors`) exactly when every simple ideal of `L` has positive real rank.
The real rank of `L` is the sum of the real ranks of the simple ideals, so for `L` with no compact
factors it is at least the number of simple ideals, and it is positive when `L ≠ 0`.

For a Cartan involution `θ` and a subspace `𝔞` of its `-1`-eigenspace `𝔭`, the compact ideal lies
in `𝔪 = 𝔤_0 ∩ 𝔨`, the centralizer of `𝔞` in the fixed subalgebra `𝔨` of `θ`: it is fixed by `θ`,
and it commutes with `𝔭`, which lies in the noncompact ideal. So if `𝔪 = 0`, in particular for the
split real forms, `L` has no compact factors.

## Main results

* `LieAlgebra.hasNoCompactFactors_iff_forall_realRank_pos`: no compact factors means that every
  simple ideal has positive real rank.
* `LieAlgebra.HasNoCompactFactors.card_atoms_le_realRank`,
  `LieAlgebra.HasNoCompactFactors.realRank_pos`: lower bounds for the real rank.
* `LieEquiv.IsCartanInvolution.compactIdeal_le_restrictedRootSpace_zero_inf_fixedSubalgebra`: the
  compact ideal lies in `𝔪`.
* `LieEquiv.IsCartanInvolution.hasNoCompactFactors`: if `𝔪 = 0` then there are no compact factors.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §§2 and 4.
-/

public section

open LieAlgebra

namespace LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [IsKilling ℝ L]

/-- **A finite-dimensional real semisimple Lie algebra has no compact factors exactly when every
simple ideal has positive real rank.** -/
theorem hasNoCompactFactors_iff_forall_realRank_pos :
    HasNoCompactFactors ℝ L ↔ ∀ I : LieIdeal ℝ L, IsAtom I → 0 < realRank I :=
  let ⟨_, hθ⟩ := TauCeti.exists_isCartanInvolution L
  hasNoCompactFactors_iff.trans <| forall₂_congr fun I _ ↦
    (realRank_eq_zero_iff_of_isCartanInvolution
      (hθ.isCartanInvolution_restrictIdeal I)).not.symm.trans Nat.pos_iff_ne_zero.symm

/-- The real rank of a finite-dimensional real semisimple Lie algebra with no compact factors is at
least the number of its simple ideals. -/
theorem HasNoCompactFactors.card_atoms_le_realRank (h : HasNoCompactFactors ℝ L) :
    Nat.card {I : LieIdeal ℝ L // IsAtom I} ≤ realRank L := by
  have : FiniteDimensional ℝ L := TauCeti.finite_of_isKilling
  have := Fintype.ofFinite {I : LieIdeal ℝ L // IsAtom I}
  rw [realRank_eq_sum_atoms, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun I _ ↦ hasNoCompactFactors_iff_forall_realRank_pos.mp h I I.property

/-- A nonzero finite-dimensional real semisimple Lie algebra with no compact factors has positive
real rank. -/
theorem HasNoCompactFactors.realRank_pos [Nontrivial L] (h : HasNoCompactFactors ℝ L) :
    0 < realRank L := by
  have : FiniteDimensional ℝ L := TauCeti.finite_of_isKilling
  refine Nat.pos_of_ne_zero fun h₀ ↦ hasNoCompactFactors_iff_forall_ne_bot.mp h ⊤ top_ne_bot ?_
  exact (⊤ : LieIdeal ℝ L).forall_killingForm_neg_iff.mp fun x _ ↦ realRank_eq_zero_iff.mp h₀ x

end LieAlgebra

namespace LieEquiv.IsCartanInvolution

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L} {𝔞 : Submodule K L}

/-- **The compact ideal lies in `𝔪 = 𝔤_0 ∩ 𝔨`**, the centralizer in `𝔨` of a subspace `𝔞` of
`𝔭`. -/
theorem compactIdeal_le_restrictedRootSpace_zero_inf_fixedSubalgebra (hθ : θ.IsCartanInvolution)
    (h𝔞 : 𝔞 ≤ θ.cartanP) : (compactIdeal K L).toSubmodule ≤
      𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule := by
  have := hθ.isSemisimple
  refine fun x hx ↦ ⟨Submodule.mem_restrictedRootSpace_zero.mpr fun H ↦ ?_,
    LieHom.mem_fixedSubalgebra.mpr (hθ.apply_eq_of_mem_compactIdeal hx)⟩
  exact LieIdeal.lie_eq_zero_of_disjoint isCompl_compactIdeal_noncompactIdeal.disjoint.symm
    (hθ.cartanP_le_noncompactIdeal (h𝔞 H.property)) hx

/-- **If `𝔪 = 𝔤_0 ∩ 𝔨` is zero then there are no compact factors.** This applies to the split real
forms. -/
theorem hasNoCompactFactors (hθ : θ.IsCartanInvolution) (h𝔞 : 𝔞 ≤ θ.cartanP)
    (h𝔪 : 𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥) :
    HasNoCompactFactors K L := by
  have := hθ.finiteDimensional
  rw [hasNoCompactFactors_iff_compactIdeal_eq_bot, ← LieSubmodule.toSubmodule_eq_bot, ← le_bot_iff,
    ← h𝔪]
  exact hθ.compactIdeal_le_restrictedRootSpace_zero_inf_fixedSubalgebra h𝔞

end LieEquiv.IsCartanInvolution
