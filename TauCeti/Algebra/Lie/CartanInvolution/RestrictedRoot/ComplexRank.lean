/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.Lie.BaseChange.Cartan
public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.MaximallySplit

/-!
# The real rank and the rank of the complexification

Let `θ` be a Cartan involution of a real Lie algebra `L`, with fixed subalgebra `𝔨` and
`-1`-eigenspace `𝔭`, let `𝔞` be a maximal abelian subspace of `𝔭`, with centralizer
`𝔤_0 = 𝔪 ⊕ 𝔞`, where `𝔪 = 𝔤_0 ∩ 𝔨`, and let `𝔱` be a maximal abelian subspace of `𝔪`. This file
compares `dim 𝔞` with the rank `rank_ℂ (ℂ ⊗ L)` of the complexification, the dimension of its
Cartan subalgebras.

The maximally split Cartan subalgebra `𝔥 = 𝔞 ⊕ 𝔱` of `L`
(`LieEquiv.IsMaximalAbelianInM.isCartanSubalgebra_cartanSubalgebra`) complexifies to a Cartan
subalgebra of `ℂ ⊗[ℝ] L` (`LieSubalgebra.isCartanSubalgebra_baseChange`), so

`dim 𝔞 + dim 𝔱 = dim 𝔥 = rank_ℂ (ℂ ⊗ L)`.

Hence `dim 𝔞 ≤ rank_ℂ (ℂ ⊗ L)`, with equality exactly when `𝔱 = 0`, that is when `𝔪 = 0`, the
split case. Taking the supremum over all choices of `θ` and `𝔞`, the real rank is at most the rank
of the complexification; and if `𝔪 = 0` for one choice, then that choice attains the real rank,
which is the rank of the complexification.

## Main results

* `LieEquiv.IsMaximalAbelianInM.finrank_add_finrank_eq_rank`: `dim 𝔞 + dim 𝔱` is the rank of
  `ℂ ⊗[ℝ] L`.
* `LieEquiv.IsMaximalAbelianInP.finrank_le_rank`: `dim 𝔞 ≤ rank_ℂ (ℂ ⊗ L)`.
* `LieEquiv.IsMaximalAbelianInP.finrank_eq_rank_iff`: equality holds exactly when `𝔪 = 0`.
* `LieAlgebra.realRank_le_rank`: the real rank of `L` is at most the rank of `ℂ ⊗[ℝ] L`.
* `LieEquiv.IsMaximalAbelianInP.realRank_eq_rank` and
  `LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank_of_eq_bot`: if `𝔪 = 0`, the real rank is the
  rank of `ℂ ⊗[ℝ] L`, and `dim 𝔞` is the real rank.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §§5–6.
-/

public section

open LieAlgebra Module TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 𝔱 : Submodule ℝ L}

namespace LieEquiv

/-- **`dim 𝔞 + dim 𝔱` is the rank of the complexification.** For a Cartan involution `θ`, a
maximal abelian subspace `𝔞` of `𝔭` and a maximal abelian subspace `𝔱` of `𝔪 = 𝔤_0 ∩ 𝔨`, the
dimension of the maximally split Cartan subalgebra `𝔞 ⊕ 𝔱` is the rank of `ℂ ⊗[ℝ] L`. -/
theorem IsMaximalAbelianInM.finrank_add_finrank_eq_rank [FiniteDimensional ℝ L]
    (hθ : θ.IsCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (h𝔱 : θ.IsMaximalAbelianInM 𝔞 𝔱) :
    finrank ℝ 𝔞 + finrank ℝ 𝔱 = LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L) := by
  have := hθ.isKilling
  have := h𝔱.isCartanSubalgebra_cartanSubalgebra hθ h𝔞
  rw [(h𝔱.cartanSubalgebra h𝔞).rank_baseChange_eq_finrank ℂ,
    h𝔱.finrank_cartanSubalgebra two_ne_zero h𝔞]

namespace IsMaximalAbelianInP

/-- **`dim 𝔞` is at most the rank of the complexification.** For a Cartan involution `θ`, every
maximal abelian subspace `𝔞` of `𝔭` has dimension at most the rank of `ℂ ⊗[ℝ] L`. -/
theorem finrank_le_rank [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) : finrank ℝ 𝔞 ≤ LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L) := by
  obtain ⟨𝔱, h𝔱⟩ := θ.exists_isMaximalAbelianInM 𝔞
  rw [← h𝔱.finrank_add_finrank_eq_rank hθ h𝔞]
  exact Nat.le_add_right _ _

/-- **`dim 𝔞` is the rank of the complexification exactly when `𝔪 = 0`.** For a Cartan
involution `θ` and a maximal abelian subspace `𝔞` of `𝔭`, `finrank ℝ 𝔞` is the rank of
`ℂ ⊗[ℝ] L` exactly when the centralizer `𝔪 = 𝔤_0 ∩ 𝔨` of `𝔞` in `𝔨` is zero. By
`LieEquiv.IsMaximalAbelianInP.isCartanSubalgebra_iff`, this is also when `𝔞` is a Cartan
subalgebra. -/
theorem finrank_eq_rank_iff [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) :
    finrank ℝ 𝔞 = LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L) ↔
      𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥ := by
  obtain ⟨𝔱, h𝔱⟩ := θ.exists_isMaximalAbelianInM 𝔞
  rw [← h𝔱.finrank_add_finrank_eq_rank hθ h𝔞,
    ← (θ.isMaximalAbelianInM_iff_isMaximalAbelianIn.mp h𝔱).eq_bot_iff, Nat.left_eq_add,
    Submodule.finrank_eq_zero]

end IsMaximalAbelianInP

end LieEquiv

namespace LieAlgebra

/-- **The real rank is at most the rank of the complexification.** The real rank of a
finite-dimensional real Lie algebra `L` is at most the rank of `ℂ ⊗[ℝ] L`, the dimension of its
Cartan subalgebras. -/
theorem realRank_le_rank [FiniteDimensional ℝ L] : realRank L ≤ LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L) :=
  realRank_le_iff.mpr fun _ hθ _ h𝔞 ↦ h𝔞.finrank_le_rank hθ

end LieAlgebra

namespace LieEquiv.IsMaximalAbelianInP

/-- **The real rank of a split form is the rank of its complexification.** If some Cartan
involution `θ` and maximal abelian subspace `𝔞` of `𝔭` have `𝔪 = 𝔤_0 ∩ 𝔨 = 0`, then the real rank
of `L` is the rank of `ℂ ⊗[ℝ] L`. -/
theorem realRank_eq_rank [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (h𝔪 : 𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥) :
    realRank L = LieAlgebra.rank ℂ (ℂ ⊗[ℝ] L) :=
  le_antisymm realRank_le_rank
    (((h𝔞.finrank_eq_rank_iff hθ).mpr h𝔪).symm.le.trans (finrank_le_realRank hθ h𝔞))

/-- **A maximal abelian subspace with `𝔪 = 0` attains the real rank.** If a Cartan involution `θ`
and a maximal abelian subspace `𝔞` of `𝔭` have `𝔪 = 𝔤_0 ∩ 𝔨 = 0`, then `finrank ℝ 𝔞` is the real
rank of `L`. -/
theorem finrank_eq_realRank_of_eq_bot [FiniteDimensional ℝ L] (hθ : θ.IsCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (h𝔪 : 𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule = ⊥) :
    finrank ℝ 𝔞 = realRank L := by
  rw [h𝔞.realRank_eq_rank hθ h𝔪, h𝔞.finrank_eq_rank_iff hθ]
  exact h𝔪

end LieEquiv.IsMaximalAbelianInP
