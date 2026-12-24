/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Normalizer
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Parabolic.Basic
import Mathlib.Algebra.Lie.EngelSubalgebra
import TauCeti.Algebra.Lie.CartanInvolution.Spectral

/-!
# Standard parabolic subalgebras are self-normalizing

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, `𝔞` a maximal abelian subspace of the
`-1`-eigenspace of `θ`, and `𝔮_J` the standard parabolic subalgebra of a set `J` of simple
restricted roots. This file proves that `𝔮_J` is its own normalizer in `𝔤₀`. By the dynamical
description, `𝔮_J` is the sum of the eigenspaces of `ad X` with nonnegative eigenvalue for some
`X ∈ 𝔞`. Since `ad X` is semisimple, its kernel is the Engel subalgebra of `X`, so `𝔮_J` contains an
Engel subalgebra, and such subalgebras are self-normalizing
(`LieSubalgebra.normalizer_eq_self_of_engel_le`).

## Main results

* `LieEquiv.IsCartanInvolution.normalizer_standardParabolic`: `𝔮_J` is self-normalizing.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

open LieAlgebra Module

namespace LieEquiv.IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}
  {hθ : θ.IsCartanInvolution} {h𝔞 : θ.IsMaximalAbelianInP 𝔞}

/-- **The standard parabolic subalgebra `𝔮_J` is self-normalizing.** -/
@[simp]
theorem normalizer_standardParabolic (b : (hθ.restrictedRootPairing h𝔞).indivisible.Base)
    (J : Set b.support) : (standardParabolic b J).normalizer = standardParabolic b J := by
  have := hθ.finiteDimensional
  obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
  -- `ad X` is semisimple, so the Engel subalgebra of `X` is the kernel of `ad X`.
  refine LieSubalgebra.normalizer_eq_self_of_engel_le _ (X : L) fun y hy ↦ ?_
  have hy' : y ∈ (ad ℝ L (X : L)).maxGenEigenspace 0 := by
    simpa only [End.mem_maxGenEigenspace, zero_smul, sub_zero, LieSubalgebra.mem_engel_iff] using hy
  rw [(hθ.isSemisimple_ad (h𝔞.le_cartanP X.property)).isFinitelySemisimple
    |>.maxGenEigenspace_eq_eigenspace] at hy'
  rw [← LieSubalgebra.mem_toSubmodule,
    toSubmodule_standardParabolic_eq_nonnegEigenspaces (fun j ↦ (hX j).1) fun j ↦ (hX j).2]
  exact End.eigenspace_le_nonnegEigenspaces _ le_rfl hy'

end LieEquiv.IsCartanInvolution
