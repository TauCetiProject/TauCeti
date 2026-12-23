/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Normalizer
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Parabolic.Basic

/-!
# Standard parabolic subalgebras are self-normalizing

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, `𝔞` a maximal abelian subspace of the
`-1`-eigenspace of `θ`, and `𝔮_J` the standard parabolic subalgebra of a set `J` of simple
restricted roots. This file proves that `𝔮_J` is its own normalizer in `𝔤₀`. By the dynamical
description, `𝔮_J` is the sum of the eigenspaces of `ad X` with nonnegative eigenvalue for some
`X ∈ 𝔞`, and `X ∈ 𝔮_J`; if `x` normalizes `𝔮_J`, then `[X, x] ∈ 𝔮_J`, so the components of `x` in
the eigenspaces of negative eigenvalue vanish.

## Main results

* `LieEquiv.IsCartanInvolution.normalizer_standardParabolic`: `𝔮_J` is self-normalizing.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

open LieAlgebra Module Submodule

namespace LieEquiv.IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}
  {hθ : θ.IsCartanInvolution} {h𝔞 : θ.IsMaximalAbelianInP 𝔞}

/-- **The standard parabolic subalgebra `𝔮_J` is self-normalizing.** -/
@[simp]
theorem normalizer_standardParabolic (b : (hθ.restrictedRootPairing h𝔞).indivisible.Base)
    (J : Set b.support) : (standardParabolic b J).normalizer = standardParabolic b J := by
  refine le_antisymm (fun x hx ↦ ?_) (LieSubalgebra.le_normalizer _)
  obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
  have hq := toSubmodule_standardParabolic_eq_nonnegEigenspaces (fun j ↦ (hX j).1) fun j ↦ (hX j).2
  have hspan : ⨆ c, (ad ℝ L (X : L)).eigenspace c = ⊤ := eq_top_iff.mpr <|
    (hθ.iSup_restrictedRootSpace_eq_top_of_isMaximalAbelianInP h𝔞).symm.le.trans <|
      iSup_le fun μ ↦ le_iSup_of_le (μ X) (restrictedRootSpace_le_eigenspace_ad X μ)
  have hXq : (X : L) ∈ standardParabolic b J := by
    rw [← LieSubalgebra.mem_toSubmodule, hq]
    exact End.ker_le_nonnegEigenspaces _ (by simp)
  have h := (LieSubalgebra.mem_normalizer_iff' _ x).mp hx X hXq
  rw [← LieSubalgebra.mem_toSubmodule, hq] at h ⊢
  exact (End.apply_mem_nonnegEigenspaces_iff hspan).mp h

end LieEquiv.IsCartanInvolution
