/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Common perpendiculars in finite dimension

Two subspaces whose dimensions add up to less than the ambient dimension admit a common
perpendicular of any prescribed nonnegative length.
-/

public section

open Module

namespace Submodule

/-- If the dimensions of `U` and `V` sum to less than the ambient dimension, there is a vector of
norm `r` perpendicular to both. -/
theorem exists_mem_orthogonal_inf_norm_eq_of_finrank_add_lt {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (U V : Submodule 𝕜 E) (h : finrank 𝕜 U + finrank 𝕜 V < finrank 𝕜 E)
    {r : ℝ} (hr : 0 ≤ r) : ∃ x ∈ Uᗮ ⊓ Vᗮ, ‖x‖ = r := by
  have : FiniteDimensional 𝕜 E := FiniteDimensional.of_finrank_pos ((Nat.zero_le _).trans_lt h)
  have hU := U.finrank_add_finrank_orthogonal
  have hV := V.finrank_add_finrank_orthogonal
  have hUV := Uᗮ.finrank_sup_add_finrank_inf_eq Vᗮ
  have hle := (Uᗮ ⊔ Vᗮ).finrank_le
  have hdim : 0 < finrank 𝕜 ↥(Uᗮ ⊓ Vᗮ) := by omega
  have : Nontrivial ↥(Uᗮ ⊓ Vᗮ) := Module.nontrivial_of_finrank_pos hdim
  let := NormedSpace.restrictScalars ℝ 𝕜 ↥(Uᗮ ⊓ Vᗮ)
  obtain ⟨x, hx⟩ := exists_norm_eq ↥(Uᗮ ⊓ Vᗮ) hr
  exact ⟨x, x.property, hx⟩

end Submodule
