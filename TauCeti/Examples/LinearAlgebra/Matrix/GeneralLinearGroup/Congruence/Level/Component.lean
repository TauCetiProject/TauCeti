/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component

/-!
# Two components of `Γ₀` over `ℤ` are different subgroups of `GL₂(ℚ)`

Over `A = ℤ` with fraction field `ℚ` and unit level, the upper unipotent matrix
`(1, 1/2; 0, 1)` (Mathlib's `Matrix.GeneralLinearGroup.upperRightHom (1 / 2)`) lies in the
component group `Γ₀(ℤ, 2ℤ)`, whose upper-right entries range over `(2ℤ)⁻¹ = ½ℤ`, but not in the
principal component `Γ₀(ℤ, ℤ)`, whose upper-right entries are integers. So the component groups
of different fractional ideals are in general different subgroups of `GL₂(K)`, although they are
conjugate when the ideals differ by a principal factor
(`TauCeti.Gamma0Component.map_conj_diagGL`).
-/

public section

namespace TauCeti

open FractionalIdeal Matrix.GeneralLinearGroup
open scoped nonZeroDivisors

/-- `(1, 1/2; 0, 1)` lies in the component group `Γ₀(ℤ, 2ℤ)` of unit level. -/
example :
    upperRightHom (1 / 2 : ℚ) ∈ Gamma0Component (⊤ : Ideal ℤ) (spanSingleton ℤ⁰ (2 : ℚ)) := by
  refine Gamma0Component.mem_iff.mpr
    ⟨by simp, by simp, ?_, by simp, 1, by simp [Matrix.det_fin_two]⟩
  rw [spanSingleton_inv, mem_spanSingleton]
  exact ⟨1, by norm_num⟩

/-- `(1, 1/2; 0, 1)` does not lie in the principal component group `Γ₀(ℤ, ℤ)` of unit level:
its upper-right entry is not an integer. -/
example :
    upperRightHom (1 / 2 : ℚ) ∉ Gamma0Component (⊤ : Ideal ℤ) (1 : FractionalIdeal ℤ⁰ ℚ) := by
  rw [Gamma0Component.mem_iff]
  rintro ⟨-, -, h, -⟩
  rw [inv_eq, FractionalIdeal.div_one, mem_one_iff] at h
  obtain ⟨n, hn⟩ := h
  -- The upper-right entry of `upperRightHom (1 / 2)` is `1 / 2`.
  have hn : (n : ℚ) = 1 / 2 := by simpa using hn
  have h2 : (n : ℚ) * 2 = 1 := by
    rw [hn]
    norm_num
  norm_cast at h2
  omega

end TauCeti
