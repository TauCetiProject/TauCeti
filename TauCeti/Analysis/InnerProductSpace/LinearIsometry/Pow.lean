/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Inner products of powers of a linear isometry

For a linear isometry `U` of an inner product space, the inner product `⟪Uᵐ f, Uⁿ g⟫` only
depends on `n - m` (`LinearIsometry.inner_pow_apply_pow_apply`,
`LinearIsometry.inner_pow_apply_pow_apply_eq_toNat`).
-/

public section

open scoped InnerProductSpace

namespace LinearIsometry

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For a linear isometry `U`, the inner product `⟪Uᵐ f, Uⁿ g⟫` only depends on the difference
of the exponents: it equals `⟪U^(m - n) f, U^(n - m) g⟫`, with truncated subtraction, so that one
of the two powers is the identity. -/
theorem inner_pow_apply_pow_apply (U : E →ₗᵢ[𝕜] E) (f g : E) (m n : ℕ) :
    ⟪(U ^ m) f, (U ^ n) g⟫_𝕜 = ⟪(U ^ (m - n)) f, (U ^ (n - m)) g⟫_𝕜 := by
  rcases le_total m n with h | h <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h <;>
    simp [pow_add, inner_map_map]

/-- For a linear isometry `U`, the inner product `⟪Uᵐ f, Uⁿ g⟫` written in terms of the integer
difference `n - m` of the exponents: it equals `⟪U^(m - n) f, U^(n - m) g⟫`, where the two powers
are the positive and negative parts of `n - m`. -/
theorem inner_pow_apply_pow_apply_eq_toNat (U : E →ₗᵢ[𝕜] E) (f g : E) (m n : ℕ) :
    ⟪(U ^ m) f, (U ^ n) g⟫_𝕜 =
      ⟪(U ^ (-((n : ℤ) - m)).toNat) f, (U ^ ((n : ℤ) - m).toNat) g⟫_𝕜 := by
  have hmn : (-((n : ℤ) - m)).toNat = m - n := by omega
  have hnm : ((n : ℤ) - m).toNat = n - m := by omega
  rw [hmn, hnm, inner_pow_apply_pow_apply]

end LinearIsometry
