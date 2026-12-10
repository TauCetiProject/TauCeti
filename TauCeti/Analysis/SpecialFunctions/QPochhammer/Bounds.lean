/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import Mathlib.Analysis.Normed.Field.Instances

/-!
# Lower bounds for norms of finite q-products

Real q-Pochhammer products with parameters in `[0, 1]` give lower bounds for the norms of
q-Pochhammer products in a normed field. For radii less than one, the positive real products
control reciprocal finite products on a closed disc. These comparisons provide summable
majorants for analytic q-series without estimating each denominator anew.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NormedField 𝕜]

/-- A real finite product bounds the norm of a finite q-product from below when its
parameter and base bound the norms of the corresponding parameters. -/
theorem qPochhammer_le_norm_of_norm_le {x q : 𝕜} {a r : ℝ}
    (hx : ‖x‖ ≤ a) (ha : a ≤ 1) (hq : ‖q‖ ≤ r) (hr : r ≤ 1) (n : ℕ) :
    qPochhammer a r n ≤ ‖qPochhammer x q n‖ := by
  have ha₀ : 0 ≤ a := (norm_nonneg x).trans hx
  have hr₀ : 0 ≤ r := (norm_nonneg q).trans hq
  simp only [qPochhammer_def, norm_prod]
  apply Finset.prod_le_prod₀
  · intro i _
    exact sub_nonneg.mpr ((mul_le_of_le_one_right ha₀ (pow_le_one₀ hr₀ hr)).trans ha)
  · intro i _
    calc
      1 - a * r ^ i ≤ 1 - ‖x * q ^ i‖ := by
        rw [norm_mul, norm_pow]
        gcongr
      _ ≤ ‖1 - x * q ^ i‖ := by simpa using norm_sub_norm_le (1 : 𝕜) (x * q ^ i)

end TauCeti
