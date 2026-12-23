/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A multiplicative pigeonhole principle for norms of images

Let `G` be a finite group, `a`, `b : G → R` functions to a commutative ring and `V : R` with
`V ^ |G| = ∏_{χ ∈ G} a(χ) b(χ)`. For a ring homomorphism `ι` into a normed field, every `ψ ∈ G`
factors as `ψ = φ χ` with `‖ι V‖ ≤ ‖ι (a(φ) b(χ))‖`: the products `a(ψ χ⁻¹) b(χ)` over `χ ∈ G`
multiply to `V ^ |G|`, so one of them is at least `‖ι V‖` in norm
(`TauCeti.exists_mul_eq_norm_map_le_norm_map_mul`). Applied to the embeddings of a number field
into `ℂ_ℓ`, it bounds a twisted value from below by an untwisted one.

`TauCeti.norm_map_mul_le_iff_le_div` moves a nonzero factor `ρ` across such a bound:
`‖ι (V ρ)‖ a ≤ ‖ι y‖ ↔ ‖ι V‖ a ≤ ‖ι (y / ρ)‖`.

## Attribution

Ported from `New.exists_mul_eq_norm_map_le_norm_map_mul` and `New.norm_map_mul_le_iff_le_div` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the ring is `ℂ`; here it is any commutative ring.
-/

public section

open Finset Fintype

namespace TauCeti

/-- **Multiplicative pigeonhole for norms.** Let `V ^ |G| = ∏_χ a(χ) b(χ)` over a finite group `G`,
and let `ι` be a ring homomorphism into a normed field. Then every `ψ` factors as `ψ = φ χ` with
`‖ι V‖ ≤ ‖ι (a(φ) b(χ))‖`. -/
theorem exists_mul_eq_norm_map_le_norm_map_mul {G R F : Type*} [Group G] [Fintype G] [CommRing R]
    [NormedField F] (ι : R →+* F) {a b : G → R} {V : R}
    (hV : V ^ Fintype.card G = ∏ χ : G, a χ * b χ) (ψ : G) :
    ∃ φ χ : G, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (a φ * b χ)‖ := by
  -- Take `χ` with `‖ι (a (ψ / χ) * b χ)‖` largest; `χ ↦ ψ / χ` permutes `G`, so the product of
  -- these sizes is `‖ι V‖ ^ card G`.
  obtain ⟨χ, -, h_max⟩ :=
    exists_max_image univ (fun χ ↦ ‖ι (a (ψ / χ) * b χ)‖) univ_nonempty
  refine ⟨ψ / χ, χ, div_mul_cancel .., le_of_pow_le_pow_left₀ (n := card G) card_ne_zero
    (norm_nonneg _) ?_⟩
  calc ‖ι V‖ ^ card G = ∏ χ, ‖ι (a (ψ / χ) * b χ)‖ := by
        simp [← norm_pow, ← map_pow, hV, ← (Equiv.divLeft ψ).prod_comp a, prod_mul_distrib]
    _ ≤ ∏ _, ‖ι (a (ψ / χ) * b χ)‖ := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h_max
    _ = ‖ι (a (ψ / χ) * b χ)‖ ^ card G := prod_const _

/-- For a ring homomorphism `ι : E →+* F` from a division ring into a normed division ring and
`ρ ≠ 0`, the bound `‖ι (V * ρ)‖ * a ≤ ‖ι y‖` is equivalent to `‖ι V‖ * a ≤ ‖ι (y / ρ)‖`. -/
theorem norm_map_mul_le_iff_le_div {E F : Type*} [DivisionRing E] [NormedDivisionRing F]
    (ι : E →+* F) {V y ρ : E} {a : ℝ} (hρ : ρ ≠ 0) :
    ‖ι (V * ρ)‖ * a ≤ ‖ι y‖ ↔ ‖ι V‖ * a ≤ ‖ι (y / ρ)‖ := by
  have h_pos : 0 < ‖ι ρ‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hρ)
  rw [map_mul, map_div₀, norm_mul, norm_div, le_div_iff₀ h_pos, mul_right_comm]

end TauCeti
