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

Let `G` be a finite group, `a`, `b : G → R` functions to a commutative monoid and `V : R` with
`V ^ |G| = ∏_{χ ∈ G} a(χ) b(χ)`. For a monoid homomorphism `ι` into a normed division ring, every
`ψ ∈ G` factors as `ψ = φ χ` with `‖ι V‖ ≤ ‖ι (a(φ) b(χ))‖`: the products `a(ψ χ⁻¹) b(χ)` over
`χ ∈ G` multiply to `V ^ |G|`, so one of them is at least `‖ι V‖` in norm
(`TauCeti.exists_mul_eq_norm_map_le_norm_map_mul`). Applied to the embeddings of a number field
into `ℂ_ℓ`, it bounds a twisted value from below by an untwisted one.

## Attribution

Ported from `New.exists_mul_eq_norm_map_le_norm_map_mul` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the source is `ℂ`, `ι` a ring homomorphism and the
target a normed field; here they are any commutative monoid, any monoid homomorphism and any normed
division ring.
-/

public section

open Finset Fintype

namespace TauCeti

/-- **Multiplicative pigeonhole for norms.** Let `V ^ |G| = ∏_χ a(χ) b(χ)` over a finite group `G`,
and let `ι` be a monoid homomorphism into a normed division ring. Then every `ψ` factors as
`ψ = φ χ` with `‖ι V‖ ≤ ‖ι (a(φ) b(χ))‖`. -/
theorem exists_mul_eq_norm_map_le_norm_map_mul {G R F : Type*} [Group G] [Fintype G]
    [CommMonoid R] [NormedDivisionRing F] {H : Type*} [FunLike H R F] [MonoidHomClass H R F]
    (ι : H) {a b : G → R} {V : R}
    (hV : V ^ Fintype.card G = ∏ χ : G, a χ * b χ) (ψ : G) :
    ∃ φ χ : G, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (a φ * b χ)‖ := by
  -- Take `χ` with `‖ι (a (ψ / χ) * b χ)‖` largest; `χ ↦ ψ / χ` permutes `G`, so the product of
  -- these sizes is `‖ι V‖ ^ card G`.
  obtain ⟨χ, -, h_max⟩ :=
    exists_max_image univ (fun χ ↦ ‖ι (a (ψ / χ) * b χ)‖) univ_nonempty
  refine ⟨ψ / χ, χ, div_mul_cancel .., le_of_pow_le_pow_left₀ (n := card G) card_ne_zero
    (norm_nonneg _) ?_⟩
  -- The norm of `ι`, a monoid homomorphism from the commutative `R` to `ℝ`, takes products to
  -- products.
  let N : R →* ℝ := (normHom : F →*₀ ℝ).toMonoidHom.comp (ι : R →* F)
  have hN (x : R) : ‖ι x‖ = N x := rfl
  calc ‖ι V‖ ^ card G = ∏ χ, ‖ι (a (ψ / χ) * b χ)‖ := by
        simp only [hN, ← map_pow, ← map_prod, hV]
        congr 1
        simp [← (Equiv.divLeft ψ).prod_comp a, prod_mul_distrib]
    _ ≤ ∏ _, ‖ι (a (ψ / χ) * b χ)‖ := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h_max
    _ = ‖ι (a (ψ / χ) * b χ)‖ ^ card G := prod_const _

end TauCeti
