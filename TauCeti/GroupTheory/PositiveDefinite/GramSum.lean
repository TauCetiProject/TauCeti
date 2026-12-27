/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.GroupTheory.PositiveDefinite.Basic

/-!
# Gram sums over a finite group

A function `Θ` on a group `G` has *positive type* if `Θ (a⁻¹ * b) = ⟪u a, u b⟫` for vectors `u a`
of an inner product space. Pairings of this shape, depending only on `a⁻¹ * b`, have Gram sums
that collapse: if `⟪v a, w b⟫ = f (a⁻¹ * b)` for all `a, b` in a finite group `G`, then
`⟪∑ a, v a, ∑ b, w b⟫ = #G · ∑ s, f s`, since `b ↦ a⁻¹ * b` is a bijection of `G` for each `a`.

Such a `Θ` is positive definite in the sense of `TauCeti.GroupTheory.PositiveDefinite.Basic`,
whose kernel `(a, b) ↦ Θ (a⁻¹ * b)` is the Gram matrix of the vectors `u a`; this file works with
the vectors directly.

## Main results

* `TauCeti.inner_sum_sum_eq_card_mul_sum`: `⟪∑ a, v a, ∑ b, w b⟫ = #G ∑ s, f s` when
  `⟪v a, w b⟫ = f (a⁻¹ * b)`.
* `TauCeti.norm_sq_sum_tmul_eq_card_mul_sum`: for `Θ` of positive type, an orthonormal family `c`
  and indices `y` with `y a = y b ↔ P (a⁻¹ * b)`, `‖∑ a, c (y a) ⊗ u a‖² = #G ∑_{P s} Θ s`.
* `TauCeti.norm_apply_le_re_apply_one_of_inner_eq`: `‖φ s‖ ≤ re (φ 1)` for `φ` of positive type.
* `TauCeti.le_apply_one_of_inner_eq`: a real function of positive type is largest at `1`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/New/Spanning/SecondMoment/PositiveType.lean`,
declarations `New.inner_sum_sum_eq_card_mul` and `New.norm_sq_sum_tmul_eq_card_mul_sum`. Here both
results are stated over any `RCLike` field, and the tensor-norm identity is stated for any index
family `y` whose fibres are the cosets of `P`, rather than for the orbit map of a matrix
representation.

`TauCeti.le_apply_one_of_inner_eq` is adapted from `New.le_apply_one_of_inner_eq` in
`src/New/Spanning/Unfolding/SquareExpansion.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There the
inner product space is complex and the function is real; here it is derived from the bound
`TauCeti.norm_apply_le_re_apply_one_of_inner_eq` for the norm of a function with values in any
`RCLike` field, itself a case of `Matrix.PosSemidef.norm_apply_le_re_apply_one`.
-/

public section

open Finset

open scoped InnerProductSpace TensorProduct

namespace TauCeti

variable {G : Type*} [Group G] [Fintype G]

/-- **Gram sums over a group.** If `⟪v a, w b⟫ = f (a⁻¹ * b)` for all `a, b` in a finite group
`G`, then `⟪∑ a, v a, ∑ b, w b⟫ = #G · ∑ s, f s`. -/
theorem inner_sum_sum_eq_card_mul_sum {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {v w : G → E} (f : G → 𝕜) (h : ∀ a b, ⟪v a, w b⟫_𝕜 = f (a⁻¹ * b)) :
    ⟪∑ a, v a, ∑ b, w b⟫_𝕜 = Fintype.card G * ∑ s, f s := by
  -- For each `a` the map `b ↦ a⁻¹ * b` is a bijection of `G`.
  have h_row (a : G) : ⟪v a, ∑ b, w b⟫_𝕜 = ∑ s, f s := by
    simpa [inner_sum, h] using (Group.mulLeft_bijective a⁻¹).sum_comp f
  simp [sum_inner, h_row]

/-- **Squared norms of tensor sums against a function of positive type.** Let `Θ` have positive
type, `Θ (a⁻¹ * b) = ⟪u a, u b⟫`, let `c` be an orthonormal family and `y : G → X` a family of
indices with `y a = y b` exactly when `P (a⁻¹ * b)`. Then the squared norm of
`∑ a, c (y a) ⊗ u a` is `#G` times the `Θ`-mass of `P`. -/
theorem norm_sq_sum_tmul_eq_card_mul_sum {𝕜 X E H : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {c : X → E}
    (hc : Orthonormal 𝕜 c) (y : G → X) (P : G → Prop) [DecidablePred P]
    (hy : ∀ a b, y a = y b ↔ P (a⁻¹ * b)) {Θ : G → ℝ} {u : G → H}
    (hu : ∀ a b, ⟪u a, u b⟫_𝕜 = Θ (a⁻¹ * b)) :
    ‖∑ a, c (y a) ⊗ₜ[𝕜] u a‖ ^ 2 = Fintype.card G * ∑ s with P s, Θ s := by
  classical
  have h_inner (a b : G) : ⟪c (y a) ⊗ₜ[𝕜] u a, c (y b) ⊗ₜ[𝕜] u b⟫_𝕜 =
      ((if P (a⁻¹ * b) then Θ (a⁻¹ * b) else 0 : ℝ) : 𝕜) := by
    rw [TensorProduct.inner_tmul, orthonormal_iff_ite.1 hc, hu]
    by_cases h : P (a⁻¹ * b)
    · simp [(hy a b).2 h, h]
    · simp [mt (hy a b).1 h, h]
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), inner_sum_sum_eq_card_mul_sum
    (fun s ↦ ((if P s then Θ s else 0 : ℝ) : 𝕜)) h_inner, sum_filter]
  rw [← RCLike.ofReal_sum, ← RCLike.ofReal_natCast, ← RCLike.ofReal_mul, RCLike.ofReal_re]

omit [Fintype G] in
/-- **Functions of positive type are bounded by their value at `1`.** If `φ (a⁻¹ * b) = ⟪u a, u b⟫`
for vectors `u a` of an inner product space, then `‖φ s‖ ≤ re (φ 1)` for all `s`. -/
theorem norm_apply_le_re_apply_one_of_inner_eq {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {φ : G → 𝕜} {u : G → V}
    (h : ∀ a b, ⟪u a, u b⟫_𝕜 = φ (a⁻¹ * b)) (s : G) : ‖φ s‖ ≤ RCLike.re (φ 1) := by
  -- The kernel `φ (a⁻¹ * b)` is the Gram matrix of `u`.
  open scoped ComplexOrder in
  exact (show (Matrix.of fun a b : G ↦ φ (a⁻¹ * b)).PosSemidef by
    convert Matrix.posSemidef_gram 𝕜 u using 1
    ext a b
    simp [Matrix.gram, h]).norm_apply_le_re_apply_one s

omit [Fintype G] in
/-- **Real functions of positive type are largest at `1`.** If `β (a⁻¹ * b) = ⟪u a, u b⟫` for
vectors `u a` of an inner product space, then `β s ≤ β 1` for all `s`. -/
theorem le_apply_one_of_inner_eq {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] {β : G → ℝ} {u : G → V}
    (h : ∀ a b, ⟪u a, u b⟫_𝕜 = β (a⁻¹ * b)) (s : G) : β s ≤ β 1 := by
  have h_bound := norm_apply_le_re_apply_one_of_inner_eq (φ := fun s ↦ (β s : 𝕜)) h s
  rw [RCLike.norm_ofReal, RCLike.ofReal_re] at h_bound
  exact (le_abs_self _).trans h_bound

end TauCeti
