/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.Combinatorics.Expanders.RotationMap.Family
public import TauCeti.InformationTheory.Coding.Tanner
import TauCeti.Combinatorics.Expanders.Bipartite.DoubleCover
import TauCeti.InformationTheory.Coding.Tanner.Distance

/-!
# Tanner codes on the zig-zag family

Fix an involutive rotation map `H` on `W` with ports `Q`, spectral parameter at most `1/4`
and a bijection from pairs of elements of `Q × Q` to `W`. The double covers of the graphs
in `TauCeti.zigZagFamily` have degree `D = |Q|²` and `N = |W|^(n+1)` vertices on each side
at step `n`. The same inner code on `Q × Q` thus gives a Tanner code of length `D N` at
every step.

`TauCeti.tannerCode_zigZagFamily` gives simultaneous dimension and weight bounds for these
codes. For positive lengths the rate bound is `2 k₀ / D - 1` and the relative weight bound
is `δ₀ (δ₀ - 1/2)` when the inner code has dimension `k₀` and relative weight bound `δ₀ ≥ 0`.
These bounds are independent of `n`. The result is conditional on the given base graph.

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product,
  and new constant-degree expanders*, Theorem 1.4 (p. 161), for the family construction.
* S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*,
  Proposition 9.2 (p. 509), for the constants `1/4` and `1/2`. The family in
  `TauCeti.zigZagFamily_spec` starts at index zero with their first graph.
* Daniel A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025,
  §29.2 (p. 238) and Theorem 29.4.1 (pp. 239–240). We apply the weight estimate from
  the proof with `ε = 1/2`, without requiring `ε ≤ δ₀ / 2`.
-/

public section

namespace TauCeti

/-- **Tanner codes on the zig-zag family.** For an involutive base map with `λ(H) ≤ 1/4`
and an inner code of dimension `k₀` and nonzero weights at least `δ₀ D` with `δ₀ ≥ 0`,
the Tanner code of each double cover has dimension at least `2 k₀ N - D N` and nonzero
weights at least `δ₀ (δ₀ - 1/2) D N`, where `D = |Q|²` and `N = |W|^(n+1)`. -/
theorem tannerCode_zigZagFamily {W Q : Type*} [Fintype W] [DecidableEq W] [Fintype Q]
    {H : W × Q → W × Q} (hH : Function.Involutive H) (e : (Fin 2 → Q × Q) ≃ W)
    (hHquarter : secondEigenvalue H ≤ 1 / 4) {F : Type*} [DivisionRing F] [DecidableEq F]
    {C₀ : LinearCode F (Q × Q)} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hC₀ : ∀ c ∈ C₀, c ≠ 0 → δ₀ * Fintype.card (Q × Q) ≤ hammingNorm c) (n : ℕ) :
    2 * Module.finrank F C₀ * Fintype.card W ^ (n + 1) ≤
        Module.finrank F (tannerCode (zigZagFamily H e n) C₀) +
          Fintype.card (Q × Q) * Fintype.card W ^ (n + 1) ∧
      ∀ x ∈ tannerCode (zigZagFamily H e n) C₀, x ≠ 0 →
        δ₀ * (δ₀ - 1 / 2) * Fintype.card (Q × Q) * Fintype.card W ^ (n + 1) ≤ hammingNorm x := by
  obtain ⟨hG, hN, _, _, hhalf⟩ := zigZagFamily_spec H hH e hHquarter n
  simp only [← Nat.cast_pow, ← hN]
  refine ⟨two_mul_finrank_mul_card_le_finrank_tannerCode_add_card_mul_card hG.injective C₀,
    fun x hx hx0 ↦ mul_le_hammingNorm_of_mem_tannerCode hG.bijective hδ₀ hC₀ ?_ hx hx0⟩
  rw [secondSingularValue_eq_card_mul_secondEigenvalue _ hG, mul_comm]
  gcongr

end TauCeti
