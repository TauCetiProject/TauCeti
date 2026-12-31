/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.SchneiderLang.Criterion

/-!
# The homogeneous corollaries of the Schneider–Lang criterion

The criterion of Schneider and Lang for `ℂ^d₀ × (ℂˣ)^d₁`
(`TauCeti.SchneiderLang.exists_transcendental_of_span_eq_top`) has two special cases in which no
coordinate of the `yⱼ` remains in the conclusion, so that only the values `exp (xᵢ · yⱼ)` with
`x · y = ∑_v x_v y_v` are left (Waldschmidt, Corollaries 4.3 and 4.4).

* For `d₀ = 0`: if `x₁, …, x_d ∈ ℂⁿ` have algebraic coordinates and are linearly independent over
  `ℚ` with `n < d`, and the `yⱼ` span `ℂⁿ` over `ℂ`, then some `exp (xᵢ · yⱼ)` is transcendental.
* For `d₀ = 1`: if instead only `0 < n ≤ d`, but the first coordinate of every `yⱼ` is
  algebraic, then the same conclusion holds.

Applied to the conjugates of a basis of a number field, they are the input of Bertrand and
Masser's proof of Baker's theorem (Waldschmidt, Theorem 4.5). The second, with `n = d = 1`,
contains Hermite–Lindemann, and the first, with `n = 1` and `d = 2`, Gelfond–Schneider.

## Main results

* `TauCeti.SchneiderLang.exists_transcendental_exp_of_span_eq_top`: the case `d₀ = 0`
  (Waldschmidt, Corollary 4.3, for `ℚ`-linearly independent `xᵢ`).
* `TauCeti.SchneiderLang.exists_transcendental_exp_of_isAlgebraic_coord`: the case `d₀ = 1`
  (Waldschmidt, Corollary 4.4).

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, Corollaries 4.3 and 4.4, p. 118.
-/

public section

namespace TauCeti.SchneiderLang

variable {n : ℕ} {ι κ : Type*} [Fintype ι]

/-- **The Schneider–Lang criterion for `d₀ = 0`** (Waldschmidt, Corollary 4.3, for `ℚ`-linearly
independent `xᵢ`). If `xᵢ ∈ ℂⁿ` (`i : ι`) have algebraic coordinates and are linearly independent
over `ℚ`, with `n < card ι`, and the `yⱼ ∈ ℂⁿ` (`j : κ`) span `ℂⁿ` over `ℂ`, then some
`exp (xᵢ · yⱼ)` is transcendental. -/
theorem exists_transcendental_exp_of_span_eq_top (hn : n < Fintype.card ι) (x : ι → Fin n → ℂ)
    (hx : ∀ i v, IsAlgebraic ℚ (x i v)) (hxli : LinearIndependent ℚ x) (y : κ → Fin n → ℂ)
    (hy : Submodule.span ℂ (Set.range y) = ⊤) :
    ∃ (i : ι) (j : κ), Transcendental ℚ (Complex.exp (∑ v, x i v * y j v)) :=
  (exists_transcendental_of_span_eq_top (d₀ := 0) n.zero_le (by rwa [zero_add]) x hx hxli y
    hy).resolve_left fun ⟨h, _⟩ ↦ h.elim0

/-- **The Schneider–Lang criterion for `d₀ = 1`** (Waldschmidt, Corollary 4.4). If `xᵢ ∈ ℂⁿ`
(`i : ι`) have algebraic coordinates and are linearly independent over `ℚ`, with
`0 < n ≤ card ι`, and the `yⱼ ∈ ℂⁿ` (`j : κ`) span `ℂⁿ` over `ℂ` and have algebraic first
coordinates, then some `exp (xᵢ · yⱼ)` is transcendental. -/
theorem exists_transcendental_exp_of_isAlgebraic_coord [NeZero n] (hn : n ≤ Fintype.card ι)
    (x : ι → Fin n → ℂ) (hx : ∀ i v, IsAlgebraic ℚ (x i v)) (hxli : LinearIndependent ℚ x)
    (y : κ → Fin n → ℂ) (hy : Submodule.span ℂ (Set.range y) = ⊤)
    (hy₀ : ∀ j, IsAlgebraic ℚ (y j 0)) :
    ∃ (i : ι) (j : κ), Transcendental ℚ (Complex.exp (∑ v, x i v * y j v)) :=
  (exists_transcendental_of_span_eq_top (d₀ := 1) NeZero.one_le (by omega) x hx hxli y
    hy).resolve_left fun ⟨h, j, hj⟩ ↦ hj <| by
      rw [show Fin.castLE NeZero.one_le h = 0 from Fin.ext (by simp [Fin.fin_one_eq_zero h])]
      exact hy₀ j

end TauCeti.SchneiderLang
