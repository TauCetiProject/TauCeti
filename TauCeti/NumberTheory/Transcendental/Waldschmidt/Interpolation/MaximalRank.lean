/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.ShiftedPolynomial
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.ZeroEstimate

/-!
# The interpolation matrix of the rank argument has maximal rank

This file proves the rank statement of the rank argument in Waldschmidt's proof of his lower
bound for linear forms in logarithms (W00 §9.2.3, Proposition 9.16; §9.3.2, Steps 1–2). Throughout,
`m = n + 1`, `b = (β₀, β₁, …, β_{m-1})` defines the grid points `s · y`
(`TauCeti.waldschmidtPoint`), and `c = (β₁, …, β_{m-1}, -1)` is the coefficient vector of the
normalized linear form.

Take the hypotheses of the rank argument: the `α_j` have multiplicative rank at least `m - 1`,
`T₁ > 0`, `S₀ + 1 ≥ 2 T₀`, the finite set `S ⊆ ℤᵐ` has `‖s‖∞ < T₀ / 4`,
`(S₀ + 1) #S > 2 (m + 1) T₀^m T₁`, and either `β₀ ≠ 0` or `(S - S)[2]` meets the line `K c`
only in `0`. Let `V` be a residual subspace of dimension `d` (`TauCeti.IsWaldschmidtResidual`: it
contains `c`, satisfies `(d + 1) #π_V(S) ≤ (m + 1) T₀^(m-d)`, and has the smallest dimension
among the subspaces containing `c` that satisfy this inequality). Then Waldschmidt's
interpolation matrix, with the rows
`z^τ exp(t (z₀ + λ₁ z₁ + ⋯))`, `τ` of total degree at most `T₀` and `|t| ≤ T₁`, and the columns
`∂^σ/∂z₀^σ` at `s · y`, `σ ≤ (m + 1) S₀` and `s ∈ ((S - S) ∩ V)[m + 1]`, has rank exactly
`L_d = (T₀ + d choose d) (2 T₁ + 1)`
(`TauCeti.rank_waldschmidtInterpolationMatrix_eq_of_isWaldschmidtResidual`).

The rank is at most `L_d` by `TauCeti.rank_waldschmidtInterpolationMatrix_le`. Conversely, by
`TauCeti.rank_waldschmidtInterpolationMatrix_eq_iff_curveJet` it suffices that every family
`(G_t)_{|t| ≤ T₁}` of polynomials of total degree at most `T₀` whose shifted polynomial
`F = ∑_t G_t(z) Y^(t + T₁)` vanishes to order `(m + 1) S₀ + 1` along `D = ∂/∂z₀ + Y ∂/∂Y` at the
points `(s · y, α^s)` vanishes on `W × 𝔾ₘ`, where `W = V · y + K e₀`. The polynomial `F` has
bidegree at most `(T₀, 2 T₁)` (`TauCeti.waldschmidtShiftedPolynomial_mem_multiWeightFiltration`),
so this is the zero estimate
`TauCeti.eval_eq_zero_of_forall_eval_iterate_waldschmidtDerivation_eq_zero`.

The field `K` is algebraically closed of characteristic zero, as in the zero estimate; in the
application it is `ℂ`, and the entries of the matrix are algebraic numbers.

## Main results

* `TauCeti.rank_waldschmidtInterpolationMatrix_eq_of_isWaldschmidtResidual`: under the hypotheses
  of the rank argument, the interpolation matrix on a residual subspace has rank `L_d`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §9.2.3, Proposition 9.16, and §9.3.2, Steps 1–2.
-/

public section

open Finset MvPolynomial Module
open scoped Pointwise

namespace TauCeti

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- **The rank of Waldschmidt's interpolation matrix** (W00 §9.2.3, Proposition 9.16). Let `K` be
algebraically closed of characteristic zero, `m = n + 1` and `b = (β₀, …, β_{m-1})`, and assume the
hypotheses of the rank argument: the `α_j` have multiplicative rank at least `m - 1`,
`S ⊆ ℤᵐ` has `‖s‖∞ < T₀ / 4`, `T₁ > 0`, `S₀ + 1 ≥ 2 T₀`, `(S₀ + 1) #S > (m + 1) T₀^m (2T₁)`, and
either `β₀ ≠ 0` or `(S - S)[2]` meets the line through `(β₁, …, β_{m-1}, -1)` only in `0`. Let `V`
be a residual subspace (`TauCeti.IsWaldschmidtResidual`), and let the finite set `C` of column
indices contain `((S - S) ∩ V)[m + 1]` and lie in `V`. Then the interpolation matrix with the
rows `z^τ exp(t (z₀ + λ₁ z₁ + ⋯))`, `τ` of total degree at most `T₀` and `|t| ≤ T₁`, and the
columns `∂^σ/∂z₀^σ` at the grid points `s · y`, `σ ≤ (m + 1) S₀` and `s ∈ C`, has rank
`L_d = (T₀ + d choose d) (2 T₁ + 1)`, where `d = dim V`. -/
theorem rank_waldschmidtInterpolationMatrix_eq_of_isWaldschmidtResidual (b : Fin (n + 1) → K)
    (α : Fin (n + 1) → Kˣ)
    (hα : n + 1 ≤ finrank ℤ (Submodule.span ℤ (Set.range fun j ↦ Additive.ofMul (α j))) + 1)
    {S : Set (Fin (n + 1) → ℤ)} {T₀ T₁ S₀ : ℕ} (hS : ∀ s ∈ S, ∀ i, 4 * |s i| < T₀)
    (hT₁ : 0 < T₁) (hS₀ : 2 * T₀ ≤ S₀ + 1)
    (hcard : (n + 2) * T₀ ^ (n + 1) * (2 * T₁) < (S₀ + 1) * S.ncard)
    (hb : b 0 ≠ 0 ∨ ∀ v ∈ 2 • (S - S),
      (fun i ↦ (v i : K)) ∈ K ∙ Fin.snoc (fun k : Fin n ↦ b k.succ) (-1) → v = 0)
    {V : Submodule K (Fin (n + 1) → K)}
    (hV : IsWaldschmidtResidual (Fin.snoc (fun k : Fin n ↦ b k.succ) (-1)) S T₀ V)
    {C : Finset (Fin (n + 1) → ℤ)}
    (hC : (n + 2) • ((S - S) ∩ {s | (fun i ↦ (s i : K)) ∈ V}) ⊆ C)
    (hCV : ∀ s ∈ C, (fun i ↦ (s i : K)) ∈ V) :
    (waldschmidtInterpolationMatrix (fun j ↦ (α j : K)) b
        (fun r : {τ : Fin (n + 1) →₀ ℕ // τ.degree ≤ T₀} × Icc (-(T₁ : ℤ)) T₁ ↦
          monomial r.1.val 1)
        (fun r ↦ r.2.val) (fun c : Fin ((n + 2) * S₀ + 1) × C ↦ Polynomial.X ^ c.1.val)
        (fun c ↦ c.2.val)).rank =
      (T₀ + finrank K V).choose (finrank K V) * (2 * T₁ + 1) := by
  have hq : ∀ t ∈ Icc (-(T₁ : ℤ)) T₁, 0 ≤ t + T₁ := fun t ht ↦ by
    have := (Finset.mem_Icc.1 ht).1
    lia
  have hcardT : #(Icc (-(T₁ : ℤ)) T₁) = 2 * T₁ + 1 := by
    rw [Int.card_Icc]
    lia
  rw [← hcardT, ← finrank_map_waldschmidtPointMap_sup b hV.mem]
  refine (rank_waldschmidtInterpolationMatrix_eq_iff_curveJet (fun j ↦ (α j : K)) b
    (fun j ↦ (α j).ne_zero) _ T₁ hq T₀ _ C
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) fun s hs ↦ ?_).2 ?_
  · rw [← waldschmidtPointMap_intCast]
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem (hCV s hs))
  intro G hG hjet w hw y _
  refine eval_eq_zero_of_forall_eval_iterate_waldschmidtDerivation_eq_zero b α hα hS hT₁ hS₀ hcard
    hb hV (waldschmidtShiftedPolynomial_mem_multiWeightFiltration _ _ hG fun t ht ↦ ?_)
    (fun s hs k hk ↦ ?_) (x := fun i ↦ i.elim y w) hw
  · have := (Finset.mem_Icc.1 ht).2
    lia
  · have h := (Derivation.curveJet_eq_zero_iff _ _ _ _).1 (hjet ⟨s, hC hs⟩) k (by lia)
    simpa [Units.coe_prod] using h

end TauCeti
