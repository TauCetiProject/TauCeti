/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Precision
import TauCeti.Analysis.Matrix.PosDef.Correlation

/-!
# Partial correlations of a Gaussian vector

Let `x` have the Gaussian law `N(μ, Q⁻¹)` on `ι → ℝ`, with positive definite precision `Q`, and
let `i ≠ j`. Given the other coordinates `x_{-ij}`, the residuals
`r_k = x_k - E(x_k ∣ x_{-ij})`, `k ∈ {i, j}`, have conditional covariance matrix the inverse of
the `2 × 2` principal block `[[Q_{ii}, Q_{ij}], [Q_{ji}, Q_{jj}]]` of `Q`. Hence the conditional
correlation of `x_i` and `x_j` given `x_{-ij}` is almost surely `-Q_{ij} / √(Q_{ii} Q_{jj})`.

The matrix step is `Matrix.PosDef.inv_apply_div_sqrt_eq_neg_apply_div_sqrt` in
`TauCeti.Analysis.Matrix.PosDef.Correlation`: on an index type covered by two distinct indices,
the correlation formed from `Q⁻¹` is the negative of the correlation formed from `Q`.

## Main results

* `TauCeti.Probability.condCorr_gaussianLaw_coord`: the partial correlation
  `Corr(x_i, x_j ∣ x_{-ij}) = -Q_{ij} / √(Q_{ii} Q_{jj})` (Rue–Held, Theorem 2.3, (2.7)).

The route follows `condCorr_gaussianLaw_coord` in `MSSS/Lattice/GaussianMarkov.lean` of
B. Braams, `lean-MSSS` <https://github.com/bjbraams/lean-MSSS>, with blocks indexed by finite
sets and the inverse of the pair block computed without a reindexing by `Fin 2`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.3, (2.7), p. 22, with proof on p. 24.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Partial correlations of a Gaussian vector** (Rue–Held, Theorem 2.3, (2.7)): for
`x ~ N(μ, Q⁻¹)` with `Q` positive definite and `i ≠ j`, form the residuals
`r_k = x_k - E(x_k ∣ x_{-ij})` given the other coordinates. The conditional correlation
`E(r_i r_j ∣ x_{-ij}) / √(E(r_i² ∣ x_{-ij}) E(r_j² ∣ x_{-ij}))` is almost surely
`-Q_{ij} / √(Q_{ii} Q_{jj})`. -/
theorem condCorr_gaussianLaw_coord (μ : ι → ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {i j : ι}
    (hij : i ≠ j) :
    let P := gaussianLaw μ Q⁻¹
    let m := MeasurableSpace.comap ((univ \ {i, j}).restrict (π := fun _ ↦ ℝ)) inferInstance
    let r : ι → (ι → ℝ) → ℝ := fun k x ↦ x k - P[fun y ↦ y k | m] x
    (fun x ↦ P[fun y ↦ r i y * r j y | m] x /
        √(P[fun y ↦ r i y ^ 2 | m] x * P[fun y ↦ r j y ^ 2 | m] x)) =ᵐ[P]
      fun _ ↦ -Q i j / √(Q i i * Q j j) := by
  intro P m r
  let A : Finset ι := {i, j}
  let a : A := ⟨i, by simp [A]⟩
  let b : A := ⟨j, by simp [A]⟩
  let G : A → (ι → ℝ) → ℝ := fun c x ↦ x c - precisionCondMean μ Q A ((univ \ A).restrict x) c
  have hr (c : A) : r c =ᵐ[P] G c := by
    filter_upwards [condExp_gaussianLaw_restrict (Q := Q) μ A c] with x hx
    -- `P`, `m` and `A` are the `let`-bound law, σ-algebra and block of `hx`.
    exact congrArg (fun t ↦ x c - t) hx
  have hmul (c d : A) : P[fun y ↦ r c y * r d y | m] =ᵐ[P]
      fun _ ↦ (Q.submatrix ((↑) : A → ι) ((↑) : A → ι))⁻¹ c d :=
    (condExp_congr_ae ((hr c).mul (hr d))).trans (condExp_mul_gaussianLaw_restrict μ hQ A c d)
  have hab : a ≠ b := fun h ↦ hij (congrArg Subtype.val h)
  have hcover : ∀ c : A, c = a ∨ c = b := fun c ↦ by
    rcases mem_insert.1 c.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (mem_singleton.1 h))
  have hcorr := (hQ.submatrix Subtype.val_injective).inv_apply_div_sqrt_eq_neg_apply_div_sqrt
    hab hcover
  simp only [Matrix.submatrix_apply] at hcorr
  -- Reindex from the pair block `A` back to `ι`: the coercions of `a` and `b` are `i` and `j`.
  have ha : (a : ι) = i := rfl
  have hb : (b : ι) = j := rfl
  filter_upwards [hmul a b, hmul a a, hmul b b] with x hxy hxx hyy
  simp only [← sq, ha, hb] at hxx hyy hxy hcorr
  rw [hxy, hxx, hyy]
  exact hcorr

end TauCeti.Probability
