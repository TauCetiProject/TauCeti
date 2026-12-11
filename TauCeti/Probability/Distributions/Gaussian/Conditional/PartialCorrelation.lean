/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Precision

/-!
# Partial correlations of a Gaussian vector

Let `x` have the Gaussian law `N(μ, Q⁻¹)` on `ι → ℝ`, with positive definite precision `Q`, and
let `i ≠ j`. Given the other coordinates `x_{-ij}`, the residuals
`r_k = x_k - E(x_k ∣ x_{-ij})`, `k ∈ {i, j}`, have conditional covariance matrix the inverse of
the `2 × 2` principal block `[[Q_{ii}, Q_{ij}], [Q_{ji}, Q_{jj}]]` of `Q`. Hence the conditional
correlation of `x_i` and `x_j` given `x_{-ij}` is almost surely `-Q_{ij} / √(Q_{ii} Q_{jj})`.

The matrix step holds for every positive definite real matrix on an index type covered by two
distinct indices `a, b`: the correlation formed from `Q⁻¹` is the negative of the correlation
formed from `Q`.

## Main results

* `Matrix.PosDef.inv_apply_div_sqrt_eq_neg_apply_div_sqrt`: for a positive definite real matrix
  on an index type covered by `a ≠ b`,
  `Q⁻¹_{ab} / √(Q⁻¹_{aa} Q⁻¹_{bb}) = -Q_{ab} / √(Q_{aa} Q_{bb})`.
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

namespace Matrix.PosDef

/-- **The correlations of a positive definite matrix and of its inverse, in dimension two.** Let
`Q` be a positive definite real matrix on an index type covered by two distinct indices `a` and
`b`. Then `Q⁻¹_{ab} / √(Q⁻¹_{aa} Q⁻¹_{bb}) = -Q_{ab} / √(Q_{aa} Q_{bb})`: inverting a `2 × 2`
positive definite matrix changes the sign of its correlation coefficient. -/
theorem inv_apply_div_sqrt_eq_neg_apply_div_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {a b : n} (hab : a ≠ b) (hn : ∀ k, k = a ∨ k = b) :
    Q⁻¹ a b / √(Q⁻¹ a a * Q⁻¹ b b) = -Q a b / √(Q a a * Q b b) := by
  have hentry : ∀ i j, Q i a * Q⁻¹ a j + Q i b * Q⁻¹ b j = (1 : Matrix n n ℝ) i j := by
    intro i j
    rw [← mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ.isUnit), Matrix.mul_apply,
      Finset.sum_eq_add a b hab (fun k _ hk ↦ ((hn k).elim hk.1 hk.2).elim) (by simp) (by simp)]
  have h1 := hentry a a
  have h2 := hentry a b
  have h4 := hentry b b
  rw [one_apply_eq] at h1 h4
  rw [one_apply_ne hab] at h2
  have hQs : Q b a = Q a b := by simpa using hQ.isHermitian.apply a b
  have hSs : Q⁻¹ b a = Q⁻¹ a b := by simpa using hQ.inv.isHermitian.apply a b
  have ha : 0 < Q a a := hQ.diag_pos
  set c := Q⁻¹ b b / Q a a with hc_def
  have hc : 0 < c := div_pos hQ.inv.diag_pos ha
  have hbb : Q⁻¹ b b = c * Q a a := by rw [hc_def, div_mul_cancel₀ _ ha.ne']
  have hSab : Q⁻¹ a b = -Q a b * c := by
    rw [hbb] at h2
    exact mul_left_cancel₀ ha.ne' (by linear_combination h2)
  have hSaa : Q⁻¹ a a = Q b b * c := by
    rw [hSs, hSab] at h1
    rw [hQs, hSab, hbb] at h4
    exact mul_left_cancel₀ ha.ne' (by linear_combination h1 - h4)
  rw [hSab, hSaa, hbb, show Q b b * c * (c * Q a a) = c ^ 2 * (Q a a * Q b b) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_comm c, mul_div_mul_right _ _ hc.ne']

end Matrix.PosDef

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
  filter_upwards [hmul a b, hmul a a, hmul b b] with x hxy hxx hyy
  simp only [← sq] at hxx hyy
  rw [hxy, hxx, hyy]
  exact hcorr

end TauCeti.Probability
