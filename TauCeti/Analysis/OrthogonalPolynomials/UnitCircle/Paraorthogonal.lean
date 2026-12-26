/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.ChristoffelDarboux
import Mathlib.LinearAlgebra.Lagrange

/-!
# Paraorthogonal polynomials on the unit circle

Let `μ` be a measure on the unit circle with monic orthogonal polynomials `Φₙ = monicOP μ n` and
reversed polynomials `Φₙ* = reversedPoly n Φₙ`. The zeros of `Φₙ` lie in the open unit disc, so
they are not nodes of a quadrature rule on the circle. The paraorthogonal polynomials
`paraOP μ β n = z Φₙ - conj β Φₙ*` replace the Verblunsky coefficient `αₙ` in Szegő's recursion by
an arbitrary `β`. They are orthogonal to `z, z², ..., zⁿ`, though in general not to `1`.

For `|β| = 1` and a nontrivial measure, `paraOP μ β n` has `n + 1` distinct zeros, all on the unit
circle, and they are the nodes of a quadrature rule with positive weights that is exact for `zᵏ`,
`|k| ≤ n`. This is the analogue on the circle of Gauss quadrature. The weight of a zero `ζ` is the
value `μ.christoffel n ζ` of the Christoffel function.

The zeros are read off from the Christoffel-Darboux kernel `K(z, ζ)` of degree `n`: if `ζ` is a zero
of `paraOP μ β n`, then `(1 - conj ζ z) K(z, ζ)` is a constant multiple of `paraOP μ β n`, while
`K(ζ, ζ) > 0`. In particular the kernel at one zero vanishes at all the others, and the reproducing
property gives the quadrature rule.

## Main definitions

* `TauCeti.paraOP μ β n`: the paraorthogonal polynomial `z Φₙ - conj β Φₙ*` of degree `n + 1`.

## Main statements

* `TauCeti.polyInner_X_pow_paraOP_eq_zero`: `paraOP μ β n` is orthogonal to `z, z², ..., zⁿ`.
* `TauCeti.norm_eq_one_of_isRoot_paraOP`, `TauCeti.nodup_roots_paraOP` and
  `TauCeti.card_roots_paraOP`: for `|β| = 1` the zeros lie on the unit circle and are simple, and
  there are `n + 1` of them.
* `TauCeti.polyInner_eq_sum_roots_paraOP`: the quadrature rule for the inner product of two
  polynomials of degree at most `n`.
* `TauCeti.circleMoment_eq_sum_roots_paraOP`: the quadrature rule for `zᵏ`, `|k| ≤ n`.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), §5 of the preprint
  arXiv:math/0502485v1, remark after Theorem 5.3 (zeros on the circle; the polynomial is written
  there with `β` in place of `conj β`).
* W. B. Jones, O. Njåstad, W. J. Thron, *Moment theory, orthogonal polynomials, quadrature, and
  continued fractions associated with the unit circle*, Bull. London Math. Soc. 21 (1989), 113-152
  (paraorthogonal polynomials and the quadrature rule at their zeros).
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate Finset

namespace TauCeti

variable {μ : Measure Circle} {β : ℂ} {n : ℕ}

/-- The paraorthogonal polynomial `z Φₙ - conj β Φₙ*` of degree `n + 1`, with `Φₙ = monicOP μ n`
and `Φₙ* = reversedPoly n Φₙ`. -/
def paraOP (μ : Measure Circle) (β : ℂ) (n : ℕ) : ℂ[X] :=
  X * monicOP μ n - C (conj β) * reversedPoly n (monicOP μ n)

theorem paraOP_def (μ : Measure Circle) (β : ℂ) (n : ℕ) :
    paraOP μ β n = X * monicOP μ n - C (conj β) * reversedPoly n (monicOP μ n) := (rfl)

@[simp]
theorem paraOP_zero (μ : Measure Circle) (β : ℂ) : paraOP μ β 0 = X - C (conj β) := by
  simp [paraOP_def]

/-- For the parameter `αₙ`, the paraorthogonal polynomial is the next orthogonal polynomial. -/
@[simp]
theorem paraOP_verblunsky (hμ : IsNontrivial μ) (n : ℕ) :
    paraOP μ (verblunsky μ n) n = monicOP μ (n + 1) := by
  rw [paraOP_def, monicOP_succ hμ]

/-- The constant coefficient of `paraOP μ β n` is `-conj β`. -/
@[simp]
theorem coeff_zero_paraOP (μ : Measure Circle) (β : ℂ) (n : ℕ) :
    (paraOP μ β n).coeff 0 = -conj β := by
  simp [paraOP_def]

private theorem degree_C_mul_reversedPoly_monicOP_lt (μ : Measure Circle) (c : ℂ) (n : ℕ) :
    (C c * reversedPoly n (monicOP μ n)).degree < (X * monicOP μ n).degree := by
  rw [X_mul, degree_mul_X, degree_monicOP]
  exact (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
    (natDegree_reversedPoly_le (natDegree_monicOP μ n).le))).trans_lt
      (by exact_mod_cast n.lt_succ_self)

@[simp]
theorem paraOP_monic (μ : Measure Circle) (β : ℂ) (n : ℕ) : (paraOP μ β n).Monic :=
  (monic_X.mul (monicOP_monic μ n)).sub_of_left (degree_C_mul_reversedPoly_monicOP_lt μ _ n)

@[simp]
theorem natDegree_paraOP (μ : Measure Circle) (β : ℂ) (n : ℕ) :
    (paraOP μ β n).natDegree = n + 1 := by
  rw [paraOP_def, natDegree_eq_of_degree_eq
    (degree_sub_eq_left_of_degree_lt (degree_C_mul_reversedPoly_monicOP_lt μ _ n)),
    natDegree_X_mul (monicOP_monic μ n).ne_zero, natDegree_monicOP]

@[simp]
theorem degree_paraOP (μ : Measure Circle) (β : ℂ) (n : ℕ) :
    (paraOP μ β n).degree = (n + 1 : ℕ) := by
  rw [degree_eq_natDegree (paraOP_monic μ β n).ne_zero, natDegree_paraOP]

/-- Counted with multiplicity, `paraOP μ β n` has `n + 1` zeros. -/
theorem card_roots_paraOP (μ : Measure Circle) (β : ℂ) (n : ℕ) :
    Multiset.card (paraOP μ β n).roots = n + 1 := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_paraOP]

/-- **Paraorthogonality.** The polynomial `paraOP μ β n` is orthogonal to `z, z², ..., zⁿ`. -/
theorem polyInner_X_pow_paraOP_eq_zero [IsFiniteMeasure μ] {k : ℕ} (hk₀ : 0 < k) (hkn : k ≤ n) :
    polyInner μ (X ^ k) (paraOP μ β n) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  rw [paraOP_def, polyInner_sub_right, polyInner_C_mul_right,
    polyInner_X_pow_reversedPoly_monicOP_eq_zero hk₀ hkn, pow_succ', polyInner_X_mul_X_mul,
    polyInner_monicOP_eq_zero_of_degree_lt (by rw [degree_X_pow]; exact_mod_cast hkn)]
  simp

/-! ## The Christoffel-Darboux kernel at a zero -/

/-- The Christoffel-Darboux kernel `∑_{k≤n} conj (Φₖ(ζ)) Φₖ / Pₖ` as a polynomial. -/
private def kernelPoly (μ : Measure Circle) (n : ℕ) (ζ : ℂ) : ℂ[X] :=
  ∑ k ∈ range (n + 1), C (conj ((monicOP μ k).eval ζ) / (verblunskyProd μ k : ℂ)) * monicOP μ k

private theorem natDegree_kernelPoly_le (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    (kernelPoly μ n ζ).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_monicOP μ k).trans_le (mem_range_succ_iff.1 hk))

private theorem eval_kernelPoly (μ : Measure Circle) (n : ℕ) (ζ z : ℂ) :
    (kernelPoly μ n ζ).eval z = ∑ k ∈ range (n + 1),
      conj ((monicOP μ k).eval ζ) * (monicOP μ k).eval z / (verblunskyProd μ k : ℂ) := by
  simp [kernelPoly, eval_finsetSum, div_mul_eq_mul_div]

private theorem eval_kernelPoly_self (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    (kernelPoly μ n ζ).eval ζ =
      ((∑ k ∈ range (n + 1), ‖(monicOP μ k).eval ζ‖ ^ 2 / verblunskyProd μ k : ℝ) : ℂ) := by
  simp [eval_kernelPoly, Complex.conj_mul']

private theorem eval_kernelPoly_self_ne_zero (hμ : IsNontrivial μ) (n : ℕ) (ζ : ℂ) :
    (kernelPoly μ n ζ).eval ζ ≠ 0 := by
  rw [eval_kernelPoly_self]
  exact Complex.ofReal_ne_zero.2 (sum_norm_sq_eval_monicOP_div_pos hμ n ζ).ne'

/-- At a zero `ζ` of `paraOP μ β n`, `|β| = 1`, the polynomial `(1 - conj ζ z) K(z, ζ)` is a
constant multiple of `paraOP μ β n`. -/
private theorem exists_mul_kernelPoly_eq (hμ : IsNontrivial μ) (hβ : ‖β‖ = 1) {ζ : ℂ}
    (hζ : (paraOP μ β n).IsRoot ζ) :
    ∃ c : ℂ, (1 - C (conj ζ) * X) * kernelPoly μ n ζ = C c * paraOP μ β n := by
  have hββ : β * conj β = 1 := by simp [Complex.mul_conj', hβ]
  have hζ' : conj ζ * conj ((monicOP μ n).eval ζ) =
      β * conj ((reversedPoly n (monicOP μ n)).eval ζ) := by
    have h : ζ * (monicOP μ n).eval ζ = conj β * (reversedPoly n (monicOP μ n)).eval ζ := by
      simpa [paraOP_def, sub_eq_zero] using hζ
    simpa using congrArg conj h
  refine ⟨-β * conj ((reversedPoly n (monicOP μ n)).eval ζ) / verblunskyProd μ n,
    Polynomial.funext fun z ↦ ?_⟩
  have h := μ.christoffelDarboux' hμ n z ζ
  simp only [paraOP_def, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_kernelPoly]
  rw [h, div_mul_eq_mul_div]
  congr 1
  linear_combination -(z * (monicOP μ n).eval z) * hζ' -
    conj ((reversedPoly n (monicOP μ n)).eval ζ) * (reversedPoly n (monicOP μ n)).eval z * hββ

/-! ## Zeros -/

/-- **Zeros on the circle.** For a nontrivial measure and `|β| = 1`, every zero of `paraOP μ β n`
lies on the unit circle. -/
theorem norm_eq_one_of_isRoot_paraOP (hμ : IsNontrivial μ) (hβ : ‖β‖ = 1) {ζ : ℂ}
    (hζ : (paraOP μ β n).IsRoot ζ) : ‖ζ‖ = 1 := by
  obtain ⟨c, hc⟩ := exists_mul_kernelPoly_eq hμ hβ hζ
  have h := congrArg (eval ζ) hc
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, hζ.eq_zero, mul_zero] at h
  have h1 := (mul_eq_zero.1 h).resolve_right (eval_kernelPoly_self_ne_zero hμ n ζ)
  rw [Complex.conj_mul', sub_eq_zero] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) two_ne_zero).1 (by exact_mod_cast h1.symm)

/-- The kernel at one zero of `paraOP μ β n` vanishes at the other zeros. -/
private theorem eval_kernelPoly_eq_zero (hμ : IsNontrivial μ) (hβ : ‖β‖ = 1) {ζ z : ℂ}
    (hζ : (paraOP μ β n).IsRoot ζ) (hz : (paraOP μ β n).IsRoot z) (hne : z ≠ ζ) :
    (kernelPoly μ n ζ).eval z = 0 := by
  obtain ⟨c, hc⟩ := exists_mul_kernelPoly_eq hμ hβ hζ
  have h := congrArg (eval z) hc
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, hz.eq_zero, mul_zero] at h
  refine (mul_eq_zero.1 h).resolve_left fun h1 ↦ hne ?_
  have hζζ : ζ * conj ζ = 1 := by
    simp [Complex.mul_conj', norm_eq_one_of_isRoot_paraOP hμ hβ hζ]
  linear_combination -ζ * h1 - z * hζζ

/-- **Simple zeros.** For a nontrivial measure and `|β| = 1`, the zeros of `paraOP μ β n` are
distinct. -/
theorem nodup_roots_paraOP (hμ : IsNontrivial μ) (hβ : ‖β‖ = 1) (n : ℕ) :
    (paraOP μ β n).roots.Nodup := by
  classical
  refine Multiset.nodup_iff_count_le_one.2 fun ζ ↦ ?_
  rw [count_roots]
  by_contra! hlt
  obtain ⟨hζ, hζ'⟩ := (one_lt_rootMultiplicity_iff_isRoot (paraOP_monic μ β n).ne_zero).1 hlt
  obtain ⟨c, hc⟩ := exists_mul_kernelPoly_eq hμ hβ hζ
  have hζζ : conj ζ * ζ = 1 := by
    simp [Complex.conj_mul', norm_eq_one_of_isRoot_paraOP hμ hβ hζ]
  have h := congrArg (eval ζ) (congrArg derivative hc)
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_C, derivative_X, eval_add,
    eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_zero, hζ'.eq_zero, hζζ] at h
  have hζ0 : conj ζ ≠ 0 := left_ne_zero_of_mul_eq_one hζζ
  exact mul_ne_zero hζ0 (eval_kernelPoly_self_ne_zero hμ n ζ) (by linear_combination -h)

/-! ## Quadrature -/

/-- A polynomial of degree at most `n` is a combination of the kernels at the zeros of
`paraOP μ β n`. -/
private theorem eq_sum_kernelPoly (hμ : IsNontrivial μ) (hβ : ‖β‖ = 1) {q : ℂ[X]}
    (hq : q.natDegree ≤ n) :
    q = ∑ ζ ∈ (paraOP μ β n).roots.toFinset,
      C (q.eval ζ / (kernelPoly μ n ζ).eval ζ) * kernelPoly μ n ζ := by
  have hcard : #(paraOP μ β n).roots.toFinset = n + 1 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots_paraOP hμ hβ n), card_roots_paraOP]
  have hdeg {r : ℂ[X]} (hr : r.natDegree ≤ n) :
      r.degree < #(paraOP μ β n).roots.toFinset := by
    rw [hcard]
    exact (degree_le_of_natDegree_le hr).trans_lt (by exact_mod_cast n.lt_succ_self)
  refine eq_of_degrees_lt_of_eval_finset_eq (paraOP μ β n).roots.toFinset (hdeg hq)
    (hdeg (natDegree_sum_le_of_forall_le _ _ fun ζ _ ↦
      (natDegree_C_mul_le _ _).trans (natDegree_kernelPoly_le μ n ζ))) fun z hz ↦ ?_
  rw [eval_finsetSum, Finset.sum_eq_single z _ fun h ↦ absurd hz h]
  · simp [eval_kernelPoly_self_ne_zero hμ n z]
  · intro ζ hζ hne
    rw [eval_mul, eval_kernelPoly_eq_zero hμ hβ (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hζ))
      (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hz)) hne.symm, mul_zero]

/-- **Quadrature at the zeros of a paraorthogonal polynomial.** For a finite nontrivial measure
and `|β| = 1`, the inner product of two polynomials of degree at most `n` is the sum of
`conj (p ζ) * q ζ` over the zeros `ζ` of `paraOP μ β n`, with the values `μ.christoffel n ζ` of the
Christoffel function as weights. -/
theorem polyInner_eq_sum_roots_paraOP [IsFiniteMeasure μ] (hμ : IsNontrivial μ) (hβ : ‖β‖ = 1)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    polyInner μ p q = ∑ ζ ∈ (paraOP μ β n).roots.toFinset,
      (μ.christoffel n ζ : ℂ) * (conj (p.eval ζ) * q.eval ζ) := by
  conv_lhs => rw [eq_sum_kernelPoly hμ hβ hq, polyInner_sum_right]
  refine sum_congr rfl fun ζ _ ↦ ?_
  have hrep : polyInner μ p (kernelPoly μ n ζ) = μ.real Set.univ * conj (p.eval ζ) := by
    rw [← polyInner_conj_symm, kernelPoly, polyInner_sum_monicOP_eq_mul_eval hμ hp, map_mul,
      Complex.conj_ofReal]
  rw [polyInner_C_mul_right, hrep, μ.christoffel_eq hμ, eval_kernelPoly_self, Complex.ofReal_mul,
    Complex.ofReal_inv]
  ring

/-- **Quadrature for the moments.** For a nontrivial measure and `|β| = 1`, the moments
`∫ zᵏ dμ` with `|k| ≤ n` are the sums of `ζᵏ` over the zeros `ζ` of `paraOP μ β n`, with the values
`μ.christoffel n ζ` of the Christoffel function as weights. For a finite measure these weights are
positive, by `MeasureTheory.Measure.christoffel_pos`. For a measure of infinite mass both sides
are `0`. -/
theorem circleMoment_eq_sum_roots_paraOP (hμ : IsNontrivial μ) (hβ : ‖β‖ = 1) {k : ℤ}
    (hk : |k| ≤ n) :
    μ.circleMoment k =
      ∑ ζ ∈ (paraOP μ β n).roots.toFinset, (μ.christoffel n ζ : ℂ) * ζ ^ k := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · have h0 : μ.real Set.univ = 0 := by
      rw [measureReal_def, not_isFiniteMeasure_iff.1 hfin, ENNReal.toReal_top]
    simp [Measure.circleMoment_eq_zero_of_not_isFiniteMeasure hfin, μ.christoffel_eq hμ, h0]
  -- `zᵏ` is `conj (zⁱ) zʲ` on the circle, with `i = max (-k) 0` and `j = max k 0`.
  have hkey := polyInner_eq_sum_roots_paraOP hμ hβ (n := n) (p := X ^ (-k).toNat)
    (q := X ^ k.toNat) ((natDegree_X_pow_le _).trans (by grind))
    ((natDegree_X_pow_le _).trans (by grind))
  have hij : ((k.toNat : ℤ) - (-k).toNat) = k := by omega
  rw [polyInner_X_pow_X_pow, hij] at hkey
  rw [hkey]
  refine sum_congr rfl fun ζ hζ ↦ ?_
  have h1 := norm_eq_one_of_isRoot_paraOP hμ hβ (isRoot_of_mem_roots (Multiset.mem_toFinset.1 hζ))
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by simp [h1])
  conv_rhs => rw [← hij, zpow_sub₀ hζ0, zpow_natCast, zpow_natCast]
  rw [eval_pow, eval_pow, eval_X, map_pow, ← Complex.inv_eq_conj h1, inv_pow, div_eq_inv_mul]

end TauCeti
