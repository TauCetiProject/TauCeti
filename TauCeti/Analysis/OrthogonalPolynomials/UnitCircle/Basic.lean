/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Analysis.PositiveDefinite.CircleMoment
import TauCeti.MeasureTheory.Measure.Real

/-!
# Monic orthogonal polynomials on the unit circle

For a measure `μ` on the unit circle, two complex polynomials have the inner product
`polyInner μ p q = ∫ conj (p z) * q z dμ(z)` of `L²(μ)`, antilinear in the first argument.
Gram-Schmidt applied to the monomials `1, X, X², ...` gives the monic orthogonal polynomials
`monicOP μ n`. With the convention `x / 0 = 0` neither the definition nor the orthogonality
needs a hypothesis on `μ`. For a finite measure, a polynomial `monicOP μ k` of norm `0` vanishes
`μ`-almost everywhere, so it is orthogonal to every polynomial. For a measure of infinite mass,
no monomial is square integrable, every Gram-Schmidt coefficient is `0` and `monicOP μ n = Xⁿ`.
A measure is nontrivial when no finite set carries it; for a finite nontrivial measure the inner
product is definite on polynomials, since a nonzero polynomial has finitely many zeros.

## Main definitions

* `TauCeti.polyInner μ p q`: the inner product `∫ conj (p z) * q z dμ(z)` of two polynomials.
* `TauCeti.IsNontrivial μ`: no finite set carries `μ`.
* `TauCeti.monicOP μ n`: the `n`-th monic orthogonal polynomial,
  `monicOP μ n = Xⁿ - ∑_{k<n} (⟨Φₖ, Xⁿ⟩ / ⟨Φₖ, Φₖ⟩) Φₖ` with `Φₖ = monicOP μ k`.

## Main statements

* `TauCeti.polyInner_self_eq_integral_norm_sq`: `polyInner μ p p = ∫ ‖p z‖² dμ(z)`.
* `TauCeti.IsNontrivial.polyInner_self_eq_zero_iff`: for a finite nontrivial measure, only the
  zero polynomial has norm `0`.
* `TauCeti.IsNontrivial.mono_ac`: if a nontrivial measure is absolutely continuous with respect to
  `ν`, then `ν` is nontrivial.
* `TauCeti.polyInner_X_pow_left`: `polyInner μ (Xᵐ) p = ∫ z⁻ᵐ p(z) dμ(z)`.
* `TauCeti.polyInner_X_pow_X_pow`: `polyInner μ (Xʲ) (Xᵏ)` is the moment `circleMoment μ (k - j)`.
* `TauCeti.polyInner_eq_sum_sum_coeff`: `⟨p, q⟩ = ∑_{j,k} conj pⱼ qₖ circleMoment μ (k - j)`.
* `TauCeti.polyInner_eq_of_circleMoment_eq`: for finite measures, the moments up to order `n`
  determine the inner product of the polynomials of degree at most `n`.
* `TauCeti.monicOP_eq_of_circleMoment_eq`: the moments up to order `n` determine `monicOP μ n`.
* `TauCeti.monicOP_eq_X_pow_of_measureReal_univ_eq_zero`: `monicOP μ n = Xⁿ` when the real total
  mass of `μ` is `0`.
* `TauCeti.monicOP_monic_and_orthogonal`: `monicOP μ n` is monic of degree `n` and orthogonal
  to `1, X, ..., Xⁿ⁻¹`.
* `TauCeti.monicOP_eq_of_forall_polyInner_X_pow_eq_zero`: if no nonzero polynomial `p` of degree
  less than `n` has `⟨p, p⟩ = 0`, then `monicOP μ n` is the only monic polynomial of degree `n`
  orthogonal to `1, X, ..., Xⁿ⁻¹`.
* `TauCeti.polyInner_X_pow_monicOP_self`: `⟨Xⁿ, Φₙ⟩ = ⟨Φₙ, Φₙ⟩` for `Φₙ = monicOP μ n`.
* `TauCeti.polyInner_monicOP_of_natDegree_le`: for a finite measure `μ` and a polynomial `q` of
  degree at most `n`, `⟨q, Φₙ⟩ = conj qₙ ⟨Φₙ, Φₙ⟩` with `qₙ` the coefficient of `Xⁿ` in `q`.
* `TauCeti.polyInner_monicOP_le`: the extremal property, `monicOP μ n` has the least norm in
  `L²(μ)` among the monic polynomials of degree `n`.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), §2 of the preprint
  arXiv:math/0502485v1 (orthogonality).
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; p. 200 (orthogonality) and
  Theorem 9.1.1, p. 201 (extremal property).
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate

namespace TauCeti

/-- The inner product `⟨p, q⟩ = ∫ conj (p z) * q z dμ(z)` of two complex polynomials in
`L²(μ)` for a measure `μ` on the unit circle. It is antilinear in the first argument. -/
def polyInner (μ : Measure Circle) (p q : ℂ[X]) : ℂ :=
  ∫ z : Circle, conj (p.eval (z : ℂ)) * q.eval (z : ℂ) ∂μ

/-- The monic orthogonal polynomials of a measure `μ` on the unit circle, by Gram-Schmidt applied
to the monomials: `monicOP μ n = Xⁿ - ∑_{k<n} (⟨Φₖ, Xⁿ⟩ / ⟨Φₖ, Φₖ⟩) Φₖ` with
`Φₖ = monicOP μ k`. -/
def monicOP (μ : Measure Circle) : ℕ → ℂ[X]
  | n => X ^ n - ∑ k : Fin n,
      C (polyInner μ (monicOP μ k) (X ^ n) / polyInner μ (monicOP μ k) (monicOP μ k)) *
        monicOP μ k
decreasing_by exact k.isLt

variable {μ : Measure Circle}

/-! ## The inner product -/

section PolyInner

theorem polyInner_def (μ : Measure Circle) (p q : ℂ[X]) :
    polyInner μ p q = ∫ z : Circle, conj (p.eval (z : ℂ)) * q.eval (z : ℂ) ∂μ := (rfl)

/-- The inner product is conjugate symmetric: `conj ⟨q, p⟩ = ⟨p, q⟩`. -/
@[simp]
theorem polyInner_conj_symm (μ : Measure Circle) (p q : ℂ[X]) :
    conj (polyInner μ q p) = polyInner μ p q := by
  rw [polyInner_def, polyInner_def, ← integral_conj]
  simp only [map_mul, Complex.conj_conj, mul_comm]

@[simp]
theorem polyInner_zero_left (μ : Measure Circle) (q : ℂ[X]) : polyInner μ 0 q = 0 := by
  simp [polyInner_def]

@[simp]
theorem polyInner_zero_right (μ : Measure Circle) (p : ℂ[X]) : polyInner μ p 0 = 0 := by
  simp [polyInner_def]

/-- A constant factor in the first argument comes out conjugated. -/
@[simp]
theorem polyInner_C_mul_left (μ : Measure Circle) (c : ℂ) (p q : ℂ[X]) :
    polyInner μ (C c * p) q = conj c * polyInner μ p q := by
  simp only [polyInner_def, eval_mul, eval_C, map_mul, mul_assoc, integral_const_mul]

@[simp]
theorem polyInner_C_mul_right (μ : Measure Circle) (c : ℂ) (p q : ℂ[X]) :
    polyInner μ p (C c * q) = c * polyInner μ p q := by
  simp only [polyInner_def, eval_mul, eval_C, mul_left_comm _ c, integral_const_mul]

@[simp]
theorem polyInner_neg_left (μ : Measure Circle) (p q : ℂ[X]) :
    polyInner μ (-p) q = -polyInner μ p q := by
  simp only [polyInner_def, eval_neg, map_neg, neg_mul, integral_neg]

@[simp]
theorem polyInner_neg_right (μ : Measure Circle) (p q : ℂ[X]) :
    polyInner μ p (-q) = -polyInner μ p q := by
  simp only [polyInner_def, eval_neg, mul_neg, integral_neg]

/-- The inner product of `p` with itself is the integral of `‖p z‖²`; in particular it is real. -/
theorem polyInner_self_eq_integral_norm_sq (μ : Measure Circle) (p : ℂ[X]) :
    polyInner μ p p = ((∫ z : Circle, ‖p.eval (z : ℂ)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [polyInner_def, Complex.conj_mul', ← integral_complex_ofReal, Complex.ofReal_pow]

theorem polyInner_self_nonneg (μ : Measure Circle) (p : ℂ[X]) : 0 ≤ (polyInner μ p p).re := by
  rw [polyInner_self_eq_integral_norm_sq, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ by positivity

/-- The squared norm `⟨p, p⟩` in `L²(μ)` has positive real part exactly when it is nonzero. This
holds for every measure; if finitely many points carry `μ`, then `p ≠ 0` does not suffice. -/
theorem re_polyInner_self_pos_iff {μ : Measure Circle} {p : ℂ[X]} :
    0 < (polyInner μ p p).re ↔ polyInner μ p p ≠ 0 := by
  rw [(polyInner_self_nonneg μ p).lt_iff_ne', polyInner_self_eq_integral_norm_sq,
    Complex.ofReal_re, Complex.ofReal_ne_zero]

@[simp]
theorem polyInner_one_one (μ : Measure Circle) : polyInner μ 1 1 = μ.real Set.univ := by
  simp [polyInner_def]

/-- The inner product with a monomial in the first argument: `⟨Xᵐ, p⟩ = ∫ z⁻ᵐ p(z) dμ(z)`, since
`conj z = z⁻¹` on the circle. -/
theorem polyInner_X_pow_left (μ : Measure Circle) (m : ℕ) (p : ℂ[X]) :
    polyInner μ (X ^ m) p = ∫ z : Circle, (z : ℂ)⁻¹ ^ m * p.eval (z : ℂ) ∂μ := by
  simp [polyInner_def, ← Circle.coe_inv_eq_conj]

/-- The inner product of two monomials is a moment of `μ`: `⟨Xʲ, Xᵏ⟩ = ∫ zᵏ⁻ʲ dμ(z)`. -/
theorem polyInner_X_pow_X_pow (μ : Measure Circle) (j k : ℕ) :
    polyInner μ (X ^ j) (X ^ k) = μ.circleMoment ((k : ℤ) - j) := by
  rw [polyInner_X_pow_left, Measure.circleMoment_def]
  congr 1 with z
  rw [eval_pow, eval_X, zpow_sub₀ (Circle.coe_ne_zero z), zpow_natCast, zpow_natCast, inv_pow,
    div_eq_mul_inv, mul_comm]

variable [IsFiniteMeasure μ]

/-- For a finite measure, the integrand of `polyInner μ p q` is integrable. -/
theorem integrable_conj_eval_mul_eval (p q : ℂ[X]) :
    Integrable (fun z : Circle ↦ conj (p.eval (z : ℂ)) * q.eval (z : ℂ)) μ :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

theorem polyInner_add_left (p q r : ℂ[X]) :
    polyInner μ (p + q) r = polyInner μ p r + polyInner μ q r := by
  simp only [polyInner_def, eval_add, map_add, add_mul]
  exact integral_add (integrable_conj_eval_mul_eval p r) (integrable_conj_eval_mul_eval q r)

theorem polyInner_add_right (p q r : ℂ[X]) :
    polyInner μ p (q + r) = polyInner μ p q + polyInner μ p r := by
  simp only [polyInner_def, eval_add, mul_add]
  exact integral_add (integrable_conj_eval_mul_eval p q) (integrable_conj_eval_mul_eval p r)

theorem polyInner_sub_left (p q r : ℂ[X]) :
    polyInner μ (p - q) r = polyInner μ p r - polyInner μ q r := by
  simp only [polyInner_def, eval_sub, map_sub, sub_mul]
  exact integral_sub (integrable_conj_eval_mul_eval p r) (integrable_conj_eval_mul_eval q r)

theorem polyInner_sub_right (p q r : ℂ[X]) :
    polyInner μ p (q - r) = polyInner μ p q - polyInner μ p r := by
  simp only [polyInner_def, eval_sub, mul_sub]
  exact integral_sub (integrable_conj_eval_mul_eval p q) (integrable_conj_eval_mul_eval p r)

theorem polyInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (q : ℂ[X]) :
    polyInner μ (∑ i ∈ s, f i) q = ∑ i ∈ s, polyInner μ (f i) q := by
  simp only [polyInner_def, eval_finsetSum, map_sum, Finset.sum_mul]
  exact integral_finsetSum s fun i _ ↦ integrable_conj_eval_mul_eval (f i) q

theorem polyInner_sum_right {ι : Type*} (s : Finset ι) (p : ℂ[X]) (f : ι → ℂ[X]) :
    polyInner μ p (∑ i ∈ s, f i) = ∑ i ∈ s, polyInner μ p (f i) := by
  simp only [polyInner_def, eval_finsetSum, Finset.mul_sum]
  exact integral_finsetSum s fun i _ ↦ integrable_conj_eval_mul_eval p (f i)

/-- For a finite measure, a polynomial of norm `0` vanishes `μ`-almost everywhere. -/
theorem ae_eval_eq_zero_of_polyInner_self_eq_zero {p : ℂ[X]} (h : polyInner μ p p = 0) :
    ∀ᵐ z : Circle ∂μ, p.eval (z : ℂ) = 0 := by
  have hcont : Continuous fun z : Circle ↦ ‖p.eval (z : ℂ)‖ ^ 2 := by fun_prop
  rw [polyInner_self_eq_integral_norm_sq, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
      (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))] at h
  filter_upwards [h] with z hz
  simpa using hz

/-- For a finite measure, a polynomial of norm `0` is orthogonal to every polynomial: it vanishes
`μ`-almost everywhere. -/
theorem polyInner_eq_zero_of_polyInner_self_eq_zero {p : ℂ[X]} (h : polyInner μ p p = 0)
    (q : ℂ[X]) : polyInner μ p q = 0 := by
  rw [polyInner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_eval_eq_zero_of_polyInner_self_eq_zero h] with z hz
  rw [hz, map_zero, zero_mul, Pi.zero_apply]

/-- For a finite measure, a polynomial orthogonal to the monomials `Xᵏ` with `k < n` is
orthogonal to every polynomial of degree less than `n`. -/
theorem polyInner_eq_zero_of_degree_lt {p q : ℂ[X]} {n : ℕ}
    (h : ∀ k < n, polyInner μ (X ^ k) p = 0) (hq : q.degree < n) : polyInner μ q p = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact polyInner_zero_left μ _
  rw [q.as_sum_range_C_mul_X_pow' ((natDegree_lt_iff_degree_lt hq0).2 hq), polyInner_sum_left]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [polyInner_C_mul_left, h j (Finset.mem_range.1 hj), mul_zero]

/-- For a finite measure, the inner product of two polynomials of degree less than `n` is the
sesquilinear form of their coefficients with the moments:
`⟨p, q⟩ = ∑_{j,k<n} conj pⱼ qₖ circleMoment μ (k - j)`. -/
theorem polyInner_eq_sum_sum_coeff {p q : ℂ[X]} {n : ℕ} (hp : p.natDegree < n)
    (hq : q.natDegree < n) :
    polyInner μ p q = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      conj (p.coeff j) * (q.coeff k * μ.circleMoment ((k : ℤ) - j)) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hp, q.as_sum_range_C_mul_X_pow' hq]
  rw [polyInner_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polyInner_C_mul_left, polyInner_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [polyInner_C_mul_right, polyInner_X_pow_X_pow]

/-- Two finite measures whose moments agree up to order `n` have the same inner product on the
polynomials of degree at most `n`. -/
theorem polyInner_eq_of_circleMoment_eq {ν : Measure Circle} [IsFiniteMeasure ν] {n : ℕ}
    (h : ∀ k ≤ n, μ.circleMoment k = ν.circleMoment k) {p q : ℂ[X]} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) : polyInner μ p q = polyInner ν p q := by
  have hmoment : ∀ j ≤ n, ∀ k ≤ n,
      μ.circleMoment ((k : ℤ) - j) = ν.circleMoment ((k : ℤ) - j) := by
    intro j hj k hk
    rcases le_total j k with hjk | hjk
    · rw [← Nat.cast_sub hjk, h _ ((k.sub_le j).trans hk)]
    · rw [← neg_sub, ← Nat.cast_sub hjk, Measure.circleMoment_neg, Measure.circleMoment_neg,
        h _ ((j.sub_le k).trans hj)]
  rw [polyInner_eq_sum_sum_coeff (Nat.lt_succ_of_le hp) (Nat.lt_succ_of_le hq),
    polyInner_eq_sum_sum_coeff (Nat.lt_succ_of_le hp) (Nat.lt_succ_of_le hq)]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hmoment j (Finset.mem_range_succ_iff.1 hj) k (Finset.mem_range_succ_iff.1 hk)]

end PolyInner

/-! ## Nontrivial measures -/

section IsNontrivial

/-- A measure on the unit circle is *nontrivial* when no finite set carries it: `μ sᶜ ≠ 0` for
every finite set `s`. For a finite measure this says that the monomials `1, X, X², ...` are
linearly independent in `L²(μ)`, so that `polyInner μ` is definite on polynomials. -/
def IsNontrivial (μ : Measure Circle) : Prop :=
  ∀ s : Finset Circle, μ (↑s)ᶜ ≠ 0

theorem isNontrivial_iff : IsNontrivial μ ↔ ∀ s : Finset Circle, μ (↑s)ᶜ ≠ 0 := Iff.rfl

/-- A nonzero measure for which every point is a null set is nontrivial. -/
theorem IsNontrivial.of_nullSingletonClass [NullSingletonClass μ] [NeZero μ] :
    IsNontrivial μ := fun s hs ↦
  NeZero.ne μ <| Measure.measure_univ_eq_zero.1 <| measure_mono_null (by simp)
    (measure_union_null (s.finite_toSet.measure_zero μ) hs)

/-- A measure is nontrivial if a nontrivial measure is absolutely continuous with respect to it. -/
theorem IsNontrivial.mono_ac {ν : Measure Circle} (hμ : IsNontrivial μ) (h : μ ≪ ν) :
    IsNontrivial ν := fun s hs ↦ hμ s (h hs)

variable [IsFiniteMeasure μ]

/-- For a nontrivial finite measure, `polyInner μ` is definite: a polynomial of norm `0`
is `0`. -/
theorem IsNontrivial.polyInner_self_eq_zero_iff (hμ : IsNontrivial μ) {p : ℂ[X]} :
    polyInner μ p p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, polyInner_zero_left]⟩
  by_contra hp
  have hfin : {z : Circle | p.eval (z : ℂ) = 0}.Finite :=
    (finite_setOfPred_isRoot hp).preimage Circle.coe_injective.injOn
  refine hμ hfin.toFinset (measure_mono_null (fun z hz ↦ ?_)
    (ae_iff.1 (ae_eval_eq_zero_of_polyInner_self_eq_zero h)))
  simpa using hz

/-- For a nontrivial finite measure, a nonzero polynomial has positive norm. -/
theorem IsNontrivial.re_polyInner_self_pos (hμ : IsNontrivial μ) {p : ℂ[X]} (hp : p ≠ 0) :
    0 < (polyInner μ p p).re :=
  re_polyInner_self_pos_iff.2 (mt hμ.polyInner_self_eq_zero_iff.1 hp)

end IsNontrivial

/-! ## The monic orthogonal polynomials -/

theorem monicOP_def (μ : Measure Circle) (n : ℕ) :
    monicOP μ n = X ^ n - ∑ k : Fin n,
      C (polyInner μ (monicOP μ k) (X ^ n) / polyInner μ (monicOP μ k) (monicOP μ k)) *
        monicOP μ k := by
  rw [monicOP]

/-- The Gram-Schmidt recursion read backwards: `Xⁿ` is `monicOP μ n` plus a combination of the
`monicOP μ k` with `k < n`. -/
theorem X_pow_eq_monicOP_add_sum (μ : Measure Circle) (n : ℕ) :
    X ^ n = monicOP μ n + ∑ k : Fin n,
      C (polyInner μ (monicOP μ k) (X ^ n) / polyInner μ (monicOP μ k) (monicOP μ k)) *
        monicOP μ k := by
  rw [monicOP_def, sub_add_cancel]

@[simp]
theorem monicOP_zero (μ : Measure Circle) : monicOP μ 0 = 1 := by
  rw [monicOP_def]
  simp

/-- `monicOP μ n` is monic of degree `n`. -/
private theorem monicOP_monic_and_natDegree (μ : Measure Circle) (n : ℕ) :
    (monicOP μ n).Monic ∧ (monicOP μ n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hlt : (∑ k : Fin n,
        C (polyInner μ (monicOP μ k) (X ^ n) / polyInner μ (monicOP μ k) (monicOP μ k)) *
          monicOP μ k).degree < (X ^ n : ℂ[X]).degree := by
      rw [degree_X_pow, ← mem_degreeLT]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [← smul_eq_C_mul]
      refine Submodule.smul_mem _ _ (mem_degreeLT.2 ?_)
      rw [degree_eq_natDegree (ih k k.isLt).1.ne_zero, (ih k k.isLt).2]
      exact_mod_cast k.isLt
    rw [monicOP_def]
    exact ⟨(monic_X_pow n).sub_of_left hlt, by
      rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt), natDegree_X_pow]⟩

/-- `monicOP μ n` is monic, for every measure `μ`. -/
@[simp]
theorem monicOP_monic (μ : Measure Circle) (n : ℕ) : (monicOP μ n).Monic :=
  (monicOP_monic_and_natDegree μ n).1

@[simp]
theorem natDegree_monicOP (μ : Measure Circle) (n : ℕ) : (monicOP μ n).natDegree = n :=
  (monicOP_monic_and_natDegree μ n).2

@[simp]
theorem degree_monicOP (μ : Measure Circle) (n : ℕ) : (monicOP μ n).degree = n := by
  rw [degree_eq_natDegree (monicOP_monic μ n).ne_zero, natDegree_monicOP]

/-- The coefficient of `Xⁿ` in `monicOP μ n` is `1`. -/
@[simp]
theorem coeff_monicOP_self (μ : Measure Circle) (n : ℕ) : (monicOP μ n).coeff n = 1 := by
  simpa using (monicOP_monic μ n).coeff_natDegree

/-- If no nonzero polynomial of degree at most `n` has norm `0` in `L²(μ)`, then
`monicOP μ n` has positive norm. -/
theorem re_polyInner_monicOP_self_pos {n : ℕ}
    (h : ∀ p : ℂ[X], p.degree < (n + 1 : ℕ) → polyInner μ p p = 0 → p = 0) :
    0 < (polyInner μ (monicOP μ n) (monicOP μ n)).re :=
  re_polyInner_self_pos_iff.2 fun h0 ↦ (monicOP_monic μ n).ne_zero <|
    h _ (by rw [degree_monicOP]; exact_mod_cast n.lt_succ_self) h0

/-! ## Measures of infinite mass -/

/-- For a measure of infinite mass, the inner product of two monomials is `0`: the integrand has
modulus `1`, so it is not integrable. -/
theorem polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure (h : ¬IsFiniteMeasure μ)
    (j k : ℕ) : polyInner μ (X ^ j) (X ^ k) = 0 := by
  rw [polyInner_X_pow_X_pow, Measure.circleMoment_eq_zero_of_not_isFiniteMeasure h]

/-- For a measure of infinite mass, every Gram-Schmidt coefficient is `0`, so `monicOP μ n` is
the monomial `Xⁿ`. -/
theorem monicOP_eq_X_pow_of_not_isFiniteMeasure (h : ¬IsFiniteMeasure μ) (n : ℕ) :
    monicOP μ n = X ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [monicOP_def, sub_eq_self]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ih k k.isLt, polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure h, zero_div, C_0,
      zero_mul]

/-- If the total mass of `μ` is `0` as a real number, so that `μ` is `0` or infinite, then
`monicOP μ n` is the monomial `Xⁿ`. -/
theorem monicOP_eq_X_pow_of_measureReal_univ_eq_zero (hμ : μ.real Set.univ = 0) (n : ℕ) :
    monicOP μ n = X ^ n := by
  rcases eq_zero_or_not_isFiniteMeasure_of_measureReal_univ_eq_zero hμ with rfl | hfin
  · rw [monicOP_def]
    simp [polyInner_def]
  · exact monicOP_eq_X_pow_of_not_isFiniteMeasure hfin n

/-- Two measures whose moments agree up to order `n` have the same monic orthogonal polynomial of
degree `n`. -/
theorem monicOP_eq_of_circleMoment_eq {ν : Measure Circle} {n : ℕ}
    (h : ∀ k ≤ n, μ.circleMoment k = ν.circleMoment k) : monicOP μ n = monicOP ν n := by
  have hmass : μ.real Set.univ = ν.real Set.univ := by simpa using h 0 n.zero_le
  by_cases h0 : μ.real Set.univ = 0
  · rw [monicOP_eq_X_pow_of_measureReal_univ_eq_zero h0,
      monicOP_eq_X_pow_of_measureReal_univ_eq_zero (hmass ▸ h0)]
  have := isFiniteMeasure_of_measureReal_univ_ne_zero h0
  have := isFiniteMeasure_of_measureReal_univ_ne_zero (hmass ▸ h0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [monicOP_def μ, monicOP_def ν]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (monicOP ν k).natDegree ≤ n := (natDegree_monicOP ν k).trans_le k.isLt.le
    rw [ih k k.isLt fun j hj ↦ h j (hj.trans k.isLt.le),
      polyInner_eq_of_circleMoment_eq h hk (natDegree_X_pow_le n),
      polyInner_eq_of_circleMoment_eq h hk hk]

/-! ## Orthogonality -/

/-- The monic orthogonal polynomials are pairwise orthogonal: `⟨monicOP μ m, monicOP μ n⟩ = 0`
for `m < n`. -/
theorem polyInner_monicOP_monicOP_eq_zero {m n : ℕ} (hmn : m < n) :
    polyInner μ (monicOP μ m) (monicOP μ n) = 0 := by
  by_cases hμ : IsFiniteMeasure μ
  swap
  · rw [monicOP_eq_X_pow_of_not_isFiniteMeasure hμ, monicOP_eq_X_pow_of_not_isFiniteMeasure hμ,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hμ]
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    -- The lower polynomials `monicOP μ k`, `k < n`, are pairwise orthogonal by induction.
    have horth : ∀ k : Fin n, k.val ≠ m → polyInner μ (monicOP μ m) (monicOP μ k) = 0 := by
      intro k hkm
      rcases lt_or_gt_of_ne hkm with hk | hk
      · rw [← polyInner_conj_symm, ih m hmn hk, map_zero]
      · exact ih k k.isLt hk
    by_cases h0 : polyInner μ (monicOP μ m) (monicOP μ m) = 0
    · exact polyInner_eq_zero_of_polyInner_self_eq_zero h0 _
    rw [monicOP_def μ n, polyInner_sub_right, polyInner_sum_right,
      Finset.sum_eq_single ⟨m, hmn⟩ (fun k _ hk ↦ by
        rw [polyInner_C_mul_right, horth k fun h ↦ hk (Fin.ext h), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      polyInner_C_mul_right, div_mul_cancel₀ _ h0, sub_self]

section Orthogonality

variable [IsFiniteMeasure μ]

/-- For a finite measure, `monicOP μ n` is orthogonal to every polynomial of degree less
than `n`. -/
theorem polyInner_monicOP_eq_zero_of_degree_lt {q : ℂ[X]} {n : ℕ} (hq : q.degree < n) :
    polyInner μ q (monicOP μ n) = 0 := by
  refine polyInner_eq_zero_of_degree_lt (fun j hjn ↦ ?_) hq
  rw [X_pow_eq_monicOP_add_sum μ j, polyInner_add_left, polyInner_sum_left,
    polyInner_monicOP_monicOP_eq_zero hjn, zero_add]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [polyInner_C_mul_left, polyInner_monicOP_monicOP_eq_zero (k.isLt.trans hjn), mul_zero]

/-- For a finite measure and a polynomial `q` of degree at most `n`, the inner product `⟨q, Φₙ⟩`
with `Φₙ = monicOP μ n` only depends on the coefficient of `Xⁿ` in `q`:
`⟨q, Φₙ⟩ = conj qₙ ‖Φₙ‖²`. -/
theorem polyInner_monicOP_of_natDegree_le {q : ℂ[X]} {n : ℕ} (hq : q.natDegree ≤ n) :
    polyInner μ q (monicOP μ n) =
      conj (q.coeff n) * polyInner μ (monicOP μ n) (monicOP μ n) := by
  have hlt : (q - C (q.coeff n) * monicOP μ n).degree < n := by
    refine (degree_lt_iff_coeff_zero _ _).2 fun m hm ↦ ?_
    rcases hm.eq_or_lt with rfl | hm
    · simp
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hq.trans_lt hm),
        coeff_eq_zero_of_natDegree_lt ((natDegree_monicOP μ n).trans_lt hm), mul_zero, sub_zero]
  have h := polyInner_monicOP_eq_zero_of_degree_lt (μ := μ) hlt
  rwa [polyInner_sub_left, polyInner_C_mul_left, sub_eq_zero] at h

omit [IsFiniteMeasure μ] in
/-- **Uniqueness of the monic orthogonal polynomials.** If no nonzero polynomial `p` of degree less
than `n` has `⟨p, p⟩ = 0`, then `monicOP μ n` is the only monic polynomial of degree `n` orthogonal
to `1, X, ..., Xⁿ⁻¹`. For `n > 0` the condition implies that `μ` is finite. -/
theorem monicOP_eq_of_forall_polyInner_X_pow_eq_zero {n : ℕ}
    (hμ : ∀ p : ℂ[X], p.degree < n → polyInner μ p p = 0 → p = 0) {P : ℂ[X]} (hP : P.Monic)
    (hn : P.natDegree = n) (h : ∀ k < n, polyInner μ (X ^ k) P = 0) : monicOP μ n = P := by
  rcases n.eq_zero_or_pos with rfl | hn0
  · rw [hP.natDegree_eq_zero.1 hn, (monicOP_monic μ 0).natDegree_eq_zero.1 (natDegree_monicOP μ 0)]
  -- In a measure of infinite mass the constant `1` has `⟨1, 1⟩ = 0`.
  have : IsFiniteMeasure μ := by
    by_contra hfin
    refine one_ne_zero (hμ 1 (by simpa using hn0) ?_)
    simpa using polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hfin 0 0
  have hlt : (monicOP μ n - P).degree < n := by
    have hdeg : P.degree = n := by rw [degree_eq_natDegree hP.ne_zero, hn]
    simpa using degree_sub_lt_left (p := monicOP μ n) (q := P) (by simp [hdeg])
      (monicOP_monic μ n).ne_zero (by simp [hP.leadingCoeff])
  refine sub_eq_zero.1 (hμ _ hlt ?_)
  rw [polyInner_sub_right, polyInner_monicOP_eq_zero_of_degree_lt hlt,
    polyInner_eq_zero_of_degree_lt h hlt, sub_zero]

end Orthogonality

/-- **Orthogonality.** `monicOP μ n` is monic of degree `n` and orthogonal to the monomials `Xᵏ`
with `k < n`. -/
theorem monicOP_monic_and_orthogonal (μ : Measure Circle) (n : ℕ) :
    (monicOP μ n).Monic ∧ (monicOP μ n).natDegree = n ∧
      ∀ k < n, polyInner μ (X ^ k) (monicOP μ n) = 0 := by
  refine ⟨monicOP_monic μ n, natDegree_monicOP μ n, fun k hk ↦ ?_⟩
  by_cases hμ : IsFiniteMeasure μ
  · exact polyInner_monicOP_eq_zero_of_degree_lt (by rw [degree_X_pow]; exact_mod_cast hk)
  · rw [monicOP_eq_X_pow_of_not_isFiniteMeasure hμ,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hμ]

/-- `⟨Xⁿ, Φₙ⟩ = ⟨Φₙ, Φₙ⟩` for `Φₙ = monicOP μ n`, since `Φₙ` is monic. -/
theorem polyInner_X_pow_monicOP_self (μ : Measure Circle) (n : ℕ) :
    polyInner μ (X ^ n) (monicOP μ n) = polyInner μ (monicOP μ n) (monicOP μ n) := by
  by_cases hμ : IsFiniteMeasure μ
  · simpa using polyInner_monicOP_of_natDegree_le (μ := μ) (natDegree_X_pow_le n)
  · rw [monicOP_eq_X_pow_of_not_isFiniteMeasure hμ]

/-- **The extremal property.** Among the monic polynomials of degree `n`, `monicOP μ n` has the
least norm in `L²(μ)`. -/
theorem polyInner_monicOP_le (μ : Measure Circle) {n : ℕ} {P : ℂ[X]}
    (hP : P.Monic) (hn : P.natDegree = n) :
    (polyInner μ (monicOP μ n) (monicOP μ n)).re ≤ (polyInner μ P P).re := by
  by_cases hμ : IsFiniteMeasure μ
  swap
  · rw [monicOP_eq_X_pow_of_not_isFiniteMeasure hμ,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hμ, Complex.zero_re]
    exact polyInner_self_nonneg μ P
  set R := P - monicOP μ n with hR
  have hdeg : P.degree = n := by rw [degree_eq_natDegree hP.ne_zero, hn]
  have hRlt : R.degree < n := by
    rw [← hdeg]
    exact degree_sub_lt_left (by rw [hdeg, degree_monicOP]) hP.ne_zero
      (by rw [hP.leadingCoeff, (monicOP_monic μ n).leadingCoeff])
  have h1 : polyInner μ R (monicOP μ n) = 0 := polyInner_monicOP_eq_zero_of_degree_lt hRlt
  have h2 : polyInner μ (monicOP μ n) R = 0 := by rw [← polyInner_conj_symm, h1, map_zero]
  have hPR : P = monicOP μ n + R := by rw [hR, add_sub_cancel]
  rw [hPR, polyInner_add_left, polyInner_add_right, polyInner_add_right, h1, h2, add_zero,
    zero_add, Complex.add_re]
  exact le_add_of_nonneg_right (polyInner_self_nonneg μ R)

end TauCeti
