/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Function.PolynomialMemLp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Support.Stieltjes

/-!
# Orthogonality measures and their monic orthogonal polynomials

A positive measure `μ` on the real line is an *orthogonality measure* if every monomial `xⁿ` is
`μ`-integrable and the support of `μ` is infinite. On the real polynomials it defines the pairing
`⟨p, q⟩ = ∫ p(x) q(x) dμ(x)`, and the two conditions say exactly that this pairing is a
positive-definite inner product: `⟨q, q⟩ > 0` for every nonzero `q`. Gram–Schmidt applied to the
monomials `1, X, X², …` then produces the *monic orthogonal polynomials* `monic μ n`, the unique
monic polynomials of degree `n` orthogonal to every polynomial of lower degree.

The Gram–Schmidt recursion is total: `monic μ n` is defined, and monic of degree `n`, for every
measure. Its orthogonality only needs finite moments, and its uniqueness finite moments and a
support of at least `n` points, so they are stated under these weaker hypotheses: a measure whose
support is a finite set of `N` points has a finite system `monic μ 0, …, monic μ N`, whose last
member vanishes on the support. This is the starting point of the general theory of orthogonal
polynomials (three-term recurrence, zeros, Gauss quadrature, moment problem); the Jacobi,
Laguerre and Hermite polynomials are the monic orthogonal polynomials of particular measures.

## Main definitions

* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure μ`: every `x ↦ xⁿ` is `μ`-integrable and
  `μ.support` is infinite.
* `TauCeti.OrthogonalPolynomials.pairing μ p q`: the pairing `∫ p(x) q(x) dμ(x)` of two real
  polynomials.
* `TauCeti.OrthogonalPolynomials.monic μ n`: the `n`-th monic orthogonal polynomial, defined by
  Gram–Schmidt on the monomials,
  `monic μ n = Xⁿ - ∑_{k<n} (⟨Xⁿ, monic μ k⟩ / ⟨monic μ k, monic μ k⟩) • monic μ k`.

## Main results

* `pairing_X_mul`: multiplication by `x` is symmetric, `⟨x p, q⟩ = ⟨p, x q⟩`.
* `lintegral_enorm_eval_sq`: for finite moments, `∫ |q|² dμ`, as a lower integral, is `⟨q, q⟩`.
* `pairing_add_self_of_pairing_eq_zero`: Pythagoras' theorem for the pairing.
* `pairing_self_eq_zero_iff`: for finite moments, `⟨q, q⟩ = 0` iff `q` vanishes on the support.
* `pairing_self_pos_of_natDegree_lt`: `⟨q, q⟩ > 0` for nonzero `q` whose degree is less than
  the number of points of the support; `IsOrthogonalityMeasure.pairing_self_pos` is the case of
  an orthogonality measure.
* `isOrthogonalityMeasure_iff_pairing_self_pos`: a measure with finite moments is an
  orthogonality measure iff its pairing is positive definite on `ℝ[X]`.
* `pairing_withDensity_abs_eval`, `IsOrthogonalityMeasure.withDensity_abs_eval`: the pairing of
  `|r(x)| dμ(x)` for a polynomial `r`, and for an orthogonality measure `μ` and `r ≠ 0` it is
  again an orthogonality measure.
* `monic_monic`, `natDegree_monic`: `monic μ n` is monic of degree `n`, for every `μ`.
* `pairing_monic_eq_zero`: `monic μ n` is orthogonal to every polynomial of degree `< n`.
* `eq_monic_iff`: `monic μ n` is the only monic polynomial of degree `n` with this property.
* `eval_monic_eq_zero_of_mem_support`: on a support of `n` points, `monic μ n` vanishes on the
  support.
* `isOrthogonalityMeasure_withDensity`: a weight with positive integral and finite moments gives an
  orthogonality measure; `isOrthogonalityMeasure_volume_restrict_Icc` is Lebesgue measure on a
  compact interval.
* `isOrthogonalityMeasure_sum_dirac`, `pairing_sum_dirac`: positive weights on an infinite set of
  points with finite moments give an orthogonality measure, whose pairing is the weighted sum of
  the values.
* `isOrthogonalityMeasure_stieltjesFunction_measure_iff`: the Stieltjes measure of a Stieltjes
  function is an orthogonality measure exactly when it has finite moments and the function has
  infinitely many points of increase.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §5.2.
* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  §§2–3.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, §1.1.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, §2.1.
* *NIST Digital Library of Mathematical Functions*, §§18.2(i)–(iii).
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

/-- A measure on `ℝ` is an *orthogonality measure* if every monomial `x ↦ xⁿ` is integrable and its
support is infinite. These are the measures whose pairing `⟨p, q⟩ = ∫ p q dμ` is a
positive-definite inner product on `ℝ[X]` (`isOrthogonalityMeasure_iff_pairing_self_pos`). -/
structure IsOrthogonalityMeasure (μ : Measure ℝ) : Prop where
  /-- Every moment of `μ` is finite. -/
  integrable_pow : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ
  /-- The support of `μ` is infinite. -/
  support_infinite : μ.support.Infinite

/-- The pairing `⟨p, q⟩ = ∫ p(x) q(x) dμ(x)` of two real polynomials with respect to a measure
`μ` on `ℝ`. -/
noncomputable def pairing (μ : Measure ℝ) (p q : ℝ[X]) : ℝ :=
  ∫ x, p.eval x * q.eval x ∂μ

variable {μ : Measure ℝ} {p q : ℝ[X]}

theorem pairing_def (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing μ p q = ∫ x, p.eval x * q.eval x ∂μ := (rfl)

/-- The pairing of `μ + ν` is the sum of the pairings of `μ` and of `ν`, at two polynomials whose
product is integrable for both measures. -/
theorem pairing_add_measure {ν : Measure ℝ}
    (hμ : Integrable (fun x ↦ p.eval x * q.eval x) μ)
    (hν : Integrable (fun x ↦ p.eval x * q.eval x) ν) :
    pairing (μ + ν) p q = pairing μ p q + pairing ν p q := by
  simp only [pairing_def, integral_add_measure hμ hν]

open scoped ENNReal in
/-- The pairing of the weighted point mass `c δ_a` is `c p(a) q(a)`; for `c = ∞` it is the junk
value `0`. -/
@[simp]
theorem pairing_smul_dirac (c : ℝ≥0∞) (a : ℝ) (p q : ℝ[X]) :
    pairing (c • Measure.dirac a) p q = c.toReal * (p.eval a * q.eval a) := by
  rw [pairing_def, integral_smul_measure, integral_dirac, smul_eq_mul]

/-- The sum of an orthogonality measure and a measure with finite moments is an orthogonality
measure. -/
theorem IsOrthogonalityMeasure.add {ν : Measure ℝ}
    (hμ : IsOrthogonalityMeasure μ)
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) : IsOrthogonalityMeasure (μ + ν) where
  integrable_pow k := (hμ.integrable_pow k).add_measure (hν k)
  support_infinite := by
    rw [Measure.support_add]
    exact hμ.support_infinite.mono Set.subset_union_left

/-! ## The pairing -/

section Pairing

/-- The inner product of the classes of two real polynomials is their pairing. -/
theorem inner_eq_pairing {𝕜 : Type*} [RCLike 𝕜] {q r : ℝ[X]} {u v : Lp 𝕜 2 μ}
    (hu : u =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 (q.eval x))
    (hv : v =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 (r.eval x)) :
    inner 𝕜 u v = (pairing μ q r : 𝕜) := by
  rw [L2.inner_eq_integral_algebraMap_mul hu, pairing_def, ← integral_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hv] with x hx
  simp [hx]

/-- When every monomial lies in `L²(μ)`, the `L²` inner product of the classes of two polynomials
is their pairing. -/
@[simp] theorem inner_polynomialEvalLp (hmom : ∀ k : ℕ, MemLp (fun x : ℝ => x ^ k) 2 μ)
    (𝕜 : Type*) [RCLike 𝕜] (p q : ℝ[X]) :
    inner 𝕜 (polynomialEvalLp 𝕜 hmom p) (polynomialEvalLp 𝕜 hmom q) = (pairing μ p q : 𝕜) :=
  inner_eq_pairing (coeFn_polynomialEvalLp 𝕜 hmom p) (coeFn_polynomialEvalLp 𝕜 hmom q)

/-- The squared norm of the class of a real polynomial is its pairing with itself. -/
theorem norm_sq_eq_pairing {𝕜 : Type*} [RCLike 𝕜] {q : ℝ[X]} {u : Lp 𝕜 2 μ}
    (hu : u =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 (q.eval x)) : ‖u‖ ^ 2 = pairing μ q q := by
  have h := inner_eq_pairing hu hu
  rw [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem pairing_comm (μ : Measure ℝ) (p q : ℝ[X]) : pairing μ p q = pairing μ q p := by
  simp only [pairing_def, mul_comm]

@[simp]
theorem pairing_zero_left (μ : Measure ℝ) (q : ℝ[X]) : pairing μ 0 q = 0 := by
  simp [pairing_def]

@[simp]
theorem pairing_zero_right (μ : Measure ℝ) (p : ℝ[X]) : pairing μ p 0 = 0 := by
  simp [pairing_def]

@[simp]
theorem pairing_smul_left (μ : Measure ℝ) (c : ℝ) (p q : ℝ[X]) :
    pairing μ (c • p) q = c * pairing μ p q := by
  simp only [pairing_def, eval_smul, smul_eq_mul, mul_assoc, integral_const_mul]

@[simp]
theorem pairing_smul_right (μ : Measure ℝ) (c : ℝ) (p q : ℝ[X]) :
    pairing μ p (c • q) = c * pairing μ p q := by
  rw [pairing_comm, pairing_smul_left, pairing_comm]

@[simp]
theorem pairing_C_mul_left (μ : Measure ℝ) (c : ℝ) (p q : ℝ[X]) :
    pairing μ (C c * p) q = c * pairing μ p q := by
  rw [← smul_eq_C_mul, pairing_smul_left]

@[simp]
theorem pairing_C_mul_right (μ : Measure ℝ) (c : ℝ) (p q : ℝ[X]) :
    pairing μ p (C c * q) = c * pairing μ p q := by
  rw [← smul_eq_C_mul, pairing_smul_right]

/-- Negating the left argument negates the pairing, without a moment hypothesis. -/
@[simp]
theorem pairing_neg_left (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing μ (-p) q = -pairing μ p q := by
  simp only [pairing_def, eval_neg, neg_mul, integral_neg]

/-- Negating the right argument negates the pairing, without a moment hypothesis. -/
@[simp]
theorem pairing_neg_right (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing μ p (-q) = -pairing μ p q := by
  rw [pairing_comm, pairing_neg_left, pairing_comm]

/-- Multiplication by `x` is symmetric for the pairing: `⟨x p, q⟩ = ⟨p, x q⟩`, without a moment
hypothesis. -/
theorem pairing_X_mul (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing μ (X * p) q = pairing μ p (X * q) := by
  simp only [pairing_def, eval_mul, eval_X, mul_assoc, mul_left_comm]

theorem pairing_self_nonneg (μ : Measure ℝ) (q : ℝ[X]) : 0 ≤ pairing μ q q :=
  integral_nonneg fun _ => mul_self_nonneg _

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
include hint

/-- With finite moments, the integrand `p(x) q(x)` of the pairing is integrable. -/
theorem integrable_eval_mul_eval (p q : ℝ[X]) :
    Integrable (fun x => p.eval x * q.eval x) μ := by
  simpa only [eval_mul, id] using
    TauCeti.integrable_eval_of_forall_integrable_pow (g := id) hint (p * q)

/-- With finite moments, the lower integral of `|q|²` is the pairing of `q` with itself. -/
theorem lintegral_enorm_eval_sq (q : ℝ[X]) :
    ∫⁻ x, ‖q.eval x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (pairing μ q q) := by
  have h := integrable_eval_mul_eval hint q q
  simp only [pairing_def, ← abs_mul_abs_self (q.eval _), ← Real.norm_eq_abs, ← sq] at h ⊢
  exact h.lintegral_enorm_pow_eq_ofReal_integral

open scoped ENNReal NNReal in
/-- With finite moments, the pairing of `μ + M δ_a` is `⟨p, q⟩ + M p(a) q(a)`. -/
theorem pairing_add_smul_dirac (a : ℝ) (M : ℝ≥0) (p q : ℝ[X]) :
    pairing (μ + (M : ℝ≥0∞) • Measure.dirac a) p q =
      pairing μ p q + M * (p.eval a * q.eval a) := by
  rw [pairing_add_measure (integrable_eval_mul_eval hint p q)
    (integrable_eval_mul_eval (integrable_pow_smul_dirac M a) p q), pairing_smul_dirac,
    ENNReal.coe_toReal]

/-- With finite moments, every polynomial lies in `Lᵖ(μ)` for every finite exponent `p`. -/
theorem memLp_eval {p : ENNReal} (hp : p ≠ ⊤) (q : ℝ[X]) : MemLp (fun x => q.eval x) p μ :=
  TauCeti.memLp_eval_of_forall_integrable_pow (g := id) (fun x _ _ => norm_pow x _)
    hp hint q

theorem pairing_add_left (p q r : ℝ[X]) :
    pairing μ (p + q) r = pairing μ p r + pairing μ q r := by
  simp only [pairing_def, eval_add, add_mul]
  exact integral_add (integrable_eval_mul_eval hint p r) (integrable_eval_mul_eval hint q r)

theorem pairing_add_right (p q r : ℝ[X]) :
    pairing μ p (q + r) = pairing μ p q + pairing μ p r := by
  rw [pairing_comm, pairing_add_left hint, pairing_comm, pairing_comm μ r]

theorem pairing_sub_left (p q r : ℝ[X]) :
    pairing μ (p - q) r = pairing μ p r - pairing μ q r := by
  simp only [pairing_def, eval_sub, sub_mul]
  exact integral_sub (integrable_eval_mul_eval hint p r) (integrable_eval_mul_eval hint q r)

theorem pairing_sub_right (p q r : ℝ[X]) :
    pairing μ p (q - r) = pairing μ p q - pairing μ p r := by
  rw [pairing_comm, pairing_sub_left hint, pairing_comm, pairing_comm μ r]

/-- **Pythagoras' theorem for the pairing.** With finite moments, `⟨p + q, p + q⟩ = ⟨p, p⟩ + ⟨q, q⟩`
for polynomials `p` and `q` with `⟨p, q⟩ = 0`. -/
theorem pairing_add_self_of_pairing_eq_zero (h : pairing μ p q = 0) :
    pairing μ (p + q) (p + q) = pairing μ p p + pairing μ q q := by
  rw [pairing_add_left hint, pairing_add_right hint, pairing_add_right hint, pairing_comm μ q p, h,
    add_zero, zero_add]

theorem pairing_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) :
    pairing μ (∑ i ∈ s, f i) q = ∑ i ∈ s, pairing μ (f i) q := by
  simp only [pairing_def, eval_finsetSum, Finset.sum_mul]
  exact integral_finsetSum s fun i _ => integrable_eval_mul_eval hint (f i) q

theorem pairing_sum_right {ι : Type*} (s : Finset ι) (p : ℝ[X]) (f : ι → ℝ[X]) :
    pairing μ p (∑ i ∈ s, f i) = ∑ i ∈ s, pairing μ p (f i) := by
  rw [pairing_comm, pairing_sum_left hint]
  exact Finset.sum_congr rfl fun i _ => pairing_comm μ _ _

/-- With finite moments, a polynomial orthogonal to every member of a family of polynomials is
orthogonal to their span. -/
theorem pairing_eq_zero_of_mem_span {ι : Type*} {f : ι → ℝ[X]} {s : Set ι} {r : ℝ[X]}
    (hq : ∀ i ∈ s, pairing μ q (f i) = 0) (hr : r ∈ Submodule.span ℝ (f '' s)) :
    pairing μ q r = 0 := by
  induction hr using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i, hi, rfl⟩ := ht
    exact hq i hi
  | zero => exact pairing_zero_right μ q
  | add t u _ _ ht hu => rw [pairing_add_right hint, ht, hu, add_zero]
  | smul c t _ ht => rw [pairing_smul_right, ht, mul_zero]

omit hint in
/-- A polynomial vanishing on the support of `μ` pairs to zero with every polynomial. -/
theorem pairing_eq_zero_of_forall_mem_support (h : ∀ x ∈ μ.support, p.eval x = 0) (q : ℝ[X]) :
    pairing μ p q = 0 := by
  rw [pairing_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.support_mem_ae] with x hx
  simp [h x hx]

omit hint in
/-- If the support of `μ` is finite, the nodal polynomial `∏_{y ∈ supp μ} (X - y)` vanishes on the
support, so it pairs to zero with every polynomial. -/
theorem pairing_nodal_eq_zero (hfin : μ.support.Finite) (q : ℝ[X]) :
    pairing μ (Lagrange.nodal hfin.toFinset id) q = 0 :=
  pairing_eq_zero_of_forall_mem_support
    (fun _ hx => Lagrange.eval_nodal_at_node (v := id) (hfin.mem_toFinset.2 hx)) q

/-- **Degeneracy of the pairing.** With finite moments, `⟨q, q⟩ = 0` exactly when `q` vanishes on
the support of `μ`. -/
theorem pairing_self_eq_zero_iff : pairing μ q q = 0 ↔ ∀ x ∈ μ.support, q.eval x = 0 := by
  rw [pairing_def, integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _)
    (integrable_eval_mul_eval hint q q),
    Measure.ae_eq_iff_eqOn_support μ (f := fun x => q.eval x * q.eval x) (by fun_prop)
      continuous_zero]
  simp [Set.EqOn]

/-- With finite moments, a polynomial `q` with `⟨q, q⟩ = 0` vanishes `μ`-almost everywhere, so
`∫ f q dμ = 0` for every function `f`. -/
theorem integral_mul_eval_eq_zero_of_pairing_self_eq_zero
    (h : pairing μ q q = 0) (f : ℝ → ℝ) :
    ∫ x, f x * q.eval x ∂μ = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.support_mem_ae] with x hx
  simp [(pairing_self_eq_zero_iff hint).1 h x hx]

/-- **Positivity of the pairing.** For finite moments, `⟨q, q⟩ > 0` for every nonzero `q` whose
degree is less than the number of points of the support of `μ`. -/
theorem pairing_self_pos_of_natDegree_lt (hq : q ≠ 0)
    (hdeg : (q.natDegree : ℕ∞) < μ.support.encard) : 0 < pairing μ q q := by
  refine (pairing_self_nonneg μ q).lt_of_ne fun h => hdeg.not_ge ?_
  have hsub : μ.support ⊆ (q.roots.toFinset : Set ℝ) := fun x hx => by
    simpa [Multiset.mem_toFinset, mem_roots hq] using
      (pairing_self_eq_zero_iff hint).1 h.symm x hx
  calc μ.support.encard ≤ (q.roots.toFinset : Set ℝ).encard := Set.encard_le_encard hsub
    _ = q.roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ q.natDegree := by
      exact_mod_cast (Multiset.toFinset_card_le q.roots).trans (card_roots' q)

end Pairing

/-! ## Orthogonality measures -/

namespace IsOrthogonalityMeasure

variable (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- An orthogonality measure is finite: its moment of order `0` is finite. -/
theorem isFiniteMeasure : IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).1 (by simpa using hμ.integrable_pow 0)

theorem encard_support : μ.support.encard = ⊤ :=
  hμ.support_infinite.encard_eq

theorem natCast_le_encard_support (n : ℕ) : (n : ℕ∞) ≤ μ.support.encard := by
  simp [hμ.encard_support]

/-- Every polynomial is integrable for an orthogonality measure. -/
theorem integrable_eval (q : ℝ[X]) : Integrable (fun x => q.eval x) μ :=
  TauCeti.integrable_eval_of_forall_integrable_pow (g := id) hμ.integrable_pow q

/-- Every polynomial lies in `Lᵖ` of an orthogonality measure, for every finite exponent `p`; in
particular in `L²`. -/
theorem memLp_eval {p : ENNReal} (hp : p ≠ ⊤) (q : ℝ[X]) : MemLp (fun x => q.eval x) p μ :=
  OrthogonalPolynomials.memLp_eval hμ.integrable_pow hp q

/-- For an orthogonality measure, the product of two polynomials is integrable. -/
theorem integrable_eval_mul_eval (p q : ℝ[X]) :
    Integrable (fun x => p.eval x * q.eval x) μ :=
  OrthogonalPolynomials.integrable_eval_mul_eval hμ.integrable_pow p q

/-- **Positive definiteness.** For an orthogonality measure, `⟨q, q⟩ > 0` for every nonzero
polynomial `q`. -/
theorem pairing_self_pos (hq : q ≠ 0) : 0 < pairing μ q q :=
  pairing_self_pos_of_natDegree_lt hμ.integrable_pow hq (by simp [hμ.encard_support])

end IsOrthogonalityMeasure

/-- **Orthogonality measures as positive-definite moment functionals.** A measure with finite
moments is an orthogonality measure iff its pairing is positive definite on `ℝ[X]`. -/
theorem isOrthogonalityMeasure_iff_pairing_self_pos :
    IsOrthogonalityMeasure μ ↔
      (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) ∧ ∀ q : ℝ[X], q ≠ 0 → 0 < pairing μ q q := by
  refine ⟨fun hμ => ⟨hμ.integrable_pow, fun q hq => hμ.pairing_self_pos hq⟩,
    fun ⟨hint, hpos⟩ => ⟨hint, fun hfin => ?_⟩⟩
  exact (hpos _ Lagrange.nodal_ne_zero).ne' (pairing_nodal_eq_zero hfin _)

/-- The pairing of the measure `|r(x)| dμ(x)` is `∫ |r(x)| p(x) q(x) dμ(x)`. -/
theorem pairing_withDensity_abs_eval (μ : Measure ℝ) (r p q : ℝ[X]) :
    pairing (μ.withDensity fun x ↦ ENNReal.ofReal |r.eval x|) p q =
      ∫ x, |r.eval x| * (p.eval x * q.eval x) ∂μ := by
  rw [pairing_def, integral_withDensity_eq_integral_toReal_smul
    r.continuous.abs.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- `⟨Xᵈ p, Xᵈ q⟩` is the pairing of `p` and `q` for the measure `x²ᵈ dμ`. -/
theorem pairing_X_pow_mul_X_pow_mul (μ : Measure ℝ) (d : ℕ) (p q : ℝ[X]) :
    pairing μ (X ^ d * p) (X ^ d * q) =
      pairing (μ.withDensity fun x => ENNReal.ofReal |(X ^ (2 * d) : ℝ[X]).eval x|) p q := by
  rw [pairing_withDensity_abs_eval, pairing_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [eval_mul, eval_pow, eval_X, abs_of_nonneg ((even_two_mul d).pow_nonneg x)]
  ring

/-- If the moment of order `2 k` is not finite, then `⟨Xᵏ, Xᵏ⟩` has the value `0`. -/
theorem pairing_X_pow_self_eq_zero {k : ℕ}
    (h : ¬Integrable (fun x : ℝ => x ^ (2 * k)) μ) : pairing μ (X ^ k) (X ^ k) = 0 := by
  rw [pairing_def]
  simp only [eval_pow, eval_X, ← pow_add, ← two_mul]
  exact integral_undef h

/-- For an orthogonality measure `μ` and a nonzero polynomial `r`, the measure `|r(x)| dμ(x)` is an
orthogonality measure. -/
theorem IsOrthogonalityMeasure.withDensity_abs_eval (hμ : IsOrthogonalityMeasure μ) {r : ℝ[X]}
    (hr : r ≠ 0) :
    IsOrthogonalityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal |r.eval x|) := by
  have hint (q : ℝ[X]) : Integrable (fun x ↦ |r.eval x| * q.eval x) μ := by
    refine (hμ.integrable_eval_mul_eval r q).mono
      (r.continuous.abs.mul q.continuous).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs |_|, abs_abs, Real.norm_eq_abs (eval x r)]
  refine isOrthogonalityMeasure_iff_pairing_self_pos.2 ⟨fun n ↦ ?_, fun q hq ↦ ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul' r.continuous.abs.measurable.ennreal_ofReal
      (by simp)]
    simpa [ENNReal.toReal_ofReal] using hint (X ^ n)
  · have h0 (x : ℝ) : 0 ≤ |r.eval x| * (q.eval x * q.eval x) :=
      mul_nonneg (abs_nonneg _) (mul_self_nonneg _)
    rw [pairing_withDensity_abs_eval]
    refine (integral_nonneg h0).lt_of_ne' fun h ↦ ?_
    -- otherwise `r q` vanishes almost everywhere
    have hae := (integral_eq_zero_iff_of_nonneg h0 (by simpa using hint (q * q))).1 h
    refine (hμ.pairing_self_pos (mul_ne_zero hr hq)).ne' ?_
    rw [pairing_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with x hx
    simp only [Pi.zero_apply, mul_eq_zero, abs_eq_zero, or_self] at hx
    simpa [mul_eq_zero] using hx

/-- For an orthogonality measure `μ`, a nonzero polynomial `r` that is nonnegative almost
everywhere and a nonzero polynomial `p`, the integral `∫ r p² dμ` is positive. -/
theorem IsOrthogonalityMeasure.pairing_mul_self_pos (hμ : IsOrthogonalityMeasure μ) {r : ℝ[X]}
    (hr : r ≠ 0) (hr0 : ∀ᵐ x ∂μ, 0 ≤ r.eval x) (hp : p ≠ 0) : 0 < pairing μ (r * p) p := by
  refine ((hμ.withDensity_abs_eval hr).pairing_self_pos hp).trans_eq ?_
  rw [pairing_withDensity_abs_eval, pairing_def]
  refine integral_congr_ae ?_
  filter_upwards [hr0] with x hx
  rw [abs_of_nonneg hx, eval_mul, mul_assoc]

/-! ## The monic orthogonal polynomials -/

/-- The `n`-th *monic orthogonal polynomial* of `μ`, obtained by Gram–Schmidt from the monomials:
`monic μ n = Xⁿ - ∑_{k<n} (⟨Xⁿ, monic μ k⟩ / ⟨monic μ k, monic μ k⟩) • monic μ k`.

It is monic of degree `n` for every measure (`monic_monic`, `natDegree_monic`). When `μ` has finite
moments, it is orthogonal to every polynomial of lower degree (`pairing_monic_eq_zero`); when
moreover the support has at least `n` points, it is the only monic polynomial of degree `n` that
is (`eq_monic_iff`). -/
noncomputable def monic (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  X ^ n - ∑ k : Fin n,
    (pairing μ (X ^ n) (monic μ k) / pairing μ (monic μ k) (monic μ k)) • monic μ k
decreasing_by exact k.isLt

theorem monic_def (μ : Measure ℝ) (n : ℕ) :
    monic μ n = X ^ n - ∑ k : Fin n,
      (pairing μ (X ^ n) (monic μ k) / pairing μ (monic μ k) (monic μ k)) • monic μ k := by
  rw [monic]

/-- If no moment of order `2 k` with `k < n` is finite, then `monic μ n = Xⁿ`, because all
denominators in the Gram–Schmidt sum are `0`. -/
theorem monic_eq_X_pow {n : ℕ} (h : ∀ k < n, ¬Integrable (fun x : ℝ => x ^ (2 * k)) μ) :
    monic μ n = X ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [monic_def, sub_eq_self]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ih k k.isLt fun j hj => h j (hj.trans k.isLt), pairing_X_pow_self_eq_zero (h k k.isLt),
      div_zero, zero_smul]

/-- If no moment of order `2 k` with `k < d` is finite, then the polynomials `monic μ (d + n)` are
the products of `Xᵈ` with the monic orthogonal polynomials of the measure `x²ᵈ dμ`. -/
theorem monic_add_eq_X_pow_mul {d : ℕ}
    (h : ∀ k < d, ¬Integrable (fun x : ℝ => x ^ (2 * k)) μ) (n : ℕ) :
    monic μ (d + n) = X ^ d *
      monic (μ.withDensity fun x => ENNReal.ofReal |(X ^ (2 * d) : ℝ[X]).eval x|) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [monic_def, Fin.sum_univ_add, Finset.sum_eq_zero fun k _ => ?_, zero_add, monic_def _ n,
      mul_sub, ← pow_add, Finset.mul_sum]
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.val_natAdd, ih k k.isLt, pow_add, pairing_X_pow_mul_X_pow_mul,
        pairing_X_pow_mul_X_pow_mul, mul_smul_comm]
    · rw [Fin.val_castAdd, monic_eq_X_pow fun j hj => h j (hj.trans k.isLt),
        pairing_X_pow_self_eq_zero (h k k.isLt), div_zero, zero_smul]

/-- The Gram–Schmidt recursion read backwards: `Xⁿ` is `monic μ n` plus a combination of the
`monic μ k` with `k < n`. -/
theorem X_pow_eq_monic_add_sum (μ : Measure ℝ) (n : ℕ) :
    X ^ n = monic μ n + ∑ k : Fin n,
      (pairing μ (X ^ n) (monic μ k) / pairing μ (monic μ k) (monic μ k)) • monic μ k := by
  rw [monic_def, sub_add_cancel]

@[simp]
theorem monic_zero (μ : Measure ℝ) : monic μ 0 = 1 := by
  rw [monic_def]
  simp

/-- The first monic orthogonal polynomial is `X` minus the mean `∫ x dμ / μ(ℝ)` of `μ`. -/
theorem monic_one (μ : Measure ℝ) : monic μ 1 = X - C ((∫ x, x ∂μ) / μ.real Set.univ) := by
  rw [monic_def]
  simp [pairing_def, smul_eq_C_mul]

/-- `monic μ n` is monic of degree `n`. -/
private theorem monic_monic_and_natDegree (μ : Measure ℝ) (n : ℕ) :
    (monic μ n).Monic ∧ (monic μ n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hlt : (∑ k : Fin n, (pairing μ (X ^ n) (monic μ k) /
        pairing μ (monic μ k) (monic μ k)) • monic μ k).degree < (X ^ n : ℝ[X]).degree := by
      rw [degree_X_pow, ← mem_degreeLT]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mem_degreeLT.2 ?_)
      rw [degree_eq_natDegree (ih k k.isLt).1.ne_zero, (ih k k.isLt).2]
      exact_mod_cast k.isLt
    rw [monic_def]
    exact ⟨(monic_X_pow n).sub_of_left hlt, by
      rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt), natDegree_X_pow]⟩

/-- `monic μ n` is monic, for every measure `μ`. -/
@[simp]
theorem monic_monic (μ : Measure ℝ) (n : ℕ) : (monic μ n).Monic :=
  (monic_monic_and_natDegree μ n).1

@[simp]
theorem natDegree_monic (μ : Measure ℝ) (n : ℕ) : (monic μ n).natDegree = n :=
  (monic_monic_and_natDegree μ n).2

@[simp]
theorem degree_monic (μ : Measure ℝ) (n : ℕ) : (monic μ n).degree = n := by
  rw [degree_eq_natDegree (monic_monic μ n).ne_zero, natDegree_monic]

theorem monic_ne_zero (μ : Measure ℝ) (n : ℕ) : monic μ n ≠ 0 :=
  (monic_monic μ n).ne_zero

section Orthogonality

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
include hint

/-- The squared norm `⟨monic μ k, monic μ k⟩` is positive while `k` is less than the number of
points of the support. -/
theorem pairing_monic_self_pos {k : ℕ} (hk : (k : ℕ∞) < μ.support.encard) :
    0 < pairing μ (monic μ k) (monic μ k) :=
  pairing_self_pos_of_natDegree_lt hint (monic_ne_zero μ k) (by rwa [natDegree_monic])

/-- The monic orthogonal polynomials are pairwise orthogonal: `⟨monic μ n, monic μ m⟩ = 0` for
`m < n`. (If `⟨monic μ m, monic μ m⟩ = 0`, then `monic μ m` vanishes on the support.) -/
theorem pairing_monic_monic_eq_zero {m n : ℕ} (hmn : m < n) :
    pairing μ (monic μ n) (monic μ m) = 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    -- The lower polynomials `monic μ k`, `k < n`, are pairwise orthogonal by induction.
    have horth : ∀ k : Fin n, k.val ≠ m → pairing μ (monic μ k) (monic μ m) = 0 := by
      intro k hkm
      rcases lt_or_gt_of_ne hkm with hk | hk
      · rw [pairing_comm]
        exact ih m hmn hk
      · exact ih k k.isLt hk
    by_cases h0 : pairing μ (monic μ m) (monic μ m) = 0
    · rw [pairing_comm]
      exact pairing_eq_zero_of_forall_mem_support ((pairing_self_eq_zero_iff hint).1 h0) _
    have hpos := (pairing_self_nonneg μ (monic μ m)).lt_of_ne' h0
    rw [monic_def, pairing_sub_left hint, pairing_sum_left hint,
      Finset.sum_eq_single ⟨m, hmn⟩ (fun k _ hk => by
        rw [pairing_smul_left, horth k fun h => hk (Fin.ext h), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h),
      pairing_smul_left, div_mul_cancel₀ _ hpos.ne', sub_self]

/-- `monic μ n` is orthogonal to the monomials `Xʲ` with `j < n`. -/
theorem pairing_monic_X_pow_eq_zero {j n : ℕ} (hjn : j < n) :
    pairing μ (monic μ n) (X ^ j) = 0 := by
  rw [X_pow_eq_monic_add_sum μ j, pairing_add_right hint, pairing_sum_right hint,
    pairing_monic_monic_eq_zero hint hjn, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [pairing_smul_right, pairing_monic_monic_eq_zero hint (k.isLt.trans hjn), mul_zero]

/-- **Orthogonality.** `monic μ n` is orthogonal to every polynomial of degree less than `n`, as
long as `μ` has finite moments. -/
theorem pairing_monic_eq_zero {n : ℕ} (hq : q.natDegree < n) : pairing μ (monic μ n) q = 0 := by
  rw [q.as_sum_range_C_mul_X_pow, pairing_sum_right hint]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [pairing_C_mul_right,
    pairing_monic_X_pow_eq_zero hint ((Finset.mem_range_succ_iff.1 hi).trans_lt hq), mul_zero]

/-- **Uniqueness.** If the support of `μ` has at least `n` points, then a monic polynomial of
degree `n` orthogonal to every polynomial of lower degree is `monic μ n`. -/
theorem eq_monic {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) (hp : p.Monic)
    (hdeg : p.natDegree = n) (horth : ∀ q : ℝ[X], q.natDegree < n → pairing μ p q = 0) :
    p = monic μ n := by
  by_contra hne
  have hr : p - monic μ n ≠ 0 := sub_ne_zero.2 hne
  have hlt : (p - monic μ n).natDegree < n := by
    have := natDegree_lt_natDegree hr (degree_sub_lt_left
      (by rw [degree_monic, degree_eq_natDegree hp.ne_zero, hdeg]) hp.ne_zero
      (by rw [hp.leadingCoeff, (monic_monic μ n).leadingCoeff]))
    rwa [hdeg] at this
  have hpos := pairing_self_pos_of_natDegree_lt hint hr ((Nat.cast_lt.2 hlt).trans_le hn)
  rw [pairing_sub_left hint, horth _ hlt, pairing_monic_eq_zero hint hlt, sub_zero] at hpos
  exact hpos.ne rfl

/-- **Characterization of the monic orthogonal polynomials.** If `μ` has finite moments and its
support has at least `n` points, then `monic μ n` is the unique monic polynomial of degree `n`
orthogonal to every polynomial of lower degree. -/
theorem eq_monic_iff {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    p = monic μ n ↔
      p.Monic ∧ p.natDegree = n ∧ ∀ q : ℝ[X], q.natDegree < n → pairing μ p q = 0 := by
  refine ⟨?_, fun ⟨hp, hdeg, horth⟩ => eq_monic hint hn hp hdeg horth⟩
  rintro rfl
  exact ⟨monic_monic μ n, natDegree_monic μ n, fun q hq => pairing_monic_eq_zero hint hq⟩

/-- **The last polynomial of a finite system.** If the support of `μ` has exactly `n` points,
then `monic μ n` vanishes on the support. -/
theorem eval_monic_eq_zero_of_mem_support {n : ℕ} (hn : μ.support.encard = n) {x : ℝ}
    (hx : x ∈ μ.support) : (monic μ n).eval x = 0 := by
  -- `monic μ n` is the product of the `X - y` over the support points `y`, by uniqueness
  have hfin := Set.finite_of_encard_eq_coe hn
  have hdeg : (Lagrange.nodal hfin.toFinset id).natDegree = n := by
    rw [Lagrange.natDegree_nodal]
    exact_mod_cast hfin.encard_eq_coe_toFinset_card.symm.trans hn
  rw [← eq_monic hint hn.ge Lagrange.nodal_monic hdeg fun q _ => pairing_nodal_eq_zero hfin q]
  exact Lagrange.eval_nodal_at_node (v := id) (hfin.mem_toFinset.2 hx)

end Orthogonality

/-! ## Examples of orthogonality measures -/

/-- A nonzero measure vanishing on singletons has infinite support, so finite moments
suffice for it to be an orthogonality measure. -/
theorem isOrthogonalityMeasure_of_ne_zero [NullSingletonClass μ] (hμ : μ ≠ 0)
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) : IsOrthogonalityMeasure μ := by
  refine ⟨hint, fun hfin => hμ ?_⟩
  rw [← Measure.measure_univ_eq_zero, ← Set.union_compl_self μ.support]
  exact measure_union_null (hfin.measure_zero μ) Measure.measure_compl_support

/-- **Weights.** A weight `w` on a set `s` with `0 < ∫_s w` and every moment `∫_s |x|ⁿ w(x) dx`
finite gives an orthogonality measure `w(x) dx` on `s`. The weight need not be nonnegative: the
measure has density `max(w, 0)`, which inherits both conditions from `w`. -/
theorem isOrthogonalityMeasure_withDensity {s : Set ℝ} {w : ℝ → ℝ} (hpos : 0 < ∫ x in s, w x)
    (hmom : ∀ n : ℕ, IntegrableOn (fun x => |x| ^ n * w x) s) :
    IsOrthogonalityMeasure ((volume.restrict s).withDensity fun x => ENNReal.ofReal (w x)) := by
  have hw : IntegrableOn w s := by simpa using hmom 0
  have hf : AEMeasurable (fun x => ENNReal.ofReal (w x)) (volume.restrict s) :=
    hw.aemeasurable.ennreal_ofReal
  refine isOrthogonalityMeasure_of_ne_zero ?_ (fun n => ?_)
  · rw [ne_eq, withDensity_eq_zero_iff hf]
    exact fun h0 => hpos.not_ge (integral_nonpos_of_ae (h0.mono fun x hx => by simpa using hx))
  · rw [integrable_withDensity_iff_integrable_smul₀' hf
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (hmom n).norm.mono' (hf.ennreal_toReal.aestronglyMeasurable.smul
      (continuous_pow n).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal', norm_smul, norm_mul, norm_pow, Real.norm_eq_abs, abs_abs,
      abs_of_nonneg (le_max_right (w x) 0)]
    rw [mul_comm]
    gcongr
    exact max_le (le_abs_self _) (abs_nonneg _)

/-- Lebesgue measure on a nondegenerate compact interval, the orthogonality measure of the Legendre
polynomials on `[-1, 1]`, is an orthogonality measure. -/
theorem isOrthogonalityMeasure_volume_restrict_Icc {a b : ℝ} (hab : a < b) :
    IsOrthogonalityMeasure (volume.restrict (Set.Icc a b)) := by
  simpa using isOrthogonalityMeasure_withDensity (s := Set.Icc a b) (w := fun _ => 1)
    (by simp [hab]) fun n => (by fun_prop : Continuous fun x : ℝ => |x| ^ n * 1).integrableOn_Icc

section Discrete

open Set
open scoped ENNReal NNReal

/-- Positive weights `w x` at the points `x` of an infinite set `X` with finite moments
`Σ_x |x|ⁿ w x < ∞` give an orthogonality measure `Σ_{x ∈ X} w x δ_x` (DLMF 18.2.2, 18.2.4). -/
theorem isOrthogonalityMeasure_sum_dirac {X : Set ℝ} (hX : X.Infinite) (w : ℝ → ℝ≥0)
    (hw : ∀ x ∈ X, 0 < w x) (hmom : ∀ n : ℕ, Summable fun x : X => |(x : ℝ)| ^ n * w x) :
    IsOrthogonalityMeasure (Measure.sum fun x : X => (w x : ℝ≥0∞) • Measure.dirac (x : ℝ)) := by
  refine ⟨fun n => ?_, ?_⟩
  · refine (by fun_prop : StronglyMeasurable fun x : ℝ => x ^ n).integrable_sum_dirac
      (fun _ => ENNReal.coe_ne_top) ?_
    simpa [mul_comm] using hmom n
  · refine hX.mono fun x hx => ?_
    exact Measure.mem_support_sum_smul_dirac (fun y : X => (y : ℝ))
      (c := fun y : X => (w y : ℝ≥0∞)) (i := ⟨x, hx⟩) (by simpa using (hw x hx).ne')

/-- The pairing of a weighted sum of Dirac masses at the points of a set `S` is the weighted sum
`Σ_{x ∈ S} w x p(x) q(x)` of the values (DLMF 18.2.2). Both sides are `0` when the sum does not
converge absolutely. -/
theorem pairing_sum_dirac (S : Set ℝ) (w : ℝ → ℝ≥0) (p q : ℝ[X]) :
    pairing (Measure.sum fun x : S => (w x : ℝ≥0∞) • Measure.dirac (x : ℝ)) p q =
      ∑' x : S, w x * (p.eval (x : ℝ) * q.eval (x : ℝ)) := by
  set f : ℝ → ℝ := fun x => p.eval x * q.eval x
  rw [pairing_def]
  by_cases hf : Integrable f (Measure.sum fun x : S => (w x : ℝ≥0∞) • Measure.dirac (x : ℝ))
  · rw [integral_sum_measure hf]
    refine tsum_congr fun x => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]
  · rw [integral_undef hf, tsum_eq_zero_of_not_summable]
    refine fun hs => hf <| (by fun_prop : StronglyMeasurable f).integrable_sum_dirac
      (fun _ => ENNReal.coe_ne_top) ?_
    simpa [f, norm_mul] using hs.norm

end Discrete

/-- The Stieltjes measure of a Stieltjes function `α` is an orthogonality measure exactly when it
has finite moments and `α` has infinitely many points of increase, the points `x` with
`α a < α b` whenever `a < x < b` (Andrews–Askey–Roy, §5.2, p. 244; DLMF 18.2.4_5). -/
theorem isOrthogonalityMeasure_stieltjesFunction_measure_iff (α : StieltjesFunction ℝ) :
    IsOrthogonalityMeasure α.measure ↔
      (∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) α.measure) ∧
        {x | ∀ a b, a < x → x < b → α a < α b}.Infinite := by
  rw [← α.support_measure]
  exact ⟨fun h => ⟨h.integrable_pow, h.support_infinite⟩, fun h => ⟨h.1, h.2⟩⟩

end TauCeti.OrthogonalPolynomials
