/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Orthogonality measures and their monic orthogonal polynomials

A positive measure `μ` on the real line is an *orthogonality measure* if every monomial `xⁿ` is
`μ`-integrable and the support of `μ` is infinite. On the real polynomials it defines the pairing
`⟨p, q⟩ = ∫ p(x) q(x) dμ(x)`, and the two conditions say exactly that this pairing is a
positive-definite inner product: `⟨q, q⟩ > 0` for every nonzero `q`. Gram–Schmidt applied to the
monomials `1, X, X², …` then produces the *monic orthogonal polynomials* `monic μ n`, the unique
monic polynomials of degree `n` orthogonal to every polynomial of lower degree.

The Gram–Schmidt recursion is total: `monic μ n` is defined, and monic of degree `n`, for every
measure. Its orthogonality and uniqueness only need finite moments and a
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

* `pairing_self_eq_zero_iff`: for finite moments, `⟨q, q⟩ = 0` iff `q` vanishes on the support.
* `pairing_self_pos_of_natDegree_lt`: `⟨q, q⟩ > 0` for nonzero `q` with fewer roots than the
  support has points; `IsOrthogonalityMeasure.pairing_self_pos` is the case of an orthogonality
  measure.
* `isOrthogonalityMeasure_iff_pairing_self_pos`: a measure with finite moments is an
  orthogonality measure iff its pairing is positive definite on `ℝ[X]`.
* `monic_monic`, `natDegree_monic`: `monic μ n` is monic of degree `n`, for every `μ`.
* `pairing_monic_eq_zero`: `monic μ n` is orthogonal to every polynomial of degree `< n`.
* `eq_monic_iff`: `monic μ n` is the only monic polynomial of degree `n` with this property.
* `eval_monic_eq_zero_of_mem_support`: on a support of `n` points, `monic μ n` vanishes on the
  support.
* `isOrthogonalityMeasure_withDensity`: a weight with positive integral and finite moments gives an
  orthogonality measure; `isOrthogonalityMeasure_volume_restrict_Icc` is Lebesgue measure on a
  compact interval.
* `isOrthogonalityMeasure_gaussianReal`: a nondegenerate Gaussian is an orthogonality measure.

## References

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

/-! ## The pairing -/

section Pairing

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

theorem pairing_self_nonneg (μ : Measure ℝ) (q : ℝ[X]) : 0 ≤ pairing μ q q :=
  integral_nonneg fun _ => mul_self_nonneg _

variable (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
include hint

/-- With finite moments, the integrand `p(x) q(x)` of the pairing is integrable. -/
theorem integrable_eval_mul_eval (p q : ℝ[X]) :
    Integrable (fun x => p.eval x * q.eval x) μ := by
  simpa only [eval_mul, id] using
    TauCeti.integrable_eval_of_forall_integrable_pow (g := id) hint (p * q)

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

theorem pairing_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) :
    pairing μ (∑ i ∈ s, f i) q = ∑ i ∈ s, pairing μ (f i) q := by
  simp only [pairing_def, eval_finsetSum, Finset.sum_mul]
  exact integral_finsetSum s fun i _ => integrable_eval_mul_eval hint (f i) q

theorem pairing_sum_right {ι : Type*} (s : Finset ι) (p : ℝ[X]) (f : ι → ℝ[X]) :
    pairing μ p (∑ i ∈ s, f i) = ∑ i ∈ s, pairing μ p (f i) := by
  rw [pairing_comm, pairing_sum_left hint]
  exact Finset.sum_congr rfl fun i _ => pairing_comm μ _ _

omit hint in
/-- A polynomial vanishing on the support of `μ` pairs to zero with every polynomial. -/
theorem pairing_eq_zero_of_forall_mem_support (h : ∀ x ∈ μ.support, p.eval x = 0) (q : ℝ[X]) :
    pairing μ p q = 0 := by
  rw [pairing_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Measure.support_mem_ae] with x hx
  simp [h x hx]

/-- **Degeneracy of the pairing.** With finite moments, `⟨q, q⟩ = 0` exactly when `q` vanishes on
the support of `μ`. -/
theorem pairing_self_eq_zero_iff : pairing μ q q = 0 ↔ ∀ x ∈ μ.support, q.eval x = 0 := by
  rw [pairing_def, integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _)
    (integrable_eval_mul_eval hint q q),
    Measure.ae_eq_iff_eqOn_support μ (f := fun x => q.eval x * q.eval x) (by fun_prop)
      continuous_zero]
  simp [Set.EqOn]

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

/-- Every polynomial lies in `L²` of an orthogonality measure. -/
theorem memLp_eval (q : ℝ[X]) : MemLp (fun x => q.eval x) 2 μ :=
  TauCeti.memLp_eval_of_forall_integrable_pow (g := id) (fun x _ _ => norm_pow x _)
    ENNReal.ofNat_ne_top hμ.integrable_pow q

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
  -- the product of `X - x` over the finitely many support points vanishes on the support
  have hPz : ∀ x ∈ μ.support, (Lagrange.nodal hfin.toFinset id).eval x = 0 := fun x hx =>
    Lagrange.eval_nodal_at_node (v := id) (hfin.mem_toFinset.2 hx)
  exact (hpos _ Lagrange.nodal_ne_zero).ne' (pairing_eq_zero_of_forall_mem_support hPz _)

/-! ## The monic orthogonal polynomials -/

/-- The `n`-th *monic orthogonal polynomial* of `μ`, obtained by Gram–Schmidt from the monomials:
`monic μ n = Xⁿ - ∑_{k<n} (⟨Xⁿ, monic μ k⟩ / ⟨monic μ k, monic μ k⟩) • monic μ k`.

It is monic of degree `n` for every measure (`monic_monic`, `natDegree_monic`). When `μ` has finite
moments and at least `n` points in its support, it is orthogonal to every polynomial of lower
degree (`pairing_monic_eq_zero`) and is the only monic polynomial of degree `n` that is
(`eq_monic_iff`). -/
noncomputable def monic (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  X ^ n - ∑ k : Fin n,
    (pairing μ (X ^ n) (monic μ k) / pairing μ (monic μ k) (monic μ k)) • monic μ k
decreasing_by exact k.isLt

theorem monic_def (μ : Measure ℝ) (n : ℕ) :
    monic μ n = X ^ n - ∑ k : Fin n,
      (pairing μ (X ^ n) (monic μ k) / pairing μ (monic μ k) (monic μ k)) • monic μ k := by
  rw [monic]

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
theorem monic_monic (μ : Measure ℝ) (n : ℕ) : (monic μ n).Monic :=
  (monic_monic_and_natDegree μ n).1

@[simp]
theorem natDegree_monic (μ : Measure ℝ) (n : ℕ) : (monic μ n).natDegree = n :=
  (monic_monic_and_natDegree μ n).2

@[simp]
theorem degree_monic (μ : Measure ℝ) (n : ℕ) : (monic μ n).degree = n := by
  rw [degree_eq_natDegree (monic_monic μ n).ne_zero, natDegree_monic]

@[simp]
theorem leadingCoeff_monic (μ : Measure ℝ) (n : ℕ) : (monic μ n).leadingCoeff = 1 :=
  monic_monic μ n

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
`m < n`, as long as the support of `μ` has at least `n` points. -/
theorem pairing_monic_monic_eq_zero {m n : ℕ} (hmn : m < n)
    (hn : (n : ℕ∞) ≤ μ.support.encard) : pairing μ (monic μ n) (monic μ m) = 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    -- The lower polynomials `monic μ k`, `k < n`, are pairwise orthogonal by induction.
    have horth : ∀ k : Fin n, k.val ≠ m → pairing μ (monic μ k) (monic μ m) = 0 := by
      intro k hkm
      rcases lt_or_gt_of_ne hkm with hk | hk
      · rw [pairing_comm]
        exact ih m hmn hk ((Nat.cast_le.2 hmn.le).trans hn)
      · exact ih k k.isLt hk ((Nat.cast_le.2 k.isLt.le).trans hn)
    have hpos := pairing_monic_self_pos hint ((Nat.cast_lt.2 hmn).trans_le hn)
    rw [monic_def, pairing_sub_left hint, pairing_sum_left hint,
      Finset.sum_eq_single ⟨m, hmn⟩ (fun k _ hk => by
        rw [pairing_smul_left, horth k fun h => hk (Fin.ext h), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h),
      pairing_smul_left, div_mul_cancel₀ _ hpos.ne', sub_self]

/-- `monic μ n` is orthogonal to the monomials `Xʲ` with `j < n`, as long as the support of `μ` has
at least `n` points. -/
theorem pairing_monic_X_pow_eq_zero {j n : ℕ} (hjn : j < n)
    (hn : (n : ℕ∞) ≤ μ.support.encard) : pairing μ (monic μ n) (X ^ j) = 0 := by
  rw [X_pow_eq_monic_add_sum μ j, pairing_add_right hint, pairing_sum_right hint,
    pairing_monic_monic_eq_zero hint hjn hn, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [pairing_smul_right, pairing_monic_monic_eq_zero hint (k.isLt.trans hjn) hn, mul_zero]

/-- **Orthogonality.** `monic μ n` is orthogonal to every polynomial of degree less than `n`, as
long as `μ` has finite moments and its support has at least `n` points. -/
theorem pairing_monic_eq_zero {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard)
    (hq : q.natDegree < n) : pairing μ (monic μ n) q = 0 := by
  rw [q.as_sum_range_C_mul_X_pow, pairing_sum_right hint]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← smul_eq_C_mul, pairing_smul_right,
    pairing_monic_X_pow_eq_zero hint ((Finset.mem_range_succ_iff.1 hi).trans_lt hq) hn, mul_zero]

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
      (by rw [hp.leadingCoeff, leadingCoeff_monic]))
    rwa [hdeg] at this
  have hpos := pairing_self_pos_of_natDegree_lt hint hr ((Nat.cast_lt.2 hlt).trans_le hn)
  rw [pairing_sub_left hint, horth _ hlt, pairing_monic_eq_zero hint hn hlt, sub_zero] at hpos
  exact hpos.ne rfl

/-- **Characterization of the monic orthogonal polynomials.** If `μ` has finite moments and its
support has at least `n` points, then `monic μ n` is the unique monic polynomial of degree `n`
orthogonal to every polynomial of lower degree. -/
theorem eq_monic_iff {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    p = monic μ n ↔
      p.Monic ∧ p.natDegree = n ∧ ∀ q : ℝ[X], q.natDegree < n → pairing μ p q = 0 := by
  refine ⟨?_, fun ⟨hp, hdeg, horth⟩ => eq_monic hint hn hp hdeg horth⟩
  rintro rfl
  exact ⟨monic_monic μ n, natDegree_monic μ n, fun q hq => pairing_monic_eq_zero hint hn hq⟩

/-- **The last polynomial of a finite system.** If the support of `μ` has exactly `n` points,
then `monic μ n` vanishes on the support. -/
theorem eval_monic_eq_zero_of_mem_support {n : ℕ} (hn : μ.support.encard = n) {x : ℝ}
    (hx : x ∈ μ.support) : (monic μ n).eval x = 0 := by
  -- `monic μ n` is the product of the `X - y` over the support points `y`, by uniqueness
  have hfin := Set.finite_of_encard_eq_coe hn
  have hPz : ∀ y ∈ μ.support, (Lagrange.nodal hfin.toFinset id).eval y = 0 := fun y hy =>
    Lagrange.eval_nodal_at_node (v := id) (hfin.mem_toFinset.2 hy)
  have hdeg : (Lagrange.nodal hfin.toFinset id).natDegree = n := by
    rw [Lagrange.natDegree_nodal]
    exact_mod_cast hfin.encard_eq_coe_toFinset_card.symm.trans hn
  rw [← eq_monic hint hn.ge Lagrange.nodal_monic hdeg fun q _ =>
    pairing_eq_zero_of_forall_mem_support hPz q]
  exact hPz x hx

end Orthogonality

/-! ## Examples of orthogonality measures -/

/-- **Weights.** A weight `w` on a set `s` with `0 < ∫_s w` and every moment `∫_s |x|ⁿ w(x) dx`
finite gives an orthogonality measure `w(x) dx` on `s`. The weight need not be nonnegative: the
measure has density `max(w, 0)`, which inherits both conditions from `w`. -/
theorem isOrthogonalityMeasure_withDensity {s : Set ℝ} {w : ℝ → ℝ} (hpos : 0 < ∫ x in s, w x)
    (hmom : ∀ n : ℕ, IntegrableOn (fun x => |x| ^ n * w x) s) :
    IsOrthogonalityMeasure ((volume.restrict s).withDensity fun x => ENNReal.ofReal (w x)) := by
  have hw : IntegrableOn w s := by simpa using hmom 0
  have hf : AEMeasurable (fun x => ENNReal.ofReal (w x)) (volume.restrict s) :=
    hw.aemeasurable.ennreal_ofReal
  refine ⟨fun n => ?_, fun hfin => ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul₀' hf
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (hmom n).norm.mono' (hf.ennreal_toReal.aestronglyMeasurable.smul
      (continuous_pow n).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal', norm_smul, norm_mul, norm_pow, Real.norm_eq_abs, abs_abs,
      abs_of_nonneg (le_max_right (w x) 0)]
    rw [mul_comm]
    gcongr
    exact max_le (le_abs_self _) (abs_nonneg _)
  · -- a measure absolutely continuous with respect to `volume` and carried by a finite set is `0`
    have hac : (volume.restrict s).withDensity (fun x => ENNReal.ofReal (w x)) ≪ volume :=
      (withDensity_absolutelyContinuous _ _).trans
        (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    have h0 : (volume.restrict s).withDensity (fun x => ENNReal.ofReal (w x)) = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Set.union_compl_self (Measure.support _)]
      exact measure_union_null (hac (hfin.measure_zero _))
        Measure.measure_compl_support
    rw [withDensity_eq_zero_iff hf] at h0
    exact hpos.not_ge (integral_nonpos_of_ae (h0.mono fun x hx => by simpa using hx))

/-- Lebesgue measure on a nondegenerate compact interval, the orthogonality measure of the Legendre
polynomials on `[-1, 1]`, is an orthogonality measure. -/
theorem isOrthogonalityMeasure_volume_restrict_Icc {a b : ℝ} (hab : a < b) :
    IsOrthogonalityMeasure (volume.restrict (Set.Icc a b)) := by
  simpa using isOrthogonalityMeasure_withDensity (s := Set.Icc a b) (w := fun _ => 1)
    (by simp [hab]) fun n => (by fun_prop : Continuous fun x : ℝ => |x| ^ n * 1).integrableOn_Icc

open ProbabilityTheory in
/-- A Gaussian measure of nonzero variance, the orthogonality measure of the Hermite polynomials,
is an orthogonality measure. -/
theorem isOrthogonalityMeasure_gaussianReal (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    IsOrthogonalityMeasure (gaussianReal m v) where
  integrable_pow n := integrable_pow_of_mem_interior_integrableExpSet (X := id)
    (by simp [integrableExpSet_id_gaussianReal]) n
  support_infinite := by
    simpa [TauCeti.Probability.support_gaussianReal, hv] using Set.infinite_univ

end TauCeti.OrthogonalPolynomials
