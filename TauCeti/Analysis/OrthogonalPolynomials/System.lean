/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Sequence

/-!
# Orthogonal systems, their constants and the orthonormal polynomials

A sequence of real polynomials `p 0, p 1, …` is an *orthogonal system* for a measure `μ` on `ℝ`
(`IsOrthogonal μ p`) if `p n` has degree exactly `n`, is nonzero, and `⟨p m, p n⟩ = 0` for
`m ≠ n`, where `⟨p, q⟩ = ∫ p q dμ` is the pairing of `TauCeti.OrthogonalPolynomials.pairing`.
For an orthogonality measure the orthogonal systems are exactly the sequences `c_n • monic μ n`
with `c_n ≠ 0`: an orthogonal system is determined by its standardization, the choice of the
leading coefficients `k_n`. This file sets up the constants of a system (DLMF 18.2.5–18.2.7):
the squared norms `h_n = ⟨p n, p n⟩`, the moments `h'_n = ∫ x p_n(x)² dμ` (DLMF's h-tilde), the
leading coefficient `k_n` and the next coefficient `k'_n` (Mathlib's `nextCoeff`), and the two
standardizations used throughout: the monic one, `monic μ`, and the orthonormal one,
`orthonormal μ`.

## Main definitions

* `TauCeti.OrthogonalPolynomials.IsOrthogonal μ p`: `p` is an orthogonal system for `μ`.
* `TauCeti.OrthogonalPolynomials.normSq μ p n`: the squared norm `h_n = ⟨p n, p n⟩`.
* `TauCeti.OrthogonalPolynomials.normSqX μ p n`: the moment `h'_n = ∫ x p_n(x)² dμ(x)`.
* `TauCeti.OrthogonalPolynomials.orthonormal μ n`: the orthonormal polynomial
  `h_n^{-1/2} • monic μ n`, with positive leading coefficient for an orthogonality measure; it is
  `0` when the squared norm `h_n` of `monic μ n` is `0`.

## Main results

* `IsOrthogonal.pairing_eq`: `⟨p m, p n⟩ = h_n δ_{mn}`, and `IsOrthogonal.tsum_sum_dirac_eq` its
  form for weighted point masses; `normSq_pos_of_natDegree_lt`: for finite moments, `h_n > 0` when
  `p n ≠ 0` has degree less than the number of points of the support, and
  `IsOrthogonalityMeasure.normSq_pos` for an orthogonality measure.
* `normSq_C_mul`, `normSqX_C_mul`: both moments scale quadratically, even at scale zero.
* `IsOrthogonal.normSq_eq_zero_iff`: with finite moments, vanishing is equivalent to the
  support having at most `n` points for any orthogonal system.
* `normSq_monic_eq_zero_iff`, `normSq_monic_pos_iff`: for finite moments and `p n = monic μ n`,
  `h_n = 0` exactly when the support has at most `n` points, and then `orthonormal μ n = 0`
  (`orthonormal_eq_zero_of_encard_le`).
* `normSq_orthonormal_of_lt_encard`, `monic_eq_C_sqrt_mul_orthonormal`: for finite moments, when the
  support has more than `n` points, `orthonormal μ n` has squared norm `1` and
  `monic μ n = √h_n • orthonormal μ n`.
* `IsOrthogonal.pairing_eq_zero_of_natDegree_lt`: for finite moments, `p n` is orthogonal to every
  polynomial of degree `< n`.
* `isOrthogonal_iff`: for an orthogonality measure, the orthogonal systems are the sequences of
  nonzero multiples of `monic μ n`; `IsOrthogonal.eq_C_leadingCoeff_mul_monic` gives, for finite
  moments, the multiple, `k_n`, for every `n` up to the number of points of the support.
* `isOrthogonal_monic`: for finite moments, the monic standardization is an orthogonal system.
* `orthonormal_spec`: for an orthogonality measure, the orthonormal standardization is an orthogonal
  system with `h_n = 1` and `k_n > 0`.
* `eq_sum_pairing_of_natDegree_lt`: for finite moments, the finite orthogonal expansion
  `q = ∑_{k ≤ deg q} (⟨q, p_k⟩ / h_k) p_k` when `deg q` is less than the number of points of the
  support; `eq_sum_pairing` for an orthogonality measure.
* `IsOrthogonal.nextCoeff_zero`, `IsOrthogonal.nextCoeff_succ`: `k'₀ = 0`, and `k'_{n+1}` is the
  coefficient of `xⁿ` in `p (n + 1)`.
* `IsOrthogonal.coeff_self`: the coefficient of `xⁿ` in `p n` is its leading coefficient `k_n`.
* `IsOrthogonal.eq_C_leadingCoeff_zero`: `p 0` is the constant `k_0`.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  §2 (Definition 2.2, Theorem 2.2 and its corollary).
* *NIST Digital Library of Mathematical Functions*, §18.2(iii), 18.2.5–18.2.7.

The finite orthogonal expansion and the orthogonality to lower degrees follow the orthogonal
expansion part of the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/OrthogonalPolynomials/Basic/General.lean` (`expansion`,
`integral_mul_eq_zero_of_degree_lt`), adapted with AI assistance to the present definitions.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]} {q : ℝ[X]}

/-- A sequence of real polynomials `p` is an *orthogonal system* for the measure `μ` if `p n` is
a nonzero polynomial of degree exactly `n` and `⟨p m, p n⟩ = 0` whenever `m ≠ n` (DLMF
18.2.1–18.2.4_5). The definition is meant for measures with finite moments: the pairing is a Bochner
integral, which is `0` when the product is not integrable. -/
structure IsOrthogonal (μ : Measure ℝ) (p : ℕ → ℝ[X]) : Prop where
  /-- `p n` has degree `n`. -/
  natDegree_eq : ∀ n, (p n).natDegree = n
  /-- `p n` is nonzero. -/
  ne_zero : ∀ n, p n ≠ 0
  /-- Distinct members of the system are orthogonal. -/
  pairing_eq_zero : ∀ m n, m ≠ n → pairing μ (p m) (p n) = 0

/-- Reflecting the variable in every polynomial of an orthogonal system gives an orthogonal
system for the pushforward of the measure under negation. -/
theorem IsOrthogonal.comp_neg_X (hp : IsOrthogonal μ p) :
    IsOrthogonal (μ.map (MeasurableEquiv.neg ℝ)) fun n => (p n).comp (-X) := by
  refine ⟨fun n => natDegree_comp_neg_X.trans (hp.natDegree_eq n),
    fun n h => hp.ne_zero n (comp_neg_X_eq_zero_iff.mp h), fun m n hmn => ?_⟩
  rw [pairing_def, integral_map_equiv]
  simpa [eval_comp, pairing_def] using hp.pairing_eq_zero m n hmn

/-- The squared norm `h_n = ⟨p n, p n⟩ = ∫ p_n(x)² dμ(x)` of the `n`-th member of a sequence of
polynomials (DLMF 18.2.5). -/
noncomputable def normSq (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  pairing μ (p n) (p n)

/-- The moment `h'_n = ∫ x p_n(x)² dμ(x)` of the `n`-th member of a sequence of polynomials
(DLMF 18.2.6). -/
noncomputable def normSqX (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  ∫ x, x * (p n).eval x ^ 2 ∂μ

/-- The `n`-th *orthonormal polynomial* `h_n^{-1/2} • monic μ n` of `μ`, where `h_n` is the
squared norm of the monic polynomial `monic μ n`. For an orthogonality measure it has norm `1` and
a positive leading coefficient (`orthonormal_spec`); when `h_n = 0` it is the junk value `0`. -/
noncomputable def orthonormal (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (normSq μ (monic μ) n))⁻¹ * monic μ n

/-- `h_n` is the pairing of `p n` with itself. -/
theorem normSq_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    normSq μ p n = pairing μ (p n) (p n) := (rfl)

/-- Pairing the monic orthogonal polynomial of degree `n` with any monic polynomial of
degree `n` gives its squared norm, since their leading terms cancel. -/
theorem pairing_monic_eq_normSq (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    {n : ℕ} (hq : IsMonicOfDegree q n) :
    pairing μ (monic μ n) q = normSq μ (monic μ) n := by
  by_cases hn : n = 0
  · subst n
    simp [isMonicOfDegree_zero_iff.mp hq, normSq_def]
  have hdeg : (q - monic μ n).natDegree < n :=
    hq.natDegree_sub_lt hn ⟨natDegree_monic μ n, monic_monic μ n⟩
  have h := pairing_monic_eq_zero hint hdeg
  rw [pairing_sub_right hint, sub_eq_zero] at h
  exact h

/-- `h'_n` is the integral of `x p_n(x)²`. -/
theorem normSqX_def (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    normSqX μ p n = ∫ x, x * (p n).eval x ^ 2 ∂μ := (rfl)

/-- The orthonormal polynomial is `monic μ n` divided by the square root of its squared norm. -/
theorem orthonormal_def (μ : Measure ℝ) (n : ℕ) :
    orthonormal μ n = C (Real.sqrt (normSq μ (monic μ) n))⁻¹ * monic μ n := (rfl)

/-- `h_n ≥ 0`, for every measure. -/
theorem normSq_nonneg (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) : 0 ≤ normSq μ p n :=
  pairing_self_nonneg μ (p n)

/-- `h'_n` is the pairing `⟨x p_n, p_n⟩`. -/
theorem normSqX_eq_pairing (μ : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) :
    normSqX μ p n = pairing μ (X * p n) (p n) := by
  simp only [normSqX_def, pairing_def, eval_mul, eval_X, mul_assoc, sq]

/-- Scaling a polynomial by a constant scales its squared norm by the square of the constant. -/
theorem normSq_C_mul {q : ℕ → ℝ[X]} {n : ℕ} {c : ℝ} (h : p n = C c * q n) :
    normSq μ p n = c ^ 2 * normSq μ q n := by
  rw [normSq_def, normSq_def, h, pairing_C_mul_left, pairing_C_mul_right, ← mul_assoc, sq]

/-- The first moment of the squared polynomial obeys the same scaling law. -/
theorem normSqX_C_mul {q : ℕ → ℝ[X]} {n : ℕ} {c : ℝ} (h : p n = C c * q n) :
    normSqX μ p n = c ^ 2 * normSqX μ q n := by
  rw [normSqX_eq_pairing, normSqX_eq_pairing, h, mul_left_comm, pairing_C_mul_left,
    pairing_C_mul_right, ← mul_assoc, sq]

/-- `h₀` of the monic system is `μ.real Set.univ = (μ Set.univ).toReal`: the total mass `μ(ℝ)`
when `μ` is finite, and `0` when it is infinite. -/
@[simp]
theorem normSq_monic_zero (μ : Measure ℝ) : normSq μ (monic μ) 0 = μ.real Set.univ := by
  simp [normSq_def, pairing_def]

/-- For a measure with finite moments, once a squared norm `h_k` of the monic orthogonal polynomials
vanishes, so do all later ones: `monic μ k` vanishes on the support, and `monic μ n` differs from
`X ^ (n - k) * monic μ k` by a polynomial of degree less than `n`. -/
theorem normSq_monic_eq_zero_of_le
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {k n : ℕ} (hk : normSq μ (monic μ) k = 0)
    (hkn : k ≤ n) : normSq μ (monic μ) n = 0 := by
  have hvan := (pairing_self_eq_zero_iff hint).1 ((normSq_def μ (monic μ) k).symm.trans hk)
  have hq : IsMonicOfDegree (X ^ (n - k) * monic μ k) n := by
    simpa [Nat.sub_add_cancel hkn] using
      (isMonicOfDegree_X_pow ℝ (n - k)).mul ⟨natDegree_monic μ k, monic_monic μ k⟩
  rw [← pairing_monic_eq_normSq hint hq, pairing_comm]
  exact pairing_eq_zero_of_forall_mem_support (fun x hx => by simp [hvan x hx]) _

/-- **Vanishing of the squared norms.** For a measure with finite moments, the squared norm
`h_n = ⟨p_n, p_n⟩` of `p_n = monic μ n` vanishes exactly when the support of `μ` has at most `n`
points. -/
theorem normSq_monic_eq_zero_iff (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {n : ℕ} :
    normSq μ (monic μ) n = 0 ↔ μ.support.encard ≤ n := by
  refine ⟨fun h ↦ not_lt.1 fun hlt ↦
    (pairing_monic_self_pos hint hlt).ne' ((normSq_def ..).symm.trans h), fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, μ.support.encard = N :=
    ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h) |>.imp fun _ h ↦
      h.symm
  refine normSq_monic_eq_zero_of_le hint ?_ (by exact_mod_cast hN ▸ h)
  rw [normSq_def]
  exact (pairing_self_eq_zero_iff hint).2 fun x hx ↦ eval_monic_eq_zero_of_mem_support hint hN hx

/-- **Positivity of the squared norms.** For a measure with finite moments, the squared norm `h_n`
of `monic μ n` is positive exactly when the support of `μ` has more than `n` points. -/
theorem normSq_monic_pos_iff (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {n : ℕ} :
    0 < normSq μ (monic μ) n ↔ (n : ℕ∞) < μ.support.encard := by
  rw [(normSq_nonneg μ (monic μ) n).lt_iff_ne', ne_eq, normSq_monic_eq_zero_iff hint, not_le]

/-- The leading coefficient `k_n` of the orthonormal polynomial is `h_n^{-1/2}`, `h_n` being the
squared norm of `monic μ n`. -/
@[simp]
theorem leadingCoeff_orthonormal (μ : Measure ℝ) (n : ℕ) :
    (orthonormal μ n).leadingCoeff = (Real.sqrt (normSq μ (monic μ) n))⁻¹ :=
  (monic_monic μ n).leadingCoeff_C_mul _

/-- The orthonormal polynomial of degree `0` is the constant `m^{-1/2}`, where
`m = μ.real Set.univ = (μ Set.univ).toReal` is the total mass `μ(ℝ)` when `μ` is finite. When
`m = 0` (the zero measure, or a measure of infinite total mass) it is the junk value `0`. -/
@[simp]
theorem orthonormal_zero (μ : Measure ℝ) :
    orthonormal μ 0 = C (Real.sqrt (μ.real Set.univ))⁻¹ := by
  simp [orthonormal_def]

/-- For a measure with finite moments, the orthonormal polynomial is the junk value `0` from the
size of the support on. -/
theorem orthonormal_eq_zero_of_encard_le
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {n : ℕ}
    (hn : μ.support.encard ≤ n) :
    orthonormal μ n = 0 := by
  rw [orthonormal_def, (normSq_monic_eq_zero_iff hint).2 hn, Real.sqrt_zero, inv_zero, C_0,
    zero_mul]

/-- The squared norm of `orthonormal μ n` is `1`, for every measure, except when the squared norm
`h_n` of `monic μ n` is `0`, where `orthonormal μ n` is the junk value `0`. -/
theorem normSq_orthonormal (μ : Measure ℝ) (n : ℕ) :
    normSq μ (orthonormal μ) n = if normSq μ (monic μ) n = 0 then 0 else 1 := by
  rw [normSq_C_mul (orthonormal_def μ n), inv_pow, Real.sq_sqrt (normSq_nonneg _ _ _)]
  split_ifs with h
  · rw [h, mul_zero]
  · exact inv_mul_cancel₀ h

/-- For a measure with finite moments whose support has more than `n` points, `orthonormal μ n`
has squared norm `1`. -/
theorem normSq_orthonormal_of_lt_encard
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) : normSq μ (orthonormal μ) n = 1 := by
  rw [normSq_orthonormal, ite_eq_right ((normSq_monic_pos_iff hint).2 hn).ne']

/-- For a measure with finite moments whose support has more than `n` points,
`monic μ n = √h_n • orthonormal μ n`, where `h_n` is the squared norm of `monic μ n`. -/
theorem monic_eq_C_sqrt_mul_orthonormal
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {n : ℕ}
    (hn : (n : ℕ∞) < μ.support.encard) :
    monic μ n = C √(normSq μ (monic μ) n) * orthonormal μ n := by
  rw [orthonormal_def, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 ((normSq_monic_pos_iff hint).2 hn)).ne', C_1, one_mul]

/-- With finite moments, a nonzero member `p n` of a sequence of polynomials whose degree is less
than the number of points of the support of `μ` has positive squared norm `h_n > 0`. -/
theorem normSq_pos_of_natDegree_lt (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {n : ℕ}
    (hn : p n ≠ 0) (hdeg : ((p n).natDegree : ℕ∞) < μ.support.encard) : 0 < normSq μ p n :=
  pairing_self_pos_of_natDegree_lt hint hn hdeg

/-- For an orthogonality measure, every nonzero member of a sequence of polynomials has positive
squared norm `h_n > 0`. -/
theorem IsOrthogonalityMeasure.normSq_pos (hμ : IsOrthogonalityMeasure μ) {n : ℕ}
    (hn : p n ≠ 0) : 0 < normSq μ p n :=
  hμ.pairing_self_pos hn

namespace IsOrthogonal

variable (hp : IsOrthogonal μ p)
include hp

/-- `p n` has degree `n`. -/
theorem degree_eq (n : ℕ) : (p n).degree = n := by
  rw [degree_eq_natDegree (hp.ne_zero n), hp.natDegree_eq]

/-- **Orthogonality relation.** `⟨p m, p n⟩ = h_n δ_{mn}` (DLMF 18.2.5). -/
theorem pairing_eq (m n : ℕ) : pairing μ (p m) (p n) = if m = n then normSq μ p n else 0 := by
  split_ifs with h
  · rw [h, normSq_def]
  · exact hp.pairing_eq_zero m n h

/-- The `L²` classes of an orthogonal polynomial system are pairwise orthogonal. -/
theorem pairwise_inner_eq_zero {𝕜 : Type*} [RCLike 𝕜] {g : ℕ → Lp 𝕜 2 μ}
    (hg : ∀ n, g n =ᵐ[μ] fun x ↦ algebraMap ℝ 𝕜 ((p n).eval x)) :
    Pairwise fun m n ↦ inner 𝕜 (g m) (g n) = 0 := fun m n hmn ↦ by
  simpa only [hp.pairing_eq_zero m n hmn, RCLike.ofReal_zero] using inner_eq_pairing (hg m) (hg n)

omit hp in
/-- **Orthogonality relation for weighted point masses** (DLMF 18.2.5_5). For the measure
`∑_{x ∈ S} w x δ_x`, the weighted sums `∑_{x ∈ S} w x p_m(x) p_n(x)` vanish for `m ≠ n` and equal
`h_n` for `m = n`. -/
theorem tsum_sum_dirac_eq {S : Set ℝ} {w : ℝ → NNReal}
    (hp : IsOrthogonal (Measure.sum fun x : S => (w x : ENNReal) • Measure.dirac (x : ℝ)) p)
    (m n : ℕ) :
    ∑' x : S, w x * ((p m).eval (x : ℝ) * (p n).eval (x : ℝ)) =
      if m = n then normSq (Measure.sum fun x : S => (w x : ENNReal) • Measure.dirac (x : ℝ)) p n
      else 0 := by
  rw [← pairing_sum_dirac, hp.pairing_eq]

/-- The first `n` members of an orthogonal system span the polynomials of degree `< n`. -/
theorem span_image_Iio (n : ℕ) : Submodule.span ℝ (p '' Set.Iio n) = degreeLT ℝ n :=
  Sequence.span_degreeLT ⟨p, hp.degree_eq⟩ fun i _ => (leadingCoeff_ne_zero.2 (hp.ne_zero i)).isUnit

/-- If the support of `μ` has at most `n` points, then the squared norm `hₙ` of every orthogonal
system is `0`. No moment need be finite; if `pₙ²` is not integrable, then `hₙ = 0` by convention. -/
@[simp] theorem normSq_eq_zero_of_encard_support_le {n : ℕ}
    (hn : μ.support.encard ≤ n) : normSq μ p n = 0 := by
  have hfin : μ.support.Finite := Set.finite_of_encard_le_coe hn
  rw [normSq_def]
  by_cases hi : Integrable (fun x ↦ (p n).eval x * (p n).eval x) μ
  swap
  · rw [pairing_def, integral_undef hi]
  -- On the finite support `pₙ q` is dominated by a multiple of `pₙ²`.
  have hint (q : ℝ[X]) : Integrable (fun x ↦ (p n).eval x * q.eval x) μ := by
    obtain ⟨c, hc⟩ := (hfin.image fun x ↦ ‖q.eval x / (p n).eval x‖).bddAbove
    have hb : ∀ᵐ x ∂μ, ‖q.eval x / (p n).eval x‖ ≤ c := by
      filter_upwards [Measure.support_mem_ae] with x hx using hc ⟨x, hx, rfl⟩
    refine (hi.mul_bdd (Measurable.aestronglyMeasurable (by fun_prop)) hb).congr ?_
    filter_upwards with x
    rw [← sq, ← mul_div_assoc, div_sq_cancel]
  -- So the pairing with `pₙ` is linear, and vanishes on the polynomials of degree less than `n`.
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := pairing μ (p n)
      map_add' := fun q r ↦ by
        simp only [pairing_def, eval_add, mul_add]
        exact integral_add (hint q) (hint r)
      map_smul' := fun c q ↦ pairing_smul_right μ c (p n) q }
  have hLa (q : ℝ[X]) : L q = pairing μ (p n) q := rfl
  have hL : degreeLT ℝ n ≤ L.ker := by
    rw [← hp.span_image_Iio, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hLa]
    exact hp.pairing_eq_zero n k (ne_of_gt hk)
  -- Reduce `pₙ` modulo the nodal polynomial `w` of the support, which vanishes on the support.
  set w := Lagrange.nodal hfin.toFinset (id : ℝ → ℝ)
  have hdeg : w.degree ≤ n := by
    rw [Lagrange.degree_nodal]
    exact_mod_cast hfin.encard_eq_coe_toFinset_card ▸ hn
  have hr : L (p n %ₘ w) = 0 :=
    LinearMap.mem_ker.1 <| hL <| mem_degreeLT.2 <|
      (degree_modByMonic_lt _ Lagrange.nodal_monic).trans_le hdeg
  have hq : L (w * (p n /ₘ w)) = 0 := by
    rw [hLa, pairing_comm]
    refine pairing_eq_zero_of_forall_mem_support (fun x hx ↦ ?_) _
    have h₀ : w.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) (hfin.mem_toFinset.2 hx)
    rw [eval_mul, h₀, zero_mul]
  rw [← hLa]
  calc L (p n) = L (p n %ₘ w + w * (p n /ₘ w)) := by rw [modByMonic_add_div]
    _ = 0 := by rw [map_add, hr, hq, add_zero]

/-- With finite moments, an orthogonal polynomial has zero squared norm exactly when its
degree is at least the cardinality of the support. -/
theorem normSq_eq_zero_iff (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) {n : ℕ} :
    normSq μ p n = 0 ↔ μ.support.encard ≤ n := by
  refine ⟨fun h ↦ le_of_not_gt fun hn ↦ ?_, hp.normSq_eq_zero_of_encard_support_le⟩
  exact (normSq_pos_of_natDegree_lt hint (hp.ne_zero n) (by rwa [hp.natDegree_eq n])).ne' h

/-- With finite moments, a member `p n` of an orthogonal system is orthogonal to every polynomial
of degree `< n` (DLMF §18.2(iii)). -/
theorem pairing_eq_zero_of_natDegree_lt (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    {n : ℕ} (hq : q.natDegree < n) : pairing μ (p n) q = 0 := by
  refine pairing_eq_zero_of_mem_span hint (fun k hk => hp.pairing_eq_zero n k
    (Set.mem_Iio.1 hk).ne') ?_
  rw [hp.span_image_Iio, mem_degreeLT]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hq)

/-- **Standardization.** With finite moments, if the support of `μ` has at least `n` points, the
`n`-th member of an orthogonal system is its leading coefficient `k_n` times the monic orthogonal
polynomial `monic μ n`. -/
theorem eq_C_leadingCoeff_mul_monic (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) :
    p n = C (p n).leadingCoeff * monic μ n := by
  have hlc : (p n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero n)
  have hmon : (C (p n).leadingCoeff⁻¹ * p n).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  rw [← eq_monic hint hn hmon (by rw [natDegree_C_mul (inv_ne_zero hlc), hp.natDegree_eq])
      fun r hr => by rw [pairing_C_mul_left, hp.pairing_eq_zero_of_natDegree_lt hint hr, mul_zero],
    ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]

/-- `k'₀ = 0`: the next coefficient of the constant `p 0` is `0`. Not a `simp` lemma, since its
left side does not determine the measure `μ`. -/
theorem nextCoeff_zero : (p 0).nextCoeff = 0 :=
  nextCoeff_eq_zero.2 (Or.inl (hp.natDegree_eq 0))

/-- `k'_{n+1}` is the coefficient of `xⁿ` in `p (n + 1)`. -/
theorem nextCoeff_succ (n : ℕ) : (p (n + 1)).nextCoeff = (p (n + 1)).coeff n := by
  rw [nextCoeff_of_natDegree_pos (by rw [hp.natDegree_eq]; exact n.succ_pos), hp.natDegree_eq,
    Nat.add_sub_cancel]

/-- The coefficient of `xⁿ` in `p n` is its leading coefficient `k_n`. -/
theorem coeff_self (n : ℕ) : (p n).coeff n = (p n).leadingCoeff :=
  (congrArg (p n).coeff (hp.natDegree_eq n)).symm.trans coeff_natDegree

/-- The constant member `p 0` of an orthogonal system is its leading coefficient `k_0`. -/
theorem eq_C_leadingCoeff_zero : p 0 = C (p 0).leadingCoeff :=
  (eq_C_of_natDegree_eq_zero (hp.natDegree_eq 0)).trans (by rw [hp.coeff_self])

end IsOrthogonal

/-- **Orthogonal systems are the standardizations of the monic one.** For an orthogonality measure
`μ`, a sequence of polynomials is an orthogonal system iff each member is a nonzero multiple of
the monic orthogonal polynomial of the same degree (Chihara, Ch. I, Definition 2.2 and the
corollary to Theorem 2.2). -/
theorem isOrthogonal_iff (hμ : IsOrthogonalityMeasure μ) (p : ℕ → ℝ[X]) :
    IsOrthogonal μ p ↔ ∀ n, ∃ c : ℝ, c ≠ 0 ∧ p n = C c * monic μ n := by
  refine ⟨fun hp n => ⟨_, leadingCoeff_ne_zero.2 (hp.ne_zero n),
    hp.eq_C_leadingCoeff_mul_monic hμ.integrable_pow (hμ.natCast_le_encard_support n)⟩, fun h => ?_⟩
  choose c hc hpc using h
  refine ⟨fun n => by rw [hpc, natDegree_C_mul (hc n), natDegree_monic],
    fun n => by rw [hpc]; exact mul_ne_zero (C_ne_zero.2 (hc n)) (monic_ne_zero μ n),
    fun m n hmn => ?_⟩
  rw [hpc, hpc, pairing_C_mul_left, pairing_C_mul_right]
  rcases hmn.lt_or_gt with h | h
  · rw [pairing_comm, pairing_monic_monic_eq_zero hμ.integrable_pow h, mul_zero, mul_zero]
  · rw [pairing_monic_monic_eq_zero hμ.integrable_pow h, mul_zero, mul_zero]

/-- The monic standardization `k_n = 1`: for a measure with finite moments, the monic orthogonal
polynomials form an orthogonal system. -/
theorem isOrthogonal_monic (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) :
    IsOrthogonal μ (monic μ) where
  natDegree_eq := natDegree_monic μ
  ne_zero := monic_ne_zero μ
  pairing_eq_zero m n hmn := by
    rcases hmn.lt_or_gt with h | h
    · rw [pairing_comm, pairing_monic_monic_eq_zero hint h]
    · exact pairing_monic_monic_eq_zero hint h

/-- **The orthonormal standardization.** For an orthogonality measure, the orthonormal
polynomials form an orthogonal system with `h_n = 1` and positive leading coefficients `k_n`. -/
theorem orthonormal_spec (hμ : IsOrthogonalityMeasure μ) :
    IsOrthogonal μ (orthonormal μ) ∧ (∀ n, normSq μ (orthonormal μ) n = 1) ∧
      ∀ n, 0 < (orthonormal μ n).leadingCoeff := by
  have hpos (n : ℕ) : 0 < normSq μ (monic μ) n := hμ.normSq_pos (monic_ne_zero μ n)
  refine ⟨(isOrthogonal_iff hμ _).2 fun n => ⟨_, (inv_pos.2 (Real.sqrt_pos.2 (hpos n))).ne',
    orthonormal_def μ n⟩, fun n => ?_, fun n => ?_⟩
  · rw [normSq_orthonormal, ite_eq_right (hpos n).ne']
  · rw [leadingCoeff_orthonormal]
    exact inv_pos.2 (Real.sqrt_pos.2 (hpos n))

/-- **Finite orthogonal expansion.** For a measure with finite moments and an orthogonal system
`p`, every polynomial `q` whose degree is less than the number of points of the support of `μ` is
`q = ∑_{k ≤ deg q} (⟨q, p_k⟩ / h_k) p_k` (Chihara, Ch. I, Theorem 2.2). -/
theorem eq_sum_pairing_of_natDegree_lt (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    (hp : IsOrthogonal μ p) (hq : (q.natDegree : ℕ∞) < μ.support.encard) :
    q = ∑ k ∈ Finset.range (q.natDegree + 1), C (pairing μ q (p k) / normSq μ p k) * p k := by
  set r := q - ∑ k ∈ Finset.range (q.natDegree + 1), C (pairing μ q (p k) / normSq μ p k) * p k
  -- `r` lies in the span of `p 0, …, p (deg q)` and is orthogonal to each of them
  have hmem : r ∈ Submodule.span ℝ (p '' Set.Iio (q.natDegree + 1)) := by
    refine sub_mem ?_ (Submodule.sum_mem _ fun k hk => ?_)
    · rw [hp.span_image_Iio, mem_degreeLT]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast q.natDegree.lt_succ_self)
    · rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨k, Set.mem_Iio.2 (Finset.mem_range.1 hk), rfl⟩)
  have horth (j : ℕ) (hj : j < q.natDegree + 1) : pairing μ r (p j) = 0 := by
    have hpos : 0 < normSq μ p j := normSq_pos_of_natDegree_lt hint (hp.ne_zero j)
      (by rw [hp.natDegree_eq]; exact (Nat.cast_le.2 (Nat.lt_succ_iff.1 hj)).trans_lt hq)
    rw [pairing_sub_left hint, pairing_sum_left hint,
      Finset.sum_eq_single j (fun k _ hkj => by
        rw [pairing_C_mul_left, hp.pairing_eq_zero k j hkj, mul_zero])
        (fun h => absurd (Finset.mem_range.2 hj) h), pairing_C_mul_left, ← normSq_def,
      div_mul_cancel₀ _ hpos.ne', sub_self]
  have hrr : pairing μ r r = 0 := pairing_eq_zero_of_mem_span hint horth hmem
  by_contra hne
  have hr : r ≠ 0 := sub_ne_zero.2 hne
  -- `r` has degree at most `deg q`, which is less than the number of points of the support
  rw [hp.span_image_Iio, mem_degreeLT] at hmem
  have hdeg : r.natDegree < q.natDegree + 1 := (natDegree_lt_iff_degree_lt hr).2 hmem
  exact (pairing_self_pos_of_natDegree_lt hint hr
    ((Nat.cast_le.2 (Nat.lt_succ_iff.1 hdeg)).trans_lt hq)).ne' hrr

/-- **Finite orthogonal expansion.** For an orthogonality measure and an orthogonal system `p`,
every polynomial is `q = ∑_{k ≤ deg q} (⟨q, p_k⟩ / h_k) p_k` (Chihara, Ch. I, Theorem 2.2). -/
theorem eq_sum_pairing (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (q : ℝ[X]) :
    q = ∑ k ∈ Finset.range (q.natDegree + 1), C (pairing μ q (p k) / normSq μ p k) * p k :=
  eq_sum_pairing_of_natDegree_lt hμ.integrable_pow hp
    ((Nat.cast_lt.2 q.natDegree.lt_succ_self).trans_le (hμ.natCast_le_encard_support _))

end TauCeti.OrthogonalPolynomials
