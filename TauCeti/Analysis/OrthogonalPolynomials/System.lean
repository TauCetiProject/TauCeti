/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.L2Space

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
  `h_n^{-1/2} • monic μ n` with positive leading coefficient.

## Main results

* `integral_sq_sum_mul_eval`: Parseval's identity for finite orthogonal combinations;
  `sum_normSq_mul_sq_le_integral_sq`: Bessel's inequality for finite orthogonal families.
* `IsOrthogonal.pairing_eq`: `⟨p m, p n⟩ = h_n δ_{mn}`, and `IsOrthogonal.tsum_sum_dirac_eq` its
  form for weighted point masses; `normSq_pos_of_natDegree_lt`: `h_n > 0` when `p n ≠ 0` has
  degree less than the number of points of the support, and `IsOrthogonalityMeasure.normSq_pos`
  for an orthogonality measure.
* `IsOrthogonal.pairing_eq_zero_of_natDegree_lt`: `p n` is orthogonal to every polynomial of
  degree `< n`.
* `isOrthogonal_iff`: for an orthogonality measure, the orthogonal systems are the sequences of
  nonzero multiples of `monic μ n`; `IsOrthogonal.eq_C_leadingCoeff_mul_monic` gives the
  multiple, `k_n`, for every `n` up to the number of points of the support.
* `isOrthogonal_monic`: the monic standardization is an orthogonal system.
* `orthonormal_spec`: the orthonormal standardization is an orthogonal system with `h_n = 1` and
  `k_n > 0`.
* `eq_sum_pairing_of_natDegree_lt`: the finite orthogonal expansion
  `q = ∑_{k ≤ deg q} (⟨q, p_k⟩ / h_k) p_k` when `deg q` is less than the number of points of the
  support; `eq_sum_pairing` for an orthogonality measure.
* `IsOrthogonal.nextCoeff_zero`, `IsOrthogonal.nextCoeff_succ`: `k'₀ = 0`, and `k'_{n+1}` is the
  coefficient of `xⁿ` in `p (n + 1)`.
* `IsOrthogonal.coeff_self`: the coefficient of `xⁿ` in `p n` is its leading coefficient `k_n`.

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
a nonzero polynomial of degree exactly `n` and `⟨p m, p n⟩ = 0` whenever `m ≠ n`
(DLMF 18.2.1–18.2.4_5). -/
structure IsOrthogonal (μ : Measure ℝ) (p : ℕ → ℝ[X]) : Prop where
  /-- `p n` has degree `n`. -/
  natDegree_eq : ∀ n, (p n).natDegree = n
  /-- `p n` is nonzero. -/
  ne_zero : ∀ n, p n ≠ 0
  /-- Distinct members of the system are orthogonal. -/
  pairing_eq_zero : ∀ m n, m ≠ n → pairing μ (p m) (p n) = 0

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

/-- `h₀` of the monic system is `μ.real Set.univ = (μ Set.univ).toReal`: the total mass `μ(ℝ)`
when `μ` is finite, and `0` when it is infinite. -/
@[simp]
theorem normSq_monic_zero (μ : Measure ℝ) : normSq μ (monic μ) 0 = μ.real Set.univ := by
  simp [normSq_def, pairing_def]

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

/-- **Parseval's identity for a finite combination.** For square-integrable polynomials
that are pairwise orthogonal on `s`, `∫ (∑ k ∈ s, c_k p_k)² dμ = ∑ k ∈ s, c_k² h_k`. -/
theorem integral_sq_sum_mul_eval {s : Finset ℕ}
    (hint : ∀ k ∈ s, MemLp (fun x ↦ (p k).eval x) 2 μ)
    (hp : Set.Pairwise ↑s fun i j ↦ pairing μ (p i) (p j) = 0) (c : ℕ → ℝ) :
    ∫ x, (∑ k ∈ s, c k * (p k).eval x) ^ 2 ∂μ = ∑ k ∈ s, c k ^ 2 * normSq μ p k := by
  rw [TauCeti.integral_sq_sum_of_pairwise_integral_mul_eq_zero
    (fun k hk ↦ (hint k hk).const_mul (c k)) (fun i hi j hj hij ↦ by
      simp_rw [mul_mul_mul_comm, integral_const_mul, ← pairing_def, hp hi hj hij, mul_zero])]
  simp_rw [mul_pow, integral_const_mul, normSq_def, pairing_def, sq]

/-- **Bessel's inequality.** For any finite pairwise orthogonal family of polynomials and
`f ∈ L²(μ)`, `∑ k ∈ s, h_k ((∫ f p_k dμ) / h_k)² ≤ ∫ f² dμ`
(Andrews–Askey–Roy, Corollary 5.7.2). No moment hypothesis is needed: when `h_k = 0` its
summand is zero, and otherwise `p_k` is square integrable. -/
theorem sum_normSq_mul_sq_le_integral_sq {s : Finset ℕ}
    (hp : Set.Pairwise ↑s fun i j ↦ pairing μ (p i) (p j) = 0) {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    ∑ k ∈ s, normSq μ p k * ((∫ y, f y * (p k).eval y ∂μ) / normSq μ p k) ^ 2 ≤
      ∫ x, f x ^ 2 ∂μ := by
  let c := fun k ↦ (∫ y, f y * (p k).eval y ∂μ) / normSq μ p k
  have hmem (k : ℕ) : MemLp (fun x ↦ c k * (p k).eval x) 2 μ := by
    by_cases h0 : normSq μ p k = 0
    · simp [c, h0]
    · have hpk : MemLp (fun x ↦ (p k).eval x) 2 μ :=
        (p k).continuous.aestronglyMeasurable.memLp_two_of_integral_norm_sq_ne_zero (by
          simpa only [Real.norm_eq_abs, sq_abs, normSq_def, pairing_def, ← sq] using h0)
      exact hpk.const_mul (c k)
  have hc (k : ℕ) : c k * (∫ y, f y * (p k).eval y ∂μ) = normSq μ p k * c k ^ 2 := by
    dsimp [c]
    by_cases h0 : normSq μ p k = 0
    · simp [h0]
    · field_simp
  have hS := memLp_finsetSum s fun k _ ↦ hmem k
  have hparseval := TauCeti.integral_sq_sum_of_pairwise_integral_mul_eq_zero
    (X := fun k x ↦ c k * (p k).eval x) (s := s) (fun k (_ : k ∈ s) ↦ hmem k)
    (fun i hi j hj hij ↦ by
      have horth : pairing μ (C (c i) * p i) (C (c j) * p j) = 0 := by
        rw [pairing_C_mul_left, pairing_C_mul_right, hp hi hj hij, mul_zero, mul_zero]
      simpa only [pairing_def, eval_mul, eval_C] using horth)
  have hnorm : ∫ x, (∑ k ∈ s, c k * (p k).eval x) ^ 2 ∂μ =
      ∑ k ∈ s, normSq μ p k * c k ^ 2 := by
    simp_rw [mul_pow, integral_const_mul] at hparseval
    simpa only [normSq_def, pairing_def, sq, mul_comm] using hparseval
  have hcross : ∫ x, f x * (∑ k ∈ s, c k * (p k).eval x) ∂μ =
      ∑ k ∈ s, normSq μ p k * c k ^ 2 := by
    simp_rw [Finset.mul_sum, mul_left_comm (f _)]
    rw [integral_finsetSum s fun k _ ↦ by
      have hi : Integrable (fun x ↦ f x * (c k * (p k).eval x)) μ :=
        hf.integrable_mul (hmem k)
      simpa only [mul_left_comm] using hi]
    simp_rw [integral_const_mul, hc]
  have hex (x : ℝ) : (f x - ∑ k ∈ s, c k * (p k).eval x) ^ 2 =
      f x ^ 2 + (∑ k ∈ s, c k * (p k).eval x) ^ 2 -
        2 * (f x * ∑ k ∈ s, c k * (p k).eval x) := by ring
  have hnonneg := integral_nonneg (μ := μ) fun x ↦
    sq_nonneg (f x - ∑ k ∈ s, c k * (p k).eval x)
  simp_rw [hex] at hnonneg
  have h12 : Integrable (fun x ↦ f x ^ 2 + (∑ k ∈ s, c k * (p k).eval x) ^ 2) μ :=
    hf.integrable_sq.add hS.integrable_sq
  have h3 : Integrable (fun x ↦ f x * ∑ k ∈ s, c k * (p k).eval x) μ := hf.integrable_mul hS
  rw [integral_sub h12 (h3.const_mul 2), integral_add hf.integrable_sq hS.integrable_sq,
    integral_const_mul, hnorm, hcross] at hnonneg
  linarith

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
  · rw [normSq_def, orthonormal_def, pairing_C_mul_left, pairing_C_mul_right, ← normSq_def,
      ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos n).le, inv_mul_cancel₀ (hpos n).ne']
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
