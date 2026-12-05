/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import Mathlib.Analysis.Real.Sqrt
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
  `h_n^{-1/2} • monic μ n` with positive leading coefficient.

## Main results

* `IsOrthogonal.pairing_eq`: `⟨p m, p n⟩ = h_n δ_{mn}`, and `IsOrthogonal.tsum_sum_dirac_eq` its
  form for weighted point masses; `IsOrthogonalityMeasure.normSq_pos`: `h_n > 0`.
* `IsOrthogonal.pairing_eq_zero_of_natDegree_lt`: `p n` is orthogonal to every polynomial of
  degree `< n`.
* `isOrthogonal_iff`: for an orthogonality measure, the orthogonal systems are the sequences of
  nonzero multiples of `monic μ n`; `IsOrthogonal.eq_C_leadingCoeff_mul_monic` gives the
  multiple, `k_n`.
* `isOrthogonal_monic`: the monic standardization is an orthogonal system.
* `orthonormal_spec`: the orthonormal standardization is an orthogonal system with `h_n = 1` and
  `k_n > 0`.
* `eq_sum_pairing`: the finite orthogonal expansion `q = ∑_{k ≤ deg q} (⟨q, p_k⟩ / h_k) p_k`.
* `IsOrthogonal.nextCoeff_zero`, `IsOrthogonal.nextCoeff_succ`: `k'₀ = 0`, and `k'_{n+1}` is the
  coefficient of `xⁿ` in `p (n + 1)`.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  §2 (Definition 2.2, Theorem 2.2 and its corollary).
* *NIST Digital Library of Mathematical Functions*, §18.2(iii), 18.2.5–18.2.7.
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

/-- `h₀` of the monic system is the total mass `μ(ℝ)`. -/
@[simp]
theorem normSq_monic_zero (μ : Measure ℝ) : normSq μ (monic μ) 0 = μ.real Set.univ := by
  simp [normSq_def, pairing_def]

/-- The leading coefficient `k_n` of the orthonormal polynomial is `h_n^{-1/2}`, `h_n` being the
squared norm of `monic μ n`. -/
@[simp]
theorem leadingCoeff_orthonormal (μ : Measure ℝ) (n : ℕ) :
    (orthonormal μ n).leadingCoeff = (Real.sqrt (normSq μ (monic μ) n))⁻¹ :=
  (monic_monic μ n).leadingCoeff_C_mul _

/-- The orthonormal polynomial of degree `0` is the constant `μ(ℝ)^{-1/2}`. -/
theorem orthonormal_zero (μ : Measure ℝ) :
    orthonormal μ 0 = C (Real.sqrt (μ.real Set.univ))⁻¹ := by
  simp [orthonormal_def]

/-- For an orthogonality measure, every nonzero member of a sequence of polynomials has positive
squared norm `h_n > 0`. -/
theorem IsOrthogonalityMeasure.normSq_pos (hμ : IsOrthogonalityMeasure μ) {n : ℕ}
    (hn : p n ≠ 0) : 0 < normSq μ p n :=
  hμ.pairing_self_pos hn

/-- With finite moments, a polynomial orthogonal to every member of a family of polynomials is
orthogonal to their span. -/
theorem pairing_eq_zero_of_mem_span (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ)
    {ι : Type*} {f : ι → ℝ[X]} {s : Set ι} {r : ℝ[X]} (hq : ∀ i ∈ s, pairing μ q (f i) = 0)
    (hr : r ∈ Submodule.span ℝ (f '' s)) : pairing μ q r = 0 := by
  induction hr using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i, hi, rfl⟩ := ht
    exact hq i hi
  | zero => exact pairing_zero_right μ q
  | add t u _ _ ht hu => rw [pairing_add_right hint, ht, hu, add_zero]
  | smul c t _ ht => rw [pairing_smul_right, ht, mul_zero]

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

/-- **Standardization.** For an orthogonality measure, the `n`-th member of an orthogonal system is
its leading coefficient `k_n` times the monic orthogonal polynomial `monic μ n`. -/
theorem eq_C_leadingCoeff_mul_monic (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    p n = C (p n).leadingCoeff * monic μ n := by
  have hlc : (p n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hp.ne_zero n)
  have hmon : (C (p n).leadingCoeff⁻¹ * p n).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  rw [← eq_monic hμ.integrable_pow (hμ.natCast_le_encard_support n) hmon
      (by rw [natDegree_C_mul (inv_ne_zero hlc), hp.natDegree_eq]) fun r hr => by
        rw [pairing_C_mul_left, hp.pairing_eq_zero_of_natDegree_lt hμ.integrable_pow hr,
          mul_zero],
    ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]

/-- `k'₀ = 0`: the next coefficient of the constant `p 0` is `0`. Not a `simp` lemma, since its
left side does not determine the measure `μ`. -/
theorem nextCoeff_zero : (p 0).nextCoeff = 0 :=
  nextCoeff_eq_zero.2 (Or.inl (hp.natDegree_eq 0))

/-- `k'_{n+1}` is the coefficient of `xⁿ` in `p (n + 1)`. -/
theorem nextCoeff_succ (n : ℕ) : (p (n + 1)).nextCoeff = (p (n + 1)).coeff n := by
  rw [nextCoeff_of_natDegree_pos (by rw [hp.natDegree_eq]; exact n.succ_pos), hp.natDegree_eq,
    Nat.add_sub_cancel]

end IsOrthogonal

/-- **Orthogonal systems are the standardizations of the monic one.** For an orthogonality measure
`μ`, a sequence of polynomials is an orthogonal system iff each member is a nonzero multiple of
the monic orthogonal polynomial of the same degree (Chihara, Ch. I, Definition 2.2 and the
corollary to Theorem 2.2). -/
theorem isOrthogonal_iff (hμ : IsOrthogonalityMeasure μ) (p : ℕ → ℝ[X]) :
    IsOrthogonal μ p ↔ ∀ n, ∃ c : ℝ, c ≠ 0 ∧ p n = C c * monic μ n := by
  refine ⟨fun hp n => ⟨_, leadingCoeff_ne_zero.2 (hp.ne_zero n),
    hp.eq_C_leadingCoeff_mul_monic hμ n⟩, fun h => ?_⟩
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

/-- **Finite orthogonal expansion.** For an orthogonality measure and an orthogonal system `p`,
every polynomial is `q = ∑_{k ≤ deg q} (⟨q, p_k⟩ / h_k) p_k` (Chihara, Ch. I, Theorem 2.2). -/
theorem eq_sum_pairing (hμ : IsOrthogonalityMeasure μ) (hp : IsOrthogonal μ p) (q : ℝ[X]) :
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
    rw [pairing_sub_left hμ.integrable_pow, pairing_sum_left hμ.integrable_pow,
      Finset.sum_eq_single j (fun k _ hkj => by
        rw [pairing_C_mul_left, hp.pairing_eq_zero k j hkj, mul_zero])
        (fun h => absurd (Finset.mem_range.2 hj) h), pairing_C_mul_left, ← normSq_def,
      div_mul_cancel₀ _ (hμ.normSq_pos (hp.ne_zero j)).ne', sub_self]
  have hrr : pairing μ r r = 0 :=
    pairing_eq_zero_of_mem_span hμ.integrable_pow horth hmem
  by_contra hne
  exact (hμ.pairing_self_pos (sub_ne_zero.2 hne)).ne' hrr

end TauCeti.OrthogonalPolynomials
