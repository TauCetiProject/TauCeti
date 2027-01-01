/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Hankel.PosSemidef
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Markov
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Moments.CompactDeterminacy
import TauCeti.Probability.Moments.Determinacy

/-!
# Representing measures, rank, and singular moment sections

A measure `μ` on `ℝ` *represents* a sequence `m : ℕ → ℝ` up to degree `d` when every power
`x ↦ x ^ k` with `k ≤ d` is `μ`-integrable with `∫ x ^ k ∂μ = m k`
(`TauCeti.RepresentsUpTo`); it represents `m` when this holds in every degree
(`TauCeti.Represents`). The integrability clause matters, since the Bochner integral of a
non-integrable function is `0`: without it the Cauchy measure `dx / (π (1 + x ^ 2))`, whose
support is all of `ℝ`, would represent `1, 0, 0` up to degree `2`.

If `μ` represents `m` up to degree `2 n`, the Riesz functional of `m` is integration against `μ`
on the polynomials of degree at most `2 n`, so the Hankel form of the section of size `n + 1` is
`ξ ⬝ᵥ (hankelMatrix m (n + 1) *ᵥ η) = ∫ p_ξ p_η dμ` for `p_ξ = ∑_{i ≤ n} ξᵢ Xⁱ`. In particular
the section is positive semidefinite, and a vector `ξ` lies in its kernel exactly when `p_ξ`
vanishes on the support of `μ`, because `∫ p_ξ ^ 2 dμ = 0` forces the continuous function `p_ξ`
to vanish on the support. The kernel of the section is thus the kernel of the rectangular
Vandermonde matrix of the support, and the rank of the section is `min (n + 1) |supp μ|`. For a
measure with infinite support every section has full rank, and for a measure with `s` atoms the
sections of size at least `s` have rank `s`.

If the section of size `k + 1` is singular, any two measures representing `m` up to degree
`2 * k` are carried by the roots of a common nonzero polynomial of degree at most `k`.
The finite-support moment determinacy theorem
`TauCeti.Measure.ext_of_forall_lt_card_integral_pow_eq_of_support` then gives uniqueness.

## Main definitions

* `TauCeti.RepresentsUpTo μ m d`: `μ` represents `m` up to degree `d`.
* `TauCeti.Represents μ m`: `μ` represents `m` in every degree.

## Main results

* `TauCeti.Represents.isProbabilityMeasure`: a measure representing `m` with `m 0 = 1` is a
  probability measure.
* `TauCeti.Represents.ae_abs_le`: a measure representing `m` is carried by `[-R, R]` when
  `m (2 * n) ≤ C * R ^ (2 * n)` for all `n`.
* `TauCeti.RepresentsUpTo.integral_eval`: integration against a representing measure is the
  Riesz functional on the polynomials of degree at most `d`.
* `TauCeti.RepresentsUpTo.dotProduct_hankelMatrix_mulVec`: the Hankel form of the section of
  size `n + 1` as an integral.
* `TauCeti.RepresentsUpTo.posSemidef_hankelMatrix`, `TauCeti.Represents.posSemidef_hankel`: the
  Hankel sections, and the infinite Hankel matrix, of a represented sequence are positive
  semidefinite.
* `TauCeti.RepresentsUpTo.hankelMatrix_mulVec_eq_zero_iff`: the kernel of the section consists
  of the coefficient vectors of the polynomials vanishing on the support.
* `TauCeti.RepresentsUpTo.rank_hankelMatrix_eq_min`: the rank of the section of size `n + 1` is
  `min (n + 1) |supp μ|`.
* `TauCeti.rank_hankelMatrix_sum_mul_pow`: the section of size `N` of the moment sequence of
  `∑_{x ∈ s} w x δ_x`, with weights positive on `s`, has rank `min N |s|`.
* `TauCeti.RepresentsUpTo.posDef_hankelMatrix_iff_le_encard`,
  `TauCeti.posDef_hankelMatrix_sum_mul_pow_iff`: the section of size `n + 1` is positive definite
  exactly when the support has at least `n + 1` points.
* `TauCeti.represents_rademacherMeasure`, `TauCeti.represents_volume_restrict_Icc_zero_one`:
  the alternating moments of the fair sign law and the Hilbert moments of the unit interval.
* `TauCeti.represents_dirac`, `TauCeti.represents_zero`, `TauCeti.RepresentsUpTo.add`,
  `TauCeti.RepresentsUpTo.smul`, `TauCeti.RepresentsUpTo.sum`: Dirac masses represent the
  sequences of powers, and representing measures add, scale and sum.
* `TauCeti.represents_sum_smul_dirac`: the atomic measure `∑_{x ∈ s} w x δ_x` represents
  `k ↦ ∑_{x ∈ s} w x * x ^ k`.
* `TauCeti.represents_map_subtypeVal`: the image in `ℝ` of a finite measure on a bounded set
  represents its moment sequence.
* `TauCeti.represents_of_isCompact_support`: a finite measure with compact support represents its
  moment sequence.
* `TauCeti.RepresentsUpTo.rieszFunctional_nonneg`, `TauCeti.Represents.rieszFunctional_nonneg`:
  the Riesz functional of a represented sequence is nonnegative on the polynomials, of degree at
  most `d` in the first case, that are nonnegative almost everywhere;
  `TauCeti.RepresentsUpTo.rieszFunctional_pos`: it is positive on the nonzero ones when the support
  is infinite.
* `TauCeti.Represents.posSemidef_hankel_rieszFunctional_mul_X_pow`: the Hankel matrix of the
  localized sequence `k ↦ ∫ q(x) x ^ k ∂μ` is positive semidefinite when `q ≥ 0` almost everywhere.
* `TauCeti.Represents.eq_of_isCompact`: a measure carried by a compact set is the only measure
  representing its moment sequence.
* `TauCeti.eq_of_representsUpTo_of_not_posDef`: uniqueness of the representing measure for a
  singular moment section.

## References

* K. Schmüdgen, *Ten Lectures on the Moment Problem*, arXiv:2008.12698, Proposition 9.2,
  p. 68, and Proposition 9.10, pp. 71–72 (the rank of a moment section of a finitely atomic
  measure).
* A. Zalar, *The strong truncated Hamburger moment problem with and without gaps*,
  arXiv:2101.00486, Theorem 2.4 (i) (uniqueness in the singular case).
-/

public section

open MeasureTheory Polynomial Matrix
open scoped ENNReal

namespace TauCeti

variable {μ ν : Measure ℝ} {m m' : ℕ → ℝ} {d n : ℕ}

section Defs

/-- The measure `μ` *represents the sequence `m` up to degree `d`*: for every `k ≤ d` the power
`x ↦ x ^ k` is `μ`-integrable and `∫ x ^ k ∂μ = m k`. -/
def RepresentsUpTo (μ : Measure ℝ) (m : ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ k ≤ d, Integrable (fun x : ℝ => x ^ k) μ ∧ ∫ x, x ^ k ∂μ = m k

/-- The measure `μ` *represents the sequence `m`*: every power `x ↦ x ^ k` is `μ`-integrable
and `∫ x ^ k ∂μ = m k`, that is, `m` is the moment sequence of `μ`. -/
def Represents (μ : Measure ℝ) (m : ℕ → ℝ) : Prop :=
  ∀ k, Integrable (fun x : ℝ => x ^ k) μ ∧ ∫ x, x ^ k ∂μ = m k

/-- The defining property of `TauCeti.RepresentsUpTo`. -/
theorem representsUpTo_iff :
    RepresentsUpTo μ m d ↔ ∀ k ≤ d, Integrable (fun x : ℝ => x ^ k) μ ∧ ∫ x, x ^ k ∂μ = m k :=
  Iff.rfl

/-- The defining property of `TauCeti.Represents`. -/
theorem represents_iff :
    Represents μ m ↔ ∀ k, Integrable (fun x : ℝ => x ^ k) μ ∧ ∫ x, x ^ k ∂μ = m k :=
  Iff.rfl

/-- A measure represents `m` exactly when it represents `m` up to every degree. -/
theorem represents_iff_forall_representsUpTo : Represents μ m ↔ ∀ d, RepresentsUpTo μ m d :=
  ⟨fun h _ k _ => h k, fun h k => h k k le_rfl⟩

/-- A measure representing `m` represents it up to every degree. -/
theorem Represents.representsUpTo (h : Represents μ m) (d : ℕ) : RepresentsUpTo μ m d :=
  represents_iff_forall_representsUpTo.mp h d

/-- Representing `m` up to degree `d` implies representing it up to every lower degree. -/
theorem RepresentsUpTo.mono (h : RepresentsUpTo μ m d) {d' : ℕ} (hd : d' ≤ d) :
    RepresentsUpTo μ m d' :=
  fun k hk => h k (hk.trans hd)

/-- The powers of degree at most `d` are integrable against a measure representing a sequence up
to degree `d`. -/
theorem RepresentsUpTo.integrable_pow (h : RepresentsUpTo μ m d) {k : ℕ} (hk : k ≤ d) :
    Integrable (fun x : ℝ => x ^ k) μ :=
  (h k hk).1

/-- A measure representing `m` up to degree `d` is finite. -/
theorem RepresentsUpTo.isFiniteMeasure (h : RepresentsUpTo μ m d) : IsFiniteMeasure μ :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).mp (by
    simpa only [pow_zero] using h.integrable_pow (Nat.zero_le _))

/-- The integral of `x ^ k`, `k ≤ d`, against a measure representing `m` up to degree `d` is
`m k`. -/
theorem RepresentsUpTo.integral_pow (h : RepresentsUpTo μ m d) {k : ℕ} (hk : k ≤ d) :
    ∫ x, x ^ k ∂μ = m k :=
  (h k hk).2

/-- Every power is integrable against a measure representing a sequence. -/
theorem Represents.integrable_pow (h : Represents μ m) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) μ :=
  (h k).1

/-- The integral of `x ^ k` against a measure representing `m` is `m k`. -/
theorem Represents.integral_pow (h : Represents μ m) (k : ℕ) : ∫ x, x ^ k ∂μ = m k :=
  (h k).2

/-- A measure representing a sequence `m` with `m 0 = 1` is a probability measure. -/
theorem Represents.isProbabilityMeasure (h : Represents μ m) (h0 : m 0 = 1) :
    IsProbabilityMeasure μ := by
  have := (h.representsUpTo 0).isFiniteMeasure
  have h1 : μ.real Set.univ = 1 := by simpa [h0] using h.integral_pow 0
  exact ⟨by rw [← ofReal_measureReal, h1, ENNReal.ofReal_one]⟩

/-- **Supports from moment growth.** If `μ` represents `m` and the even moments grow at most like
`m (2 * n) ≤ C * R ^ (2 * n)` for some `R ≥ 0`, then `μ` is carried by `[-R, R]`. -/
theorem Represents.ae_abs_le (h : Represents μ m) {C R : ℝ} (hR : 0 ≤ R)
    (hm : ∀ n, m (2 * n) ≤ C * R ^ (2 * n)) : ∀ᵐ x ∂μ, |x| ≤ R := by
  have := measure_lt_abs_eq_zero_of_integral_pow_le (f := fun x : ℝ => x) hR
    (fun n => h.integrable_pow (2 * n)) fun n => (h.integral_pow (2 * n)).trans_le (hm n)
  rw [ae_iff]
  simpa only [not_le] using this

end Defs

section Constructions

/-- The Dirac mass at `a` represents the sequence of powers of `a`. -/
theorem represents_dirac (a : ℝ) : Represents (Measure.dirac a) (fun k => a ^ k) :=
  fun _ => ⟨integrable_dirac eNorm_lt_top, integral_dirac _ a⟩

/-- The fair sign law represents the sequence of alternating ones and zeros. -/
theorem represents_rademacherMeasure :
    Represents Probability.rademacherMeasure (fun k => if Even k then 1 else 0) :=
  represents_iff.mpr fun k =>
    ⟨Probability.integrable_pow_rademacherMeasure k, Probability.integral_pow_rademacherMeasure k⟩

/-- Lebesgue measure on the unit interval represents the Hilbert moments. -/
theorem represents_volume_restrict_Icc_zero_one :
    Represents (volume.restrict (Set.Icc 0 1)) (fun k => 1 / ((k : ℝ) + 1)) := by
  refine represents_iff.mpr fun k => ⟨(continuous_pow k).integrableOn_Icc.integrable, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

/-- The zero measure represents the zero sequence up to every degree. -/
theorem representsUpTo_zero (d : ℕ) : RepresentsUpTo 0 0 d :=
  fun _ _ => ⟨integrable_zero_measure, by rw [integral_zero_measure, Pi.zero_apply]⟩

/-- The zero measure represents the zero sequence. -/
theorem represents_zero : Represents 0 0 :=
  represents_iff_forall_representsUpTo.mpr representsUpTo_zero

/-- The sum of two measures represents the sum of the sequences they represent. -/
theorem RepresentsUpTo.add (hμ : RepresentsUpTo μ m d) (hν : RepresentsUpTo ν m' d) :
    RepresentsUpTo (μ + ν) (m + m') d := fun _ hk =>
  ⟨(hμ.integrable_pow hk).add_measure (hν.integrable_pow hk), by
    rw [integral_add_measure (hμ.integrable_pow hk) (hν.integrable_pow hk), hμ.integral_pow hk,
      hν.integral_pow hk, Pi.add_apply]⟩

/-- The sum of two measures represents the sum of the sequences they represent. -/
theorem Represents.add (hμ : Represents μ m) (hν : Represents ν m') :
    Represents (μ + ν) (m + m') :=
  represents_iff_forall_representsUpTo.mpr fun d =>
    (hμ.representsUpTo d).add (hν.representsUpTo d)

/-- A finite multiple `c • μ` of a measure represents `c.toReal • m` when `μ` represents `m`. -/
theorem RepresentsUpTo.smul (h : RepresentsUpTo μ m d) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    RepresentsUpTo (c • μ) (c.toReal • m) d := fun _ hk =>
  ⟨(h.integrable_pow hk).smul_measure hc, by
    rw [integral_smul_measure, h.integral_pow hk, Pi.smul_apply]⟩

/-- A finite multiple `c • μ` of a measure represents `c.toReal • m` when `μ` represents `m`. -/
theorem Represents.smul (h : Represents μ m) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Represents (c • μ) (c.toReal • m) :=
  represents_iff_forall_representsUpTo.mpr fun d => (h.representsUpTo d).smul hc

/-- A finite sum of measures represents the sum of the sequences they represent. -/
theorem RepresentsUpTo.sum {ι : Type*} {s : Finset ι} {μ : ι → Measure ℝ} {m : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, RepresentsUpTo (μ i) (m i) d) :
    RepresentsUpTo (∑ i ∈ s, μ i) (∑ i ∈ s, m i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using representsUpTo_zero d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A finite sum of measures represents the sum of the sequences they represent. -/
theorem Represents.sum {ι : Type*} {s : Finset ι} {μ : ι → Measure ℝ} {m : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, Represents (μ i) (m i)) : Represents (∑ i ∈ s, μ i) (∑ i ∈ s, m i) :=
  represents_iff_forall_representsUpTo.mpr fun d =>
    RepresentsUpTo.sum fun i hi => (h i hi).representsUpTo d

/-- The atomic measure `∑_{x ∈ s} w x δ_x` with nonnegative weights represents the sequence
`k ↦ ∑_{x ∈ s} w x * x ^ k`. -/
theorem represents_sum_smul_dirac (s : Finset ℝ) {w : ℝ → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x) :
    Represents (∑ x ∈ s, ENNReal.ofReal (w x) • Measure.dirac x)
      fun k => ∑ x ∈ s, w x * x ^ k := by
  convert Represents.sum (s := s) (m := fun x k => (ENNReal.ofReal (w x)).toReal * x ^ k)
    fun x _ => (represents_dirac x).smul ENNReal.ofReal_ne_top using 1
  ext k
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun x hx => by rw [ENNReal.toReal_ofReal (hw x hx)]

/-- The image in `ℝ` of a finite measure `ρ` on a bounded set `s` represents its moment
sequence `k ↦ ∫ y ^ k dρ`. -/
theorem represents_map_subtypeVal {s : Set ℝ} (hs : Bornology.IsBounded s) (ρ : Measure s)
    [IsFiniteMeasure ρ] : Represents (ρ.map Subtype.val) fun k => ∫ y, (y : ℝ) ^ k ∂ρ := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  have hae : ∀ᵐ x ∂ρ.map Subtype.val, |x| ≤ C :=
    (ae_map_iff measurable_subtypeVal.aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)).mpr
      (ae_of_all _ fun y => (Real.norm_eq_abs _).symm.trans_le (hC y y.property))
  exact fun k => ⟨integrable_pow_of_ae_abs_le hae k, integral_map
    measurable_subtypeVal.aemeasurable (continuous_pow k).aestronglyMeasurable⟩

/-- A finite measure with compact support represents its moment sequence `k ↦ ∫ x ^ k ∂μ`. -/
theorem represents_of_isCompact_support [IsFiniteMeasure μ] (hμ : IsCompact μ.support) :
    Represents μ fun k => ∫ x, x ^ k ∂μ := by
  obtain ⟨C, hC⟩ := hμ.isBounded.exists_norm_le
  have hae : ∀ᵐ x ∂μ, |x| ≤ C := by
    filter_upwards [Measure.support_mem_ae] with x hx
    exact (Real.norm_eq_abs x).symm.trans_le (hC x hx)
  exact fun k => ⟨integrable_pow_of_ae_abs_le hae k, rfl⟩

end Constructions

section Riesz

/-- Polynomials of degree at most `d` are integrable against a measure representing a sequence
up to degree `d`. -/
theorem RepresentsUpTo.integrable_eval (h : RepresentsUpTo μ m d) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) : Integrable (fun x => p.eval x) μ := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact integrable_finsetSum _ fun i hi =>
    (h.integrable_pow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).const_mul _

/-- Integration against a measure representing `m` up to degree `d` is the Riesz functional of
`m` on the polynomials of degree at most `d`. -/
theorem RepresentsUpTo.integral_eval (h : RepresentsUpTo μ m d) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) : ∫ x, p.eval x ∂μ = rieszFunctional m p := by
  have hk {i : ℕ} (hi : i ∈ Finset.range (d + 1)) : i ≤ d :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  rw [integral_finsetSum _ fun i hi => (h.integrable_pow (hk hi)).const_mul _,
    rieszFunctional_apply,
    sum_over_range' _ (f := fun k a => a * m k) (fun _ => zero_mul _) _ (Nat.lt_succ_of_le hp)]
  exact Finset.sum_congr rfl fun i hi => by rw [integral_const_mul, h.integral_pow (hk hi)]

/-- If `μ` represents `m` up to degree `2 n`, the Hankel form of the section of size `n + 1` is
`ξ ⬝ᵥ (hankelMatrix m (n + 1) *ᵥ η) = ∫ p_ξ p_η dμ` for the polynomials
`p_ξ = ∑_{i ≤ n} ξᵢ Xⁱ` and `p_η`. -/
theorem RepresentsUpTo.dotProduct_hankelMatrix_mulVec (h : RepresentsUpTo μ m (2 * n))
    (ξ η : Fin (n + 1) → ℝ) :
    ξ ⬝ᵥ (hankelMatrix m (n + 1) *ᵥ η) =
      ∫ x, (∑ i, ξ i * x ^ (i : ℕ)) * ∑ j, η j * x ^ (j : ℕ) ∂μ := by
  rw [TauCeti.dotProduct_hankelMatrix_mulVec, ← h.integral_eval]
  · simp [eval_finsetSum]
  · exact natDegree_mul_le.trans (by
      linarith [natDegree_sum_fin_monomial_le ξ, natDegree_sum_fin_monomial_le η])

/-- If `μ` represents `m` up to degree `d`, the Riesz functional of `m` is nonnegative on the
polynomials of degree at most `d` that are nonnegative `μ`-almost everywhere. -/
theorem RepresentsUpTo.rieszFunctional_nonneg (h : RepresentsUpTo μ m d) {q : ℝ[X]}
    (hd : q.natDegree ≤ d) (hq : ∀ᵐ x ∂μ, 0 ≤ q.eval x) : 0 ≤ rieszFunctional m q := by
  rw [← h.integral_eval hd]
  exact integral_nonneg_of_ae hq

/-- If `μ` represents `m` up to degree `2 n`, the Hankel section of size `n + 1` is positive
semidefinite. -/
theorem RepresentsUpTo.posSemidef_hankelMatrix (h : RepresentsUpTo μ m (2 * n)) :
    (hankelMatrix m (n + 1)).PosSemidef := by
  refine (posSemidef_hankelMatrix_iff m (n + 1)).mpr fun p hp => ?_
  have hpn : p.natDegree ≤ n := natDegree_le_of_degree_le (Order.le_of_lt_succ hp)
  exact h.rieszFunctional_nonneg (natDegree_mul_le.trans (by omega)) <| ae_of_all _ fun x => by
    rw [eval_mul]
    exact mul_self_nonneg _

/-- The Riesz functional of the moment sequence of `μ` is nonnegative on the polynomials that are
nonnegative `μ`-almost everywhere. -/
theorem Represents.rieszFunctional_nonneg (h : Represents μ m) {q : ℝ[X]}
    (hq : ∀ᵐ x ∂μ, 0 ≤ q.eval x) : 0 ≤ rieszFunctional m q :=
  (h.representsUpTo _).rieszFunctional_nonneg le_rfl hq

/-- The infinite Hankel matrix `(m (i + j))_{i,j ∈ ℕ}` of the moment sequence of a measure is
positive semidefinite. -/
theorem Represents.posSemidef_hankel (h : Represents μ m) :
    (Matrix.of fun i j : ℕ => m (i + j)).PosSemidef :=
  (posSemidef_hankel_iff m).mpr fun p => h.rieszFunctional_nonneg <| ae_of_all _ fun x => by
    rw [eval_mul]
    exact mul_self_nonneg _

/-- If `μ` has infinite support and represents `m` up to degree `d`, the Riesz functional of `m` is
positive on the nonzero polynomials of degree at most `d` that are nonnegative `μ`-almost
everywhere. -/
theorem RepresentsUpTo.rieszFunctional_pos (h : RepresentsUpTo μ m d) (hμ : μ.support.Infinite)
    {q : ℝ[X]} (hd : q.natDegree ≤ d) (hq0 : q ≠ 0) (hq : ∀ᵐ x ∂μ, 0 ≤ q.eval x) :
    0 < rieszFunctional m q := by
  refine (h.rieszFunctional_nonneg hd hq).lt_of_ne' fun h0 => hq0 ?_
  rw [← h.integral_eval hd, integral_eq_zero_iff_of_nonneg_ae hq (h.integrable_eval hd),
    Measure.ae_eq_iff_eqOn_support μ q.continuous continuous_zero] at h0
  exact eq_zero_of_infinite_isRoot q (hμ.mono h0)

/-- **Localized Hankel matrices.** If the polynomial `q` is nonnegative `μ`-almost everywhere, the
infinite Hankel matrix of the localized sequence `k ↦ L_m (q * X ^ k) = ∫ q(x) x ^ k ∂μ` is positive
semidefinite. -/
theorem Represents.posSemidef_hankel_rieszFunctional_mul_X_pow (h : Represents μ m) {q : ℝ[X]}
    (hq : ∀ᵐ x ∂μ, 0 ≤ q.eval x) :
    (Matrix.of fun i j : ℕ => rieszFunctional m (q * X ^ (i + j))).PosSemidef :=
  (posSemidef_hankel_iff fun k => rieszFunctional m (q * X ^ k)).mpr fun p => by
    rw [rieszFunctional_rieszFunctional_mul_X_pow]
    refine h.rieszFunctional_nonneg (hq.mono fun x hx => ?_)
    rw [eval_mul, eval_mul]
    exact mul_nonneg hx (mul_self_nonneg _)

end Riesz

section Rank

/-- **The kernel of a moment section.** If `μ` represents `m` up to degree `2 n`, a vector `ξ`
lies in the kernel of the Hankel section of size `n + 1` exactly when the polynomial
`∑_{i ≤ n} ξᵢ Xⁱ` vanishes on the support of `μ`. -/
theorem RepresentsUpTo.hankelMatrix_mulVec_eq_zero_iff (h : RepresentsUpTo μ m (2 * n))
    {ξ : Fin (n + 1) → ℝ} :
    hankelMatrix m (n + 1) *ᵥ ξ = 0 ↔ ∀ x ∈ μ.support, ∑ i, ξ i * x ^ (i : ℕ) = 0 := by
  -- `ξ ⬝ᵥ H ξ = ∫ p_ξ ^ 2 dμ` vanishes iff `p_ξ ^ 2` vanishes a.e., that is on the support
  set P : ℝ[X] := ∑ i : Fin (n + 1), monomial i (ξ i)
  have hP (x : ℝ) : P.eval x = ∑ i, ξ i * x ^ (i : ℕ) := by simp [P, eval_finsetSum]
  have hint := h.integrable_eval (p := P * P)
    (natDegree_mul_le.trans (by linarith [natDegree_sum_fin_monomial_le ξ]))
  rw [← h.posSemidef_hankelMatrix.dotProduct_mulVec_zero_iff, star_trivial,
    h.dotProduct_hankelMatrix_mulVec]
  simp_rw [← hP, ← eval_mul]
  rw [integral_eq_zero_iff_of_nonneg (fun x => by simpa using mul_self_nonneg (P.eval x)) hint,
    Measure.ae_eq_iff_eqOn_support μ (Polynomial.continuous (P * P)) continuous_zero]
  simp [Set.EqOn]

/-- **The rank of a moment section.** If `μ` represents `m` up to degree `2 n`, the Hankel section
of size `n + 1` has rank `min (n + 1) |supp μ|`, where `|supp μ|` is the cardinality of the
support of `μ` in `ℕ∞`. -/
theorem RepresentsUpTo.rank_hankelMatrix_eq_min (h : RepresentsUpTo μ m (2 * n)) :
    ((hankelMatrix m (n + 1)).rank : ℕ∞) = min ((n : ℕ∞) + 1) μ.support.encard := by
  -- the section has the kernel of the Vandermonde matrix of the support, hence the same rank
  set V := rectVandermonde (Subtype.val : μ.support → ℝ) 1 (n + 1)
  have hker : (hankelMatrix m (n + 1)).mulVecLin.ker = V.mulVecLin.ker := by
    ext ξ
    simp [h.hankelMatrix_mulVec_eq_zero_iff, V, funext_iff]
  rw [rank_eq_of_ker_mulVecLin_eq hker, rank_rectVandermonde_one Subtype.val_injective,
    ENat.card_coe_set_eq, Nat.cast_succ]

/-- **The ranks of an atomic moment sequence.** If the weights `w` are positive on the finite set
`s`, the Hankel section of size `N` of the moment sequence `k ↦ ∑_{x ∈ s} w x * x ^ k` of
`∑_{x ∈ s} w x δ_x` has rank `min N |s|`. -/
theorem rank_hankelMatrix_sum_mul_pow {s : Finset ℝ} {w : ℝ → ℝ} (hw : ∀ x ∈ s, 0 < w x)
    (N : ℕ) : (hankelMatrix (fun k => ∑ x ∈ s, w x * x ^ k) N).rank = min N s.card := by
  cases N with
  | zero => simpa using rank_le_width (hankelMatrix (fun k => ∑ x ∈ s, w x * x ^ k) 0)
  | succ N =>
    have hsupp := Measure.support_finset_sum_smul_dirac s fun x hx =>
      (ENNReal.ofReal_pos.mpr (hw x hx)).ne'
    have := ((represents_sum_smul_dirac s fun x hx => (hw x hx).le).representsUpTo
      (2 * N)).rank_hankelMatrix_eq_min
    rw [hsupp, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this.trans (Nat.mono_cast.map_min (a := N + 1) (b := s.card)).symm

/-- **Positive definite moment sections.** If `μ` represents `m` up to degree `2 n`, the Hankel
section of size `n + 1` is positive definite exactly when the support of `μ` has at least `n + 1`
points. -/
theorem RepresentsUpTo.posDef_hankelMatrix_iff_le_encard (h : RepresentsUpTo μ m (2 * n)) :
    (hankelMatrix m (n + 1)).PosDef ↔ (n : ℕ∞) + 1 ≤ μ.support.encard := by
  rw [h.posSemidef_hankelMatrix.posDef_iff_isUnit, ← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_rank_eq_card, Fintype.card_fin, ← Nat.cast_inj (R := ℕ∞),
    h.rank_hankelMatrix_eq_min, Nat.cast_succ, min_eq_left_iff]

/-- If the weights `w` are positive on the finite set `s`, the Hankel section of size `N` of the
moment sequence `k ↦ ∑_{x ∈ s} w x * x ^ k` of `∑_{x ∈ s} w x δ_x` is positive definite exactly
when `N ≤ |s|`. -/
theorem posDef_hankelMatrix_sum_mul_pow_iff {s : Finset ℝ} {w : ℝ → ℝ} (hw : ∀ x ∈ s, 0 < w x)
    (N : ℕ) : (hankelMatrix (fun k => ∑ x ∈ s, w x * x ^ k) N).PosDef ↔ N ≤ s.card := by
  cases N with
  | zero => simp [posDef_hankelMatrix_iff_forall_hankelDet_pos]
  | succ N =>
    rw [((represents_sum_smul_dirac s fun x hx => (hw x hx).le).representsUpTo
      (2 * N)).posDef_hankelMatrix_iff_le_encard, Measure.support_finset_sum_smul_dirac s
      fun x hx => (ENNReal.ofReal_pos.mpr (hw x hx)).ne', Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Iff.rfl

end Rank

/-- If the Hankel section of size `k + 1` is not positive definite, any two measures
representing `m` up to degree `2 * k` coincide. See Zalar, Theorem 2.4 (i). -/
theorem eq_of_representsUpTo_of_not_posDef {k : ℕ}
    (hm : ¬ (hankelMatrix m (k + 1)).PosDef)
    (hμ : RepresentsUpTo μ m (2 * k)) (hν : RepresentsUpTo ν m (2 * k)) : μ = ν := by
  classical
  rw [posDef_hankelMatrix_iff] at hm
  push Not at hm
  obtain ⟨p, hp, hdeg, hle⟩ := hm
  have hdeg₁ : p.natDegree ≤ k := Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hp).mpr hdeg)
  have hdeg₂ : (p * p).natDegree ≤ 2 * k := natDegree_mul_le.trans (by omega)
  have hzero : rieszFunctional m (p * p) = 0 :=
    le_antisymm hle ((posSemidef_hankelMatrix_iff m (k + 1)).mp hμ.posSemidef_hankelMatrix p hdeg)
  have hnorm (x : ℝ) : ‖p.eval x‖ ^ 2 = (p * p).eval x := by
    rw [Real.norm_eq_abs, sq_abs, pow_two, eval_mul]
  have hroots {ρ : Measure ℝ} (hρ : RepresentsUpTo ρ m (2 * k)) :
      ρ (↑p.roots.toFinset)ᶜ = 0 := by
    apply MeasureTheory.measure_compl_roots_eq_zero_of_integral_norm_eval_sq_eq_zero hp
    · simpa only [hnorm] using hρ.integrable_eval hdeg₂
    · simpa only [hnorm, hzero] using hρ.integral_eval hdeg₂
  let : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let : IsFiniteMeasure ν := hν.isFiniteMeasure
  have hcard : p.roots.toFinset.card ≤ k :=
    (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hdeg₁)
  refine Measure.ext_of_forall_lt_card_integral_pow_eq_of_support _ (hroots hμ) (hroots hν)
    fun j hj => ?_
  have hj' : j ≤ 2 * k := by omega
  rw [hμ.integral_pow hj', hν.integral_pow hj']

/-- A measure carried by a compact set is the only measure on `ℝ` representing its moment
sequence. -/
theorem Represents.eq_of_isCompact (hμ : Represents μ m) (hν : Represents ν m) {K : Set ℝ}
    (hK : IsCompact K) (hμK : ∀ᵐ x ∂μ, x ∈ K) : ν = μ := by
  have := (hμ.representsUpTo 0).isFiniteMeasure
  exact (Measure.IsMomentDeterminate.of_isCompact_of_measure_compl_eq_zero hK
    (mem_ae_iff.mp hμK)).eq_of_forall_integral_pow_eq hν.integrable_pow
      fun k => (hν.integral_pow k).trans (hμ.integral_pow k).symm

/-! ### Checks -/

/-- For `δ₀ + δ₁`, with moments `2, 1, 1, …`, the sections of size `n + 1` have rank
`min (n + 1) 2`: the ranks of the sections of sizes `1, 2, 3, …` are `1, 2, 2, …`. -/
example (n : ℕ) :
    ((hankelMatrix ((fun k : ℕ => (0 : ℝ) ^ k) + fun k : ℕ => (1 : ℝ) ^ k) (n + 1)).rank : ℕ∞) =
      min ((n : ℕ∞) + 1) 2 := by
  rw [(((represents_dirac 0).add (represents_dirac 1)).representsUpTo
      (2 * n)).rank_hankelMatrix_eq_min]
  simp [Measure.support_add, Set.encard_pair one_ne_zero]

end TauCeti
