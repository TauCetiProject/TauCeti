/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Lattice.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# The lattice local limit theorem for lattice laws of any span

Let `X 0, X 1, …` be independent identically distributed real random variables whose common law
is carried by a coset `b + hℤ` with `h > 0`, and by no coset `b' + h'ℤ` with `h' > h`: `h` is the
maximal span of the law. Gnedenko's local limit theorem in this setting says that, uniformly in
the integer `k`,

`(√n / h) · P(Sₙ = n b + h k) - (2πσ²)^(-1/2) exp (-(n b + h k - n m)² / (2 n σ²)) → 0`,

where `Sₙ = X 0 + ⋯ + X (n - 1)`, `m` is the mean and `σ²` the variance of `X 0`. The points
`n b + h k` are exactly the values that `Sₙ` can take, and `h / √n` is the spacing of the lattice
`(n b + hℤ) / √n` on which the normalized sum `Sₙ / √n` lives. No moment is assumed: when `X 0`
is not square integrable, its variance is `0` by the convention of `variance`, the normal term
vanishes, and the theorem says that `(√n / h) · P(Sₙ = n b + h k) → 0` uniformly in `k`.

The theorem is reduced to the integer case (`TauCeti.Probability.localLimit_lattice`) by
the affine change of variable `Y = (X - b) / h`. Almost surely `Y` is an integer, namely
`⌊(X - b) / h⌋`, and its law has maximal span one, because a coset `c + dℤ` with `d ≥ 2` carrying
it would make `b + h c + h dℤ` carry the law of `X`, with `h d > h`
(`MeasureTheory.Measure.hasMaximalSpanOne_map_floor_sub_div`). The local probabilities of the two
partial sums agree, the mean and variance of `Y` are `(m - b) / h` and `σ² / h²`, and the normal
densities rescale accordingly, so the absolute errors of the two local approximations differ by
the factor `h⁻¹` at every `n` and `k`
(`TauCeti.Probability.abs_sqrt_div_mul_measureReal_sum_sub_gaussianPDFReal_eq`). This identity
holds whatever the moments of `X 0` are: without a finite second moment both variances are `0`
and both normal terms vanish.

For integer variables whose law has maximal span `d` on `c + dℤ`, in the sense of
`MeasureTheory.Measure.HasMaximalSpan`, the same identity with `Y = (X - c) / d` gives the theorem
at the points `n c + d k` (`TauCeti.Probability.localLimit_lattice_of_hasMaximalSpan`).

## Main results

* `MeasureTheory.Measure.pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero`: a law on `ℝ`
  carried by `b + hℤ` and by no `b' + h'ℤ` with `h' > h` has `h > 0`.
* `MeasureTheory.Measure.hasMaximalSpanOne_map_floor_sub_div`: a law on `ℝ` with maximal span
  `h` on the coset `b + hℤ` is sent by `x ↦ ⌊(x - b) / h⌋` to an integer law of maximal span one.
* `AEMeasurable.ae_eq_add_mul_floor_sub_div`: a random variable `X` whose law is carried by
  `b + hℤ` is almost surely `b + h ⌊(X - b) / h⌋`.
* `TauCeti.Probability.measureReal_sum_eq_add_mul_eq`: if `X i = b + h Y i` almost surely for
  integer variables `Y i` and `h ≠ 0`, the partial sum of the `X i` is `n b + h k` with the same
  probability as that of the `Y i` is `k`.
* `TauCeti.Probability.abs_sqrt_div_mul_measureReal_sum_sub_gaussianPDFReal_eq`: if
  `X i = b + h Y i` almost surely for integer variables `Y i`, the absolute error of the local
  approximation for `X` at `n b + h k` is `h⁻¹` times that for `Y` at `k`.
* `TauCeti.Probability.localLimit_lattice_real`: the lattice local limit theorem for real
  lattice laws of maximal span `h`, with no moment hypothesis; when the second moment is
  infinite, `(√n / h) · P(Sₙ = n b + h k) → 0` uniformly in `k`.
* `TauCeti.Probability.localLimit_lattice_of_hasMaximalSpan`: the lattice local limit theorem for
  integer laws of maximal span `d` on `c + dℤ`, with no moment hypothesis.
* `ProbabilityTheory.iIndepFun.localLimit_lattice_gaussianPDFReal`: the same theorem, stated at the
  integers `j` with `d ∣ j - n c`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, the definitions of a lattice law
  and its span before Example 3.5.1 (p. 161) and Theorem 3.5.3 (p. 162).
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace MeasureTheory.Measure

variable {μ : Measure ℝ} {b h : ℝ}

/-- A measure carried by `b + hℤ` and by no `b' + h'ℤ` with `h' > h` has `h > 0`: for `h < 0` the
coset `b + (-h)ℤ` is the same as `b + hℤ`, and for `h = 0` the coset `b + ℤ` contains `b`. -/
theorem pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero
    (hcarrier : μ {x | ¬ ∃ j : ℤ, x = b + h * j} = 0)
    (hspan : ∀ b' h' : ℝ, h < h' → μ {x | ¬ ∃ j : ℤ, x = b' + h' * j} ≠ 0) : 0 < h := by
  by_contra! hh
  rcases hh.lt_or_eq with hh | rfl
  · refine hspan b (-h) (by linarith) (measure_mono_null ?_ hcarrier)
    rintro x hx ⟨j, rfl⟩
    exact hx ⟨-j, by push_cast; ring⟩
  · refine hspan b 1 one_pos (measure_mono_null ?_ hcarrier)
    rintro x hx ⟨j, rfl⟩
    exact hx ⟨0, by simp⟩

/-- A law on `ℝ` carried by the coset `b + hℤ` and by no coset `b' + h'ℤ` with `h' > h` (which
forces `h > 0`) is sent by `x ↦ ⌊(x - b) / h⌋` to an integer law of maximal span one. -/
theorem hasMaximalSpanOne_map_floor_sub_div
    (hcarrier : μ {x | ¬ ∃ j : ℤ, x = b + h * j} = 0)
    (hspan : ∀ b' h' : ℝ, h < h' → μ {x | ¬ ∃ j : ℤ, x = b' + h' * j} ≠ 0) :
    (μ.map fun x ↦ ⌊(x - b) / h⌋).HasMaximalSpanOne := by
  have hh := pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero hcarrier hspan
  rw [hasMaximalSpanOne_iff]
  intro c d hd hzero
  have hf : Measurable fun x : ℝ ↦ ⌊(x - b) / h⌋ := ((measurable_id.sub_const b).div_const h).floor
  rw [map_apply hf (MeasurableSet.of_discrete)] at hzero
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- A point of `b + hℤ` whose coordinate lies in `c + dℤ` lies in `b + h c + h dℤ`.
  refine hspan (b + h * c) (h * d) (by nlinarith) (measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null hzero hcarrier))
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
  by_contra! H
  obtain ⟨⟨i, hi⟩, j, rfl⟩ := H
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hh.ne', Int.floor_intCast] at hi
  exact hx ⟨i, by rw [show j = c + d * i by omega]; push_cast; ring⟩

end MeasureTheory.Measure

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Integer coordinates on a lattice.** If the law of `X` is carried by the coset `b + hℤ`, then
`X = b + h ⌊(X - b) / h⌋` almost surely. For `h = 0` this says that `X = b` almost surely. -/
theorem _root_.AEMeasurable.ae_eq_add_mul_floor_sub_div {X : Ω → ℝ} (hX : AEMeasurable X P)
    {b h : ℝ} (hcarrier : P.map X {x | ¬ ∃ j : ℤ, x = b + h * j} = 0) :
    X =ᵐ[P] fun ω ↦ b + h * ⌊(X ω - b) / h⌋ := by
  filter_upwards [ae_of_ae_map hX (ae_iff.2 hcarrier)] with ω ⟨j, hj⟩
  rcases eq_or_ne h 0 with rfl | hh <;> simp_all

/-- If `X i = b + h Y i` almost surely with `h ≠ 0`, then the partial sum of the `X i` equals
`n b + h k` with the same probability as the partial sum of the `Y i` equals `k`. -/
theorem measureReal_sum_eq_add_mul_eq {X : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℤ} {b h : ℝ}
    (hXY : ∀ i, X i =ᵐ[P] fun ω ↦ b + h * Y i ω) (hh : h ≠ 0) (n : ℕ) (k : ℤ) :
    P.real {ω | ∑ i ∈ Finset.range n, X i ω = n * b + h * k} =
      P.real {ω | ∑ i ∈ Finset.range n, Y i ω = k} := by
  refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_all_iff.2 hXY] with ω hω
  have hsum : ∑ i ∈ Finset.range n, X i ω =
      n * b + h * ((∑ i ∈ Finset.range n, Y i ω : ℤ) : ℝ) := by
    simp [hω, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [hsum, add_right_inj, mul_right_inj' hh, Int.cast_inj]

/-- **The affine change of variable in the lattice local limit theorem.** Let `Y i` be integer
random variables and `X i = b + h Y i` almost surely, with `h ≥ 0`. Then for every `n` and every
integer `k`, the absolute value of the error
`(√n / h) · P(Sₙ = n b + h k) - n_{σ²}((n b + h k - n m) / √n)` of the local approximation for
the `X i`, with `m` and `σ²` the mean and variance of `X 0`, is `h⁻¹` times the absolute value of
the error `√n · P(Tₙ = k) - n_{τ²}((k - n m') / √n)` for the `Y i`, with `Tₙ` the partial
sums of the `Y i` and `m'`, `τ²` the mean and variance of `Y 0`. No moment is assumed. -/
theorem abs_sqrt_div_mul_measureReal_sum_sub_gaussianPDFReal_eq [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Y : ℕ → Ω → ℤ} {b h : ℝ} (hh : 0 ≤ h) (hY : AEMeasurable (Y 0) P)
    (hXY : ∀ i, X i =ᵐ[P] fun ω ↦ b + h * Y i ω) (n : ℕ) (k : ℤ) :
    |√(n : ℝ) / h * P.real {ω | ∑ i ∈ Finset.range n, X i ω = n * b + h * k} -
        gaussianPDFReal 0 (Var[X 0; P]).toNNReal ((n * b + h * k - n * P[X 0]) / √(n : ℝ))| =
      h⁻¹ * |√(n : ℝ) * P.real {ω | ∑ i ∈ Finset.range n, Y i ω = k} -
        gaussianPDFReal 0 (Var[fun ω ↦ (Y 0 ω : ℝ); P]).toNNReal
          ((k - n * P[fun ω ↦ (Y 0 ω : ℝ)]) / √(n : ℝ))| := by
  have hY₀ : AEStronglyMeasurable (fun ω ↦ (Y 0 ω : ℝ)) P :=
    ((measurable_of_countable _).comp_aemeasurable hY).aestronglyMeasurable
  have hVar : Var[X 0; P] = h ^ 2 * Var[fun ω ↦ (Y 0 ω : ℝ); P] := by
    rw [variance_congr (hXY 0), variance_const_add (hY₀.const_mul h), variance_const_mul]
  rcases hh.eq_or_lt with rfl | hh
  · simp [hVar]
  rw [measureReal_sum_eq_add_mul_eq hXY hh.ne', hVar]
  by_cases hmem : MemLp (fun ω ↦ (Y 0 ω : ℝ)) 2 P
  · have hmean : P[X 0] = b + h * P[fun ω ↦ (Y 0 ω : ℝ)] := by
      rw [integral_congr_ae (hXY 0),
        integral_add (integrable_const _) ((hmem.integrable one_le_two).const_mul h),
        integral_const_mul]
      simp
    rw [hmean, abs_sqrt_div_mul_sub_gaussianPDFReal_eq hh]
  · rw [variance_of_not_memLp hY₀ hmem, div_mul_eq_mul_div, div_eq_inv_mul]
    simp [abs_mul, abs_of_pos hh]

/-- **The lattice local limit theorem for real lattice laws.** Let `X 0, X 1, …` be independent,
identically distributed and real, with the law of `X 0` carried by `b + hℤ` and by no `b' + h'ℤ`
with `h' > h` (so `h > 0` is the maximal span), and let `m = P[X 0]` and `σ² = Var[X 0; P]`.
Then, uniformly in `k : ℤ`,
`(√n / h) · P(X 0 + ⋯ + X (n - 1) = n b + h k) - (2πσ²)^(-1/2) exp (-(n b + h k - n m)² / (2nσ²))`
tends to `0`; the second term is the normal density with mean `0` and variance `σ²` at
`(n b + h k - n m) / √n`. No moment is assumed: if `X 0` is not square integrable, then `σ² = 0`
by the convention of `variance`, the normal term is the zero function, and the statement says
that `(√n / h) · P(Sₙ = n b + h k) → 0` uniformly in `k`. -/
theorem localLimit_lattice_real [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (b h : ℝ)
    (hcarrier : P.map (X 0) {x : ℝ | ¬ ∃ j : ℤ, x = b + h * j} = 0)
    (hspan : ∀ b' h' : ℝ, h < h' → P.map (X 0) {x : ℝ | ¬ ∃ j : ℤ, x = b' + h' * j} ≠ 0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |√(n : ℝ) / h * P.real {ω | ∑ i ∈ Finset.range n, X i ω = n * b + h * k} -
          gaussianPDFReal 0 (Var[X 0; P]).toNNReal
            ((n * b + h * k - n * P[X 0]) / √(n : ℝ))| ≤ ε := by
  have hh := Measure.pos_of_measure_setOf_not_exists_eq_add_mul_eq_zero hcarrier hspan
  set f : ℝ → ℤ := fun x ↦ ⌊(x - b) / h⌋
  have hf : Measurable f := ((measurable_id.sub_const b).div_const h).floor
  -- The integer variables `Y i = ⌊(X i - b) / h⌋` satisfy `X i = b + h Y i` almost surely.
  have hXY (i : ℕ) : X i =ᵐ[P] fun ω ↦ b + h * (f ∘ X i) ω :=
    (hident i).aemeasurable_fst.ae_eq_add_mul_floor_sub_div ((hident i).map_eq ▸ hcarrier)
  have hspanY : (P.map (f ∘ X 0)).HasMaximalSpanOne := by
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hident 0).aemeasurable_fst]
    exact Measure.hasMaximalSpanOne_map_floor_sub_div hcarrier hspan
  intro ε hε
  filter_upwards [localLimit_lattice (fun i ↦ f ∘ X i) (hindep.comp _ fun _ ↦ hf)
    (fun i ↦ (hident i).comp hf) hspanY (h * ε) (by positivity)] with n hn k
  rw [abs_sqrt_div_mul_measureReal_sum_sub_gaussianPDFReal_eq hh.le
    (hf.comp_aemeasurable (hident 0).aemeasurable_fst) hXY]
  calc h⁻¹ * _ ≤ h⁻¹ * (h * ε) := by gcongr; exact hn k
    _ = ε := by field_simp

/-- **The lattice local limit theorem for integer laws of any span.** Let `X 0, X 1, …` be
independent, identically distributed and integer valued, with the law of `X 0` of maximal span `d`
on `c + dℤ`, mean `m` and variance `σ²`. Then, uniformly in `k : ℤ`,
`(√n / d) · P(X 0 + ⋯ + X (n - 1) = n c + d k) - (2πσ²)^(-1/2) exp (-(n c + d k - n m)² / (2nσ²))`
tends to `0`; the second term is the normal density with mean `0` and variance `σ²` at
`(n c + d k - n m) / √n`. No moment is assumed: if `X 0` is not square integrable, then `σ² = 0`
by the convention of `variance` and the normal term is `0`. The case `d = 1`, `c = 0` is
`TauCeti.Probability.localLimit_lattice`. -/
theorem localLimit_lattice_of_hasMaximalSpan {c : ℤ} {d : ℕ} (X : ℕ → Ω → ℤ)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hspan : (P.map (X 0)).HasMaximalSpan c d) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      |√(n : ℝ) / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = n * c + d * k} -
          gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
            ((n * c + d * k - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hd : (0 : ℝ) < d := by exact_mod_cast hspan.pos
  let f : ℤ → ℤ := fun k ↦ (k - c) / (d : ℤ)
  have hf : Measurable f := .of_discrete
  -- The integer variables `Y i = (X i - c) / d` satisfy `X i = c + d Y i` almost surely.
  have hXY (i : ℕ) : (fun ω ↦ (X i ω : ℝ)) =ᵐ[P] fun ω ↦ c + d * (f ∘ X i) ω := by
    have hdvd : ∀ᵐ k ∂P.map (X i), (d : ℤ) ∣ k - c := (hident i).map_eq ▸ hspan.ae_dvd_sub
    filter_upwards [ae_of_ae_map (hident i).aemeasurable_fst hdvd] with ω hω
    have h : X i ω = c + d * f (X i ω) := by rw [Int.mul_ediv_cancel' hω, add_sub_cancel]
    exact_mod_cast h
  have hspanY : (P.map (f ∘ X 0)).HasMaximalSpanOne := by
    rw [← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hident 0).aemeasurable_fst]
    exact hspan.hasMaximalSpanOne_map_sub_ediv
  intro ε hε
  filter_upwards [localLimit_lattice (fun i ↦ f ∘ X i) (hindep.comp _ fun _ ↦ hf)
    (fun i ↦ (hident i).comp hf) hspanY (d * ε) (by positivity)] with n hn k
  have key := abs_sqrt_div_mul_measureReal_sum_sub_gaussianPDFReal_eq hd.le
    (hf.comp_aemeasurable (hident 0).aemeasurable_fst) hXY n k
  have hset : {ω | ∑ i ∈ Finset.range n, (X i ω : ℝ) = n * c + d * k} =
      {ω | ∑ i ∈ Finset.range n, X i ω = n * c + d * k} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    norm_cast
  rw [hset] at key
  rw [key]
  calc (d : ℝ)⁻¹ * _ ≤ (d : ℝ)⁻¹ * (d * ε) := by gcongr; exact hn k
    _ = ε := by field_simp

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The lattice local limit theorem for integer laws of any span, on residue classes.** Let `X i`
be independent identically distributed integer random variables whose law has maximal span `d` on
`c + dℤ`, with mean `m` and variance `σ²`, and let `g` be the density of `N(0, σ²)`. Then
`(√n / d) · P(X 0 + ⋯ + X (n - 1) = j) - g((j - n m) / √n) → 0` uniformly over the integers `j` with
`d ∣ j - n c`. This is `TauCeti.Probability.localLimit_lattice_of_hasMaximalSpan` at
`j = n c + d k`. No moment is assumed: if `X 0` is not square integrable, then `σ² = 0` by the
convention of `variance`, and `g = 0`. -/
theorem localLimit_lattice_gaussianPDFReal {X : ℕ → Ω → ℤ} {c : ℤ} {d : ℕ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hspan : (P.map (X 0)).HasMaximalSpan c d) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, (d : ℤ) ∣ j - n * c →
      |√(n : ℝ) / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = j} -
        gaussianPDFReal 0 (Var[fun ω ↦ (X 0 ω : ℝ); P]).toNNReal
          ((j - n * P[fun ω ↦ (X 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε := by
  intro ε hε
  filter_upwards [TauCeti.Probability.localLimit_lattice_of_hasMaximalSpan X hindep hident hspan
    ε hε] with n hn j ⟨i, hi⟩
  obtain rfl : j = n * c + d * i := Int.sub_eq_iff_eq_add'.1 hi
  simpa using hn i

end ProbabilityTheory.iIndepFun
