/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
public import TauCeti.MeasureTheory.Function.Lp.DisjointIndicator
import TauCeti.Analysis.Normed.Module.TypeCotype.PiLp
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Optimal type and cotype constants of Bochner spaces

Let `1 ≤ r < ∞`. Minkowski's inequality moves the optimal constants of a normed space `E` to
the Bochner space `Lʳ(μ; E)` over an arbitrary measure, with the same constant:
`τ(min(p, r), Lʳ(E); s) ≤ τ(p, E; s)` for random moments `r ≤ s`
(`TauCeti.TypeCotype.tau_Lp_le`), and `c(max(q, r), Lʳ(E); s) ≤ c(q, E; s)` for moments
`s ≤ r` and a coefficient law of finite `s`-th moment (`MeasureTheory.MemLp.cot_Lp_le`). Iterating
gives the constants of mixed spaces `Lʳ¹(Lʳ²(E))`, taking the minimum with every `rᵢ` for type
and the maximum for cotype. The underlying finite-tuple estimates are
`TauCeti.eLpNorm_sum_smul_lp_le_of_type_bound` and `TauCeti.eLpNorm_lp_le_of_cotype_bound`.

Conversely, if `μ` has a measurable set `A` of finite positive measure, the indicator map
`x ↦ 𝟙_A x` from `E` into `Lʳ(μ; E)` multiplies every norm by the same factor `μ(A) ^ (1 / r)`
(`TauCeti.norm_indicatorConstLpₗ`), which leaves the constants unchanged, so the Bochner
constants are at least those of `E` for every sequence exponent `≥ 1` and every moment; these
lower bounds also hold for `r = ∞`, where the indicator map is an isometry
(`TauCeti.TypeCotype.tau_le_tau_Lp`, `TauCeti.TypeCotype.cot_le_cot_Lp`). Hence for
`p ≤ r ≤ s` and `s ≤ r ≤ q` the Bochner constants are exactly those of `E`
(`TauCeti.TypeCotype.tau_Lp_eq`, `MeasureTheory.MemLp.cot_Lp_eq`).

On the other side of `r` the constants are infinite as soon as the scalar space `Lʳ(μ)` is
infinite-dimensional. Then `μ` carries arbitrarily many disjoint sets of finite positive measure,
and the normalized indicators of these sets, times a unit vector of a nonzero space `E`, span
`ℓʳₙ` isometrically (`TauCeti.exists_norm_sum_smul_eq_of_not_finiteDimensional`). A tuple
spanning `ℓʳₙ` isometrically has random norm `n ^ (1 / r)` times the scalar `r`-th moment `‖ξ‖ᵣ`
at moment `r`, and `ℓᵖ` norm `n ^ (1 / p)`. So the type constant at length `n` is at least
`‖ξ‖ᵣ n ^ (1/r - 1/p)`, and the cotype constant at least `n ^ (1/q - 1/r) / ‖ξ‖ᵣ`
(`TauCeti.TypeCotype.eLpNorm_mul_rpow_le_typeAt_of_norm_sum_smul_eq`,
`TauCeti.TypeCotype.rpow_mul_inv_eLpNorm_le_cotypeAt_of_norm_sum_smul_eq`). For `r < p`, moments
`s ≥ r` and `‖ξ‖ᵣ ≠ 0` the optimal type constant of `Lʳ(μ; E)` is infinite
(`TauCeti.TypeCotype.tau_Lp_eq_top`), and for `1 ≤ q < r`, moments `s ≤ r` and `‖ξ‖ᵣ < ∞` so is
the optimal cotype constant (`MeasureTheory.MemLp.cot_Lp_eq_top`).

For the scalar field itself (`E = 𝕜`), the moment `s = r` and a coefficient law with finite
nonzero `r`-th moment, this says that an infinite-dimensional `Lʳ(μ)` has exactly the type and
cotype constants of `𝕜` on the admissible sides `p ≤ r ≤ q`, and infinite constants otherwise.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.4–7.1.6, pp. 57–58.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

section Transfer

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {T : Type*} [MeasurableSpace T] {μ : Measure T} {ν : Measure 𝕜}
  {p q r s : ℝ≥0∞} {n : ℕ} [Fact (1 ≤ r)]

/-- **Type of Bochner spaces at a fixed length.** For `1 ≤ r < ∞` and random moments `s ≥ r`,
the type constant of `Lʳ(μ; E)` at sequence exponent `min p r` is at most that of `E` at `p`.
The measure `μ` is arbitrary and `E` need not be complete. -/
theorem typeAt_Lp_le [SigmaFinite ν] [Fact (1 ≤ p)] (hr : r ≠ ∞) (hrs : r ≤ s) :
    typeAt (Lp E r μ) ν (min p r) s n ≤ typeAt E ν p s n := by
  have : Fact (1 ≤ min p r) := ⟨le_min Fact.out Fact.out⟩
  refine typeAt_le_iff.mpr fun f ↦ ?_
  rw [lawNorm_def, ofReal_norm, ← eLpNorm_count_eq_enorm_toLp]
  refine eLpNorm_sum_smul_lp_le_of_type_bound
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) (fun x ↦ ?_) f hr hrs
  simpa only [lawNorm_def, ofReal_norm, eLpNorm_count_eq_enorm_toLp] using
    lawNorm_le_typeAt_mul (ν := ν) (p := p) (s := s) x

/-- **Type of Bochner spaces.** For `1 ≤ r < ∞` and random moments `s ≥ r`, the uniform type
constant of `Lʳ(μ; E)` at sequence exponent `min p r` is at most that of `E` at `p`. -/
theorem tau_Lp_le [SigmaFinite ν] [Fact (1 ≤ p)] (hr : r ≠ ∞) (hrs : r ≤ s) :
    tau (Lp E r μ) ν (min p r) s ≤ tau E ν p s := by
  simp only [tau_def]
  exact iSup_mono fun _ ↦ typeAt_Lp_le hr hrs

/-- Finite `ℓʳ` sums of copies of `E` inherit type `min p r` at any moment `s ≥ r`, with the
same bound as for type `p` on `E`. -/
theorem tau_piLp_le {κ : Type*} [Fintype κ] [SigmaFinite ν] [Fact (1 ≤ p)]
    (hr : r ≠ ∞) (hrs : r ≤ s) :
    tau (PiLp r fun _ : κ ↦ E) ν (min p r) s ≤ tau E ν p s := by
  let : MeasurableSpace κ := ⊤
  have : DiscreteMeasurableSpace κ := ⟨fun _ ↦ trivial⟩
  exact (PiLp.toLpCount (ι := κ) r 𝕜 E).tau_le.trans (tau_Lp_le hr hrs)

/-- **Cotype of Bochner spaces at a fixed length.** For `1 ≤ r < ∞`, random moments `s ≤ r` and
a coefficient law with finite `s`-th moment, the cotype constant of `Lʳ(μ; E)` at sequence
exponent `max q r` is at most that of `E` at `q`, including `q = ∞`. The measure `μ` is
arbitrary and `E` need not be complete. -/
theorem _root_.MeasureTheory.MemLp.cotypeAt_Lp_le [IsProbabilityMeasure ν] (hν : MemLp id s ν)
    [Fact (1 ≤ q)] (hr : r ≠ ∞) (hsr : s ≤ r) :
    cotypeAt (Lp E r μ) ν (max q r) s n ≤ cotypeAt E ν q s n := by
  have : Fact (1 ≤ max q r) := ⟨(Fact.out : 1 ≤ q).trans (le_max_left q r)⟩
  rcases eq_or_ne (cotypeAt E ν q s n) ∞ with h | h
  · simp [h]
  refine (hν.cotypeAt_le_iff h).mpr fun f ↦ ?_
  rw [lawNorm_def, ofReal_norm, ← eLpNorm_count_eq_enorm_toLp]
  refine eLpNorm_lp_le_of_cotype_bound
    (fun i ↦ (measurable_pi_apply i).aestronglyMeasurable) (fun x ↦ ?_) f hr hsr
  simpa only [lawNorm_def, ofReal_norm, eLpNorm_count_eq_enorm_toLp] using
    hν.ofReal_norm_toLp_le_cotypeAt_mul h x

/-- **Cotype of Bochner spaces.** For `1 ≤ r < ∞`, random moments `s ≤ r` and a coefficient law
with finite `s`-th moment, the uniform cotype constant of `Lʳ(μ; E)` at sequence exponent
`max q r` is at most that of `E` at `q`. -/
theorem _root_.MeasureTheory.MemLp.cot_Lp_le [IsProbabilityMeasure ν] (hν : MemLp id s ν)
    [Fact (1 ≤ q)] (hr : r ≠ ∞) (hsr : s ≤ r) :
    cot (Lp E r μ) ν (max q r) s ≤ cot E ν q s := by
  simp only [cot_def]
  exact iSup_mono fun _ ↦ hν.cotypeAt_Lp_le hr hsr

end Transfer

section Indicator

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {T : Type*} [MeasurableSpace T] {μ : Measure T} {ν : Measure 𝕜}
  {p q r s : ℝ≥0∞} [Fact (1 ≤ r)] {A : Set T}

/-- **Bochner spaces contain the fibre.** If `μ` has a measurable set of finite positive measure,
the uniform type constant of `E` is at most that of `Lʳ(μ; E)`, for `1 ≤ p`, every moment and
every coefficient law. -/
theorem tau_le_tau_Lp [Fact (1 ≤ p)] (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) :
    tau E ν p s ≤ tau (Lp E r μ) ν p s := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hb : 0 < μ.real A ^ (1 / r.toReal) := Real.rpow_pos_of_pos (ENNReal.toReal_pos hA₀ hA₁) _
  simpa using (indicatorConstLpₗ 𝕜 r hA hA₁).tau_le_of_distortion (ν := ν) (p := p) (s := s)
    (D := 1) (Real.toNNReal_pos.mpr hb)
    (fun v ↦ by rw [norm_indicatorConstLpₗ hr₀ hA₀, Real.coe_toNNReal _ hb.le])
    (fun v ↦ by rw [one_mul, norm_indicatorConstLpₗ hr₀ hA₀, Real.coe_toNNReal _ hb.le])

/-- **Bochner spaces contain the fibre.** If `μ` has a measurable set of finite positive measure,
the uniform cotype constant of `E` is at most that of `Lʳ(μ; E)`, for `1 ≤ q`, every moment and
every coefficient law. -/
theorem cot_le_cot_Lp [Fact (1 ≤ q)] (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) :
    cot E ν q s ≤ cot (Lp E r μ) ν q s := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hb : 0 < μ.real A ^ (1 / r.toReal) := Real.rpow_pos_of_pos (ENNReal.toReal_pos hA₀ hA₁) _
  simpa using (indicatorConstLpₗ 𝕜 r hA hA₁).cot_le_of_distortion (ν := ν) (q := q) (s := s)
    (D := 1) (Real.toNNReal_pos.mpr hb)
    (fun v ↦ by rw [norm_indicatorConstLpₗ hr₀ hA₀, Real.coe_toNNReal _ hb.le])
    (fun v ↦ by rw [one_mul, norm_indicatorConstLpₗ hr₀ hA₀, Real.coe_toNNReal _ hb.le])

/-- **Bochner spaces on the admissible side of type.** If `μ` has a measurable set of finite
positive measure, then for `1 ≤ p ≤ r < ∞` and random moments `s ≥ r` the uniform type constant
of `Lʳ(μ; E)` equals that of `E`. -/
theorem tau_Lp_eq [SigmaFinite ν] [Fact (1 ≤ p)] (hA : MeasurableSet A) (hA₀ : μ A ≠ 0)
    (hA₁ : μ A ≠ ∞) (hr : r ≠ ∞) (hpr : p ≤ r) (hrs : r ≤ s) :
    tau (Lp E r μ) ν p s = tau E ν p s :=
  le_antisymm (by simpa only [min_eq_left hpr] using tau_Lp_le (E := E) (μ := μ) (p := p) hr hrs)
    (tau_le_tau_Lp hA hA₀ hA₁)

/-- **Bochner spaces on the admissible side of cotype.** If `μ` has a measurable set of finite
positive measure, then for `1 ≤ r ≤ q`, `r < ∞`, random moments `s ≤ r` and a coefficient law
with finite `s`-th moment, the uniform cotype constant of `Lʳ(μ; E)` equals that of `E`. -/
theorem _root_.MeasureTheory.MemLp.cot_Lp_eq [IsProbabilityMeasure ν] (hν : MemLp id s ν)
    [Fact (1 ≤ q)] (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hr : r ≠ ∞)
    (hrq : r ≤ q) (hsr : s ≤ r) : cot (Lp E r μ) ν q s = cot E ν q s :=
  le_antisymm (by simpa only [max_eq_left hrq] using hν.cot_Lp_le (E := E) (μ := μ) (q := q) hr hsr)
    (cot_le_cot_Lp hA hA₀ hA₁)

end Indicator

section InfiniteDimensional

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
  {T : Type*} [MeasurableSpace T] {μ : Measure T} {p q r s : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **Type of an infinite-dimensional `Lʳ` beyond `r`.** If the scalar space `Lʳ(μ)`,
`1 ≤ r < ∞`, is infinite-dimensional and `E` is nonzero, then for every sequence exponent
`p > r`, every moment `s ≥ r` and every coefficient law with nonzero `r`-th moment, the uniform
type constant of `Lʳ(μ; E)` is infinite. The case `p = ∞` is included. -/
theorem tau_Lp_eq_top [Fact (1 ≤ p)] (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 r μ))
    (hr : r ≠ ∞) (hrp : r < p) (hrs : r ≤ s) (hν₀ : eLpNorm id r ν ≠ 0) :
    tau (Lp E r μ) ν p s = ∞ := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  refine ENNReal.eq_top_of_forall_mul_natCast_rpow_le
    (sub_pos.mpr (ENNReal.toReal_inv_lt_toReal_inv hr₀ hrp)) hν₀ fun n hn ↦ ?_
  obtain ⟨y, hy⟩ := TauCeti.exists_norm_sum_smul_eq_of_not_finiteDimensional (E := E) h hr₀ hr n
  exact (eLpNorm_mul_rpow_le_typeAt_of_norm_sum_smul_eq hy hn hrs).trans (typeAt_le_tau n)

/-- **Cotype of an infinite-dimensional `Lʳ` below `r`.** If the scalar space `Lʳ(μ)`,
`1 ≤ r < ∞`, is infinite-dimensional and `E` is nonzero, then for every sequence exponent
`1 ≤ q < r`, every moment `s ≤ r` and every coefficient law with finite `r`-th moment, the
uniform cotype constant of `Lʳ(μ; E)` is infinite. -/
theorem _root_.MeasureTheory.MemLp.cot_Lp_eq_top (hν : MemLp id r ν) [Fact (1 ≤ q)]
    (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 r μ)) (hr : r ≠ ∞) (hqr : q < r)
    (hsr : s ≤ r) : cot (Lp E r μ) ν q s = ∞ := by
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  refine ENNReal.eq_top_of_forall_mul_natCast_rpow_le
    (sub_pos.mpr (ENNReal.toReal_inv_lt_toReal_inv hq₀ hqr))
    (ENNReal.inv_ne_zero.2 hν.eLpNorm_ne_top) fun n hn ↦ ?_
  obtain ⟨y, hy⟩ := TauCeti.exists_norm_sum_smul_eq_of_not_finiteDimensional (E := E) h
    (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr n
  rw [mul_comm]
  exact (rpow_mul_inv_eLpNorm_le_cotypeAt_of_norm_sum_smul_eq hy hn hsr).trans (cotypeAt_le_cot n)

end InfiniteDimensional

end TauCeti.TypeCotype
