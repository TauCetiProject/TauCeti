/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
public import TauCeti.MeasureTheory.Function.Lp.DisjointIndicator
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.FiniteSum
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Optimal type and cotype constants of Bochner spaces

Let `1 ≤ r < ∞`. Minkowski's inequality moves the optimal constants of a normed space `E` to
the Bochner space `Lʳ(μ; E)` over an arbitrary measure, with the same constant:
`τ(min(p, r), Lʳ(E); s) ≤ τ(p, E; s)` for random moments `r ≤ s`
(`TauCeti.TypeCotype.tau_lp_le`), and `c(max(q, r), Lʳ(E); s) ≤ c(q, E; s)` for moments
`s ≤ r` and a coefficient law of finite `s`-th moment (`MeasureTheory.MemLp.cot_lp_le`). Iterating
gives the constants of mixed spaces `Lʳ¹(Lʳ²(E))`, taking the minimum with every `rᵢ` for type
and the maximum for cotype. The underlying finite-tuple estimates are
`TauCeti.eLpNorm_sum_smul_lp_le_of_type_bound` and `TauCeti.eLpNorm_lp_le_of_cotype_bound`.

Conversely, if `μ` has a measurable set `A` of finite positive measure, the normalized
indicator `x ↦ μ(A) ^ (-1 / r) 𝟙_A x` embeds `E` isometrically into `Lʳ(μ; E)`, so the Bochner
constants are at least those of `E` for every sequence exponent `≥ 1` and every moment. Hence for
`p ≤ r ≤ s` and `s ≤ r ≤ q` the Bochner constants are exactly those of `E`
(`TauCeti.TypeCotype.tau_lp_eq`, `MeasureTheory.MemLp.cot_lp_eq`).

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
(`TauCeti.TypeCotype.tau_lp_eq_top`), and for `1 ≤ q < r`, moments `s ≤ r` and `‖ξ‖ᵣ < ∞` so is
the optimal cotype constant (`MeasureTheory.MemLp.cot_lp_eq_top`).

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
theorem typeAt_lp_le [SigmaFinite ν] [Fact (1 ≤ p)] (hr : r ≠ ∞) (hrs : r ≤ s) :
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
theorem tau_lp_le [SigmaFinite ν] [Fact (1 ≤ p)] (hr : r ≠ ∞) (hrs : r ≤ s) :
    tau (Lp E r μ) ν (min p r) s ≤ tau E ν p s := by
  simp only [tau_def]
  exact iSup_mono fun _ ↦ typeAt_lp_le hr hrs

/-- **Cotype of Bochner spaces at a fixed length.** For `1 ≤ r < ∞`, random moments `s ≤ r` and
a coefficient law with finite `s`-th moment, the cotype constant of `Lʳ(μ; E)` at sequence
exponent `max q r` is at most that of `E` at `q`, including `q = ∞`. The measure `μ` is
arbitrary and `E` need not be complete. -/
theorem _root_.MeasureTheory.MemLp.cotypeAt_lp_le [IsProbabilityMeasure ν] (hν : MemLp id s ν)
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
theorem _root_.MeasureTheory.MemLp.cot_lp_le [IsProbabilityMeasure ν] (hν : MemLp id s ν)
    [Fact (1 ≤ q)] (hr : r ≠ ∞) (hsr : s ≤ r) :
    cot (Lp E r μ) ν (max q r) s ≤ cot E ν q s := by
  simp only [cot_def]
  exact iSup_mono fun _ ↦ hν.cotypeAt_lp_le hr hsr

end Transfer

section Indicator

/-- The indicator class of a set of finite positive measure scales every vector by the same
positive factor `μ(A) ^ (1 / r)`. -/
private theorem norm_indicatorConstLpₗ {𝕜 E T : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [MeasurableSpace T] {μ : Measure T} {r : ℝ≥0∞} [Fact (1 ≤ r)] {A : Set T}
    (hA : MeasurableSet A) (hA₁ : μ A ≠ ∞) (hr : r ≠ ∞) (v : E) :
    ‖indicatorConstLpₗ 𝕜 r hA hA₁ v‖ = (μ.real A ^ (1 / r.toReal)).toNNReal * ‖v‖ := by
  rw [indicatorConstLpₗ_apply, norm_indicatorConstLp
    (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr, mul_comm,
    Real.coe_toNNReal _ (by positivity)]

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {T : Type*} [MeasurableSpace T] {μ : Measure T} {ν : Measure 𝕜}
  {p q r s : ℝ≥0∞} [Fact (1 ≤ r)] {A : Set T}

/-- **Bochner spaces contain the fibre.** If `μ` has a measurable set of finite positive measure,
the uniform type constant of `E` is at most that of `Lʳ(μ; E)`, for `1 ≤ p`, every moment and
every coefficient law. -/
theorem tau_le_tau_lp [Fact (1 ≤ p)] (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    (hr : r ≠ ∞) : tau E ν p s ≤ tau (Lp E r μ) ν p s := by
  have hb : 0 < (μ.real A ^ (1 / r.toReal)).toNNReal :=
    Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (ENNReal.toReal_pos hA₀ hA₁) _)
  simpa using (indicatorConstLpₗ 𝕜 r hA hA₁).tau_le_of_distortion (ν := ν) (p := p) (s := s)
    (D := 1) hb (fun v ↦ (norm_indicatorConstLpₗ hA hA₁ hr v).ge)
    (fun v ↦ by rw [one_mul, norm_indicatorConstLpₗ hA hA₁ hr v])

/-- **Bochner spaces contain the fibre.** If `μ` has a measurable set of finite positive measure,
the uniform cotype constant of `E` is at most that of `Lʳ(μ; E)`, for `1 ≤ q`, every moment and
every coefficient law. -/
theorem cot_le_cot_lp [Fact (1 ≤ q)] (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞)
    (hr : r ≠ ∞) : cot E ν q s ≤ cot (Lp E r μ) ν q s := by
  have hb : 0 < (μ.real A ^ (1 / r.toReal)).toNNReal :=
    Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (ENNReal.toReal_pos hA₀ hA₁) _)
  simpa using (indicatorConstLpₗ 𝕜 r hA hA₁).cot_le_of_distortion (ν := ν) (q := q) (s := s)
    (D := 1) hb (fun v ↦ (norm_indicatorConstLpₗ hA hA₁ hr v).ge)
    (fun v ↦ by rw [one_mul, norm_indicatorConstLpₗ hA hA₁ hr v])

/-- **Bochner spaces on the admissible side of type.** If `μ` has a measurable set of finite
positive measure, then for `1 ≤ p ≤ r < ∞` and random moments `s ≥ r` the uniform type constant
of `Lʳ(μ; E)` equals that of `E`. -/
theorem tau_lp_eq [SigmaFinite ν] [Fact (1 ≤ p)] (hA : MeasurableSet A) (hA₀ : μ A ≠ 0)
    (hA₁ : μ A ≠ ∞) (hr : r ≠ ∞) (hpr : p ≤ r) (hrs : r ≤ s) :
    tau (Lp E r μ) ν p s = tau E ν p s :=
  le_antisymm (by simpa only [min_eq_left hpr] using tau_lp_le (E := E) (μ := μ) (p := p) hr hrs)
    (tau_le_tau_lp hA hA₀ hA₁ hr)

/-- **Bochner spaces on the admissible side of cotype.** If `μ` has a measurable set of finite
positive measure, then for `1 ≤ r ≤ q`, `r < ∞`, random moments `s ≤ r` and a coefficient law
with finite `s`-th moment, the uniform cotype constant of `Lʳ(μ; E)` equals that of `E`. -/
theorem _root_.MeasureTheory.MemLp.cot_lp_eq [IsProbabilityMeasure ν] (hν : MemLp id s ν)
    [Fact (1 ≤ q)] (hA : MeasurableSet A) (hA₀ : μ A ≠ 0) (hA₁ : μ A ≠ ∞) (hr : r ≠ ∞)
    (hrq : r ≤ q) (hsr : s ≤ r) : cot (Lp E r μ) ν q s = cot E ν q s :=
  le_antisymm (by simpa only [max_eq_left hrq] using hν.cot_lp_le (E := E) (μ := μ) (q := q) hr hsr)
    (cot_le_cot_lp hA hA₀ hA₁ hr)

end Indicator

section Disjoint

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p q r s : ℝ≥0∞} [Fact (1 ≤ r)] {n : ℕ}

/-- A tuple spanning `ℓʳₙ` isometrically has random norm `n ^ (1 / r)` times the scalar `r`-th
moment at moment `r`. -/
private theorem lawNorm_eq_of_norm_sum_smul_eq {y : Fin n → F}
    (hy : ∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ = ‖WithLp.toLp r c‖) (hn : n ≠ 0) :
    lawNorm ν r y = eLpNorm id r ν * (n : ℝ≥0∞) ^ r.toReal⁻¹ := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hcoord (i : Fin n) : eLpNorm (fun z : Fin n → 𝕜 ↦ z i) r (Measure.pi fun _ ↦ ν) =
      eLpNorm id r ν :=
    eLpNorm_comp_measurePreserving measurable_id.aestronglyMeasurable
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i)
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  calc
    lawNorm ν r y = eLpNorm (fun z : Fin n → 𝕜 ↦ WithLp.toLp r z) r (Measure.pi fun _ ↦ ν) :=
      (lawNorm_def ν r y).trans <| eLpNorm_congr_norm_ae
        (by fun_prop : Continuous fun z : Fin n → 𝕜 ↦ ∑ i, z i • y i).aestronglyMeasurable
        (PiLp.continuous_toLp r _).aestronglyMeasurable (.of_forall fun z ↦ hy z)
    _ = eLpNorm (fun _ : Fin n ↦ eLpNorm id r ν) r Measure.count := by
      rw [← eLpNorm_count_eLpNorm_eval_piLp]
      simp only [hcoord]
    _ = _ := by
      rw [eLpNorm_const _ hr₀ (NeZero.ne _), Measure.count_univ, one_div]
      simp

omit [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] in
/-- The `ℓᵖ` norm of a tuple spanning `ℓʳₙ` isometrically is `n ^ (1 / p)`. -/
private theorem ofReal_norm_toLp_eq_of_norm_sum_smul_eq [Fact (1 ≤ p)] {y : Fin n → F}
    (hy : ∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ = ‖WithLp.toLp r c‖) (hn : n ≠ 0) :
    ENNReal.ofReal ‖WithLp.toLp p y‖ = (n : ℝ≥0∞) ^ p.toReal⁻¹ := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hy₁ (i : Fin n) : ‖y i‖ = 1 := by
    simpa [Pi.single_apply] using hy (Pi.single i 1)
  have h := PiLp.norm_toLp_const' (p := p) (ι := Fin n) (1 : ℝ)
  rw [PiLp.norm_eq_of_forall_norm_eq (y := WithLp.toLp p (Function.const (Fin n) (1 : ℝ)))
    fun i ↦ by simp [hy₁], h]
  simp only [Fintype.card_fin, one_div, ENNReal.toReal_inv, NNReal.coe_natCast, norm_one, mul_one]
  rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_natCast]

/-- **Type lower bound from an isometric copy of `ℓʳₙ`.** If `n ≠ 0` vectors of `F` span `ℓʳₙ`
isometrically, then the type constant of `F` at length `n`, sequence exponent `p` and every
moment `s ≥ r` is at least `‖ξ‖ᵣ n ^ (1/r - 1/p)`. -/
theorem eLpNorm_mul_rpow_le_typeAt_of_norm_sum_smul_eq [Fact (1 ≤ p)] {y : Fin n → F}
    (hy : ∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ = ‖WithLp.toLp r c‖) (hn : n ≠ 0) (hrs : r ≤ s) :
    eLpNorm id r ν * (n : ℝ≥0∞) ^ (r.toReal⁻¹ - p.toReal⁻¹) ≤ typeAt F ν p s n := by
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc
    eLpNorm id r ν * (n : ℝ≥0∞) ^ (r.toReal⁻¹ - p.toReal⁻¹) =
        lawNorm ν r y / ENNReal.ofReal ‖WithLp.toLp p y‖ := by
      rw [lawNorm_eq_of_norm_sum_smul_eq hy hn, ofReal_norm_toLp_eq_of_norm_sum_smul_eq hy hn,
        ENNReal.rpow_sub _ _ hn₀ (ENNReal.natCast_ne_top n), mul_div_assoc]
    _ ≤ typeAt F ν p r n := div_le_typeAt y
    _ ≤ typeAt F ν p s n := typeAt_mono_moment hrs

/-- **Cotype lower bound from an isometric copy of `ℓʳₙ`.** If `n ≠ 0` vectors of `F` span `ℓʳₙ`
isometrically, then the cotype constant of `F` at length `n`, sequence exponent `q` and every
moment `s ≤ r` is at least `n ^ (1/q - 1/r) / ‖ξ‖ᵣ`. -/
theorem rpow_mul_inv_eLpNorm_le_cotypeAt_of_norm_sum_smul_eq [Fact (1 ≤ q)] {y : Fin n → F}
    (hy : ∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ = ‖WithLp.toLp r c‖) (hn : n ≠ 0) (hsr : s ≤ r) :
    (n : ℝ≥0∞) ^ (q.toReal⁻¹ - r.toReal⁻¹) * (eLpNorm id r ν)⁻¹ ≤ cotypeAt F ν q s n := by
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hn₁ : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  calc
    (n : ℝ≥0∞) ^ (q.toReal⁻¹ - r.toReal⁻¹) * (eLpNorm id r ν)⁻¹ =
        ENNReal.ofReal ‖WithLp.toLp q y‖ / lawNorm ν r y := by
      rw [lawNorm_eq_of_norm_sum_smul_eq hy hn, ofReal_norm_toLp_eq_of_norm_sum_smul_eq hy hn,
        div_eq_mul_inv, ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_ne_zero hn₀ hn₁))
          (Or.inr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hn₀) hn₁).ne'),
        ENNReal.rpow_sub _ _ hn₀ hn₁, div_eq_mul_inv]
      ring
    _ ≤ cotypeAt F ν q r n := div_le_cotypeAt y
    _ ≤ cotypeAt F ν q s n := cotypeAt_anti_moment hsr

end Disjoint

section InfiniteDimensional

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
  {T : Type*} [MeasurableSpace T] {μ : Measure T} {p q r s : ℝ≥0∞} [Fact (1 ≤ r)]

/-- **Type of an infinite-dimensional `Lʳ` beyond `r`.** If the scalar space `Lʳ(μ)`,
`1 ≤ r < ∞`, is infinite-dimensional and `E` is nonzero, then for every sequence exponent
`p > r`, every moment `s ≥ r` and every coefficient law with nonzero `r`-th moment, the uniform
type constant of `Lʳ(μ; E)` is infinite. The case `p = ∞` is included. -/
theorem tau_lp_eq_top [Fact (1 ≤ p)] (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 r μ))
    (hr : r ≠ ∞) (hrp : r < p) (hrs : r ≤ s) (hν₀ : eLpNorm id r ν ≠ 0) :
    tau (Lp E r μ) ν p s = ∞ := by
  have hr' : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  have hc : 0 < r.toReal⁻¹ - p.toReal⁻¹ := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simpa using hr'
    · exact sub_pos.2 (inv_strictAnti₀ hr' ((ENNReal.toReal_lt_toReal hr hp).2 hrp))
  refine ENNReal.eq_top_of_forall_mul_natCast_rpow_le hc hν₀ fun n hn ↦ ?_
  obtain ⟨y, hy⟩ := TauCeti.exists_norm_sum_smul_eq_of_not_finiteDimensional (E := E) h hr n
  exact (eLpNorm_mul_rpow_le_typeAt_of_norm_sum_smul_eq hy hn hrs).trans (typeAt_le_tau n)

/-- **Cotype of an infinite-dimensional `Lʳ` below `r`.** If the scalar space `Lʳ(μ)`,
`1 ≤ r < ∞`, is infinite-dimensional and `E` is nonzero, then for every sequence exponent
`1 ≤ q < r`, every moment `s ≤ r` and every coefficient law with finite `r`-th moment, the
uniform cotype constant of `Lʳ(μ; E)` is infinite. -/
theorem _root_.MeasureTheory.MemLp.cot_lp_eq_top (hν : MemLp id r ν) [Fact (1 ≤ q)]
    (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 r μ)) (hr : r ≠ ∞) (hqr : q < r)
    (hsr : s ≤ r) : cot (Lp E r μ) ν q s = ∞ := by
  have hq' : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' (hqr.trans_le le_top).ne
  have hc : 0 < q.toReal⁻¹ - r.toReal⁻¹ :=
    sub_pos.2 (inv_strictAnti₀ hq' ((ENNReal.toReal_lt_toReal (hqr.trans_le le_top).ne hr).2 hqr))
  refine ENNReal.eq_top_of_forall_mul_natCast_rpow_le hc
    (ENNReal.inv_ne_zero.2 hν.eLpNorm_ne_top) fun n hn ↦ ?_
  obtain ⟨y, hy⟩ := TauCeti.exists_norm_sum_smul_eq_of_not_finiteDimensional (E := E) h hr n
  rw [mul_comm]
  exact (rpow_mul_inv_eLpNorm_le_cotypeAt_of_norm_sum_smul_eq hy hn hsr).trans (cotypeAt_le_cot n)

end InfiniteDimensional

end TauCeti.TypeCotype
