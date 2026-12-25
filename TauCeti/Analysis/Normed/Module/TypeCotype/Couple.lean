/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Matrix
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Symmetry
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
import TauCeti.Analysis.Normed.Module.TypeCotype.Length
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# Type constants of interpolation spaces

Let `(X₀, X₁)` be a compatible couple, `0 < θ < 1`, and let `1 ≤ p₀, p₁ < ∞` with
`1 / p = (1 - θ) / p₀ + θ / p₁`. For every probability law `ν` of the scalar coefficients and every
length `n`, the type constant of an interpolation space at the interpolated exponent is at most the
geometric mean of the endpoint type constants,

  `τᵛ(p, X_θ; p) ≤ τᵛ(p₀, X₀; p₀) ^ (1 - θ) * τᵛ(p₁, X₁; p₁) ^ θ`,

both at a fixed length (`typeAt`) and uniformly (`tau`). This holds for Calderón's complex
interpolation space `[X₀, X₁]_θ` of complex spaces
(`TauCeti.TypeCotype.tau_complexMethodSpace_le`) and for the Lions–Peetre second mean space over
`ℝ` or `ℂ` (`TauCeti.TypeCotype.tau_meanSpace_le`). In particular uniform phases and real signs
are allowed, and the constants may be zero or infinite, with the extended-nonnegative convention
`0 * ∞ = 0`.

The type constant is the norm of the finite synthesis map `x ↦ ∑ᵢ zᵢ xᵢ` from `ℓᵖ` of the fibre to
`Lᵖ` of the product law. When `ν` is supported by finitely many scalars, the synthesis map is a
scalar matrix between finite `Lᵖ` spaces, so the matrix interpolation theorems
`TauCeti.CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le` and
`TauCeti.CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le` apply. A general law with finite
endpoint constants has finite moments of order `max p₀ p₁`, so it is approximated in `Lᵖ` by simple
functions `q` of the coefficient. Replacing the coefficients `zᵢ` by `q zᵢ` changes the random
norms of a tuple by at most the `Lᵖ(ν)` distance times its `ℓ¹` norm
(`MeasureTheory.eLpNorm_sum_comp_smul_le_add`), and the law of `q` is finitely supported
(`MeasureTheory.Measure.lawNorm_map`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.1.3, pp. 55–56.
* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*,
  Publ. Math. IHÉS 19 (1964), Chapter I.
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal Topology

namespace TauCeti.TypeCotype

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] {ν : Measure 𝕜} {p r t : ℝ≥0∞} {n : ℕ} {a : ℝ≥0∞}

section Approximation

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

omit [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] in
/-- If `g` is within `a / n` of `h` in `Lʳ(ν)`, then for `1 ≤ t ≤ r` the random sums of length `n`
with coefficients `g zᵢ` and `h zᵢ` differ in `Lᵗ` by at most `a` times the `ℓᵗ` norm. -/
private theorem eLpNorm_sum_comp_smul_le_add_mul [IsProbabilityMeasure ν] [Fact (1 ≤ t)]
    (htr : t ≤ r) {g h : 𝕜 → 𝕜} (hg : AEStronglyMeasurable g ν) (hh : AEStronglyMeasurable h ν)
    (hgh : eLpNorm (g - h) r ν ≤ a / n) (x : Fin n → Y) :
    eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, g (z i) • x i) t (Measure.pi fun _ ↦ ν) ≤
      eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, h (z i) • x i) t (Measure.pi fun _ ↦ ν) +
        a * ‖WithLp.toLp t x‖ₑ := by
  refine (eLpNorm_sum_comp_smul_le_add Fact.out hg hh x).trans (add_le_add le_rfl ?_)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hsum : ∑ i, ‖x i‖ₑ ≤ n * ‖WithLp.toLp t x‖ₑ := by
    calc ∑ i, ‖x i‖ₑ ≤ ∑ _i : Fin n, ‖WithLp.toLp t x‖ₑ := Finset.sum_le_sum fun i _ ↦ by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (WithLp.toLp t x) i)
      _ = n * ‖WithLp.toLp t x‖ₑ := by simp
  calc eLpNorm (g - h) t ν * ∑ i, ‖x i‖ₑ ≤ a / n * (n * ‖WithLp.toLp t x‖ₑ) :=
        mul_le_mul' ((eLpNorm_le_eLpNorm_of_exponent_le htr).trans hgh) hsum
    _ = a * ‖WithLp.toLp t x‖ₑ := by
      rw [← mul_assoc, ENNReal.div_mul_cancel (by simp [hn.ne']) (by simp)]

/-- For a simple function `q`, the random sums with coefficients `q zᵢ` are random sums over the
finite set of values of `q`, with the law of `q`. -/
private theorem eLpNorm_sum_val_smul_pi_map [IsProbabilityMeasure ν] (q : SimpleFunc 𝕜 𝕜)
    (x : Fin n → Y) :
    eLpNorm (fun c : Fin n → range q ↦ ∑ i, (c i : 𝕜) • x i) t
        (Measure.pi fun _ ↦ ν.map (rangeFactorization q)) =
      eLpNorm (fun z : Fin n → 𝕜 ↦ ∑ i, q (z i) • x i) t (Measure.pi fun _ ↦ ν) := by
  have hq : Measurable (rangeFactorization q) := q.measurable.subtype_mk
  have hval : (ν.map (rangeFactorization q)).map Subtype.val = ν.map q := by
    rw [Measure.map_map measurable_subtypeVal hq]
    rfl
  rw [← lawNorm_map measurable_subtypeVal.aemeasurable, hval,
    lawNorm_map q.measurable.aemeasurable]

/-- Endpoint bound for the finite model: if a simple function `q` is within `a / n` of the
coefficient in `Lʳ(ν)`, then the random sums over the law of `q` satisfy the type inequality of
length `n` at every exponent `1 ≤ t ≤ r`, with constant `typeAt Y ν t t n + a`. -/
private theorem eLpNorm_sum_val_smul_le [IsProbabilityMeasure ν] [Fact (1 ≤ t)] (htr : t ≤ r)
    (q : SimpleFunc 𝕜 𝕜) (hq : eLpNorm (⇑q - id) r ν ≤ a / n) (x : Fin n → Y) :
    eLpNorm (fun c : Fin n → range q ↦ ∑ i, (c i : 𝕜) • x i) t
        (Measure.pi fun _ ↦ ν.map (rangeFactorization q)) ≤
      (typeAt Y ν t t n + a) * eLpNorm x t Measure.count := by
  rw [eLpNorm_sum_val_smul_pi_map, eLpNorm_count_eq_enorm_toLp, add_mul]
  refine (eLpNorm_sum_comp_smul_le_add_mul htr q.aestronglyMeasurable aestronglyMeasurable_id hq
    x).trans (add_le_add ?_ le_rfl)
  simpa only [id, lawNorm_def, ofReal_norm] using
    lawNorm_le_typeAt_mul (ν := ν) (p := t) (s := t) x

/-- If a simple function `q` is within `a / n` of the coefficient in `Lʳ(ν)`, then for
`1 ≤ t ≤ r` the random norm of a tuple of length `n` exceeds the random norm over the law of `q` by
at most `a` times its `ℓᵗ` norm. -/
private theorem lawNorm_le_eLpNorm_sum_val_smul_add [IsProbabilityMeasure ν] [Fact (1 ≤ t)]
    (htr : t ≤ r) (q : SimpleFunc 𝕜 𝕜) (hq : eLpNorm (id - ⇑q) r ν ≤ a / n) (x : Fin n → Y) :
    lawNorm ν t x ≤ eLpNorm (fun c : Fin n → range q ↦ ∑ i, (c i : 𝕜) • x i) t
        (Measure.pi fun _ ↦ ν.map (rangeFactorization q)) + a * ‖WithLp.toLp t x‖ₑ := by
  rw [eLpNorm_sum_val_smul_pi_map]
  simpa only [id, lawNorm_def] using
    eLpNorm_sum_comp_smul_le_add_mul htr aestronglyMeasurable_id q.aestronglyMeasurable hq x

/-- If the type constant of positive length of a nonzero space vanishes at a positive exponent,
then the coefficient law is concentrated at zero, and every type constant of that length
vanishes. -/
private theorem typeAt_eq_zero_of_typeAt_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [Nontrivial X] [IsProbabilityMeasure ν] [Fact (1 ≤ t)] (hr : r ≠ 0)
    (hn : 0 < n) (h : typeAt X ν r r n = 0) : typeAt Y ν t t n = 0 := by
  have hid : eLpNorm id r ν = 0 :=
    le_antisymm ((eLpNorm_le_typeAt (E := X) hr hn).trans h.le) bot_le
  rw [eLpNorm_eq_zero_iff hr] at hid
  have hid' : eLpNorm id t ν = 0 := (eLpNorm_eq_zero_iff (one_pos.trans_le Fact.out).ne').2 hid
  have hle := eLpNorm_sum_comp_smul_le_add (ν := ν) (ι := Fin n) (E := Y) (s := t) (g := id)
    (h := 0) Fact.out aestronglyMeasurable_id aestronglyMeasurable_zero
  refine le_antisymm (typeAt_le_iff.2 fun y ↦ ?_) bot_le
  simpa [lawNorm_def, hid'] using hle y

/-- A finite type constant of positive length on a nonzero space forces a finite moment of the
coefficient law at the type exponent. -/
private theorem memLp_id_of_typeAt_ne_top {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [Nontrivial X] [IsProbabilityMeasure ν] [Fact (1 ≤ t)] (hn : 0 < n)
    (hT : typeAt X ν t t n ≠ ∞) : MemLp id t ν :=
  (memLp_iff_eLpNorm_of_ne_zero (one_pos.trans_le Fact.out).ne').2 <| lt_of_le_of_lt
    (eLpNorm_le_typeAt (E := X) (one_pos.trans_le Fact.out).ne' hn) (lt_top_iff_ne_top.2 hT)

end Approximation

section Generic

variable {X₀ X₁ W : Type*} [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁]
  [NormedSpace 𝕜 X₁] [NormedAddCommGroup W] [NormedSpace 𝕜 W] {θ : ℝ} {p₀ p₁ : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]

/-- The finite matrix interpolation property of `W` between `X₀` and `X₁` at length `n`: every
scalar matrix whose rows are the tuples of a finite set of scalars and which is bounded on the
endpoint `Lᵖ` spaces is bounded on `Lᵖ(W)` by the geometric mean of the endpoint bounds. -/
private abbrev MatrixInterpolation (X₀ X₁ W : Type*) [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (θ : ℝ) (p₀ p₁ p : ℝ≥0∞) (n : ℕ) : Prop :=
  ∀ (S : Set 𝕜) [Finite S] (σ : Measure (Fin n → S)) [IsProbabilityMeasure σ] (C₀ C₁ : ℝ≥0),
    (∀ x : Fin n → X₀, eLpNorm (fun c ↦ ∑ i, (c i : 𝕜) • x i) p₀ σ ≤
      C₀ * eLpNorm x p₀ Measure.count) →
    (∀ x : Fin n → X₁, eLpNorm (fun c ↦ ∑ i, (c i : 𝕜) • x i) p₁ σ ≤
      C₁ * eLpNorm x p₁ Measure.count) →
    ∀ y : Fin n → W, eLpNorm (fun c ↦ ∑ i, (c i : 𝕜) • y i) p σ ≤
      (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ * eLpNorm y p Measure.count

/-- One approximation step: under the matrix interpolation property, finite endpoint type
constants `T₀` and `T₁` and any `0 < a < ∞` give the type bound
`(T₀ + a) ^ (1 - θ) * (T₁ + a) ^ θ + a` on `W`. -/
private theorem typeAt_le_of_matrixInterpolation_add [IsProbabilityMeasure ν]
    (hpr : p ≤ max p₀ p₁) (hr : max p₀ p₁ ≠ ∞) (hν : MemLp id (max p₀ p₁) ν)
    (hT₀ : typeAt X₀ ν p₀ p₀ n ≠ ∞) (hT₁ : typeAt X₁ ν p₁ p₁ n ≠ ∞) (ha : a ∈ Ioo 0 1)
    (hW : MatrixInterpolation (𝕜 := 𝕜) X₀ X₁ W θ p₀ p₁ p n) :
    typeAt W ν p p n ≤
      (typeAt X₀ ν p₀ p₀ n + a) ^ (1 - θ) * (typeAt X₁ ν p₁ p₁ n + a) ^ θ + a := by
  obtain ⟨q, hq, -⟩ := hν.exists_simpleFunc_eLpNorm_sub_lt hr
    (ENNReal.div_pos ha.1.ne' (ENNReal.natCast_ne_top n)).ne'
  have hq' : eLpNorm (⇑q - id) (max p₀ p₁) ν ≤ a / n := by
    rw [eLpNorm_sub_comm]
    exact hq.le
  have ha' : a ≠ ∞ := (ha.2.trans ENNReal.one_lt_top).ne
  have hC₀ := eLpNorm_sum_val_smul_le (Y := X₀) (t := p₀) le_sup_left q hq'
  have hC₁ := eLpNorm_sum_val_smul_le (Y := X₁) (t := p₁) le_sup_right q hq'
  rw [← ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hT₀, ha'⟩)] at hC₀
  rw [← ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hT₁, ha'⟩)] at hC₁
  have := q.finite_range.to_subtype
  have hmat := hW (range q) _ _ _ hC₀ hC₁
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hT₀, ha'⟩),
    ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hT₁, ha'⟩)] at hmat
  refine typeAt_le_iff.2 fun y ↦ ?_
  rw [ofReal_norm, add_mul]
  refine (lawNorm_le_eLpNorm_sum_val_smul_add hpr q hq.le y).trans (add_le_add ?_ le_rfl)
  simpa only [eLpNorm_count_eq_enorm_toLp] using hmat y

/-- Under the matrix interpolation property, finite endpoint type constants of nonzero spaces
interpolate with their geometric mean. -/
private theorem typeAt_le_of_matrixInterpolation_of_ne_top [IsProbabilityMeasure ν]
    [Nontrivial X₀] [Nontrivial X₁] (hn : 0 < n) (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)
    (hθ : θ ∈ Icc 0 1) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hT₀ : typeAt X₀ ν p₀ p₀ n ≠ ∞) (hT₁ : typeAt X₁ ν p₁ p₁ n ≠ ∞)
    (hW : MatrixInterpolation (𝕜 := 𝕜) X₀ X₁ W θ p₀ p₁ p n) :
    typeAt W ν p p n ≤ typeAt X₀ ν p₀ p₀ n ^ (1 - θ) * typeAt X₁ ν p₁ p₁ n ^ θ := by
  have hν : MemLp id (max p₀ p₁) ν := by
    rcases le_total p₀ p₁ with h | h
    · simpa [max_eq_right h] using memLp_id_of_typeAt_ne_top (X := X₁) hn hT₁
    · simpa [max_eq_left h] using memLp_id_of_typeAt_ne_top (X := X₀) hn hT₀
  set T₀ := typeAt X₀ ν p₀ p₀ n
  set T₁ := typeAt X₁ ν p₁ p₁ n
  -- Let the approximation parameter `a` tend to zero.
  have hF : Tendsto (fun a ↦ (T₀ + a) ^ (1 - θ) * (T₁ + a) ^ θ + a) (𝓝[>] 0)
      (𝓝 (T₀ ^ (1 - θ) * T₁ ^ θ)) := by
    have h₀ : Tendsto (fun a ↦ (T₀ + a) ^ (1 - θ)) (𝓝 0) (𝓝 (T₀ ^ (1 - θ))) := by
      simpa [Function.comp_def] using ((ENNReal.continuous_rpow_const).tendsto _).comp
        (tendsto_const_nhds.add tendsto_id : Tendsto (fun a ↦ T₀ + a) (𝓝 0) (𝓝 (T₀ + 0)))
    have h₁ : Tendsto (fun a ↦ (T₁ + a) ^ θ) (𝓝 0) (𝓝 (T₁ ^ θ)) := by
      simpa [Function.comp_def] using ((ENNReal.continuous_rpow_const).tendsto _).comp
        (tendsto_const_nhds.add tendsto_id : Tendsto (fun a ↦ T₁ + a) (𝓝 0) (𝓝 (T₁ + 0)))
    have hmul := ENNReal.Tendsto.mul h₀
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hθ.1 hT₁)) h₁
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) hT₀))
    simpa using (hmul.add tendsto_id).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hF ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0∞) < 1)] with a ha
  exact typeAt_le_of_matrixInterpolation_add (mem_uIcc_of_inv_eq hθ hp).2
    (by simp [hp₀, hp₁]) hν hT₀ hT₁ ha hW

/-- Under the matrix interpolation property, and when `W` vanishes as soon as an endpoint does,
the fixed-length type constants interpolate with their geometric mean, including zero and
infinite constants. -/
private theorem typeAt_le_of_matrixInterpolation [IsProbabilityMeasure ν] (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hθ : θ ∈ Ioo 0 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hW₀ : Subsingleton X₀ → Subsingleton W) (hW₁ : Subsingleton X₁ → Subsingleton W)
    (hW : MatrixInterpolation (𝕜 := 𝕜) X₀ X₁ W θ p₀ p₁ p n) :
    typeAt W ν p p n ≤ typeAt X₀ ν p₀ p₀ n ^ (1 - θ) * typeAt X₁ ν p₁ p₁ n ^ θ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rcases subsingleton_or_nontrivial X₀ with h₀ | h₀
  · have := hW₀ h₀
    simp
  rcases subsingleton_or_nontrivial X₁ with h₁ | h₁
  · have := hW₁ h₁
    simp
  have hne (s : ℝ≥0∞) [Fact (1 ≤ s)] : s ≠ 0 := (one_pos.trans_le Fact.out).ne'
  by_cases hz₀ : typeAt X₀ ν p₀ p₀ n = 0
  · simp [typeAt_eq_zero_of_typeAt_eq_zero (X := X₀) (Y := W) (t := p) (hne p₀) hn hz₀]
  by_cases hz₁ : typeAt X₁ ν p₁ p₁ n = 0
  · simp [typeAt_eq_zero_of_typeAt_eq_zero (X := X₁) (Y := W) (t := p) (hne p₁) hn hz₁]
  by_cases hT₀ : typeAt X₀ ν p₀ p₀ n = ∞
  · rw [hT₀, ENNReal.top_rpow_of_pos (sub_pos.2 hθ.2),
      ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hz₁) hθ.1.le).ne']
    exact le_top
  by_cases hT₁ : typeAt X₁ ν p₁ p₁ n = ∞
  · rw [hT₁, ENNReal.top_rpow_of_pos hθ.1, ENNReal.mul_top
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hz₀) (sub_nonneg.2 hθ.2.le)).ne']
    exact le_top
  exact typeAt_le_of_matrixInterpolation_of_ne_top hn hp₀ hp₁ (Ioo_subset_Icc_self hθ) hp hT₀ hT₁
    hW

end Generic

section ComplexMethod

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {A : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  {ν : Measure ℂ} [IsProbabilityMeasure ν]

/-- **Complex interpolation of type, fixed length.** For every probability law of the coefficients,
the type constant of length `n` of Calderón's complex interpolation space `[X₀, X₁]_θ` at the
exponent `1 / p = (1 - θ) / p₀ + θ / p₁` is at most the geometric mean of the endpoint type
constants of length `n`, for finite `p₀, p₁ ≥ 1`. Zero and infinite constants are included. -/
theorem typeAt_complexMethodSpace_le (hθ : θ ∈ Ioo 0 1) (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (n : ℕ) :
    typeAt (A.ComplexMethodSpace θ) ν p p n ≤
      typeAt X₀ ν p₀ p₀ n ^ (1 - θ) * typeAt X₁ ν p₁ p₁ n ^ θ := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hp⟩
  refine typeAt_le_of_matrixInterpolation (W := A.ComplexMethodSpace θ) hp₀ hp₁ hθ hp
    (fun _ ↦ CompatibleCouple.ComplexMethodSpace.subsingleton_of_subsingleton_fst θ)
    (fun _ ↦ CompatibleCouple.ComplexMethodSpace.subsingleton_of_subsingleton_snd θ) ?_
  intro S _ σ _ C₀ C₁ h₀ h₁ y
  have key := CompatibleCouple.ComplexMethodSpace.eLpNorm_sum_smul_le (C := A) (ρ := Measure.count)
    (σ := σ) hθ hp (fun c i ↦ (c i : ℂ)) h₀ h₁ y
  -- The two sides differ only in the instance path to the scalar action of `ℂ` (through
  -- `NormedField ℂ` or through `Complex.instSemiring`); `exact` times out unfolding them, while
  -- `convert` closes the instance goals directly.
  convert key using 4

/-- **Complex interpolation of type.** For every probability law of the coefficients, the type
constant of Calderón's complex interpolation space `[X₀, X₁]_θ` at the exponent
`1 / p = (1 - θ) / p₀ + θ / p₁` is at most the geometric mean of the endpoint type constants, for
finite `p₀, p₁ ≥ 1`. Zero and infinite constants are included. -/
theorem tau_complexMethodSpace_le (hθ : θ ∈ Ioo 0 1) (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    tau (A.ComplexMethodSpace θ) ν p p ≤ tau X₀ ν p₀ p₀ ^ (1 - θ) * tau X₁ ν p₁ p₁ ^ θ := by
  rw [tau_def]
  exact iSup_le fun n ↦ (typeAt_complexMethodSpace_le hθ hp₀ hp₁ hp n).trans <| mul_le_mul'
    (ENNReal.rpow_le_rpow (typeAt_le_tau n) (sub_nonneg.2 hθ.2.le))
    (ENNReal.rpow_le_rpow (typeAt_le_tau n) hθ.1.le)

end ComplexMethod

section MeanSpace

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {A : CompatibleCouple 𝕜 X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  [Fact (θ ∈ Ioo 0 1)] {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- **Real interpolation of type, fixed length.** For every probability law of the coefficients,
the type constant of length `n` of the Lions–Peetre second mean space `S(X₀, X₁)` at the exponent
`1 / p = (1 - θ) / p₀ + θ / p₁` is at most the geometric mean of the endpoint type constants of
length `n`, for finite `p₀, p₁ ≥ 1`. Zero and infinite constants are included. -/
theorem typeAt_meanSpace_le (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (n : ℕ) :
    typeAt (A.MeanSpace θ p₀ p₁) ν p p n ≤
      typeAt X₀ ν p₀ p₀ n ^ (1 - θ) * typeAt X₁ ν p₁ p₁ n ^ θ := by
  have hθ : θ ∈ Ioo 0 1 := Fact.out
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hp⟩
  have htrivial (hi : Subsingleton A.inter) : Subsingleton (A.MeanSpace θ p₀ p₁) :=
    let := hi
    CompatibleCouple.MeanSpace.subsingleton_of_subsingleton_inter
  refine typeAt_le_of_matrixInterpolation (W := A.MeanSpace θ p₀ p₁) hp₀ hp₁ hθ hp
    (fun _ ↦ htrivial A.interFst_injective.subsingleton)
    (fun _ ↦ htrivial A.interSnd_injective.subsingleton) ?_
  intro S _ σ _ C₀ C₁ h₀ h₁ y
  have key := CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le (C := A) (ρ := Measure.count)
    (σ := σ) hp (fun c i ↦ (c i : 𝕜)) h₀ h₁ y
  -- As in `typeAt_complexMethodSpace_le`, the sides differ only in instance paths.
  convert key using 4

/-- **Real interpolation of type.** For every probability law of the coefficients, the type
constant of the Lions–Peetre second mean space `S(X₀, X₁)` at the exponent
`1 / p = (1 - θ) / p₀ + θ / p₁` is at most the geometric mean of the endpoint type constants, for
finite `p₀, p₁ ≥ 1`. Zero and infinite constants are included. -/
theorem tau_meanSpace_le (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    tau (A.MeanSpace θ p₀ p₁) ν p p ≤ tau X₀ ν p₀ p₀ ^ (1 - θ) * tau X₁ ν p₁ p₁ ^ θ := by
  have hθ : θ ∈ Ioo 0 1 := Fact.out
  rw [tau_def]
  exact iSup_le fun n ↦ (typeAt_meanSpace_le hp₀ hp₁ hp n).trans <| mul_le_mul'
    (ENNReal.rpow_le_rpow (typeAt_le_tau n) (sub_nonneg.2 hθ.2.le))
    (ENNReal.rpow_le_rpow (typeAt_le_tau n) hθ.1.le)

end MeanSpace

end TauCeti.TypeCotype
