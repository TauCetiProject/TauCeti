/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ehrling's inequality

Let `i : X → Y` be a compact linear operator and `j : Y → Z` an injective continuous linear map.
Ehrling's inequality says that the `Y`-norm of `i x` is bounded by an arbitrarily small multiple
of the `X`-norm of `x` plus a multiple of the weaker `Z`-norm of `j (i x)`: for every `ε > 0`
there is `C` with

`‖i x‖ ≤ ε * ‖x‖ + C * ‖j (i x)‖` for all `x`.

The typical instance is a chain of Sobolev spaces `W^{k,p} ⊆ W^{l,p} ⊆ Lᵖ` on a compact base with
`k > l`, where the first inclusion is compact by Rellich's theorem. The inequality is then the
interpolation bound `‖u‖_{W^{l,p}} ≤ ε ‖u‖_{W^{k,p}} + C_ε ‖u‖_{Lᵖ}`.

Its main use is in a priori estimates. An estimate `‖x‖ ≤ C * ‖T x‖ + ‖i x‖` whose error term
is measured in an intermediate norm can be rewritten with the error term in any weaker norm
(`IsCompactOperator.exists_norm_le_of_compact_estimate`). For elliptic estimates on a compact
base this replaces the lower-order Sobolev norm by any weaker norm of the Sobolev scale.

Integrating the inequality in a parameter gives its `Lᵖ` form
`‖i ∘ f‖_{Lᵖ} ≤ ε ‖f‖_{Lᵖ} + C ‖j ∘ i ∘ f‖_{Lᵖ}` for continuous `i`
(`IsCompactOperator.exists_eLpNorm_le_mul_eLpNorm_add_mul_eLpNorm`), the form used in the
Aubin–Lions compactness theorem.

A family `f a : E → X` of continuous linear maps, bounded in operator norm on a set `s` of
parameters, whose composites `j ∘ i ∘ f a` depend continuously on `a ∈ s` in operator norm, has
composites `i ∘ f a` that already depend continuously on `a ∈ s` in operator norm
(`IsCompactOperator.continuousOn_comp_of_continuousOn_comp`). For a family of operators into a
Sobolev space `H^t` on a compact base that depends continuously on the parameter only as operators
into a weaker `H^r`, this gives continuity, and hence measurability, as operators into every
intermediate `H^s`, as needed to integrate approximate resolvents in a spectral parameter.

No completeness is assumed, the domain and the intermediate space may be seminormed, and the
scalar field is any nontrivially normed field.

The proof adapts the shell normalization of
`ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate` in
`TauCeti.Analysis.Normed.Operator.Compact.Estimate`: a failing sequence is rescaled so that its
images under the compact operator lie in a fixed shell.

## Main declarations

* `IsCompactOperator.exists_norm_le_mul_norm_add_mul_norm`: Ehrling's inequality.
* `IsCompactOperator.exists_norm_le_of_compact_estimate`: weakening the norm of the error term
  in an a priori estimate.
* `IsCompactOperator.exists_eLpNorm_le_mul_eLpNorm_add_mul_eLpNorm`: Ehrling's inequality in
  `Lᵖ`.
* `IsCompactOperator.continuousOn_comp_of_continuousOn_comp`: continuity of operator families
  through a compact operator.

## References

* G. Ehrling, *On a type of eigenvalue problem for certain elliptic differential operators*,
  Math. Scand. **2** (1954), 267–285.
* J.-L. Lions, *Quelques méthodes de résolution des problèmes aux limites non linéaires*,
  Dunod, 1969, Chapitre 1, Lemme 5.1.
-/

public section

namespace IsCompactOperator

open Filter
open scoped Topology

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
variable {i : X →ₗ[𝕜] Y} {j : Y →L[𝕜] Z}

/-- **Ehrling's inequality.** If `i : X → Y` is a compact operator and `j : Y → Z` is an injective
continuous linear map, then for every `ε > 0` there is `C ≥ 0` with
`‖i x‖ ≤ ε * ‖x‖ + C * ‖j (i x)‖` for all `x`. -/
theorem exists_norm_le_mul_norm_add_mul_norm (hi : IsCompactOperator i)
    (hj : Function.Injective j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖i x‖ ≤ ε * ‖x‖ + C * ‖j (i x)‖ := by
  by_contra! hcon
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm 𝕜
  -- A failure of the bound with constant `n + 1`, rescaled so that `i x` lies in a fixed shell.
  have hshell : ∀ n : ℕ, ∃ x : X, ‖x‖ ≤ ε⁻¹ ∧ ‖a‖⁻¹ ≤ ‖i x‖ ∧
      ‖j (i x)‖ ≤ 1 / (n + 1) := by
    intro n
    obtain ⟨u, hu⟩ := hcon (n + 1) (by positivity)
    have hu0 : ‖i u‖ ≠ 0 := (lt_of_le_of_lt (by positivity) hu).ne'
    obtain ⟨d, -, hdlt, hdge, -⟩ := rescale_to_shell_semi_normed ha one_pos hu0
    rw [norm_smul] at hdlt
    have hsmul : ‖d‖ * (ε * ‖u‖ + (n + 1) * ‖j (i u)‖) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hu.le (norm_nonneg d)).trans hdlt.le
    have hdu : 0 ≤ ‖d‖ * (ε * ‖u‖) := by positivity
    have hdj : 0 ≤ ‖d‖ * ((n + 1) * ‖j (i u)‖) := by positivity
    refine ⟨d • u, ?_, by rwa [map_smul, ← one_div], ?_⟩
    · rw [norm_smul, inv_eq_one_div, le_div_iff₀' hε]
      nlinarith
    · rw [map_smul, map_smul, norm_smul, le_div_iff₀ (by positivity)]
      nlinarith
  choose v hvbound hvge hjv using hshell
  obtain ⟨y, ψ, hψ, hy⟩ := hi.exists_subseq_tendsto hvbound
  have hjy : j y = 0 := tendsto_nhds_unique ((j.continuous.tendsto y).comp hy)
    (squeeze_zero_norm (fun n ↦ hjv (ψ n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop))
  have hy0 : y = 0 := hj (by rw [hjy, map_zero])
  have hyge : ‖a‖⁻¹ ≤ ‖y‖ := ge_of_tendsto' hy.norm fun n ↦ hvge (ψ n)
  rw [hy0, norm_zero] at hyge
  exact hyge.not_gt (by positivity)

/-- **Weakening the error term of an a priori estimate.** If `i : X → Y` is compact,
`j : Y → Z` is injective and `‖x‖ ≤ C * ‖T x‖ + ‖i x‖` for all `x`, then the error term may be
measured in the weaker norm of `Z`: there is `D ≥ 0` with `‖x‖ ≤ 2 * C * ‖T x‖ + D * ‖j (i x)‖`
for all `x`. -/
theorem exists_norm_le_of_compact_estimate {F : Type*} [SeminormedAddCommGroup F]
    (hi : IsCompactOperator i) (hj : Function.Injective j) {T : X → F} {C : ℝ}
    (hbound : ∀ x, ‖x‖ ≤ C * ‖T x‖ + ‖i x‖) :
    ∃ D, 0 ≤ D ∧ ∀ x, ‖x‖ ≤ 2 * C * ‖T x‖ + D * ‖j (i x)‖ := by
  obtain ⟨D, hD, h⟩ := hi.exists_norm_le_mul_norm_add_mul_norm hj (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨2 * D, by positivity, fun x ↦ by linarith [hbound x, h x]⟩

end IsCompactOperator

namespace IsCompactOperator

open MeasureTheory
open scoped ENNReal

variable {𝕜 X Y Z α : Type*} [NontriviallyNormedField 𝕜]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
variable [MeasurableSpace α] {μ : Measure α} {i : X →L[𝕜] Y} {j : Y →L[𝕜] Z}

/-- **Ehrling's inequality in `Lᵖ`.** If `i : X → Y` is a compact operator and `j : Y → Z` is an
injective continuous linear map, then for every `ε > 0` there is `C ≥ 0` with
`‖i ∘ f‖_p ≤ ε ‖f‖_p + C ‖j ∘ i ∘ f‖_p` for every `1 ≤ p ≤ ∞` and every `f : α → X`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_add_mul_eLpNorm (hi : IsCompactOperator i)
    (hj : Function.Injective j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ f : α → X,
      eLpNorm (fun x ↦ i (f x)) p μ ≤ ENNReal.ofReal ε * eLpNorm f p μ +
        ENNReal.ofReal C * eLpNorm (fun x ↦ j (i (f x))) p μ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_mul_norm_add_mul_norm (i := (i : X →ₗ[𝕜] Y)) hi hj hε
  refine ⟨C, hC, fun {p} hp f ↦ ?_⟩
  by_cases! hf : ¬ AEStronglyMeasurable f μ
  · simp [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (ENNReal.ofReal_pos.2 hε).ne']
  exact TauCeti.eLpNorm_le_mul_add_mul_of_ae_norm_le hp (i.continuous.comp_aestronglyMeasurable hf)
    hf ((j.comp i).continuous.comp_aestronglyMeasurable hf) (A := ε.toNNReal) (B := C.toNNReal)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.coe_toNNReal _ hε.le, Real.coe_toNNReal _ hC] using h (f x))

end IsCompactOperator

namespace IsCompactOperator

open Filter
open scoped Topology

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- **Continuity through a compact operator.** Let `i : X → Y` be compact and `j : Y → Z`
injective, and let `f a : E → X` be continuous linear maps with operator norms at most `C` for
`a ∈ s`. If `a ↦ j ∘ i ∘ f a` is continuous on `s` in operator norm, so is `a ↦ i ∘ f a`. -/
theorem continuousOn_comp_of_continuousOn_comp {E α : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace α] {i : X →L[𝕜] Y} (hi : IsCompactOperator i)
    {j : Y →L[𝕜] Z} (hj : Function.Injective j) {f : α → E →L[𝕜] X} {s : Set α} {C : ℝ}
    (hf : ∀ a ∈ s, ‖f a‖ ≤ C) (hjif : ContinuousOn (fun a ↦ (j ∘L i) ∘L f a) s) :
    ContinuousOn (fun a ↦ i ∘L f a) s := by
  intro a ha
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set C₀ := max C 0
  have : 0 ≤ C₀ := le_max_right C 0
  -- Ehrling's inequality with a constant small enough for the bounded part.
  obtain ⟨D, hD, hEhr⟩ := exists_norm_le_mul_norm_add_mul_norm (i := (i : X →ₗ[𝕜] Y))
    (by rwa [ContinuousLinearMap.coe_coe]) hj (ε := ε / (4 * (C₀ + 1))) (by positivity)
  simp only [ContinuousLinearMap.coe_coe] at hEhr
  filter_upwards [Metric.tendsto_nhds.1 (hjif a ha) (ε / (2 * (D + 1))) (by positivity),
    self_mem_nhdsWithin] with b hb hbs
  rw [dist_eq_norm] at hb ⊢
  have hfab : ‖f b - f a‖ ≤ 2 * C₀ := (norm_sub_le _ _).trans (by
    linarith [(hf b hbs).trans (le_max_left C 0), (hf a ha).trans (le_max_left C 0)])
  have hle : ‖i ∘L f b - i ∘L f a‖ ≤
      ε / (4 * (C₀ + 1)) * (2 * C₀) + D * (ε / (2 * (D + 1))) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have h1 := hEhr ((f b - f a) v)
    have h2 : ‖(f b - f a) v‖ ≤ 2 * C₀ * ‖v‖ :=
      ((f b - f a).le_opNorm v).trans (by gcongr)
    have h3 : ‖j (i ((f b - f a) v))‖ ≤ ε / (2 * (D + 1)) * ‖v‖ := by
      rw [← ContinuousLinearMap.comp_sub] at hb
      exact ((((j ∘L i) ∘L (f b - f a))).le_opNorm v).trans (by gcongr)
    rw [← ContinuousLinearMap.comp_sub]
    calc ‖i ((f b - f a) v)‖
        ≤ ε / (4 * (C₀ + 1)) * (2 * C₀ * ‖v‖) + D * (ε / (2 * (D + 1)) * ‖v‖) :=
          h1.trans (by gcongr)
      _ = _ := by ring
  refine hle.trans_lt ?_
  have h1 : ε / (4 * (C₀ + 1)) * (2 * C₀) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : D * (ε / (2 * (D + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end IsCompactOperator
