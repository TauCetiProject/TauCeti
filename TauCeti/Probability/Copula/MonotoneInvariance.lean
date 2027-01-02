/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Copula.Basic
import TauCeti.Probability.Copula.Sklar
import TauCeti.Probability.Distributions.Bernoulli.Cdf
import TauCeti.Topology.UnitInterval.Half

/-!
# Invariance of copulas under nondecreasing coordinatewise maps

If `C` is a copula of a measure `ν` on `ι → ℝ` for a finite index type `ι` and each
`T i : ℝ → ℝ` is monotone (nondecreasing), then `C` is also a copula of the pushforward law
`ν.map fun y i ↦ T i (y i)`. Neither continuity nor strict monotonicity of `T i`, nor continuity
of the margins of `ν`, is required, and `IsProbabilityMeasure ν` is inferred automatically from
`IsCopulaOf C ν` (`TauCeti.IsCopulaOf.isProbabilityMeasure`).

## Main statements

* `TauCeti.IsCopulaOf.map_monotone`: invariance of `IsCopulaOf` under coordinatewise monotone
  maps;
* `TauCeti.isCopulaOf_map_orderIso_iff`: bidirectional invariance under coordinatewise order
  isomorphisms of `ℝ`;
* `TauCeti.IsCopulaOf.map_comp_monotone` and `TauCeti.IsCopulaOf.of_hasLaw_monotone`:
  random-vector pushforward and `ProbabilityTheory.HasLaw` forms of monotone invariance;
* `TauCeti.IsCopulaOf.map_affine`, `TauCeti.isCopulaOf_map_affine_iff`,
  `TauCeti.IsCopulaOf.map_mul_left`, `TauCeti.isCopulaOf_map_mul_left_iff`,
  `TauCeti.isCopulaOf_map_add_right_iff`, and `TauCeti.IsCopulaOf.map_indicator_Ici`: invariance
  under affine, scaling, translation, and threshold-indicator coordinate maps.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, preprint, ETH Zürich, 10 September 2001
  (people.math.ethz.ch/~embrecht/ftp/copchapter.pdf); published in *Handbook of Heavy Tailed
  Distributions in Finance*, Elsevier, 2003, pp. 329-384, doi:10.1016/B978-044450896-6.50010-8.
  Thm 2.6, p. 6, for strictly increasing maps and continuous margins.
* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls*, preprint, ETH Zürich, November 1998
  (people.math.ethz.ch/~embrecht/ftp/pitfalls.pdf). Prop 2, p. 6, for continuous increasing maps.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace TauCeti

/-! ### Invariance under nondecreasing maps -/

section

variable {ι : Type*} [Finite ι] {C ν : Measure (ι → ℝ)}

/-- **Invariance of copulas under coordinatewise nondecreasing maps.** If `C` is a copula of `ν`
and each `T i : ℝ → ℝ` is monotone (nondecreasing), then `C` is a copula of the pushforward
`ν.map fun y i ↦ T i (y i)`. Neither continuity nor strict monotonicity of `T i`, nor continuity
of the margins of `ν`, is assumed. -/
theorem IsCopulaOf.map_monotone (h : IsCopulaOf C ν) {T : ι → ℝ → ℝ} (hT : ∀ i, Monotone (T i)) :
    IsCopulaOf C (ν.map fun y i ↦ T i (y i)) := by
  have := h.isProbabilityMeasure
  let μ : ι → Measure ℝ := fun i ↦ ν.map fun z ↦ z i
  have hμ (i : ι) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).2 inferInstance
  have hTμ (i : ι) : IsProbabilityMeasure ((μ i).map (T i)) :=
    (Measure.isProbabilityMeasure_map_iff (hT i).measurable.aemeasurable).2 inferInstance
  have hΦ : Measurable fun y : ι → ℝ ↦ fun i ↦ T i (y i) :=
    Measurable.of_eval fun i ↦ (hT i).measurable.comp (measurable_pi_apply i)
  have hQ : Measurable fun u : ι → ℝ ↦ fun i ↦ (μ i).quantile (u i) :=
    Measurable.of_eval fun i ↦ (μ i).measurable_quantile.comp (measurable_pi_apply i)
  have hae : (fun u : ι → ℝ ↦ fun i ↦ T i ((μ i).quantile (u i))) =ᵐ[C]
      fun u i ↦ ((μ i).map (T i)).quantile (u i) := by
    refine (ae_all_iff.2 fun i ↦ ?_).mono fun u hu ↦ funext hu
    have hq := Measure.quantile_map_volume_Ioo_ae
      ((hT i).comp_monotoneOn (μ i).monotoneOn_quantile)
    rw [← Measure.map_map (hT i).measurable (μ i).measurable_quantile,
      (μ i).map_quantile_volume_Ioo] at hq
    have hq' : ∀ᵐ t ∂(C.map fun u : ι → ℝ ↦ u i),
        T i ((μ i).quantile t) = ((μ i).map (T i)).quantile t := by
      rw [h.isCopula.map_eval i, ← restrict_Ioo_eq_restrict_Icc]
      exact hq.symm
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hq'
  have hmap : ν.map (fun y i ↦ T i (y i)) =
      C.map fun u i ↦ ((μ i).map (T i)).quantile (u i) := by
    conv_lhs => rw [← h.map_quantile_eq]
    rw [Measure.map_map hΦ hQ]
    exact Measure.map_congr hae
  rw [hmap]
  exact h.isCopula.isCopulaOf_map_quantile fun i ↦ (μ i).map (T i)

/-- Coordinatewise order isomorphisms of `ℝ` preserve the set of copulas of `ν` in both
directions. -/
theorem isCopulaOf_map_orderIso_iff (e : ι → ℝ ≃o ℝ) :
    IsCopulaOf C (ν.map fun y i ↦ e i (y i)) ↔ IsCopulaOf C ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_monotone fun i ↦ (e i).monotone⟩
  have h1 := h.map_monotone (T := fun i ↦ (e i).symm) fun i ↦ (e i).symm.monotone
  have hf : Measurable fun y : ι → ℝ ↦ fun i ↦ e i (y i) :=
    Measurable.of_eval fun i ↦ (e i).monotone.measurable.comp (measurable_pi_apply i)
  have hg : Measurable fun y : ι → ℝ ↦ fun i ↦ (e i).symm (y i) :=
    Measurable.of_eval fun i ↦ (e i).symm.monotone.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_map hg hf] at h1
  simpa [Function.comp_def] using h1

/-- **Random-vector pushforward form of monotone invariance.** If `C` is a copula of the law
`P.map X` of an a.e.-measurable random vector `X`, then `C` is a copula of the law of
`fun ω i ↦ T i (X ω i)` for any monotone maps `T i`. -/
theorem IsCopulaOf.map_comp_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ι → ℝ} (h : IsCopulaOf C (P.map X)) (hX : AEMeasurable X P)
    {T : ι → ℝ → ℝ} (hT : ∀ i, Monotone (T i)) :
    IsCopulaOf C (P.map fun ω i ↦ T i (X ω i)) := by
  have hΦ : Measurable fun y : ι → ℝ ↦ fun i ↦ T i (y i) :=
    Measurable.of_eval fun i ↦ (hT i).measurable.comp (measurable_pi_apply i)
  have hcomp : P.map (fun ω i ↦ T i (X ω i)) = (P.map X).map (fun y i ↦ T i (y i)) :=
    (AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hX).symm
  rw [hcomp]
  exact h.map_monotone hT

/-- **`HasLaw` form of monotone invariance.** If `C` is a copula of `ν` and `X` has law `ν` under
`P`, then `C` is a copula of the law of `fun ω i ↦ T i (X ω i)` for any monotone maps `T i`. -/
theorem IsCopulaOf.of_hasLaw_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ι → ℝ} (h : IsCopulaOf C ν) (hX : HasLaw X ν P)
    {T : ι → ℝ → ℝ} (hT : ∀ i, Monotone (T i)) :
    IsCopulaOf C (P.map fun ω i ↦ T i (X ω i)) :=
  (hX.map_eq.symm ▸ h).map_comp_monotone hX.aemeasurable hT

/-! ### Componentwise transformation corollaries -/

/-- Coordinatewise nonnegative-slope affine maps `t ↦ a i * t + b i` preserve `IsCopulaOf`. -/
theorem IsCopulaOf.map_affine (h : IsCopulaOf C ν) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    IsCopulaOf C (ν.map fun y i ↦ a i * y i + b i) :=
  h.map_monotone fun i _ _ hxy ↦ add_le_add_left (mul_le_mul_of_nonneg_left hxy (ha i)) (b i)

/-- Coordinatewise positive-slope affine maps preserve `IsCopulaOf` in both directions. -/
theorem isCopulaOf_map_affine_iff {a b : ι → ℝ} (ha : ∀ i, 0 < a i) :
    IsCopulaOf C (ν.map fun y i ↦ a i * y i + b i) ↔ IsCopulaOf C ν :=
  isCopulaOf_map_orderIso_iff fun i ↦
    (OrderIso.mulLeft₀ (a i) (ha i)).trans (OrderIso.addRight (b i))

/-- Coordinatewise nonnegative scaling `t ↦ a i * t` preserves `IsCopulaOf`. -/
theorem IsCopulaOf.map_mul_left (h : IsCopulaOf C ν) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    IsCopulaOf C (ν.map fun y i ↦ a i * y i) := by
  simpa using h.map_affine (b := 0) ha

/-- Coordinatewise positive scaling `t ↦ a i * t` preserves `IsCopulaOf` in both directions. -/
theorem isCopulaOf_map_mul_left_iff {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    IsCopulaOf C (ν.map fun y i ↦ a i * y i) ↔ IsCopulaOf C ν := by
  simpa using isCopulaOf_map_affine_iff (C := C) (ν := ν) (b := 0) ha

/-- Coordinatewise translation `t ↦ t + b i` preserves `IsCopulaOf` in both directions. -/
theorem isCopulaOf_map_add_right_iff (b : ι → ℝ) :
    IsCopulaOf C (ν.map fun y i ↦ y i + b i) ↔ IsCopulaOf C ν := by
  simpa using isCopulaOf_map_affine_iff (C := C) (ν := ν) (a := fun _ ↦ 1) (b := b)
    (fun _ ↦ zero_lt_one)

/-- Coordinatewise threshold indicators `(Ici (c i)).indicator 1` preserve `IsCopulaOf`. -/
theorem IsCopulaOf.map_indicator_Ici (h : IsCopulaOf C ν) (c : ι → ℝ) :
    IsCopulaOf C (ν.map fun y i ↦ (Ici (c i)).indicator (1 : ℝ → ℝ) (y i)) := by
  refine h.map_monotone fun i x y hxy ↦ ?_
  by_cases hx : c i ≤ x
  · simp [hx, hx.trans hxy]
  · by_cases hy : c i ≤ y <;> simp [hx, hy]

end

/-! ### Concrete checks and sharpness examples -/

/-- Step, clamped, and constant nondecreasing maps (discontinuous or non-strictly-monotone) all
preserve `IsCopulaOf`. -/
example {C ν : Measure (Fin 3 → ℝ)} (h : IsCopulaOf C ν) :
    IsCopulaOf C (ν.map fun y i ↦
      (![fun t : ℝ ↦ if t < 1 then (0 : ℝ) else 5, fun t : ℝ ↦ min t 1, fun _ : ℝ ↦ (3 : ℝ)] i)
        (y i)) := by
  refine h.map_monotone fun i ↦ ?_
  fin_cases i
  · intro x y hxy
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    split_ifs <;> linarith
  · exact fun _ _ hxy ↦ min_le_min_right 1 hxy
  · exact monotone_const

private theorem measureReal_comonotoneLaw_uniform_fin_two (u : Fin 2 → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) :
    (comonotoneLaw fun _ : Fin 2 ↦ volume.restrict (Icc (0 : ℝ) 1)).real (Iic u) =
      min (u 0) (u 1) := by
  rw [measureReal_comonotoneLaw_Iic]
  have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
      cdf (volume.restrict (Icc (0 : ℝ) 1)) (u i)) =
      min (cdf (volume.restrict (Icc (0 : ℝ) 1)) (u 0))
        (cdf (volume.restrict (Icc (0 : ℝ) 1)) (u 1)) := by
    simp [Fin.univ_succ, Finset.inf'_insert]
  rw [hinf, ← isCopula_comonotoneLaw_uniform.map_eval (0 : Fin 2),
    isCopula_comonotoneLaw_uniform.cdf_map_eval 0 (hu 0),
    isCopula_comonotoneLaw_uniform.cdf_map_eval 0 (hu 1)]

private theorem isCopulaOf_comonotoneLaw_twoPoint_diag :
    IsCopulaOf (comonotoneLaw fun _ : Fin 2 ↦ volume.restrict (Icc (0 : ℝ) 1))
      Ber(![(0 : ℝ), 0], ![(1 : ℝ), 1], unitInterval.half) := by
  classical
  set ν : Measure (Fin 2 → ℝ) := Ber(![(0 : ℝ), 0], ![(1 : ℝ), 1], unitInterval.half)
  refine isCopulaOf_iff.2 ⟨isCopula_comonotoneLaw_uniform, fun x ↦ ?_⟩
  have hmarg (i : Fin 2) : ν.map (fun y ↦ y i) = Ber((0 : ℝ), 1, unitInterval.half) := by
    rw [map_bernoulliMeasure' _ _ (measurable_pi_apply i)]
    fin_cases i <;> rfl
  have hF (i : Fin 2) :
      cdf (ν.map fun y ↦ y i) (x i) =
        (if (0 : ℝ) ≤ x i then (1 / 2 : ℝ) else 0) + if (1 : ℝ) ≤ x i then 1 / 2 else 0 := by
    rw [hmarg i, TauCeti.Probability.cdf_bernoulliMeasure]
    norm_num [unitInterval.coe_half]
  have hlhs : ν.real (Iic x) =
      (if (0 : ℝ) ≤ x 0 ∧ (0 : ℝ) ≤ x 1 then (1 / 2 : ℝ) else 0) +
        if (1 : ℝ) ≤ x 0 ∧ (1 : ℝ) ≤ x 1 then 1 / 2 else 0 := by
    rw [bernoulliMeasure_real_apply unitInterval.half measurableSet_Iic]
    simp only [mem_Iic, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      unitInterval.toNNReal_half, unitInterval.symm_half, NNReal.coe_inv, NNReal.coe_ofNat]
    split_ifs <;> norm_num
  have hrhs :
      (comonotoneLaw fun _ : Fin 2 ↦ volume.restrict (Icc (0 : ℝ) 1)).real
          (Iic fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) =
        min (cdf (ν.map fun y ↦ y 0) (x 0)) (cdf (ν.map fun y ↦ y 1) (x 1)) :=
    measureReal_comonotoneLaw_uniform_fin_two _ fun i ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
  rw [hlhs, hrhs, hF 0, hF 1]
  by_cases h00 : (0 : ℝ) ≤ x 0 <;> by_cases h01 : (0 : ℝ) ≤ x 1 <;>
    by_cases h10 : (1 : ℝ) ≤ x 0 <;> by_cases h11 : (1 : ℝ) ≤ x 1 <;>
    simp [h00, h01, h10, h11] <;> linarith

/-- **Sharpness of `Monotone (T i)` in `IsCopulaOf.map_monotone`.** For the comonotone two-point
law `ν = Ber(![0, 0], ![1, 1], 1 / 2)` and the comonotone copula `M`, `IsCopulaOf M ν` holds,
but negating the first coordinate (`T₀ t = -t`, `T₁ t = t`) yields a countermonotonic law for which
`IsCopulaOf M` fails at `(-1, 0)` (`0 ≠ 1 / 2`). -/
example :
    let M : Measure (Fin 2 → ℝ) := comonotoneLaw fun _ : Fin 2 ↦ volume.restrict (Icc (0 : ℝ) 1)
    let ν : Measure (Fin 2 → ℝ) := Ber(![(0 : ℝ), 0], ![(1 : ℝ), 1], unitInterval.half)
    IsCopulaOf M ν ∧
      ¬ IsCopulaOf M (ν.map fun y i ↦ (![fun t : ℝ ↦ -t, fun t : ℝ ↦ t] i) (y i)) := by
  classical
  intro M ν
  refine ⟨isCopulaOf_comonotoneLaw_twoPoint_diag, fun hbad ↦ ?_⟩
  let Φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y i ↦ (![fun t : ℝ ↦ -t, fun t : ℝ ↦ t] i) (y i)
  have hΦ : Measurable Φ := Measurable.of_eval fun i ↦ by
    fin_cases i
    · exact (measurable_pi_apply 0).neg
    · exact measurable_pi_apply 1
  have hpt0 : Φ ![(0 : ℝ), 0] = ![(0 : ℝ), 0] := by ext i; fin_cases i <;> simp [Φ]
  have hpt1 : Φ ![(1 : ℝ), 1] = ![(-1 : ℝ), 1] := by ext i; fin_cases i <;> simp [Φ]
  have hν' : ν.map Φ = Ber(![(0 : ℝ), 0], ![(-1 : ℝ), 1], unitInterval.half) := by
    rw [map_bernoulliMeasure' _ _ hΦ, hpt0, hpt1]
  have hm0 : (ν.map Φ).map (fun y ↦ y 0) = Ber((0 : ℝ), -1, unitInterval.half) := by
    rw [hν', map_bernoulliMeasure' _ _ (measurable_pi_apply 0)]; rfl
  have hm1 : (ν.map Φ).map (fun y ↦ y 1) = Ber((0 : ℝ), 1, unitInterval.half) := by
    rw [hν', map_bernoulliMeasure' _ _ (measurable_pi_apply 1)]; rfl
  have hlhs : (ν.map Φ).real (Iic ![(-1 : ℝ), 0]) = 0 := by
    rw [hν', bernoulliMeasure_real_apply unitInterval.half measurableSet_Iic]
    have h0 : ¬ ![(0 : ℝ), 0] ∈ Iic ![(-1 : ℝ), 0] := by
      simp [Pi.le_def, Fin.forall_fin_two]
    have h1 : ¬ ![(-1 : ℝ), 1] ∈ Iic ![(-1 : ℝ), 0] := by
      simp [Pi.le_def, Fin.forall_fin_two]
    simp [h0, h1]
  have hc0 : cdf ((ν.map Φ).map fun y ↦ y 0) (-1 : ℝ) = 1 / 2 := by
    rw [hm0, TauCeti.Probability.cdf_bernoulliMeasure]
    norm_num [unitInterval.coe_half]
  have hc1 : cdf ((ν.map Φ).map fun y ↦ y 1) (0 : ℝ) = 1 / 2 := by
    rw [hm1, TauCeti.Probability.cdf_bernoulliMeasure]
    norm_num [unitInterval.coe_half]
  have hrhs : M.real (Iic fun i ↦ cdf ((ν.map Φ).map fun y ↦ y i) (![(-1 : ℝ), 0] i)) = 1 / 2 := by
    calc M.real (Iic fun i ↦ cdf ((ν.map Φ).map fun y ↦ y i) (![(-1 : ℝ), 0] i))
        = min (cdf ((ν.map Φ).map fun y ↦ y 0) (-1)) (cdf ((ν.map Φ).map fun y ↦ y 1) 0) :=
          measureReal_comonotoneLaw_uniform_fin_two _ fun i ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
      _ = 1 / 2 := by rw [hc0, hc1, min_self]
  have heq := hbad.measureReal_Iic ![(-1 : ℝ), 0]
  linarith

end TauCeti
