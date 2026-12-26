/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.OpenCell.Kernel.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Sobolev.Bound
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System

/-!
# The kernels at the Gram section are `L²` contractions

For the full function `W` of a Bessel system, the Sobolev bound at the Gram section
(`TauCeti.setLIntegral_enorm_integral_smul_sq_besselGramSection_le`) bounds the integral over
the `(u, h) ∈ U⁰ × U(κ)` with `‖u‖ ≤ P²⁰` of `‖∫ β(y) W(γ_Z (u ι(h))⁻¹ y) dy‖²`. By
`TauCeti.IsBesselFunction.isL2Contraction_of_setLIntegral_eNorm_integral_smul_sq_le` the kernels
`W(s γ_Z (u ι(h))⁻¹ y) ⊗ conj W(t(u, h) y)` on a compact set are then an `L²` contraction.

## Main results

* `TauCeti.BesselSystem.isL2Contraction_besselGramSection`: the contraction.

## References

* Adapted from `New.BesselSystem.isL2Contraction_gramSection`
  in `src/New/Spanning/Bessel/OpenCellBound.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC).
-/

public section

open Matrix Matrix.unitaryGroupOf MeasureTheory TauCeti.Matrix ComplexConjugate ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "G" => unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
  [MeasurableSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]

namespace BesselSystem

variable {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  {b : ℝ} {f : ℕ} (X : BesselSystem ϱ 1 μ μq b f)

/-- **The kernels at the Gram section are `L²` contractions.** Let `μ` be the Haar measure of `G`
normalized by the Cayley measure and `μq` its quotient by `U`. Let `P ≥ 8 r`, where
`r = #(BesselIndex ϱ κ)`, and `P ≥ b⁵`, let
`c ≥ 0` and let every `Y` within `P⁻⁶` of `Z` be bounded in the open cell by `P` with
`c ≤ gramDisc 1 Y`. Let `A` be compact with norms at most `P ^ 20`, and `Ω ⊆ U⁰` with norms at most
`P ^ 20`. On `U⁰ × U(κ)` take `m`, `besselU0Volume × μU` times
`besselOpenCellConstant * c ^ (|κ| - 1)`, and let `s` and all `t x` lie in the Bessel subgroup.
Then the kernels `W(s γ_Z (u ι(h))⁻¹ y) ⊗ conj W(t(u, h) y)` on `A`, for `W = X.full`, form an `L²`
contraction from `L²` of `(m (Ω × U(κ)))⁻¹ P ^ (2000 n²) (#I / deg)` times the measure of density
`1_A ‖W‖²` to `L²` of `m` conditioned on `Ω × U(κ)`, where `n = ϱ + 1`. -/
theorem isL2Contraction_besselGramSection [μ.IsHaarMeasure] {N : ℕ}
    (e : BesselIndex ϱ κ ≃ Fin N) (k : κ)
    (μU : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μU] [μU.IsHaarMeasure]
    (hμ : μ = (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ •
      cayleyMeasure (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
        ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)))
    (hμq : μq = μ.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ (middleGram 1)).subtype)
    {P c : ℝ} (hP : 8 * Fintype.card (BesselIndex ϱ κ) ≤ P) (hbP : b ^ 5 ≤ P) (hc : 0 ≤ c)
    {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ}
    (hdisc : ∀ Y ∈ Metric.ball Z (P ^ 6)⁻¹, c ≤ gramDisc 1 Y)
    (hcell : ∀ Y ∈ Metric.ball Z (P ^ 6)⁻¹, Y.IsBoundedInCell P)
    {A : Set G} (hA : IsCompact A) (hA_norm : ∀ y ∈ A, ‖mat(y)‖ ≤ P ^ 20)
    {Ω : Set (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))} (hΩ : ∀ v ∈ Ω, ‖mat(v.val)‖ ≤ P ^ 20)
    {s : G} (hs : s ∈ besselS ϱ (middleGram 1))
    {t : besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) × unitaryGroup κ ℂ → G}
    (ht : ∀ x, t x ∈ besselS ϱ (middleGram 1)) :
    let m := ENNReal.ofReal (besselOpenCellConstant ϱ (Fintype.card κ) * c ^ (Fintype.card κ - 1)) •
      (besselU0Volume ϱ κ 1).prod μU
    IsL2Contraction m[|Ω ×ˢ Set.univ] (μ.restrict A)
      (((m (Ω ×ˢ Set.univ))⁻¹ * (ENNReal.ofReal (P ^ (2000 * (ϱ + 1) ^ 2)) *
          ENNReal.ofReal (Fintype.card X.Index / X.deg))) •
        μ.withDensity fun y ↦ A.indicator 1 y * ‖X.full y‖ₑ ^ 2)
      fun (i : X.Index × X.Index) x y ↦
        X.full (s * (besselGramSection k Z * (x.1.val * splitInclusion ϱ 1 x.2)⁻¹) * y) i.1 *
          conj (X.full (t x * y) i.2) := by
  subst hμq
  intro m
  have hg : Measurable fun x : besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) × unitaryGroup κ ℂ ↦
      besselGramSection k Z * (x.1.val * splitInclusion ϱ 1 x.2)⁻¹ :=
    (continuous_const.mul ((continuous_subtypeVal.comp continuous_fst).mul
      ((continuous_splitInclusion ϱ (1 : ℂ)).comp continuous_snd)).inv).measurable
  refine X.isCutPair.isBesselFunction.isL2Contraction_of_setLIntegral_eNorm_integral_smul_sq_le
    one_ne_zero (star_one ℂ) hA hs ht hg fun β _ hβ hβ_supp ↦ ?_
  refine (lintegral_mono_set (s := Ω ×ˢ Set.univ)
    (t := {q | ‖mat(q.1.val)‖ ≤ P ^ 20}) fun x hx ↦ hΩ x.1 hx.1).trans ?_
  exact setLIntegral_enorm_integral_smul_sq_besselGramSection_le e k μU hμ hP
    (X.hasSchurBound P hbP) hc hdisc hcell hβ fun y hy ↦ hA_norm y (hβ_supp hy)

end BesselSystem

end TauCeti
