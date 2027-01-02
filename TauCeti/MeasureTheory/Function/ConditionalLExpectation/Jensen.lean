/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Data.NNRat.Encodable
import TauCeti.Analysis.Convex.Function.ENNReal
import TauCeti.MeasureTheory.Constructions.BorelSpace.Semicontinuous
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Conditional Jensen inequality for `[0, ∞]`-valued functions

Let `φ : ℝ≥0∞ → ℝ≥0∞` be convex and lower semicontinuous on a closed set `s ⊆ [0, ∞]`, and let
`X` be a random variable with values in `s`. If the measure is σ-finite on the sub-σ-algebra `m`,
then `φ (E[X | m]) ≤ E[φ ∘ X | m]` almost everywhere, for Mathlib's conditional expectation
`MeasureTheory.condLExp` of `[0, ∞]`-valued functions. The σ-finiteness on `m` is assumed in all
results of this file: otherwise `condLExp` is `0` by convention.

Mathlib's `ConvexOn.map_condExp_le` is about real-valued convex functions and requires `X` and
`φ ∘ X` to be integrable. Here `X` and `φ ∘ X` may have infinite expectations, and `φ` may take the
value `∞`, also at finite points. The set `s` allows functions which are convex on an interval
only. An example on `[0, 1]` is the function equal to `(1 - p) f (p / (1 - p))` for `p < 1`, and to
the slope of `f` at infinity, the limit of `f x / x` as `x → ∞`, for `p = 1`. Composed with the
density of `μ` with respect to `μ + ν` and integrated for `μ + ν`, it gives the `f`-divergence of
`μ` and `ν`. Its value at `p = 1` accounts for the part of `μ` which is singular with respect to
`ν`.

The integrated forms say that conditioning decreases `∫⁻ φ(E[X | m])`: this quantity is monotone in
the sub-σ-algebra `m`, and at most `∫⁻ φ ∘ X`. For a probability measure and the trivial
sub-σ-algebra this is the unconditional inequality `φ (∫⁻ X) ≤ ∫⁻ φ ∘ X`.

## Main results

* `Convex.condLExp_mem`: a conditional expectation stays in a closed convex set of values.
* `ConvexOn.map_condLExp_le`: the conditional Jensen inequality.
* `ConvexOn.lintegral_comp_condLExp_le`, `ConvexOn.lintegral_comp_condLExp_mono`: its integrated
  forms.
* `ConvexOn.map_lintegral_le`: Jensen's inequality for the lower Lebesgue integral.

## Provenance

`ConvexOn.map_condLExp_le` is adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/Trim.lean` by Rémy Degenne, declaration `DivFunction.map_condLExp_le`,
which is the inequality for the convex functions defining `f`-divergences, a finite measure and a
measurable `X` with a finite integral. The argument, by which countably many affine inequalities
pass to the conditional expectation, is the one used there. Here the inequalities come from
`ConvexOn.exists_nnrat_affine_le_of_lt` instead of the supporting lines at rational points. The
Statlib file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds), by Rémy Degenne and Lorenzo Luccioli.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

variable {Ω : Type*} {m m₁ m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} {X : Ω → ℝ≥0∞}
  {s : Set ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞}

/-- The inequalities `p x + q ≤ φ x + r x + u` on `s` with nonnegative rational coefficients pass to
the conditional expectation, all of them outside one null set. The conditional expectation of the
sum `φ ∘ X + r X` splits because `φ ∘ X` is almost everywhere measurable; `X` need not be. -/
private lemma ae_forall_affine_condLExp_le (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    (hφX : AEMeasurable[m₀] (fun ω ↦ φ (X ω)) P) (hXs : ∀ᵐ ω ∂P, X ω ∈ s) :
    ∀ᵐ ω ∂P, ∀ p q r u : ℚ≥0, (∀ x ∈ s, p * x + q ≤ φ x + r * x + u) →
      p * P⁻[X | m] ω + q ≤ P⁻[fun ω ↦ φ (X ω) | m] ω + r * P⁻[X | m] ω + u := by
  refine ae_all_iff.2 fun p ↦ ae_all_iff.2 fun q ↦ ae_all_iff.2 fun r ↦ ae_all_iff.2 fun u ↦
    ae_all_iff.2 fun hle ↦ ?_
  have hc (c : ℚ≥0) : P⁻[fun _ : Ω ↦ (c : ℝ≥0∞) | m] = fun _ ↦ (c : ℝ≥0∞) := condLExp_const hm P _
  have hne (c : ℚ≥0) : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_nnratCast c ▸ ENNReal.coe_ne_top
  have hle' : (p : ℝ≥0∞) • X + (fun _ ↦ (q : ℝ≥0∞)) ≤ᵐ[P]
      (fun ω ↦ φ (X ω)) + (r : ℝ≥0∞) • X + (fun _ ↦ (u : ℝ≥0∞)) := by
    filter_upwards [hXs] with ω hω using hle _ hω
  have hadd : P⁻[(fun ω ↦ φ (X ω)) + (r : ℝ≥0∞) • X | m] =ᵐ[P]
      P⁻[fun ω ↦ φ (X ω) | m] + P⁻[(r : ℝ≥0∞) • X | m] :=
    condLExp_add_left _ hφX
  filter_upwards [condLExp_mono (mΩ := m) hle', condLExp_smul' (mΩ := m) X (hne p),
    condLExp_smul' (mΩ := m) X (hne r),
    condLExp_add_right (mΩ := m) ((p : ℝ≥0∞) • X) (aemeasurable_const (b := (q : ℝ≥0∞))),
    condLExp_add_right (mΩ := m) ((fun ω ↦ φ (X ω)) + (r : ℝ≥0∞) • X)
      (aemeasurable_const (b := (u : ℝ≥0∞))), hadd]
    with ω h1 h2 h3 h4 h5 h6
  simpa only [h2, h3, h4, h5, h6, hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1

/-- **A conditional expectation stays in a closed convex set.** Let the measure be σ-finite on the
sub-σ-algebra `m`. If `X` takes its values in a closed convex subset `s` of `[0, ∞]`, so does
`E[X | m]`, almost everywhere. The function `X` need not be measurable. -/
theorem Convex.condLExp_mem (hs : Convex ℝ≥0 s) (hsc : IsClosed s) (hm : m ≤ m₀)
    [SigmaFinite (P.trim hm)] (hXs : ∀ᵐ ω ∂P, X ω ∈ s) :
    ∀ᵐ ω ∂P, P⁻[X | m] ω ∈ s := by
  filter_upwards [ae_forall_affine_condLExp_le (φ := fun _ ↦ 0) hm aemeasurable_const hXs]
    with ω hω
  by_contra hmem
  obtain ⟨p, q, r, u, hle, hlt⟩ := (convexOn_const 0 hs).exists_nnrat_affine_le_of_lt
    lowerSemicontinuousOn_const hsc ENNReal.zero_ne_top fun h ↦ absurd h hmem
  refine (hω p q r u hle).not_gt ?_
  rwa [condLExp_const hm]

namespace ConvexOn

/-- **Conditional Jensen inequality for `[0, ∞]`-valued functions.** Let `φ` be convex and lower
semicontinuous on a closed set `s ⊆ [0, ∞]`, let `X` take its values in `s`, and let the measure be
σ-finite on the sub-σ-algebra `m`. Then `φ (E[X | m]) ≤ E[φ ∘ X | m]` almost everywhere. No
integrability is assumed, and `φ` may take the value `∞`. Only `φ ∘ X` has to be almost everywhere
measurable; if `X` is, this holds by `LowerSemicontinuousOn.comp_aemeasurable`. -/
theorem map_condLExp_le (hφ : ConvexOn ℝ≥0 s φ) (hlsc : LowerSemicontinuousOn φ s)
    (hs : IsClosed s) (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    (hφX : AEMeasurable[m₀] (fun ω ↦ φ (X ω)) P) (hXs : ∀ᵐ ω ∂P, X ω ∈ s) :
    (fun ω ↦ φ (P⁻[X | m] ω)) ≤ᵐ[P] P⁻[fun ω ↦ φ (X ω) | m] := by
  filter_upwards [ae_forall_affine_condLExp_le (φ := φ) hm hφX hXs] with ω hω
  by_contra! hlt
  obtain ⟨p, q, r, u, hle, hlt'⟩ := hφ.exists_nnrat_affine_le_of_lt hlsc hs hlt.ne_top fun _ ↦ hlt
  exact (hω p q r u hle).not_gt hlt'

/-- Conditioning on a sub-σ-algebra `m` on which the measure is σ-finite decreases the integral of a
convex function: `∫⁻ φ (E[X | m]) ≤ ∫⁻ φ ∘ X`. Here `φ` is convex and lower semicontinuous on a
closed set containing the values of `X`, and only `φ ∘ X` has to be almost everywhere measurable. -/
theorem lintegral_comp_condLExp_le (hφ : ConvexOn ℝ≥0 s φ) (hlsc : LowerSemicontinuousOn φ s)
    (hs : IsClosed s) (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    (hφX : AEMeasurable[m₀] (fun ω ↦ φ (X ω)) P) (hXs : ∀ᵐ ω ∂P, X ω ∈ s) :
    ∫⁻ ω, φ (P⁻[X | m] ω) ∂P ≤ ∫⁻ ω, φ (X ω) ∂P :=
  (lintegral_mono_ae (hφ.map_condLExp_le hlsc hs hm hφX hXs)).trans_eq (lintegral_condLExp hm P _)

/-- **Jensen's inequality for the lower Lebesgue integral.** Let `φ` be convex and lower
semicontinuous on a closed set `s ⊆ [0, ∞]`, and let `X` take its values in `s`. Then
`φ (∫⁻ X) ≤ ∫⁻ φ ∘ X` for a probability measure. Neither integral has to be finite, and `φ` may take
the value `∞`. Only `φ ∘ X` has to be almost everywhere measurable. -/
theorem map_lintegral_le [IsProbabilityMeasure P] (hφ : ConvexOn ℝ≥0 s φ)
    (hlsc : LowerSemicontinuousOn φ s) (hs : IsClosed s)
    (hφX : AEMeasurable[m₀] (fun ω ↦ φ (X ω)) P) (hXs : ∀ᵐ ω ∂P, X ω ∈ s) :
    φ (∫⁻ ω, X ω ∂P) ≤ ∫⁻ ω, φ (X ω) ∂P := by
  simpa only [condLExp_bot, lintegral_const, measure_univ, mul_one] using
    hφ.lintegral_comp_condLExp_le hlsc hs bot_le hφX hXs

/-- The integral `∫⁻ φ (E[X | m])` of a convex function of a conditional expectation is monotone in
the sub-σ-algebra `m`: if `m ≤ m₁` and the measure is σ-finite on the smaller σ-algebra `m`, the
integral for `m` is at most the integral for `m₁`. Here `φ` is convex and lower semicontinuous on a
closed set containing the values of `X`, and `X` need not be measurable. -/
theorem lintegral_comp_condLExp_mono (hφ : ConvexOn ℝ≥0 s φ) (hlsc : LowerSemicontinuousOn φ s)
    (hs : IsClosed s) (hle : m ≤ m₁) (hm₁ : m₁ ≤ m₀) [SigmaFinite (P.trim (hle.trans hm₁))]
    (hXs : ∀ᵐ ω ∂P, X ω ∈ s) :
    ∫⁻ ω, φ (P⁻[X | m] ω) ∂P ≤ ∫⁻ ω, φ (P⁻[X | m₁] ω) ∂P := by
  have : SigmaFinite (P.trim hm₁) := sigmaFiniteTrim_mono hm₁ hle
  calc ∫⁻ ω, φ (P⁻[X | m] ω) ∂P
      = ∫⁻ ω, φ (P⁻[P⁻[X | m₁] | m] ω) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [TauCeti.MeasureTheory.condLExp_condLExp_of_le (P := P) (X := X) hle hm₁]
          with ω hω
        rw [hω]
    _ ≤ ∫⁻ ω, φ (P⁻[X | m₁] ω) ∂P :=
        have hmem := hφ.1.condLExp_mem hs hm₁ hXs
        hφ.lintegral_comp_condLExp_le hlsc hs (hle.trans hm₁)
          (hlsc.comp_aemeasurable (measurable_condLExp' _ _ _).aemeasurable hmem) hmem

end ConvexOn
