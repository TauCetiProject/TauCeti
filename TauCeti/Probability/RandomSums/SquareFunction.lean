/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Interchange
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# Square functions of random sums

Let `ξ = (ξᵢ)` be finitely many random scalars on a probability space `(Ω, P)`, for instance
independent real signs, Haar phases or standard Gaussians, and let `fᵢ : A → E` be functions on a
measure space `(A, μ)` with values in a normed space `E`. For exponents `p` and `s` put
`u = min p s` and `v = max p s`. This file proves that the scalar comparison of random sums with
the Euclidean norm of their coefficients,

`(∑ᵢ ‖cᵢ‖²)^{1/2} ≤ a ‖∑ᵢ ξᵢ cᵢ‖_{Lᵘ(P)}` and `‖∑ᵢ ξᵢ cᵢ‖_{Lᵛ(P)} ≤ b (∑ᵢ ‖cᵢ‖²)^{1/2}`
for all `c : ι → E`,

passes to the square function in `Lˢ(μ)`:

`‖(∑ᵢ ‖fᵢ‖²)^{1/2}‖_{Lˢ(μ)} ≤ a ‖ω ↦ ‖∑ᵢ ξᵢ(ω) fᵢ‖_{Lˢ(μ)}‖_{Lᵖ(P)}`, and
`‖ω ↦ ‖∑ᵢ ξᵢ(ω) fᵢ‖_{Lˢ(μ)}‖_{Lᵖ(P)} ≤ b ‖(∑ᵢ ‖fᵢ‖²)^{1/2}‖_{Lˢ(μ)}`.

For scalar `E` and an orthonormal system `ξ`, the comparisons in the hypotheses say that `a` is an
admissible moment multiplier from `u` to `2` and `b` one from `2` to `v`: for independent signs,
phases or Gaussians these are the Khintchine inequalities, and the conclusions are the
corresponding square function estimates in `Lˢ`. The exponents are arbitrary, including `p < 1`.
For such product laws the comparisons assumed here follow from the scalar moment comparisons
together with the second-moment identity `‖∑ᵢ ξᵢ cᵢ‖_{L²(P)} = (∑ᵢ ‖cᵢ‖²)^{1/2}`; this form of the
estimates, and the necessity of the scalar comparisons, is in
`TauCeti.Probability.RandomSums.SquareFunction.MomentBound`.

The comparisons apply pointwise in `t ∈ A` to the coefficients `fᵢ(t)`. The two `Lˢ(μ)` and
`Lᵖ(P)` norms are then exchanged by Minkowski's inequality for mixed norms
(`TauCeti.eLpNorm_eLpNorm_swap_le`), valid as `u ≤ s ≤ v`, and the exponent is moved between `p`
and `u` or `v` by monotonicity of moment norms on a probability space.

## Main declarations

* `TauCeti.squareFunctionNorm μ s f`: the norm `‖(∑ᵢ ‖fᵢ‖²)^{1/2}‖_{Lˢ(μ)}`, with
  `TauCeti.squareFunctionNorm_congr_ae` and `TauCeti.squareFunctionNorm_comp_equiv`.
* `TauCeti.squareFunctionNorm_le_mul_eLpNorm_eLpNorm_sum_smul`,
  `TauCeti.eLpNorm_eLpNorm_sum_smul_le_mul_squareFunctionNorm`: the two estimates for functions
  on an s-finite measure space, for all exponents.
* `TauCeti.squareFunctionNorm_le_mul_eLpNorm_sum_smul`,
  `TauCeti.eLpNorm_sum_smul_le_mul_squareFunctionNorm`: the two estimates for elements of the
  Bochner space `Lˢ(μ; E)`, `1 ≤ s < ∞`, over an arbitrary measure space, with the random sum
  measured in `Lᵖ(P; Lˢ(μ; E))`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.3, pp. 28–29.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω A ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype ι]
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {P : Measure Ω} {μ : Measure A} {ξ : ι → Ω → 𝕜} {f : ι → A → E} {p s : ℝ≥0∞}

/-- The `Lˢ(μ)` norm `‖(∑ᵢ ‖fᵢ‖²)^{1/2}‖_{Lˢ(μ)}` of the square function of a finite family of
functions. -/
noncomputable def squareFunctionNorm (μ : Measure A) (s : ℝ≥0∞) (f : ι → A → E) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ √(∑ i, ‖f i t‖ ^ 2)) s μ

/-- The defining formula of `TauCeti.squareFunctionNorm`. -/
theorem squareFunctionNorm_def (μ : Measure A) (s : ℝ≥0∞) (f : ι → A → E) :
    squareFunctionNorm μ s f = eLpNorm (fun t ↦ √(∑ i, ‖f i t‖ ^ 2)) s μ := (rfl)

/-- `TauCeti.squareFunctionNorm` only depends on the almost everywhere classes of the functions,
so it may be computed from any representatives, for instance of elements of `Lˢ(μ; E)`. -/
theorem squareFunctionNorm_congr_ae {g : ι → A → E} (h : ∀ i, f i =ᵐ[μ] g i) :
    squareFunctionNorm μ s f = squareFunctionNorm μ s g := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_all_iff.2 h] with t ht
  simp only [ht]

/-- Relabelling a finite family does not change its square function. -/
@[simp]
theorem squareFunctionNorm_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) :
    squareFunctionNorm μ s (f ∘ e) = squareFunctionNorm μ s f := by
  simp only [squareFunctionNorm_def, Function.comp_apply]
  congr 1
  ext t
  rw [e.sum_comp fun i ↦ ‖f i t‖ ^ 2]

/-- The random sum `(ω, t) ↦ ∑ᵢ ξᵢ(ω) fᵢ(t)` is jointly almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_sum_smul
    (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun z : Ω × A ↦ ∑ i, ξ i z.1 • f i z.2) (P.prod μ) :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    ((hξ i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).smul
      ((hf i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

/-- **Lower square function estimate.** If the random sums `∑ᵢ ξᵢ cᵢ` dominate the Euclidean norm
of their coefficients in `L^{min p s}(P)` with constant `a`, then the square function of `f` in
`Lˢ(μ)` is at most `a` times the `Lᵖ(P)` norm of `ω ↦ ‖∑ᵢ ξᵢ(ω) fᵢ‖_{Lˢ(μ)}`. -/
theorem squareFunctionNorm_le_mul_eLpNorm_eLpNorm_sum_smul [IsProbabilityMeasure P] [SFinite μ]
    (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    {a : ℝ≥0∞} (ha : ∀ c : ι → E, ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2) ≤
      a * eLpNorm (fun ω ↦ ∑ i, ξ i ω • c i) (min p s) P) :
    squareFunctionNorm μ s f ≤
      a * eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) p P := by
  have hG := aestronglyMeasurable_sum_smul hξ hf
  calc squareFunctionNorm μ s f
      ≤ eLpNorm (fun t ↦ a * eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i t) (min p s) P) s μ := by
        refine eLpNorm_mono_eNorm (by fun_prop) fun t ↦ ?_
        rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _), eNorm_eq_self]
        exact ha fun i ↦ f i t
    _ = a * eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i t) (min p s) P) s μ :=
        eLpNorm_const_mul_ennreal hG.eLpNorm_prod_left
    _ ≤ a * eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) (min p s) P := by
        gcongr
        exact eLpNorm_eLpNorm_swap_le hG (min_le_right _ _)
    _ ≤ a * eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) p P := by
        gcongr
        exact eLpNorm_le_eLpNorm_of_exponent_le (min_le_left _ _)

/-- **Upper square function estimate.** If the random sums `∑ᵢ ξᵢ cᵢ` are dominated in
`L^{max p s}(P)` by `b` times the Euclidean norm of their coefficients, then the `Lᵖ(P)` norm of
`ω ↦ ‖∑ᵢ ξᵢ(ω) fᵢ‖_{Lˢ(μ)}` is at most `b` times the square function of `f` in `Lˢ(μ)`. -/
theorem eLpNorm_eLpNorm_sum_smul_le_mul_squareFunctionNorm [IsProbabilityMeasure P] [SFinite μ]
    (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    {b : ℝ≥0∞} (hb : ∀ c : ι → E, eLpNorm (fun ω ↦ ∑ i, ξ i ω • c i) (max p s) P ≤
      b * ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2)) :
    eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) p P ≤
      b * squareFunctionNorm μ s f := by
  have hG := aestronglyMeasurable_sum_smul hξ hf
  have hG' : AEStronglyMeasurable (fun z : A × Ω ↦ ∑ i, ξ i z.2 • f i z.1) (μ.prod P) :=
    hG.prod_swap
  calc eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) p P
      ≤ eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • f i t) s μ) (max p s) P :=
        eLpNorm_le_eLpNorm_of_exponent_le (le_max_left _ _)
    _ ≤ eLpNorm (fun t ↦ eLpNorm (fun ω ↦ ∑ i, ξ i ω • f i t) (max p s) P) s μ :=
        eLpNorm_eLpNorm_swap_le hG' (le_max_right _ _)
    _ ≤ eLpNorm (fun t ↦ b * ‖√(∑ i, ‖f i t‖ ^ 2)‖ₑ) s μ :=
        eLpNorm_mono_eNorm hG'.eLpNorm_prod_right fun t ↦ by
          rw [eNorm_eq_self, eNorm_eq_self, Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
          exact hb fun i ↦ f i t
    _ = b * squareFunctionNorm μ s f := by
        have hsq : AEStronglyMeasurable (fun t ↦ √(∑ i, ‖f i t‖ ^ 2)) μ := by fun_prop
        rw [eLpNorm_const_mul_ennreal hsq.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hsq,
          squareFunctionNorm_def]

section Lp

/-- Both sides of the square function estimates for finitely many `xᵢ ∈ Lˢ(μ; E)`, `s < ∞`, are
unchanged when `μ` is replaced by its restriction to a set on which it is σ-finite and outside
which all `xᵢ` vanish; there the random sum is measured by the mixed norm of its pointwise
representative. -/
private theorem exists_sigmaFinite_restrict_eq [Fact (1 ≤ s)] (hs : s ≠ ∞)
    (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) (x : ι → Lp E s μ) :
    ∃ S, SigmaFinite (μ.restrict S) ∧
      squareFunctionNorm (μ.restrict S) s (fun i ↦ x i) = squareFunctionNorm μ s (fun i ↦ x i) ∧
      eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) p P =
        eLpNorm (fun ω ↦ eLpNorm (fun t ↦ ∑ i, ξ i ω • x i t) s (μ.restrict S)) p P := by
  -- The finite sum of the norms lies in `Lˢ(μ)`, so it vanishes outside a σ-finite set `S`.
  have hg : MemLp (fun t ↦ ∑ i, ‖x i t‖) s μ :=
    memLp_finsetSum _ fun i _ ↦ (Lp.memLp (x i)).norm
  obtain ⟨S, hS, hzero, hσ⟩ := (MemLp.aefinStronglyMeasurable hg hs).exists_set_sigmaFinite
  have hx : ∀ᵐ t ∂μ, t ∉ S → ∀ i, x i t = 0 := by
    filter_upwards [(ae_restrict_iff' hS.compl).1 hzero] with t ht htS i
    exact norm_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ norm_nonneg _).1 (ht htS) i
      (Finset.mem_univ i))
  refine ⟨S, hσ, ?_, ?_⟩
  · simp only [squareFunctionNorm_def]
    refine eLpNorm_restrict_eq_of_ae_compl_eq_zero ?_
    filter_upwards [hx] with t ht htS
    simp [ht htS]
  · have hm : AEStronglyMeasurable (fun ω ↦ ∑ i, ξ i ω • x i) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hξ i).smul_const (x i)
    rw [← eLpNorm_eNorm _ hm]
    congr 1
    ext ω
    rw [Lp.eNorm_sum_smul_eq_eLpNorm, eLpNorm_restrict_eq_of_ae_compl_eq_zero]
    filter_upwards [hx] with t ht htS
    simp [ht htS]

/-- **Lower square function estimate in the Bochner space `Lˢ(μ; E)`.** For `1 ≤ s < ∞` and an
arbitrary measure `μ`, if the random sums `∑ᵢ ξᵢ cᵢ` dominate the Euclidean norm of their
coefficients in `L^{min p s}(P)` with constant `a`, then the square function of finitely many
`xᵢ ∈ Lˢ(μ; E)` is at most `a` times the `Lᵖ(P; Lˢ(μ; E))` norm of `∑ᵢ ξᵢ xᵢ`. -/
theorem squareFunctionNorm_le_mul_eLpNorm_sum_smul [Fact (1 ≤ s)] [IsProbabilityMeasure P]
    (hs : s ≠ ∞) (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) {a : ℝ≥0∞}
    (ha : ∀ c : ι → E, ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2) ≤
      a * eLpNorm (fun ω ↦ ∑ i, ξ i ω • c i) (min p s) P) (x : ι → Lp E s μ) :
    squareFunctionNorm μ s (fun i ↦ x i) ≤ a * eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) p P := by
  obtain ⟨S, hσ, hsq, hsum⟩ := exists_sigmaFinite_restrict_eq hs hξ x
  rw [hsum, ← hsq]
  exact squareFunctionNorm_le_mul_eLpNorm_eLpNorm_sum_smul hξ
    (fun i ↦ (Lp.aestronglyMeasurable (x i)).restrict) ha

/-- **Upper square function estimate in the Bochner space `Lˢ(μ; E)`.** For `1 ≤ s < ∞` and an
arbitrary measure `μ`, if the random sums `∑ᵢ ξᵢ cᵢ` are dominated in `L^{max p s}(P)` by `b`
times the Euclidean norm of their coefficients, then the `Lᵖ(P; Lˢ(μ; E))` norm of `∑ᵢ ξᵢ xᵢ` is
at most `b` times the square function of the `xᵢ ∈ Lˢ(μ; E)`. -/
theorem eLpNorm_sum_smul_le_mul_squareFunctionNorm [Fact (1 ≤ s)] [IsProbabilityMeasure P]
    (hs : s ≠ ∞) (hξ : ∀ i, AEStronglyMeasurable (ξ i) P) {b : ℝ≥0∞}
    (hb : ∀ c : ι → E, eLpNorm (fun ω ↦ ∑ i, ξ i ω • c i) (max p s) P ≤
      b * ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2)) (x : ι → Lp E s μ) :
    eLpNorm (fun ω ↦ ∑ i, ξ i ω • x i) p P ≤ b * squareFunctionNorm μ s (fun i ↦ x i) := by
  obtain ⟨S, hσ, hsq, hsum⟩ := exists_sigmaFinite_restrict_eq hs hξ x
  rw [hsum, ← hsq]
  exact eLpNorm_eLpNorm_sum_smul_le_mul_squareFunctionNorm hξ
    (fun i ↦ (Lp.aestronglyMeasurable (x i)).restrict) hb

end Lp

end TauCeti
