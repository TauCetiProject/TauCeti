/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Eigenfunction
public import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Semigroups.Group.SpectralMeasure.Correlation
import TauCeti.Analysis.SpecificLimits.Cesaro.Integral
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Const

/-!
# Weak mixing in `L²`

Let `ℝ` act jointly measurably on `X`, preserving a finite measure `μ`, and let `U_t` be the
Koopman group on complex `L²(μ)`, `U_t f = f ∘ (t +ᵥ ·)` (`TauCeti.koopmanGroup`).

The action is weakly mixing exactly when, for all `f g ∈ L²(μ)`, the centered correlations
`⟪g, U_t f⟫ - (∫ f) conj (∫ g)` tend to `0` in Cesàro mean in absolute value:
`T⁻¹ ∫₀ᵀ |⟪g, U_t f⟫ - (∫ f) conj (∫ g)| dt → 0`
(`MeasureTheory.Measure.isWeaklyMixing_iff_tendsto_average_norm_inner_koopmanGroup`). For
indicator functions `f = 1_A`, `g = 1_B` the centered correlation is
`μ((t +ᵥ ·)⁻¹' A ∩ B) - μ(A) μ(B)`, which gives one direction. For the other, the set of pairs
`(f, g)` with vanishing Cesàro mean is closed under addition in each variable, since the centered
correlation is additive in each, and closed, since it is Lipschitz in each variable uniformly in
`t`; simple functions are dense in `L²(μ)`.

For a probability measure, if every measurable eigenfunction is almost everywhere constant then the
action is weakly mixing (`MeasureTheory.Measure.isWeaklyMixing_of_forall_eigenfunction`).
Every Koopman eigenvector is then a multiple of `1`, so the centered parts `f - (∫ f) 1` and
`g - (∫ g) 1` are orthogonal to every eigenspace of the Koopman group, and their correlation is
the centered correlation of `f` and `g`. Its Cesàro averages vanish by the spectral theory of
unitary groups: Bochner's theorem, Wiener's lemma and the atomic-mass identity, then
polarization (`IsUnitary.tendsto_average_norm_inner_sub_of_forall_mem_eigenspace` in the namespace
`TauCeti.Semigroups.StronglyContinuousGroup`).

## Main results

* `MeasureTheory.Measure.IsWeaklyMixing.tendsto_average_norm_inner_koopmanGroup`: the `L²` form
  of weak mixing;
* `MeasureTheory.Measure.isWeaklyMixing_iff_tendsto_average_norm_inner_koopmanGroup`: weak mixing
  is equivalent to its `L²` form;
* `MeasureTheory.Measure.isWeaklyMixing_of_forall_mem_eigenspace_koopmanGroup`: if every Koopman
  eigenvector is a multiple of `1`, the action is weakly mixing;
* `MeasureTheory.Measure.isWeaklyMixing_of_forall_eigenfunction`: if every measurable eigenfunction
  is almost everywhere constant, the action is weakly mixing.

The converses of the last two statements, and with them the eigenvector and eigenfunction criteria,
are in `WeakMixing.Diagonal`.

## References

* M. Hochman, *Notes on ergodic theory*, 2012, Section 6.1 (for actions of `ℤ`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Semigroups
open scoped Topology ENNReal ComplexConjugate InnerProductSpace

namespace MeasureTheory.Measure

/-! ### Centered correlations of a unitary group -/

section Correlation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : StronglyContinuousGroup H) (e : H)

/-- The centered correlation `⟪g, U_t f⟫ - ⟪e, f⟫ ⟪g, e⟫` of a group `U` relative to a vector
`e`. For the Koopman group and `e = 1`, it is `⟪g, U_t f⟫ - (∫ f) conj (∫ g)`. -/
private def corr (f g : H) (t : ℝ) : ℂ :=
  ⟪g, U t f⟫_ℂ - ⟪e, f⟫_ℂ * ⟪g, e⟫_ℂ

private theorem corr_apply (f g : H) (t : ℝ) :
    corr U e f g t = ⟪g, U t f⟫_ℂ - ⟪e, f⟫_ℂ * ⟪g, e⟫_ℂ :=
  rfl

private theorem continuous_corr (f g : H) : Continuous (corr U e f g) :=
  (continuous_const.inner (U.continuous_orbit f)).sub continuous_const

private theorem corr_add_left (f₁ f₂ g : H) (t : ℝ) :
    corr U e (f₁ + f₂) g t = corr U e f₁ g t + corr U e f₂ g t := by
  simp only [corr, map_add, inner_add_right]
  ring

private theorem corr_add_right (f g₁ g₂ : H) (t : ℝ) :
    corr U e f (g₁ + g₂) t = corr U e f g₁ t + corr U e f g₂ t := by
  simp only [corr, inner_add_left]
  ring

variable {U}

private theorem norm_corr_le (hU : U.IsUnitary) (f g : H) (t : ℝ) :
    ‖corr U e f g t‖ ≤ (1 + ‖e‖ ^ 2) * (‖f‖ * ‖g‖) := by
  calc ‖corr U e f g t‖ ≤ ‖⟪g, U t f⟫_ℂ‖ + ‖⟪e, f⟫_ℂ‖ * ‖⟪g, e⟫_ℂ‖ := by
        rw [corr, ← norm_mul]
        exact norm_sub_le _ _
    _ ≤ ‖g‖ * ‖U t f‖ + (‖e‖ * ‖f‖) * (‖g‖ * ‖e‖) := by
        gcongr
        · exact norm_inner_le_norm _ _
        · exact norm_inner_le_norm _ _
        · exact norm_inner_le_norm _ _
    _ = (1 + ‖e‖ ^ 2) * (‖f‖ * ‖g‖) := by
        rw [hU.norm_map]
        ring

end Correlation

/-! ### The `L²` form of weak mixing -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem inner_const_one_const_one [IsProbabilityMeasure μ] :
    ⟪Lp.const 2 μ (1 : ℂ), Lp.const 2 μ (1 : ℂ)⟫_ℂ = 1 := by
  rw [L2.inner_const_left, integral_congr_ae (Lp.coeFn_const 2 μ (1 : ℂ))]
  simp

variable [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ]

private theorem corr_koopmanGroup (f g : Lp ℂ 2 μ) (t : ℝ) :
    corr (koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top) (Lp.const 2 μ (1 : ℂ)) f g t =
      ⟪g, koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top t f⟫_ℂ -
        (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ) := by
  unfold corr
  rw [L2.inner_const_left, L2.inner_const_right, RCLike.inner_apply, RCLike.inner_apply, map_one,
    one_mul, mul_one]
  -- `corr` reaches `Lp ℂ 2 μ` through its `InnerProductSpace ℂ` structure, so the inner product
  -- is `InnerProductSpace.toInner` of `L2.innerProductSpace` and the real scalars of the group
  -- come from `InnerProductSpace.toNormedSpace`; the right side uses the `L2` inner product and
  -- `Lp.instNormedSpace` directly. These agree definitionally but not reducibly.
  rfl

/-- The centered correlation of two indicator functions. -/
private theorem corr_indicatorConstLp {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (c d : ℂ) (t : ℝ) :
    corr (koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top) (Lp.const 2 μ (1 : ℂ))
        (indicatorConstLp 2 hA.nullMeasurableSet (measure_ne_top μ A) c)
        (indicatorConstLp 2 hB.nullMeasurableSet (measure_ne_top μ B) d) t =
      (conj d * c) * ((μ.real ((fun x => t +ᵥ x) ⁻¹' A ∩ B) - μ.real A * μ.real B : ℝ) : ℂ) := by
  rw [corr_koopmanGroup, koopmanGroup_indicatorConstLp μ ℂ 2 _ hA,
    L2.inner_indicatorConstLp_indicatorConstLp, integral_indicatorConstLp,
    integral_indicatorConstLp, inter_comm B]
  simp only [RCLike.inner_apply, map_mul, Complex.real_smul, Complex.conj_ofReal]
  push_cast
  ring

private theorem norm_corr_indicatorConstLp {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (c d : ℂ) (t : ℝ) :
    ‖corr (koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top) (Lp.const 2 μ (1 : ℂ))
        (indicatorConstLp 2 hA.nullMeasurableSet (measure_ne_top μ A) c)
        (indicatorConstLp 2 hB.nullMeasurableSet (measure_ne_top μ B) d) t‖ =
      ‖d‖ * ‖c‖ * |μ.real ((fun x => t +ᵥ x) ⁻¹' A ∩ B) - μ.real A * μ.real B| := by
  rw [corr_indicatorConstLp hA hB, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_eq_abs]

/-- **The `L²` form of weak mixing.** For a weakly mixing jointly measurable action of `ℝ`
preserving a finite measure `μ`, and all `f g` in complex `L²(μ)`, the centered correlations
`⟪g, U_t f⟫ - (∫ f) conj (∫ g)` of the Koopman group tend to `0` in Cesàro mean in absolute
value. -/
theorem IsWeaklyMixing.tendsto_average_norm_inner_koopmanGroup (h : IsWeaklyMixing μ)
    (f g : Lp ℂ 2 μ) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        ‖⟪g, koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top t f⟫_ℂ -
          (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ)‖) atTop (𝓝 0) := by
  set U := koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top
  have hU : U.IsUnitary := koopmanGroup_isUnitary μ ℂ
  set e : Lp ℂ 2 μ := Lp.const 2 μ (1 : ℂ)
  suffices hfg : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ‖corr U e f g t‖) atTop (𝓝 0) by
    simpa only [U, e, corr_koopmanGroup] using hfg
  -- Indicator functions.
  have hind : ∀ {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (c d : ℂ),
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        ‖corr U e (indicatorConstLp 2 hA.nullMeasurableSet (measure_ne_top μ A) c)
          (indicatorConstLp 2 hB.nullMeasurableSet (measure_ne_top μ B) d) t‖) atTop (𝓝 0) := by
    intro A B hA hB c d
    simp only [U, e, norm_corr_indicatorConstLp hA hB, intervalIntegral.integral_const_mul]
    simpa [mul_left_comm _ (‖d‖ * ‖c‖)] using
      (isWeaklyMixing_def.1 h A B hA hB).const_mul (‖d‖ * ‖c‖)
  -- The first variable.
  have hleft : ∀ {B : Set X} (hB : MeasurableSet B) (d : ℂ) (f : Lp ℂ 2 μ),
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        ‖corr U e f (indicatorConstLp 2 hB.nullMeasurableSet (measure_ne_top μ B) d) t‖)
        atTop (𝓝 0) := by
    intro B hB d f
    induction f using Lp.induction (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ∞) with
    | indicatorConst c hA _ => exact hind hA hB c d
    | add _ _ _ h₁ h₂ =>
      exact tendsto_average_norm_apply_add (continuous_corr U e · _)
        (corr_add_left U e · · _) h₁ h₂
    | isClosed =>
      exact isClosed_setOf_tendsto_average_norm (continuous_corr U e · _)
        (corr_add_left U e · · _)
        (C := (1 + ‖e‖ ^ 2) * ‖indicatorConstLp 2 hB.nullMeasurableSet (measure_ne_top μ B) d‖)
        fun f t => (norm_corr_le e hU f _ t).trans_eq (by ring)
  -- The second variable.
  induction g using Lp.induction (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ∞) with
  | indicatorConst d hB _ => exact hleft hB d f
  | add _ _ _ h₁ h₂ =>
    exact tendsto_average_norm_apply_add (continuous_corr U e f) (corr_add_right U e f) h₁ h₂
  | isClosed =>
    exact isClosed_setOf_tendsto_average_norm (continuous_corr U e f) (corr_add_right U e f)
      (C := (1 + ‖e‖ ^ 2) * ‖f‖) fun g t => (norm_corr_le e hU f g t).trans_eq (by ring)

/-- **Weak mixing is equivalent to its `L²` form.** A jointly measurable action of `ℝ` preserving
a finite measure `μ` is weakly mixing exactly when, for all `f g` in complex `L²(μ)`, the
centered correlations `⟪g, U_t f⟫ - (∫ f) conj (∫ g)` of the Koopman group tend to `0` in Cesàro
mean in absolute value. -/
theorem isWeaklyMixing_iff_tendsto_average_norm_inner_koopmanGroup :
    IsWeaklyMixing μ ↔ ∀ f g : Lp ℂ 2 μ,
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        ‖⟪g, koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top t f⟫_ℂ -
          (∫ x, f x ∂μ) * conj (∫ x, g x ∂μ)‖) atTop (𝓝 0) := by
  refine ⟨fun h => h.tendsto_average_norm_inner_koopmanGroup,
    fun h => isWeaklyMixing_def.2 fun A B hA hB => ?_⟩
  have := h (indicatorConstLp 2 hA.nullMeasurableSet (measure_ne_top μ A) 1)
    (indicatorConstLp 2 hB.nullMeasurableSet (measure_ne_top μ B) 1)
  simp_rw [← corr_koopmanGroup, norm_corr_indicatorConstLp hA hB, norm_one, one_mul] at this
  exact this

/-! ### The eigenfunction criterion -/

/-- **Trivial Koopman eigenvectors imply weak mixing.** For a jointly measurable action of `ℝ`
preserving a probability measure `μ`, if every common eigenvector of the Koopman group on complex
`L²(μ)` is a multiple of the constant function `1`, then the action is weakly mixing. -/
theorem isWeaklyMixing_of_forall_mem_eigenspace_koopmanGroup [IsProbabilityMeasure μ]
    (h : ∀ (ω : ℝ), ∀ u ∈ (koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top).eigenspace
      (koopmanGroup_isUnitary μ ℂ).isComplexLinear ω, ∃ c : ℂ, u = c • Lp.const 2 μ (1 : ℂ)) :
    IsWeaklyMixing μ := by
  set U := koopmanGroup μ ℂ 2 ENNReal.ofNat_ne_top
  have hU : U.IsUnitary := koopmanGroup_isUnitary μ ℂ
  refine isWeaklyMixing_iff_tendsto_average_norm_inner_koopmanGroup.2 fun f g => ?_
  have hfg := hU.tendsto_average_norm_inner_sub_of_forall_mem_eigenspace
    inner_const_one_const_one (koopmanGroup_const μ ℂ 2 ENNReal.ofNat_ne_top 1) h f g
  simp only [← corr_apply U (Lp.const 2 μ (1 : ℂ))] at hfg
  simpa only [U, corr_koopmanGroup] using hfg

/-- **Trivial eigenfunctions imply weak mixing.** For a jointly measurable action of `ℝ`
preserving a probability measure `μ`, if every a.e. strongly measurable `f : X → ℂ` with, for some
`a` and every `t`, `f(t +ᵥ x) = exp(2πiat) f(x)` for almost every `x`, is almost everywhere
constant, then the action is weakly mixing. -/
theorem isWeaklyMixing_of_forall_eigenfunction [IsProbabilityMeasure μ]
    (h : ∀ f : X → ℂ, AEStronglyMeasurable f μ → ∀ a : ℝ,
      (∀ t : ℝ, (fun x => f (t +ᵥ x)) =ᵐ[μ]
        fun x => Complex.exp (2 * Real.pi * a * t * Complex.I) * f x) →
      ∃ c : ℂ, f =ᵐ[μ] Function.const X c) :
    IsWeaklyMixing μ := by
  refine isWeaklyMixing_of_forall_mem_eigenspace_koopmanGroup fun ω u hu => ?_
  obtain ⟨c, hc⟩ := h u (Lp.aestronglyMeasurable u) _ (ae_eq_of_mem_eigenspace_koopmanGroup hu)
  refine ⟨c, ?_⟩
  rw [← Lp.const_smul, smul_eq_mul, mul_one]
  exact Lp.ext (hc.trans (Lp.coeFn_const 2 μ c).symm)

end MeasureTheory.Measure
