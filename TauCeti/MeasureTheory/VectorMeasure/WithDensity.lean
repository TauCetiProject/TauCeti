/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.ENNReal
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.RelativelyCompact
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Integration against a vector measure with density

For a measure `ν` and an integrable `g : X → F`, Mathlib's `ν.withDensityᵥ g` is the vector
measure `s ↦ ∫ x in s, g x ∂ν`. For every `g`, its variation is at most `ν.withDensity ‖g‖ₑ`, so
it is at most `C • ν` whenever `‖g‖ₑ ≤ C` holds `ν`-almost everywhere, and in particular at most
`eLpNorm g ∞ ν • ν`. Here `eLpNorm g ∞ ν` is Mathlib's extended `L^∞` seminorm: it is the
`ν`-essential supremum of `‖g‖ₑ` when `g` is `ν`-a.e. strongly measurable, and `∞` otherwise. When
`F` is a Banach space and `g` is integrable, the variation equals `ν.withDensity ‖g‖ₑ`
(`MeasureTheory.Measure.variation_withDensityᵥ`), and conversely a bound by `C • ν` gives
`‖g‖ₑ ≤ C` `ν`-almost everywhere, for an arbitrary measure `ν`. The textbook form of these bounds
assumes a σ-finite `ν`; the converse here reduces to that case through
`MeasureTheory.withDensity_le_withDensity_iff`, since an integrable density vanishes off a set on
which `ν` is σ-finite.

This file computes integrals against `ν.withDensityᵥ g` through a continuous bilinear pairing
`B : E →L[ℝ] F →L[ℝ] G`:

`∫ᵛ x, f x ∂[B; ν.withDensityᵥ g] = ∫ x, B (f x) (g x) ∂ν`

for every `f` integrable against the variation of `ν.withDensityᵥ g`. Every `ν`-a.e. strongly
measurable, essentially bounded `f` is such a function. So integration against a measure given by
a density reduces to Bochner integration against the underlying positive measure.

Over an `RCLike` field `𝕜` with the multiplication pairing, a finite positive measure `ν` is
regarded as the scalar measure `ν.withDensityᵥ (fun _ => 1)`. It takes the value `ν.real s` on a
measurable set `s` and has variation `ν`, and integration against it is Bochner integration
against `ν`. A change of `g` on a `ν`-null set does not change `ν.withDensityᵥ g`
(Mathlib's `MeasureTheory.WithDensityᵥEq.congr_ae`). A change of `f` on a `ν`-null set does not
change the integral (`MeasureTheory.VectorMeasure.integral_withDensityᵥ_congr_ae`).

The density may also be taken with respect to a vector measure `μ`: Mathlib's
`μ.withDensity g B` is the vector measure `s ↦ ∫ᵛ x in s, g x ∂[B; μ]` when `g` is integrable
against `μ`, and `0` otherwise. Its variation is at most `‖B‖` times `|μ|.withDensity ‖g‖ₑ`, so it
is finite and absolutely continuous with respect to `|μ|`. Integration against `μ.withDensity g B₂`
is associative: for bilinear pairings with `B₁ x (B₂ y z) = B₄ (B₃ x y) z`, where `B₂` takes values
in a complete space, a density `g` integrable against `μ`, and a function `f` integrable against
`|μ|.withDensity ‖g‖ₑ`,

`∫ᵛ x, f x ∂[B₁; μ.withDensity g B₂] = ∫ᵛ x, B₃ (f x) (g x) ∂[B₄; μ]`.

The hypothesis on `f` holds as soon as `f` is `|μ|`-a.e. strongly measurable and `‖f‖ * ‖g‖` is
integrable against `|μ|`. It cannot be replaced by integrability of `f` against
`μ.withDensity g B₂`, whose variation may be much smaller. For instance, take a signed measure `μ`,
real `f`, `g = (g₁, g₂)` with values in `ℝ²`, `B₂ y z = y₁ * z`, `B₃ x y = x • y`,
`B₄ y z = y₁ * z` and the product for `B₁`. If `f * g₁` is integrable and `f * g₂` is not, then the
left-hand side is the integral of `f * g₁`, while the right-hand side is `0` by convention, since
`f • g` is not integrable.

For a scalar measure `μ`, consider the weighted measure `g · μ = μ.withDensity g (mul ℝ 𝕜)`. Its
variation is at most `M • |μ|` when `‖g‖ ≤ M` holds `|μ|`-a.e. For a density `g` integrable against
`μ`, `g · μ` has variation exactly `|μ|.withDensity ‖g‖ₑ` and satisfies the change-of-density
formula

`∫ᵛ x, f x ∂[mul ℝ 𝕜; g · μ] = ∫ᵛ x, f x * g x ∂[mul ℝ 𝕜; μ]`.

Consequently `h · (g · μ) = (h * g) · μ` for such `g`, and, when `|μ|` is finite, a constant
density `c` gives `c • μ`. A change of `g` on a `|μ|`-null set does not change `g · μ` (Mathlib's
`MeasureTheory.VectorMeasure.withDensity_congr`). Weighted measures of this kind describe the
matrix elements of a Borel functional calculus: the scalar measure of `⟪ξ, g(a) ψ⟫` is `g` times
that of `⟪ξ, ψ⟫`.

Densities glue along countable measurable covers. If a vector measure `m` restricted to a
measurable set `s` is `(ν.restrict s).withDensityᵥ f` for an `f` integrable on `s`, then
`m t = ∫ x in t, f x ∂ν` and `|m| t = ∫⁻ x in t, ‖f x‖ₑ ∂ν` for measurable `t ⊆ s`.
Consequently, a vector measure of finite variation that has a density on each set `S n` of a
countable measurable cover of `X` has a single integrable density on `X`. A local density that
is not integrable on `S n` gives the zero vector measure there, so it is first replaced by `0`.
The resulting integrable local densities are glued on the disjoint pieces
`S n \ (S 0 ∪ ⋯ ∪ S (n - 1))`, and the norm of the glued density integrates to the total
variation of `m`. This is how densities obtained on pieces of finite measure combine
on a σ-finite measure space.

## Main declarations

* `MeasureTheory.Measure.variation_withDensityᵥ_le_smul`,
  `MeasureTheory.Measure.variation_withDensityᵥ_le_eLpNorm_top_smul` and
  `MeasureTheory.Measure.variation_withDensityᵥ_le_smul_iff`: a density with `‖g‖ₑ ≤ C`
  `ν`-almost everywhere gives a vector measure of variation at most `C • ν`, in particular at most
  `eLpNorm g ∞ ν • ν`; conversely for an integrable density with values in a Banach space.
* `MeasureTheory.VectorMeasure.integral_withDensityᵥ`: integration against `ν.withDensityᵥ g`
  through a bilinear pairing is the Bochner integral of the pairing against `ν`.
* `MeasureTheory.VectorMeasure.integral_mul_withDensityᵥ`: the scalar form
  `∫ᵛ x, f x ∂[mul ℝ 𝕜; ν.withDensityᵥ g] = ∫ x, f x * g x ∂ν` for every `f`.
* `MeasureTheory.withDensityᵥ_of_not_integrable`: the junk value of `ν.withDensityᵥ g`.
* `MeasureTheory.Integrable.range_withDensityᵥ`: for integrable `g`, the values of
  `ν.withDensityᵥ g` are exactly the set integrals of `g` over all sets.
* `MeasureTheory.restrict_withDensityᵥ` and `MeasurableEmbedding.map_withDensityᵥ_comp`: the
  restriction of `ν.withDensityᵥ g` to a measurable set, and its image under a measurable
  embedding.
* `MeasureTheory.Measure.totallyBounded_range_withDensityᵥ` and
  `MeasureTheory.Measure.isCompact_closure_range_withDensityᵥ`: a vector measure with a density
  has relatively norm compact range.
* `MeasureTheory.withDensityᵥ_one_apply`, `MeasureTheory.Measure.variation_withDensityᵥ_one` and
  `MeasureTheory.VectorMeasure.integral_mul_withDensityᵥ_one`: a finite positive measure as a
  scalar measure, its values, its variation, and integration against it.
* `MeasureTheory.VectorMeasure.withDensity_of_not_integrable`,
  `MeasureTheory.VectorMeasure.variation_withDensity_le_smul`,
  `MeasureTheory.VectorMeasure.variation_withDensity_absolutelyContinuous` and the instance
  `MeasureTheory.VectorMeasure.isFiniteMeasure_variation_withDensity`: the junk value of
  `μ.withDensity g B` and control of its variation.
* `MeasureTheory.VectorMeasure.integrable_withDensity_of_integrable_withDensity_eNorm` and
  `MeasureTheory.VectorMeasure.integrable_withDensity_of_integrable_norm_mul`: functions
  integrable against `μ.withDensity g B`.
* `MeasureTheory.VectorMeasure.integral_withDensity_eq_integral` and
  `MeasureTheory.VectorMeasure.withDensity_withDensity`: associativity of the integral against
  `μ.withDensity g B`, and composition of densities, for bilinear pairings.
* `MeasureTheory.VectorMeasure.variation_withDensity_mul` and
  `MeasureTheory.VectorMeasure.variation_withDensity_mul_le_smul`: the variation of `g · μ` and
  its bound.
* `MeasureTheory.VectorMeasure.integrable_withDensity_mul_iff` and
  `MeasureTheory.VectorMeasure.integral_withDensity_mul`: integrability and integration against
  `g · μ`.
* `MeasureTheory.VectorMeasure.withDensity_withDensity_mul` and
  `MeasureTheory.VectorMeasure.withDensity_const_mul`: composition of densities and constant
  densities.
* `MeasureTheory.VectorMeasure.apply_eq_setIntegral_of_restrict_eq_withDensityᵥ` and
  `MeasureTheory.VectorMeasure.variation_apply_eq_setLIntegral_of_restrict_eq_withDensityᵥ`: values
  and variation of a vector measure on subsets of a set on which it has a density.
* `MeasureTheory.VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict`: gluing of densities
  along a countable measurable cover.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill, 1987, Chapter 6.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter II, §2: Theorem 4, the variation of an indefinite Bochner
  integral is the integral of the norm of the density, and the compactness of the range.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 1.3: vector measures given
  by Bochner integrable densities and their variation; proof of Theorem 1.3.10, for gluing
  densities along an exhaustion.

## Provenance

The statements of `integrable_withDensity_of_integrable_norm_mul` and
`integral_withDensity_eq_integral`, and the computation of the latter on indicators, are adapted
from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/VectorMeasure.lean` by Rémy Degenne, declarations
`integrable_withDensity_of_integrable_norm_mul` and `integral_withDensity_eq_integral`.
-/

public section

open Filter
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X E F G : Type*} [MeasurableSpace X] {ν : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A density that is not integrable against `ν` gives the zero vector measure. -/
@[simp]
theorem withDensityᵥ_of_not_integrable {g : X → F} (hg : ¬Integrable g ν) :
    ν.withDensityᵥ g = 0 := by
  rw [Measure.withDensityᵥ, dite_eq_right hg]

/-- The variation of a vector measure with density `g` with respect to `ν` is at most the measure
with density `‖g‖ₑ` with respect to `ν`. This is an equality when the space is complete and `g` is
integrable with respect to `ν`, see `MeasureTheory.Measure.variation_withDensityᵥ`. -/
theorem Measure.variation_withDensityᵥ_le (ν : Measure X) (g : X → F) :
    (ν.withDensityᵥ g).variation ≤ ν.withDensity fun x => ‖g x‖ₑ := by
  by_cases hg : Integrable g ν
  · refine VectorMeasure.variation_le_of_forall_eNorm_le fun s hs => ?_
    rw [withDensityᵥ_apply hg hs, withDensity_apply _ hs]
    exact eNorm_integral_le_lintegral_eNorm _
  · simp only [Measure.withDensityᵥ, hg, dite_false, VectorMeasure.variation_zero]
    exact Measure.zero_le _

/-- The variation of a vector measure with density with respect to `ν` is absolutely continuous
with respect to `ν`. -/
theorem Measure.variation_withDensityᵥ_absolutelyContinuous (ν : Measure X) (g : X → F) :
    (ν.withDensityᵥ g).variation ≪ ν :=
  (Measure.absolutelyContinuous_of_le (Measure.variation_withDensityᵥ_le ν g)).trans
    (withDensity_absolutelyContinuous _ _)

/-- If `‖g‖ₑ ≤ C` holds `ν`-almost everywhere, the variation of the vector measure with density `g`
with respect to `ν` is at most `C • ν`. Neither integrability of `g` nor completeness is needed. -/
theorem Measure.variation_withDensityᵥ_le_smul {g : X → F} {C : ℝ≥0∞}
    (hg : ∀ᵐ x ∂ν, ‖g x‖ₑ ≤ C) : (ν.withDensityᵥ g).variation ≤ C • ν := by
  refine (Measure.variation_withDensityᵥ_le ν g).trans ?_
  rw [← withDensity_const]
  exact withDensity_mono hg

/-- The variation of the vector measure with density `g` with respect to `ν` is at most
`eLpNorm g ∞ ν • ν`. The coefficient is Mathlib's extended `L^∞` seminorm: the `ν`-essential
supremum of `‖g‖ₑ` when `g` is `ν`-a.e. strongly measurable, and `∞` otherwise. This is the
bound `|m|(A) ≤ ‖g‖_∞ ν(A)` that follows from Diestel–Uhl, Chapter II, §2, Theorem 4. -/
theorem Measure.variation_withDensityᵥ_le_eLpNorm_top_smul (ν : Measure X) (g : X → F) :
    (ν.withDensityᵥ g).variation ≤ eLpNorm g ∞ ν • ν :=
  Measure.variation_withDensityᵥ_le_smul <|
    ae_le_eLpNormEssSup.mono fun _ hx => hx.trans eLpNormEssSup_le_eLpNorm_top

/-- For an integrable density `g` with values in a Banach space, the variation of the vector
measure with density `g` with respect to `ν` is at most `C • ν` exactly when `‖g‖ₑ ≤ C` holds
`ν`-almost everywhere. The measure `ν` is arbitrary: the textbook argument for σ-finite `ν`
(Diestel–Uhl, Chapter II, §2, Theorem 4) extends through
`MeasureTheory.withDensity_le_withDensity_iff`. -/
theorem Measure.variation_withDensityᵥ_le_smul_iff [CompleteSpace F] {g : X → F}
    (hg : Integrable g ν) {C : ℝ≥0∞} :
    (ν.withDensityᵥ g).variation ≤ C • ν ↔ ∀ᵐ x ∂ν, ‖g x‖ₑ ≤ C := by
  rw [Measure.variation_withDensityᵥ hg, ← withDensity_const]
  exact withDensity_le_withDensity_iff <|
    ENNReal.aefinStronglyMeasurable_of_aemeasurable hg.hasFiniteIntegral.ne
      hg.aestronglyMeasurable.eNorm

/-- The total variation mass of an integrable Banach-valued density is its integral norm. -/
theorem Measure.variation_real_univ_withDensityᵥ [CompleteSpace F] {g : X → F}
    (hg : Integrable g ν) : (ν.withDensityᵥ g).variation.real Set.univ = ∫ x, ‖g x‖ ∂ν := by
  simp [Measure.variation_withDensityᵥ hg, measureReal_def,
    integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable]

namespace VectorMeasure

variable [CompleteSpace F] {g : X → F} {f : X → E}

omit [NormedSpace ℝ E] [CompleteSpace F] in
/-- A `ν`-a.e. strongly measurable, essentially bounded function is integrable against the vector
measure with density with respect to `ν`. -/
theorem integrable_withDensityᵥ_of_bound (hf : AEStronglyMeasurable f ν)
    (C : ℝ) (hfC : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) : (ν.withDensityᵥ g).Integrable f := by
  have hac := Measure.variation_withDensityᵥ_absolutelyContinuous ν g
  by_cases hg : Integrable g ν
  swap
  · simp [VectorMeasure.Integrable, Measure.withDensityᵥ, hg]
  have : IsFiniteMeasure (ν.withDensity fun x => ‖g x‖ₑ) := isFiniteMeasure_withDensity hg.2.ne
  have : IsFiniteMeasure (ν.withDensityᵥ g).variation :=
    isFiniteMeasure_of_le _ (Measure.variation_withDensityᵥ_le ν g)
  exact Integrable.of_bound (hf.mono_ac hac) C (hac.ae_le hfC)

omit [CompleteSpace F] in
/-- A change of the integrand on a `ν`-null set does not change its integral against a vector
measure with density with respect to `ν`. -/
theorem integral_withDensityᵥ_congr_ae (B : E →L[ℝ] F →L[ℝ] G) {f₁ f₂ : X → E}
    (h : f₁ =ᵐ[ν] f₂) :
    ∫ᵛ x, f₁ x ∂[B; ν.withDensityᵥ g] = ∫ᵛ x, f₂ x ∂[B; ν.withDensityᵥ g] :=
  integral_congr_ae ((Measure.variation_withDensityᵥ_absolutelyContinuous ν g).ae_le h)

/-- The Bochner integral of `x ↦ B (f x) (g x)` against `ν` is the integral, against the variation
`ν.withDensity ‖g‖ₑ` of `ν.withDensityᵥ g`, of the pairing of `f` with the direction of `g`. -/
private theorem integral_eq_integral_variation_withDensityᵥ (B : E →L[ℝ] F →L[ℝ] G)
    (hg : Integrable g ν) (f : X → E) :
    ∫ x, B (f x) (g x) ∂ν = ∫ x, B (f x) (‖g x‖⁻¹ • g x) ∂(ν.withDensityᵥ g).variation := by
  rw [Measure.variation_withDensityᵥ hg, integral_withDensity_eq_integral_toReal_smul₀
    hg.aestronglyMeasurable.eNorm (ae_of_all _ fun _ => eNorm_lt_top)]
  congr with x
  rcases eq_or_ne (g x) 0 with hx | hx
  · simp [hx]
  · rw [toReal_eNorm, ← (B (f x)).map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx),
      one_smul]

/-- **Integration against a vector measure with density.** For an integrable density `g` with
respect to `ν` and a function `f` integrable against the variation of `ν.withDensityᵥ g`,
the integral of `f` against `ν.withDensityᵥ g` through a bilinear pairing `B` is the Bochner
integral of `x ↦ B (f x) (g x)` against `ν`. -/
theorem integral_withDensityᵥ (B : E →L[ℝ] F →L[ℝ] G) (hg : Integrable g ν)
    (hf : (ν.withDensityᵥ g).Integrable f) :
    ∫ᵛ x, f x ∂[B; ν.withDensityᵥ g] = ∫ x, B (f x) (g x) ∂ν := by
  by_cases hG : CompleteSpace G; swap
  · simp [integral_of_not_completeSpace hG, MeasureTheory.integral_of_not_completeSpace hG]
  -- We prove the equality with the right-hand side written as an integral against the variation
  -- `ρ`, by induction on `f ∈ L¹(ρ)`.
  set ρ := (ν.withDensityᵥ g).variation
  set u : X → F := fun x => ‖g x‖⁻¹ • g x
  have hrhs := integral_eq_integral_variation_withDensityᵥ B hg
  have hu : AEStronglyMeasurable u ρ :=
    (hg.aestronglyMeasurable.norm.inv₀.smul hg.aestronglyMeasurable).mono_ac
      (Measure.variation_withDensityᵥ_absolutelyContinuous ν g)
  have hnorm (f : X → E) (x : X) : ‖B (f x) (u x)‖ ≤ ‖B‖ * ‖f x‖ :=
    (B.le_opNorm₂ _ _).trans (mul_le_of_le_one_right (by positivity)
      (by simp [u, norm_smul, inv_mul_le_one]))
  have hint {f : X → E} (hf : Integrable f ρ) : Integrable (fun x => B (f x) (u x)) ρ :=
    (hf.norm.const_mul ‖B‖).mono' (B.aestronglyMeasurable_comp₂ hf.1 hu)
      (ae_of_all _ (hnorm f))
  rw [hrhs]
  refine Integrable.induction (μ := ρ)
    (fun f => ∫ᵛ x, f x ∂[B; ν.withDensityᵥ g] = ∫ x, B (f x) (u x) ∂ρ) ?_ ?_ ?_ ?_ hf
  · intro c s hs hsρ
    have : IsFiniteMeasure (ρ.restrict s) := ⟨by simpa [hs] using hsρ⟩
    rw [integral_indicator_const _ hs, ← hrhs, withDensityᵥ_apply hg hs,
      ← (B c).integral_comp_comm hg.integrableOn, ← MeasureTheory.integral_indicator hs]
    congr with x
    by_cases hx : x ∈ s <;> simp [hx]
  · intro f₁ f₂ _ hf₁ hf₂ h₁ h₂
    simp only [Pi.add_apply, ContinuousLinearMap.map_add₂]
    rw [integral_fun_add hf₁ hf₂, h₁, h₂, MeasureTheory.integral_add (hint hf₁) (hint hf₂)]
  · -- Both sides are continuous on `L¹(ρ)`; the right-hand side is `‖B‖`-Lipschitz.
    refine isClosed_eq continuous_integral
      (LipschitzWith.of_dist_le_mul (K := ‖B‖₊) fun f₁ f₂ => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, L1.norm_eq_integral_norm, coe_nnNorm,
      ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub (hint (L1.integrable_coeFn f₁)) (hint (L1.integrable_coeFn f₂))]
    refine norm_integral_le_of_norm_le ((L1.integrable_coeFn _).norm.const_mul _) ?_
    filter_upwards [Lp.coeFn_sub f₁ f₂] with x hx
    rw [← ContinuousLinearMap.map_sub₂, hx]
    exact hnorm (f₁ - f₂ : X → E) x
  · intro f₁ f₂ h _ h₁
    rw [← integral_congr_ae h, h₁]
    exact MeasureTheory.integral_congr_ae (h.mono fun x hx => by simp [hx])

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Integration against a scalar measure with density.** For an integrable scalar density `g`
with respect to `ν`,
`∫ᵛ x, f x ∂[mul ℝ 𝕜; ν.withDensityᵥ g] = ∫ x, f x * g x ∂ν`. Both sides vanish when `f` is not
integrable against the variation of `ν.withDensityᵥ g`. -/
theorem integral_mul_withDensityᵥ {g : X → 𝕜} (hg : Integrable g ν) {f : X → 𝕜} :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν.withDensityᵥ g] = ∫ x, f x * g x ∂ν := by
  by_cases hf : (ν.withDensityᵥ g).Integrable f
  · simp [integral_withDensityᵥ _ hg hf]
  rw [integral_undef hf, eq_comm]
  refine MeasureTheory.integral_undef fun hfg ↦ hf ?_
  rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hg,
    integrable_withDensity_iff_integrable_smul₀' hg.aestronglyMeasurable.eNorm
      (ae_of_all _ fun _ => eNorm_lt_top)]
  simp only [toReal_eNorm]
  refine hfg.norm.mono' ?_ (ae_of_all _ fun x => ?_)
  · have : (fun x => ‖g x‖ • f x) = fun x => (f x * g x) * ((‖g x‖ : 𝕜) * (g x)⁻¹) := by
      ext x
      by_cases hx : g x = 0
      · simp [hx]
      · simp [RCLike.real_smul_eq_coe_mul]
        field_simp
    rw [this]
    exact hfg.1.mul ((RCLike.continuous_ofReal.comp_aestronglyMeasurable hg.1.norm).mul
      hg.1.inv₀)
  · simp [norm_smul, norm_mul, mul_comm]

end VectorMeasure

section Range

/-! ### The range of a vector measure with density -/

/-- Every value of the vector measure `ν.withDensityᵥ g` is a set integral of `g`. -/
theorem Measure.range_withDensityᵥ_subset (ν : Measure X) (g : X → F) :
    Set.range (ν.withDensityᵥ g) ⊆ Set.range fun A : Set X ↦ ∫ x in A, g x ∂ν := by
  rintro - ⟨A, rfl⟩
  by_cases hA : MeasurableSet A
  · by_cases hg : Integrable g ν
    · exact ⟨A, (withDensityᵥ_apply hg hA).symm⟩
    · exact ⟨∅, by simp [withDensityᵥ_of_not_integrable hg]⟩
  · exact ⟨∅, by simp [VectorMeasure.not_measurable _ hA]⟩

/-- For an integrable density `g`, the values of the vector measure `ν.withDensityᵥ g` are exactly
the set integrals of `g` over all sets, measurable or not. -/
theorem Integrable.range_withDensityᵥ {g : X → F} (hg : Integrable g ν) :
    Set.range (ν.withDensityᵥ g) = Set.range fun A : Set X ↦ ∫ x in A, g x ∂ν := by
  refine (ν.range_withDensityᵥ_subset g).antisymm (Set.range_subset_iff.2 fun A ↦ ?_)
  -- `g` vanishes off a measurable set `t` on which `ν` is σ-finite, and there `A` may be
  -- replaced by a measurable hull.
  set t := hg.aefinStronglyMeasurable.sigmaFiniteSet
  have ht : MeasurableSet t := hg.aefinStronglyMeasurable.measurableSet
  have hB : MeasurableSet (toMeasurable (ν.restrict t) A ∩ t) :=
    (measurableSet_toMeasurable _ _).inter ht
  refine ⟨toMeasurable (ν.restrict t) A ∩ t, ?_⟩
  have hdiff : ∫ x in A \ t, g x ∂ν = 0 := integral_eq_zero_of_ae
    (ae_mono (Measure.restrict_mono (Set.sdiff_subset_compl A t) le_rfl)
      hg.aefinStronglyMeasurable.ae_eq_zero_compl)
  rw [withDensityᵥ_apply hg hB, ← integral_inter_add_sdiff (s := A) ht hg.integrableOn, hdiff,
    add_zero, ← Measure.restrict_restrict' ht, ← Measure.restrict_restrict' ht,
    Measure.restrict_toMeasurable_of_sfinite]

/-- The range of the vector measure `ν.withDensityᵥ g` is totally bounded. -/
theorem Measure.totallyBounded_range_withDensityᵥ (ν : Measure X) (g : X → F) :
    TotallyBounded (Set.range (ν.withDensityᵥ g)) := by
  by_cases hg : Integrable g ν
  · exact hg.range_withDensityᵥ ▸ hg.totallyBounded_range_setIntegral
  · simp [withDensityᵥ_of_not_integrable hg]

/-- The range of the vector measure `ν.withDensityᵥ g` is relatively compact. -/
theorem Measure.isCompact_closure_range_withDensityᵥ (ν : Measure X) (g : X → F) :
    IsCompact (closure (Set.range (ν.withDensityᵥ g))) := by
  by_cases hg : Integrable g ν
  · exact hg.range_withDensityᵥ ▸ hg.isCompact_closure_range_setIntegral
  · simp [withDensityᵥ_of_not_integrable hg]

end Range

section RestrictMap

/-! ### Restriction and image of a vector measure with density -/

/-- For an integrable density `g`, restricting `ν.withDensityᵥ g` to a measurable set `s` is taking
the density `g` against `ν.restrict s`. Integrability is needed: if `g` is integrable on `s` but
not on `X`, the left-hand side is `0` while the right-hand side need not be. -/
theorem restrict_withDensityᵥ {g : X → F} (hg : Integrable g ν) {s : Set X}
    (hs : MeasurableSet s) :
    (ν.withDensityᵥ g).restrict s = (ν.restrict s).withDensityᵥ g := by
  ext t ht
  rw [VectorMeasure.restrict_apply _ hs ht, withDensityᵥ_apply hg (ht.inter hs),
    withDensityᵥ_apply hg.restrict ht, Measure.restrict_restrict ht]

/-- The image of `ν.withDensityᵥ (g ∘ e)` under a measurable embedding `e` is the vector measure
with density `g` against the image measure `ν.map e`. -/
theorem _root_.MeasurableEmbedding.map_withDensityᵥ_comp {Y : Type*} [MeasurableSpace Y]
    {e : X → Y} (he : MeasurableEmbedding e) (ν : Measure X) (g : Y → F) :
    (ν.withDensityᵥ (g ∘ e)).map e = (ν.map e).withDensityᵥ g := by
  by_cases hg : Integrable g (ν.map e)
  · ext s hs
    rw [VectorMeasure.map_apply _ he.measurable hs,
      withDensityᵥ_apply (he.integrable_map_iff.1 hg) (he.measurable hs), withDensityᵥ_apply hg hs,
      he.setIntegral_map, Function.comp_def]
  · rw [withDensityᵥ_of_not_integrable hg,
      withDensityᵥ_of_not_integrable (fun h => hg (he.integrable_map_iff.2 h)),
      VectorMeasure.map_zero]

end RestrictMap

variable {𝕜 : Type*} [RCLike 𝕜] [IsFiniteMeasure ν]

/-- A finite positive measure, regarded as a scalar measure with constant density `1`, takes the
value `ν.real s` on a measurable set `s`. -/
@[simp]
theorem withDensityᵥ_one_apply {s : Set X} (hs : MeasurableSet s) :
    ν.withDensityᵥ (fun _ => (1 : 𝕜)) s = (ν.real s : 𝕜) := by
  rw [withDensityᵥ_apply (integrable_const _) hs, setIntegral_const, RCLike.real_smul_eq_coe_mul,
    mul_one]

/-- A finite positive measure, regarded as a scalar measure with constant density `1`, has
variation the measure itself. -/
@[simp]
theorem Measure.variation_withDensityᵥ_one :
    (ν.withDensityᵥ fun _ => (1 : 𝕜)).variation = ν := by
  simp [Measure.variation_withDensityᵥ (integrable_const _)]

/-- Integration against a finite positive measure, regarded as a scalar measure with constant
density `1`, is Bochner integration against the measure. Both sides vanish when `f` is not
integrable. -/
@[simp]
theorem VectorMeasure.integral_mul_withDensityᵥ_one (f : X → 𝕜) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; ν.withDensityᵥ fun _ => (1 : 𝕜)] =
      ∫ x, f x ∂ν := by
  by_cases hf : Integrable f ν
  · rw [integral_withDensityᵥ _ (integrable_const _)
      (by rwa [VectorMeasure.Integrable, Measure.variation_withDensityᵥ_one])]
    simp
  · rw [integral_undef (by rwa [VectorMeasure.Integrable, Measure.variation_withDensityᵥ_one]),
      MeasureTheory.integral_undef hf]

/-! ### Vector measures with density with respect to a vector measure -/

namespace VectorMeasure

section General

variable {μ : VectorMeasure X F} {g : X → E} {B : E →L[ℝ] F →L[ℝ] G}

/-- A density that is not integrable against `μ` gives the zero vector measure. -/
theorem withDensity_of_not_integrable (hg : ¬μ.Integrable g) : μ.withDensity g B = 0 := by
  rw [withDensity, dite_eq_right hg]

/-- The variation of the vector measure `μ.withDensity g B` is at most `‖B‖` times the measure with
density `‖g‖ₑ` with respect to the variation of `μ`. -/
theorem variation_withDensity_le_smul (μ : VectorMeasure X F) (g : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) :
    (μ.withDensity g B).variation ≤ ‖B‖₊ • μ.variation.withDensity fun x => ‖g x‖ₑ := by
  refine variation_WithDensity_le.trans (Measure.le_iff.2 fun s hs => ?_)
  rw [MeasureTheory.withDensity_apply _ hs, smul_apply,
    MeasureTheory.withDensity_apply _ hs, ← lintegral_smul_measure, ← Measure.restrict_smul]
  exact lintegral_mono' (Measure.restrict_mono le_rfl (variation_transpose_le μ B)) le_rfl

/-- The variation of a vector measure with density with respect to `μ` is absolutely continuous
with respect to the variation of `μ`. -/
theorem variation_withDensity_absolutelyContinuous (μ : VectorMeasure X F) (g : X → E)
    (B : E →L[ℝ] F →L[ℝ] G) : (μ.withDensity g B).variation ≪ μ.variation :=
  (Measure.absolutelyContinuous_of_le variation_WithDensity_le).trans
    ((withDensity_absolutelyContinuous _ _).trans (absolutelyContinuous_variation_transpose μ B))

/-- A vector measure with density with respect to a vector measure has finite variation. This
holds for every density: a non-integrable density gives the zero vector measure. -/
instance isFiniteMeasure_variation_withDensity :
    IsFiniteMeasure (μ.withDensity g B).variation := by
  by_cases hg : μ.Integrable g
  · have := isFiniteMeasure_withDensity (μ := μ.variation) hg.2.ne
    exact isFiniteMeasure_of_le _ (variation_withDensity_le_smul μ g B)
  · rw [withDensity_of_not_integrable hg, variation_zero]
    infer_instance

/-- A function integrable against `|μ|.withDensity ‖g‖ₑ` is integrable against the vector measure
`μ.withDensity g B`, for every pairing `B`. -/
theorem integrable_withDensity_of_integrable_withDensity_eNorm {H : Type*} [NormedAddCommGroup H]
    {f : X → H} (hf : Integrable f (μ.variation.withDensity fun x => ‖g x‖ₑ)) :
    (μ.withDensity g B).Integrable f :=
  hf.of_measure_le_smul ENNReal.coe_ne_top (variation_withDensity_le_smul μ g B)

/-- Let `f` be a.e. strongly measurable for `|μ|.withDensity ‖g‖ₑ`, for instance for `|μ|`. If
`‖f‖ * ‖g‖` is integrable against `|μ|`, then `f` is integrable against the vector measure
`μ.withDensity g B`, for every pairing `B`. -/
theorem integrable_withDensity_of_integrable_norm_mul {H : Type*} [NormedAddCommGroup H]
    {f : X → H} (hf : AEStronglyMeasurable f (μ.variation.withDensity fun x => ‖g x‖ₑ))
    (hfg : Integrable (fun x => ‖f x‖ * ‖g x‖) μ.variation) :
    (μ.withDensity g B).Integrable f := by
  by_cases hg : μ.Integrable g
  · exact integrable_withDensity_of_integrable_withDensity_eNorm
      ((integrable_withDensity_eNorm_iff hf hg.1.eNorm).2 hfg)
  · rw [withDensity_of_not_integrable hg, VectorMeasure.Integrable, variation_zero]
    exact integrable_zero_measure

end General

section Associativity

/-! ### Associativity of the integral against a vector measure with density -/

variable {H I J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup I] [NormedSpace ℝ I] [NormedAddCommGroup J] [NormedSpace ℝ J]
  {B₁ : E →L[ℝ] H →L[ℝ] I} {B₂ : F →L[ℝ] G →L[ℝ] H} {B₃ : E →L[ℝ] F →L[ℝ] J}
  {B₄ : J →L[ℝ] G →L[ℝ] I} {μ : VectorMeasure X G} {g : X → F} {f : X → E}

/-- The case of `integral_withDensity_eq_integral` where `f` is the indicator `c • 1_s`: both sides
are the integral of `g` over `s` through the pairing `B₁ c ∘ B₂ = B₄ ∘ B₃ c`. -/
private theorem integral_indicator_const_withDensity [CompleteSpace H] [CompleteSpace I]
    (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hg : μ.Integrable g) (c : E) {s : Set X}
    (hs : MeasurableSet s) :
    ∫ᵛ x, s.indicator (fun _ => c) x ∂[B₁; μ.withDensity g B₂] =
      ∫ᵛ x, B₃ (s.indicator (fun _ => c) x) (g x) ∂[B₄; μ] := by
  have hpair : (ContinuousLinearMap.compL ℝ G H I (B₁ c)) ∘L B₂ = B₄ ∘L B₃ c := by
    ext y z
    simp [hB]
  have hind : (fun x => B₃ (s.indicator (fun _ => c) x) (g x)) =
      s.indicator fun x => B₃ c (g x) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [integral_indicator_const _ hs, withDensity_apply hg,
    continuousLinearMap_apply_integral hg.restrict, hpair, hind, integral_indicator hs,
    integral_continuousLinearMap_comp hg.restrict]

/-- **Associativity of the integral against a vector measure with density.** Let `B₁`, `B₂`, `B₃`,
`B₄` be pairings with `B₁ x (B₂ y z) = B₄ (B₃ x y) z`, where `B₂` takes values in a complete space.
Let `g` be integrable against `μ` and let `f` be integrable against `|μ|.withDensity ‖g‖ₑ`. Then
integrating `f` through `B₁` against the measure `μ.withDensity g B₂` is integrating
`B₃ (f x) (g x)` through `B₄` against `μ`.

By `MeasureTheory.integrable_withDensity_eNorm_iff`, the hypothesis on `f` holds when `f` is
`|μ|`-a.e. strongly measurable and `‖f‖ * ‖g‖` is integrable against `|μ|`. -/
theorem integral_withDensity_eq_integral [CompleteSpace H]
    (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hg : μ.Integrable g)
    (hf : Integrable f (μ.variation.withDensity fun x => ‖g x‖ₑ)) :
    ∫ᵛ x, f x ∂[B₁; μ.withDensity g B₂] = ∫ᵛ x, B₃ (f x) (g x) ∂[B₄; μ] := by
  by_cases hI : CompleteSpace I; swap
  · simp [integral_of_not_completeSpace hI]
  set ρ := μ.variation.withDensity fun x => ‖g x‖ₑ with hρ
  have hle : (μ.withDensity g B₂).variation ≤ ‖B₂‖₊ • ρ := variation_withDensity_le_smul μ g B₂
  have hint {f : X → E} (hf : Integrable f ρ) : μ.Integrable fun x => B₃ (f x) (g x) :=
    B₃.integrable_comp₂_of_integrable_withDensity_eNorm hg.1 hf
  have hlint (u : X → E) : ∫⁻ x, ‖u x‖ₑ ∂ρ = ∫⁻ x, ‖u x‖ₑ * ‖g x‖ₑ ∂μ.variation := by
    rw [hρ, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hg.1.eNorm
      (ae_of_all _ fun _ => eNorm_lt_top)]
    simp_rw [Pi.mul_apply, mul_comm]
  refine Integrable.induction (μ := ρ)
    (fun f => ∫ᵛ x, f x ∂[B₁; μ.withDensity g B₂] = ∫ᵛ x, B₃ (f x) (g x) ∂[B₄; μ])
    ?_ ?_ ?_ ?_ hf
  · exact fun c _ hs _ => integral_indicator_const_withDensity hB hg c hs
  · intro f₁ f₂ _ hf₁ hf₂ h₁ h₂
    simp only [Pi.add_apply, ContinuousLinearMap.map_add₂]
    rw [integral_fun_add (integrable_withDensity_of_integrable_withDensity_eNorm hf₁)
      (integrable_withDensity_of_integrable_withDensity_eNorm hf₂), h₁, h₂,
      integral_fun_add (hint hf₁) (hint hf₂)]
  · refine isClosed_eq (lipschitzWith_integral_of_lintegral_edist_le (C := ‖B₂‖₊) (fun f =>
      integrable_withDensity_of_integrable_withDensity_eNorm (L1.integrable_coeFn f))
      fun f₁ f₂ => ?_).continuous (lipschitzWith_integral_of_lintegral_edist_le (C := ‖B₃‖₊)
      (fun f => hint (L1.integrable_coeFn f)) fun f₁ f₂ => ?_).continuous
    · refine (lintegral_mono' hle le_rfl).trans_eq ?_
      rw [lintegral_smul_measure, L1.edist_def, ENNReal.smul_def, smul_eq_mul]
    · simp_rw [L1.edist_def, eDist_eq_eNorm_sub, hlint, ← ContinuousLinearMap.map_sub₂]
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono fun x => ?_
      rw [← mul_assoc, ← eNorm_eq_nnNorm]
      exact B₃.le_opENorm₂ _ _
  · intro f₁ f₂ hae _ h₁
    rw [← integral_congr_ae ((Measure.absolutelyContinuous_of_le_smul hle).ae_le hae), h₁]
    exact integral_congr_ae (B₃.comp₂_ae_eq_of_ae_eq_withDensity_eNorm hg.1.eNorm hae)

/-- **Composition of densities.** Let `B₁`, `B₂`, `B₃`, `B₄` be pairings with
`B₁ x (B₂ y z) = B₄ (B₃ x y) z`, where `B₂` takes values in a complete space. Let `g` be integrable
against `μ` and let `f` be integrable against `|μ|.withDensity ‖g‖ₑ`. Then taking density `f`
through `B₁` with respect to `μ.withDensity g B₂` is taking density `B₃ (f x) (g x)` through `B₄`
with respect to `μ`. -/
theorem withDensity_withDensity [CompleteSpace H]
    (hB : ∀ x y z, B₁ x (B₂ y z) = B₄ (B₃ x y) z) (hg : μ.Integrable g)
    (hf : Integrable f (μ.variation.withDensity fun x => ‖g x‖ₑ)) :
    (μ.withDensity g B₂).withDensity f B₁ = μ.withDensity (fun x => B₃ (f x) (g x)) B₄ := by
  ext s hs : 1
  rw [withDensity_apply (integrable_withDensity_of_integrable_withDensity_eNorm hf),
    withDensity_apply (B₃.integrable_comp₂_of_integrable_withDensity_eNorm hg.1 hf),
    restrict_withDensity hg]
  refine integral_withDensity_eq_integral hB hg.restrict ?_
  rw [variation_restrict hs, ← MeasureTheory.restrict_withDensity hs]
  exact hf.restrict

end Associativity

section Scalar

variable {μ : VectorMeasure X 𝕜} {f g : X → 𝕜}

/-- **The variation of a scalar measure with density.** For a density `g` integrable against a
scalar measure `μ`, the variation of `g · μ = μ.withDensity g (mul ℝ 𝕜)` is the measure with
density `‖g‖ₑ` with respect to the variation of `μ`. -/
theorem variation_withDensity_mul (hg : μ.Integrable g) :
    (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).variation =
      μ.variation.withDensity fun x => ‖g x‖ₑ := by
  rw [variation_withDensity hg fun x y => by simp, variation_transpose_eq _ _ fun x y => by simp]

/-- If a scalar density `g` is bounded by `M` almost everywhere for the variation of `μ`, then the
variation of `g · μ` is at most `M` times the variation of `μ`. -/
theorem variation_withDensity_mul_le_smul {M : ℝ} (hgM : ∀ᵐ x ∂μ.variation, ‖g x‖ ≤ M) :
    (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).variation ≤
      ENNReal.ofReal M • μ.variation := by
  refine (variation_withDensity_le_smul μ g _).trans ?_
  rw [ContinuousLinearMap.opNNNorm_mul, one_smul, ← withDensity_const]
  exact withDensity_mono (hgM.mono fun x hx => by
    dsimp only
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx)

/-- A function `f` is integrable against the scalar measure `g · μ` exactly when `f * g` is
integrable against `μ`. -/
theorem integrable_withDensity_mul_iff (hg : μ.Integrable g) :
    (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).Integrable f ↔
      μ.Integrable fun x => f x * g x := by
  have hgm : AEStronglyMeasurable g μ.variation := hg.1
  rw [VectorMeasure.Integrable, variation_withDensity_mul hg]
  refine ⟨(ContinuousLinearMap.mul ℝ 𝕜).integrable_comp₂_of_integrable_withDensity_eNorm hgm,
    fun hf => ?_⟩
  rw [integrable_withDensity_iff_integrable_smul₀' hgm.eNorm (ae_of_all _ fun _ => eNorm_lt_top)]
  -- The conjugate of the direction `‖g x‖⁻¹ • g x` of `g` has norm at most one and is a.e. strongly
  -- measurable. Multiplying by it converts `f * g` into `‖g‖ • f`.
  have hu : AEStronglyMeasurable (fun x => ‖g x‖⁻¹ • g x) μ.variation :=
    hgm.norm.inv₀.smul hgm
  refine (hf.mul_bdd (c := 1) hu.star (ae_of_all _ fun x => ?_)).congr (ae_of_all _ fun x => ?_)
  · simp [norm_smul, inv_mul_le_one]
  rcases eq_or_ne (g x) 0 with hx | hx
  · simp [hx]
  · have hn : (‖g x‖ : 𝕜) ≠ 0 := by simpa using hx
    simp only [toReal_eNorm, RCLike.real_smul_eq_coe_mul, Pi.star_apply, star_mul',
      RCLike.star_def, map_inv₀, RCLike.conj_ofReal]
    rw [mul_assoc, mul_left_comm (g x), RCLike.mul_conj]
    field_simp

/-- **Change of density for scalar measures.** For a density `g` integrable against a scalar
measure `μ`, integrating `f` against `g · μ = μ.withDensity g (mul ℝ 𝕜)` is integrating `f * g`
against `μ`:

`∫ᵛ x, f x ∂[mul ℝ 𝕜; g · μ] = ∫ᵛ x, f x * g x ∂[mul ℝ 𝕜; μ]`.

No hypothesis on `f` is needed: when `f` is not integrable against `g · μ`, both sides vanish. -/
theorem integral_withDensity_mul (hg : μ.Integrable g) (f : X → 𝕜) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ 𝕜; μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)] =
      ∫ᵛ x, f x * g x ∂[ContinuousLinearMap.mul ℝ 𝕜; μ] := by
  by_cases hf : (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).Integrable f; swap
  · rw [integral_undef hf, integral_undef (mt (integrable_withDensity_mul_iff hg).2 hf)]
  rw [VectorMeasure.Integrable, variation_withDensity_mul hg] at hf
  exact integral_withDensity_eq_integral (B₃ := ContinuousLinearMap.mul ℝ 𝕜)
    (fun x y z => (mul_assoc x y z).symm) hg hf

/-- **Composition of scalar densities.** Taking density `h` with respect to `g · μ` is taking
density `h * g` with respect to `μ`: `h · (g · μ) = (h * g) · μ`. When `h` is not integrable
against `g · μ`, both sides are `0`. -/
theorem withDensity_withDensity_mul (hg : μ.Integrable g) (h : X → 𝕜) :
    (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).withDensity h
        (ContinuousLinearMap.mul ℝ 𝕜) =
      μ.withDensity (fun x => h x * g x) (ContinuousLinearMap.mul ℝ 𝕜) := by
  by_cases hh : (μ.withDensity g (ContinuousLinearMap.mul ℝ 𝕜)).Integrable h; swap
  · rw [withDensity_of_not_integrable hh,
      withDensity_of_not_integrable (mt (integrable_withDensity_mul_iff hg).2 hh)]
  rw [VectorMeasure.Integrable, variation_withDensity_mul hg] at hh
  exact withDensity_withDensity (B₃ := ContinuousLinearMap.mul ℝ 𝕜)
    (fun x y z => (mul_assoc x y z).symm) hg hh

/-- A constant density `c` with respect to a scalar measure multiplies the measure by `c`. -/
@[simp]
theorem withDensity_const_mul (c : 𝕜) :
    μ.withDensity (fun _ => c) (ContinuousLinearMap.mul ℝ 𝕜) = c • μ := by
  ext s _ : 1
  rw [withDensity_apply (integrable_const c), setIntegral_const, ContinuousLinearMap.mul_apply',
    smul_apply, smul_eq_mul]

end Scalar

section Gluing

omit [IsFiniteMeasure ν]

variable {m : VectorMeasure X F} {s t : Set X} {f : X → F}

/-- If a vector measure `m` restricted to a measurable set `s` has density `f` with respect to
`ν`, where `f` is integrable on `s`, then `m t = ∫ x in t, f x ∂ν` for every measurable `t ⊆ s`. -/
theorem apply_eq_setIntegral_of_restrict_eq_withDensityᵥ (hs : MeasurableSet s)
    (hm : m.restrict s = (ν.restrict s).withDensityᵥ f) (hf : IntegrableOn f s ν)
    (ht : MeasurableSet t) (hts : t ⊆ s) : m t = ∫ x in t, f x ∂ν := by
  rw [← Set.inter_eq_left.2 hts, ← restrict_apply m hs ht, hm, withDensityᵥ_apply hf ht,
    Measure.restrict_restrict ht]

/-- If a vector measure `m` restricted to a measurable set `s` has the integrable density `f` with
respect to `ν`, then the variation of `m` on every measurable `t ⊆ s` is `∫⁻ x in t, ‖f x‖ₑ ∂ν`. -/
theorem variation_apply_eq_setLIntegral_of_restrict_eq_withDensityᵥ [CompleteSpace F]
    (hs : MeasurableSet s) (hm : m.restrict s = (ν.restrict s).withDensityᵥ f)
    (hf : IntegrableOn f s ν) (ht : MeasurableSet t) (hts : t ⊆ s) :
    m.variation t = ∫⁻ x in t, ‖f x‖ₑ ∂ν := by
  calc m.variation t = m.variation.restrict s t := by
        rw [Measure.restrict_apply ht, Set.inter_eq_left.2 hts]
    _ = ∫⁻ x in t, ‖f x‖ₑ ∂ν := by
        rw [← variation_restrict hs, hm, Measure.variation_withDensityᵥ hf,
          MeasureTheory.withDensity_apply _ ht,
          Measure.restrict_restrict ht, Set.inter_eq_left.2 hts]

/-- `MeasureTheory.VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict` for densities that
are integrable on their pieces. -/
private theorem exists_integrable_eq_withDensityᵥ_of_restrict_of_integrableOn [CompleteSpace F]
    [IsFiniteMeasure m.variation]
    {S : ℕ → Set X} (hS : ∀ n, MeasurableSet (S n)) (hcover : ⋃ n, S n = Set.univ)
    {f : ℕ → X → F} (hf : ∀ n, IntegrableOn (f n) (S n) ν)
    (hm : ∀ n, m.restrict (S n) = (ν.restrict (S n)).withDensityᵥ (f n)) :
    ∃ g : X → F, Integrable g ν ∧ m = ν.withDensityᵥ g := by
  -- Glue the densities along the disjoint pieces `D n = S n \ (S 0 ∪ ⋯ ∪ S (n - 1))`.
  set D := disjointed S
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.disjointed hS n
  have hDS (n : ℕ) : D n ⊆ S n := disjointed_subset S n
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed S
  have hDcover : ⋃ n, D n = Set.univ := iUnion_disjointed.trans hcover
  set g : X → F := fun x ↦ ∑' n, (D n).indicator (f n) x
  have hg (n : ℕ) : Set.EqOn g (f n) (D n) := fun x hx ↦ by
    simp only [g]
    rw [tsum_eq_single n fun k hk ↦
        Set.indicator_of_notMem (fun hxk ↦ Set.disjoint_left.1 (hDd hk) hxk hx) _,
      Set.indicator_of_mem hx]
  have hgm : AEStronglyMeasurable g ν := by
    rw [← Measure.restrict_univ (μ := ν), ← hDcover, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ ((hf n).aestronglyMeasurable.mono_set (hDS n)).congr
      ((ae_restrict_mem (hD n)).mono fun x hx ↦ (hg n hx).symm)
  -- The norm of `g` integrates to the total variation of `m`.
  have hlint : ∫⁻ x, ‖g x‖ₑ ∂ν = m.variation Set.univ := by
    rw [← setLIntegral_univ, ← hDcover, lintegral_iUnion hD hDd, measure_iUnion hDd hD]
    refine tsum_congr fun n ↦ ?_
    rw [setLIntegral_congr_fun (hD n) fun x hx ↦ by rw [hg n hx],
      variation_apply_eq_setLIntegral_of_restrict_eq_withDensityᵥ (hS n) (hm n) (hf n) (hD n)
        (hDS n)]
  have hgi : Integrable g ν :=
    ⟨hgm, by rw [hasFiniteIntegral_def, hlint]; exact measure_lt_top _ _⟩
  -- Both vector measures are countably additive over the pieces `A ∩ D n`.
  refine ⟨g, hgi, ext fun A hA ↦ ?_⟩
  have hAD (n : ℕ) : MeasurableSet (A ∩ D n) := hA.inter (hD n)
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ A ∩ D n) := fun i j hij ↦
    (hDd hij).mono Set.inter_subset_right Set.inter_subset_right
  have hA_eq : A = ⋃ n, A ∩ D n := by rw [← Set.inter_iUnion, hDcover, Set.inter_univ]
  rw [hA_eq, m.of_disjoint_iUnion hAD hdisj, (ν.withDensityᵥ g).of_disjoint_iUnion hAD hdisj]
  refine tsum_congr fun n ↦ ?_
  rw [apply_eq_setIntegral_of_restrict_eq_withDensityᵥ (hS n) (hm n) (hf n) (hAD n)
    (Set.inter_subset_right.trans (hDS n)), withDensityᵥ_apply hgi (hAD n)]
  exact MeasureTheory.setIntegral_congr_fun (hAD n) fun x hx ↦ (hg n hx.2).symm

/-- **Gluing of densities.** Let `S n` be measurable sets covering `X`. If a vector measure `m` of
finite variation has a density `f n` with respect to `ν` on each `S n`, then it has a single
integrable density with respect to `ν` on all of `X`. -/
theorem exists_integrable_eq_withDensityᵥ_of_restrict [CompleteSpace F]
    [IsFiniteMeasure m.variation]
    {S : ℕ → Set X} (hS : ∀ n, MeasurableSet (S n)) (hcover : ⋃ n, S n = Set.univ)
    {f : ℕ → X → F} (hm : ∀ n, m.restrict (S n) = (ν.restrict (S n)).withDensityᵥ (f n)) :
    ∃ g : X → F, Integrable g ν ∧ m = ν.withDensityᵥ g := by
  classical
  -- A density that is not integrable on `S n` gives the zero vector measure there, which also has
  -- the density `0`.
  refine exists_integrable_eq_withDensityᵥ_of_restrict_of_integrableOn hS hcover
    (f := fun n ↦ if Integrable (f n) (ν.restrict (S n)) then f n else 0) (fun n ↦ ?_) fun n ↦ ?_
  · split_ifs with h
    exacts [h, integrable_zero _ _ _]
  · split_ifs with h
    · exact hm n
    · rw [hm n, withDensityᵥ_zero]
      simp only [Measure.withDensityᵥ, h, dite_false]

end Gluing

end VectorMeasure

end MeasureTheory
