/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.SigmaFiniteSupport
import TauCeti.MeasureTheory.Measure.Decomposition.Exhaustion
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.LpDual
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.SeparableDual
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Universal
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Duality of Bochner spaces and the Radon–Nikodým property of the dual

Let `X` be a normed space over `𝕜 = ℝ` or `ℂ`, let `μ` be a σ-finite measure and let `p, q` be
Hölder conjugate exponents. The integral pairing

`TauCeti.bochnerDualMap 𝕜 X μ p q : L^q(μ; X⋆) →L[𝕜] (Lᵖ(μ; X))⋆`, `g ↦ (f ↦ ∫ g s (f s) dμ)`,

is an isometry, so it identifies `L^q(μ; X⋆)` with a closed subspace of the dual of `Lᵖ(μ; X)`.
This file proves that for `1 ≤ p < ∞` it is onto exactly when the dual `X⋆` has the Radon–Nikodým
property with respect to `μ` (`TauCeti.bochnerDualMap_surjective_iff`); `X` need not be complete.
In that case the pairing is a linear isometric equivalence `L^q(μ; X⋆) ≃ (Lᵖ(μ; X))⋆`
(`TauCeti.bochnerDualEquivOfHasRNPWith`). The implication from surjectivity to the Radon–Nikodým
property also holds at `p = ∞`.

*Surjectivity gives the Radon–Nikodým property.* The proof turns a vector measure into a
functional. Let `m` be an `X⋆`-valued vector measure of finite variation `|m| ≪ μ`. Since `|m|`
and `μ` are σ-finite, the space is exhausted by measurable sets `U n` of finite measure on which
`|m| ≤ n • μ` (`MeasureTheory.Measure.exists_monotone_restrict_le_smul_restrict`). On such a set
`s`, with `|m| ≤ C • μ` there, the set function `t ↦ m (t ∩ s)` is dominated by `C • μ`, so
`MeasureTheory.L1.setToL1'` extends `𝟙_t x ↦ m (t ∩ s) x` to a bounded functional on
`L¹(μ|_s; X)`. Composing with the restriction `Lᵖ(μ; X) → Lᵖ(μ|_s; X)` and the inclusion
`Lᵖ(μ|_s; X) ⊆ L¹(μ|_s; X)`, valid because `μ s < ∞`, gives a functional `Φ` on `Lᵖ(μ; X)`. If
`Φ = bochnerDualMap g`, then `m (t ∩ s) x = ∫_{t ∩ s} g(·) x dμ` for all `t` and `x`, so `g` is a
density of `m` on `s`. The densities on the sets `U n` glue to a single integrable density
(`MeasureTheory.VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict`).

*The Radon–Nikodým property gives surjectivity.* This direction is
`TauCeti.HasRNPWith.bochnerDualMap_surjective`, which represents each functional on `Lᵖ(μ; X)` by
a density obtained from the Radon–Nikodým property on sets of finite measure.

The σ-finiteness of `μ` cannot be dropped for `p < ∞`: if `μ` gives a single point infinite mass,
then `Lᵖ(μ; X) = 0` and the pairing is onto, but a vector measure on that point with a nonzero
value has no integrable density.

*The intrinsic property and arbitrary measures.* If `X⋆` has the intrinsic Radon–Nikodým property
`TauCeti.HasRNP`, then it has the property with respect to every σ-finite measure, so the pairing
is onto for σ-finite `μ` and `1 ≤ p < ∞`. For `1 < p < ∞` the measure may be arbitrary
(`TauCeti.HasRNP.bochnerDualMap_surjective`): a functional `Φ` on `Lᵖ(μ; X)` is carried by a set
`s` on which `μ` is σ-finite (`TauCeti.exists_sigmaFinite_restrict_forall_apply_eq_zero`), so it
is the pairing with the extension by zero of a density representing `Φ` on `Lᵖ(μ|_s; X)`.

## Main results

* `MeasureTheory.VectorMeasure.exists_strongDual_apply_indicatorConstLp_eq`: an `X⋆`-valued
  vector measure dominated by `C • μ` on a set `s` of finite measure defines a functional on
  `Lᵖ(μ; X)` sending `𝟙_t x` to `m (t ∩ s) x`.
* `TauCeti.hasRNPWith_strongDual_of_bochnerDualMap_surjective`: for a σ-finite measure `μ`,
  surjectivity of the integral pairing `L^q(μ; X⋆) → (Lᵖ(μ; X))⋆` implies that `X⋆` has the
  Radon–Nikodým property with respect to `μ`.
* `TauCeti.bochnerDualMap_surjective_iff`: for `1 ≤ p < ∞` and σ-finite `μ`, the integral pairing
  is onto if and only if `X⋆` has the Radon–Nikodým property with respect to `μ`.
* `TauCeti.bochnerDualEquivOfHasRNPWith`: the resulting linear isometric equivalence
  `L^q(μ; X⋆) ≃ₗᵢ (Lᵖ(μ; X))⋆`, with its integral formulas
  `TauCeti.bochnerDualEquivOfHasRNPWith_apply` and
  `TauCeti.integral_bochnerDualEquivOfHasRNPWith_symm_apply`.
* `TauCeti.HasRNP.bochnerDualMap_surjective`: if `X⋆` has the intrinsic Radon–Nikodým property and
  `1 ≤ p < ∞`, the pairing is onto, for an arbitrary measure when `1 < p` and for a σ-finite
  measure when `p = 1`.
* `TauCeti.bochnerDualMap_surjective_of_separable`: the pairing is onto when the dual of a real or
  complex normed space is separable, under the same conditions on `p` and `μ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 1.3.10 and Corollary 1.3.13.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter IV, §1.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

variable {𝕜 S X : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

namespace MeasureTheory.VectorMeasure

/-- An `X⋆`-valued vector measure `m` with `‖m (t ∩ s)‖ ≤ C μ (t ∩ s)` for every measurable `t`,
on a measurable set `s` of finite measure, defines a functional `Φ` on `Lᵖ(μ; X)` with
`Φ (𝟙_t x) = m (t ∩ s) x` for every measurable set `t` of finite measure and every `x`. -/
theorem exists_strongDual_apply_indicatorConstLp_eq
    (m : VectorMeasure S (StrongDual 𝕜 X)) {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    {C : ℝ≥0} (hC : ∀ t, MeasurableSet t → ‖m (t ∩ s)‖ₑ ≤ C * μ (t ∩ s)) :
    ∃ Φ : StrongDual 𝕜 (Lp X p μ), ∀ (t : Set S) (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (x : X),
      Φ (indicatorConstLp p ht hμt x) = m (t ∩ s) x := by
  -- `MeasureTheory.L1.setToL1'` extends real-linear set functions, so view `X` as a real space.
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  -- The set function `t ↦ m (t ∩ s)`, as real-linear maps `X → 𝕜`, is dominated by `C • μ|_s`.
  set T : Set S → X →L[ℝ] 𝕜 := fun t ↦ (m.restrict s t).restrictScalars ℝ with hT_def
  have hT : DominatedFinMeasAdditive (μ.restrict s) T C := by
    refine ⟨fun t u ht hu _ _ htu ↦ ?_, fun t ht _ ↦ ?_⟩
    · simp [hT_def, (m.restrict s).of_union htu ht hu]
    · have hle : ‖m.restrict s t‖ₑ ≤ C * μ.restrict s t := by
        rw [VectorMeasure.restrict_apply _ hs ht, Measure.restrict_apply ht]
        exact hC t ht
      rw [ContinuousLinearMap.norm_restrictScalars, ← toReal_eNorm, measureReal_def,
        ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) hle
  have h_smul : ∀ (c : 𝕜) (t : Set S) (x : X), T t (c • x) = c • T t x := fun c t x ↦ by
    simp [hT_def]
  -- Restrict to `s`, lower the exponent to `1`, and apply the extension of `T`.
  refine ⟨(L1.setToL1' 𝕜 hT h_smul).comp ((Lp.ofExponentLEL 𝕜 X (Fact.out : 1 ≤ p)).comp
    (LpToLpRestrictCLM S X 𝕜 μ p s)), fun t ht hμt x ↦ ?_⟩
  have hμt' : μ.restrict s t ≠ ∞ := measure_ne_top _ _
  have hind : Lp.ofExponentLEL 𝕜 X (Fact.out : 1 ≤ p)
      (LpToLpRestrictCLM S X 𝕜 μ p s (indicatorConstLp p ht hμt x)) =
      indicatorConstLp 1 ht hμt' x := by
    refine Lp.ext ?_
    rw [Lp.coeFn_ofExponentLEL]
    exact ((LpToLpRestrictCLM_coeFn 𝕜 s _).trans (ae_restrict_of_ae indicatorConstLp_coeFn)).trans
      indicatorConstLp_coeFn.symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hind,
    ← L1.setToL1_eq_setToL1' hT h_smul, L1.setToL1_indicatorConstLp hT ht hμt' x]
  simp [hT_def, VectorMeasure.restrict_apply _ hs ht]

end MeasureTheory.VectorMeasure

namespace TauCeti

variable [q.HolderConjugate p]

/-- If the integral pairing with `g ∈ L^q(μ; X⋆)` takes `𝟙_t x` to `m (t ∩ s) x` for every
measurable set `t` of finite measure and every `x`, for a measurable set `s` of finite measure, then
`g` is a density of the restriction of `m` to `s`. -/
private theorem restrict_eq_withDensityᵥ_of_bochnerDualMap_apply_indicatorConstLp
    (m : VectorMeasure S (StrongDual 𝕜 X)) {s : Set S} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (g : Lp (StrongDual 𝕜 X) q μ)
    (hg : ∀ (t : Set S) (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (x : X),
      bochnerDualMap 𝕜 X μ p q g (indicatorConstLp p ht hμt x) = m (t ∩ s) x) :
    m.restrict s = (μ.restrict s).withDensityᵥ g := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  have hgi : IntegrableOn g s μ := ((Lp.memLp g).restrict s).integrable Fact.out
  refine VectorMeasure.ext fun t ht ↦ ?_
  have hts : MeasurableSet (t ∩ s) := ht.inter hs
  rw [VectorMeasure.restrict_apply _ hs ht, withDensityᵥ_apply hgi ht, Measure.restrict_restrict ht]
  ext x
  have hμts : μ (t ∩ s) ≠ ∞ := measure_inter_ne_top_of_right_ne_top hμs
  have hgx := hg (t ∩ s) hts hμts x
  rw [inter_assoc, inter_self,
    bochnerDualMap_apply_of_ae_eq (Filter.EventuallyEq.refl _ _) indicatorConstLp_coeFn] at hgx
  rw [ContinuousLinearMap.integral_apply (hgi.mono_set inter_subset_right) x, ← hgx,
    ← integral_indicator hts]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ t ∩ s <;> simp [hy]

/-- **Duality of Bochner spaces gives the Radon–Nikodým property of the dual.** If, for a σ-finite
measure `μ` and Hölder conjugate exponents `p, q`, every functional on `Lᵖ(μ; X)` is the integral
pairing with some `g ∈ L^q(μ; X⋆)`, then `X⋆` has the Radon–Nikodým property with respect to
`μ`. -/
theorem hasRNPWith_strongDual_of_bochnerDualMap_surjective [SigmaFinite μ]
    (hJ : Function.Surjective (bochnerDualMap 𝕜 X μ p q)) :
    HasRNPWith (StrongDual 𝕜 X) μ := by
  rw [hasRNPWith_def]
  intro m _ hac
  -- Exhaust the space by sets `U n` of finite measure on which `|m| ≤ n • μ`.
  obtain ⟨U, -, hU, hcover, hμU, -, hle⟩ :=
    Measure.exists_monotone_restrict_le_smul_restrict (μ := μ) (ν := m.variation) hac
  have hbound (n : ℕ) (t : Set S) (ht : MeasurableSet t) :
      ‖m (t ∩ U n)‖ₑ ≤ (n : ℝ≥0) * μ (t ∩ U n) := by
    calc ‖m (t ∩ U n)‖ₑ ≤ m.variation (t ∩ U n) := m.eNorm_measure_le_variation _
      _ = m.variation.restrict (U n) t := (Measure.restrict_apply ht).symm
      _ ≤ ((n : ℝ≥0∞) • μ.restrict (U n)) t := hle n t
      _ = (n : ℝ≥0) * μ (t ∩ U n) := by simp [Measure.restrict_apply ht]
  -- On each `U n`, the vector measure gives a functional, represented by some `g n`.
  choose Φ hΦ using fun n ↦ m.exists_strongDual_apply_indicatorConstLp_eq (p := p) (hU n)
    (hμU n).ne (hbound n)
  choose g hg using fun n ↦ hJ (Φ n)
  -- Each `g n` is a density of `m` on `U n`, and these densities glue.
  exact VectorMeasure.exists_integrable_eq_withDensityᵥ_of_restrict hU hcover fun n ↦
    restrict_eq_withDensityᵥ_of_bochnerDualMap_apply_indicatorConstLp m (hU n) (hμU n).ne (g n)
      fun t ht hμt x ↦ by rw [hg n, hΦ n]

/-! ### Duality of Bochner spaces -/

/-- **Duality of Bochner spaces and the Radon–Nikodým property.** For a σ-finite measure `μ`,
`1 ≤ p < ∞` and the Hölder conjugate exponent `q`, the integral pairing
`L^q(μ; X⋆) → (Lᵖ(μ; X))⋆` is onto if and only if `X⋆` has the Radon–Nikodým property with respect
to `μ`. -/
theorem bochnerDualMap_surjective_iff [SigmaFinite μ] (hp : p ≠ ∞) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) ↔ HasRNPWith (StrongDual 𝕜 X) μ :=
  ⟨hasRNPWith_strongDual_of_bochnerDualMap_surjective, (·.bochnerDualMap_surjective hp)⟩

variable (𝕜 X μ p q) in
/-- **Duality of Bochner spaces.** If `μ` is σ-finite, `1 ≤ p < ∞` and `X⋆` has the Radon–Nikodým
property with respect to `μ`, the integral pairing `g ↦ (f ↦ ∫ g s (f s) dμ)` identifies
`L^q(μ; X⋆)` linearly and isometrically with the dual of `Lᵖ(μ; X)`, where `q` is the Hölder
conjugate exponent of `p`. -/
noncomputable def bochnerDualEquivOfHasRNPWith [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) :
    Lp (StrongDual 𝕜 X) q μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp X p μ) :=
  LinearIsometryEquiv.ofSurjective ⟨(bochnerDualMap 𝕜 X μ p q).toLinearMap, norm_bochnerDualMap⟩
    (hX.bochnerDualMap_surjective hp)

/-- The duality equivalence pairs `g ∈ L^q(μ; X⋆)` with `f ∈ Lᵖ(μ; X)` by integration. -/
@[simp]
theorem bochnerDualEquivOfHasRNPWith_apply [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) (g : Lp (StrongDual 𝕜 X) q μ) (f : Lp X p μ) :
    bochnerDualEquivOfHasRNPWith 𝕜 X μ p q hp hX g f = ∫ s, g s (f s) ∂μ := by
  rw [bochnerDualEquivOfHasRNPWith, LinearIsometryEquiv.coe_ofSurjective]
  exact bochnerDualMap_apply g f

/-- The density in `L^q(μ; X⋆)` representing a functional `Φ` on `Lᵖ(μ; X)` integrates to `Φ f`
against every `f ∈ Lᵖ(μ; X)`. -/
@[simp]
theorem integral_bochnerDualEquivOfHasRNPWith_symm_apply [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : HasRNPWith (StrongDual 𝕜 X) μ) (Φ : StrongDual 𝕜 (Lp X p μ)) (f : Lp X p μ) :
    ∫ s, (bochnerDualEquivOfHasRNPWith 𝕜 X μ p q hp hX).symm Φ s (f s) ∂μ = Φ f := by
  rw [← bochnerDualEquivOfHasRNPWith_apply hp hX, LinearIsometryEquiv.apply_symm_apply]

/-- **Duality of Bochner spaces under the intrinsic Radon–Nikodým property.** If the dual `X⋆`
has the Radon–Nikodým property, `1 ≤ p < ∞` and `q` is the Hölder conjugate exponent, then every
functional on `Lᵖ(μ; X)` is the integral pairing with some `g ∈ L^q(μ; X⋆)`, provided `1 < p` or
`μ` is σ-finite. For `1 < p` the measure `μ` is arbitrary. -/
theorem HasRNP.bochnerDualMap_surjective (h : HasRNP (StrongDual 𝕜 X))
    (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) := by
  obtain hp1 | hμ := hμ
  swap
  · exact (h.hasRNPWith μ).bochnerDualMap_surjective hp
  intro Φ
  -- `Φ` is carried by a set `s` on which `μ` is σ-finite; represent `Φ` on `Lᵖ(μ|_s; X)` there.
  obtain ⟨s, hs, hσ, hΦ⟩ :=
    exists_sigmaFinite_restrict_forall_apply_eq_zero ((Fact.out : 1 ≤ p).lt_of_ne' hp1) hp Φ
  set E := (extendByZeroRestrict 𝕜 μ (F := X) (p := p) hs.nullMeasurableSet).toContinuousLinearMap
  obtain ⟨g, hg⟩ := (h.hasRNPWith (μ.restrict s)).bochnerDualMap_surjective (q := q) hp (Φ.comp E)
  refine ⟨extendByZeroRestrict 𝕜 μ hs.nullMeasurableSet g, ContinuousLinearMap.ext fun f ↦ ?_⟩
  -- Cutting `f` off to `s` does not change `Φ f`.
  have hEf : E (LpToLpRestrictCLM S X 𝕜 μ p s f) =ᵐ[μ] s.indicator f := by
    simp only [E, LinearIsometry.coe_toContinuousLinearMap, extendByZeroRestrict_apply,
      castLpₗᵢ_extendByZeroLpₗᵢ_LpToLpRestrictCLM]
    exact MemLp.coeFn_toLp _
  have hΦf : Φ f = Φ (E (LpToLpRestrictCLM S X 𝕜 μ p s f)) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hΦ _ ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f (E (LpToLpRestrictCLM S X 𝕜 μ p s f))),
      ae_restrict_of_ae hEf, indicator_ae_eq_restrict (f := ⇑f) hs.nullMeasurableSet]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, sub_self, Pi.zero_apply]
  -- Both sides are the integral of `g (f)` over `s`.
  have hR : ∫ x, g x (LpToLpRestrictCLM S X 𝕜 μ p s f x) ∂μ.restrict s =
      ∫ x in s, g x (f x) ∂μ :=
    integral_congr_ae <| by
      filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 s f] with x hx
      rw [hx]
  rw [hΦf, ← ContinuousLinearMap.comp_apply, ← hg, bochnerDualMap_apply, bochnerDualMap_apply, hR,
    ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_extendByZeroRestrict 𝕜 hs.nullMeasurableSet g] with x hgx
  by_cases hx : x ∈ s <;> simp [hgx, hx]

/-- **Duality of Bochner spaces with separable dual.** If the dual of a real or complex normed
space `X` is separable, then for `1 ≤ p < ∞` every functional on `Lᵖ(μ; X)` is the integral
pairing with some `g ∈ L^q(μ; X⋆)`, `q` the Hölder conjugate exponent of `p`, provided `1 < p` or
`μ` is σ-finite. -/
theorem bochnerDualMap_surjective_of_separable
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)] (hp : p ≠ ∞) (hμ : p ≠ 1 ∨ SigmaFinite μ) :
    Function.Surjective (bochnerDualMap 𝕜 X μ p q) :=
  hasRNP_strongDual_of_separable.bochnerDualMap_surjective hp hμ

end TauCeti
