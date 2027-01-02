/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.OfReal
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.RandomSums.Duality
import TauCeti.Probability.RandomSums.FirstChaos.ProjectionNorm.Law
import TauCeti.Probability.RandomSums.FirstChaos.RademacherProjection

/-!
# The Rademacher projection bounds projections on real and complex spaces

Let `E` be a Banach space over `𝕜 = ℝ` or `ℂ`. The first-order Rademacher projection
`TauCeti.rademacherProjection` acts on `E`-valued functions on the cube `κ → ZMod 2` and uses only
the real structure of `E`. This file compares its norm with the norms of the projections
`f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (a i) • f` of `Lᵖ(μ; E)`, which are `𝕜`-linear, for independent
coordinates `a i` with values in `𝕜`. Here `1 ≤ p ≤ ∞`.

* For biorthogonal real coordinates, regarded as scalars in `𝕜`, the projection has the same norm as
  over the real numbers (`TauCeti.BiorthogonalAt.enorm_truncation_ofReal`).
* Let the `a i` be independent real signs, regarded as scalars in `𝕜`. A constant bounds the
  projection onto the coordinates in `t` exactly if it bounds the Rademacher projection on the cube
  of dimension `|t|` (`TauCeti.BiorthogonalAt.enorm_truncation_le_iff_rademacherProjection`).
* Let the `a i` be independent with a common unit law over `𝕜`, such as uniform phases over `ℂ`. If
  `C` bounds the Rademacher projection on the cube of dimension `|t|`, then `π² / 4 * C` bounds the
  projection onto the coordinates in `t`
  (`TauCeti.BiorthogonalAt.enorm_truncation_le_of_forall_rademacherProjection_le`).

The coordinates may live on any probability space, and only those with index in `t` need to be
independent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 7.4.1–7.4.8, pp. 109–113.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open TauCeti.Probability (rademacherMeasure)
open scoped ENNReal Real

namespace TauCeti.BiorthogonalAt

section RealCoordinates

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} {a b : ι → Ω → ℝ}

/-- On a Banach space over `𝕜 = ℝ` or `ℂ`, the projection onto sums in real coordinates has the
same norm as a `𝕜`-linear and as an `ℝ`-linear map. -/
theorem enorm_truncation_ofReal {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [Fact (1 ≤ p)] (h : BiorthogonalAt a b p μ)
    (t : Finset ι) : ‖(h.ofReal 𝕜).truncation E t‖ₑ = ‖h.truncation E t‖ₑ := by
  have key (f : Lp E p μ) :
      ‖(h.ofReal 𝕜).truncation E t f‖ₑ = ‖h.truncation E t f‖ₑ := by
    simp only [enorm_truncation_apply_eq_eLpNorm, RCLike.conj_ofReal, conj_trivial,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact le_antisymm
    (ContinuousLinearMap.opENorm_le_bound _ fun f ↦
      (key f).trans_le (ContinuousLinearMap.le_opENorm _ _))
    (ContinuousLinearMap.opENorm_le_bound _ fun f ↦
      (key f).symm.trans_le (ContinuousLinearMap.le_opENorm _ _))

end RealCoordinates

variable {Ω ι κ 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {μ : Measure Ω} {ν : Measure 𝕜} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → Ω → 𝕜}
  {t : Finset ι}

variable (κ 𝕜 E p) in
/-- The coordinates on `κ → ℝ`, under the product of the laws of a random sign and regarded as
scalars in `𝕜`, are independent signs for which the projection is the Rademacher projection. -/
private theorem exists_signs :
    ∃ h : BiorthogonalAt (fun (k : κ) (z : κ → ℝ) ↦ (z k : 𝕜)) (fun k z ↦ (z k : 𝕜)) p
        (Measure.pi fun _ ↦ rademacherMeasure),
      iIndepFun (fun (k : (Finset.univ : Finset κ)) (z : κ → ℝ) ↦ (z k : 𝕜))
        (Measure.pi fun _ ↦ rademacherMeasure) ∧
      (∀ k : (Finset.univ : Finset κ), HasLaw (fun z : κ → ℝ ↦ (z k : 𝕜))
        (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) (Measure.pi fun _ ↦ rademacherMeasure)) ∧
      ∀ C : ℝ≥0∞, ‖h.truncation E Finset.univ‖ₑ ≤ C ↔ ∀ g : (κ → ZMod 2) → E,
        eLpNorm (rademacherProjection g) p (uniformOn Set.univ) ≤
          C * eLpNorm g p (uniformOn Set.univ) := by
  have hiid := isIndependentIdenticallyDistributed_eval_pi (ι := κ) rademacherMeasure
  have h := isUnitLaw_rademacherMeasure.biorthogonalAt_self (fun _ _ hij ↦ hiid.indepFun hij)
    hiid.hasLaw p
  have hiid' := (hiid.comp (RCLike.continuous_ofReal (K := 𝕜)).measurable).precomp
    (Subtype.val_injective (p := (· ∈ (Finset.univ : Finset κ))))
  refine ⟨h.ofReal 𝕜, hiid'.iIndepFun, hiid'.hasLaw, fun C ↦ ?_⟩
  rw [h.enorm_truncation_ofReal, h.enorm_truncation_univ_le_iff_rademacherProjection]

/-- **Projections onto signs in a real or complex space.** Let the coordinates `a i`, `i ∈ t`, be
independent real signs, regarded as scalars in `𝕜 = ℝ` or `ℂ`. A constant bounds the norm of the
`𝕜`-linear projection of `Lᵖ(μ; E)` onto their sums exactly if it bounds the first-order Rademacher
projection on `E`-valued functions on a cube of the same dimension, in the uniform `Lᵖ` norm. -/
theorem enorm_truncation_le_iff_rademacherProjection (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun (fun i : t ↦ a i) μ)
    (ha : ∀ i : t, HasLaw (a i) (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) μ) (e : κ ≃ t)
    {C : ℝ≥0∞} :
    ‖h.truncation E t‖ₑ ≤ C ↔ ∀ g : (κ → ZMod 2) → E,
      eLpNorm (rademacherProjection g) p (uniformOn Set.univ) ≤
        C * eLpNorm g p (uniformOn Set.univ) := by
  obtain ⟨h₀, hi₀, hr₀, hC⟩ := exists_signs κ 𝕜 E p
  rw [h.enorm_truncation_eq_of_card_eq hi ha h₀ hi₀ hr₀
    (by simpa using (Fintype.card_congr e).symm), hC]

/-- **The Rademacher projection bounds the projections for unit laws.** Let the coordinates `a i`,
`i ∈ t`, be independent with a common unit law over `𝕜 = ℝ` or `ℂ`, such as uniform phases over `ℂ`.
If `C` bounds the first-order Rademacher projection on `E`-valued functions on a cube of dimension
`|t|`, in the uniform `Lᵖ` norm, then the projection of `Lᵖ(μ; E)` onto the sums in the coordinates
`a i` has norm at most `π² / 4 * C`. -/
theorem enorm_truncation_le_of_forall_rademacherProjection_le (h : BiorthogonalAt a a p μ)
    (hi : iIndepFun (fun i : t ↦ a i) μ) (ha : ∀ i : t, HasLaw (a i) ν μ) (hν : ν.IsUnitLaw)
    (e : κ ≃ t) {C : ℝ≥0∞} (hC : ∀ g : (κ → ZMod 2) → E,
      eLpNorm (rademacherProjection g) p (uniformOn Set.univ) ≤
        C * eLpNorm g p (uniformOn Set.univ)) :
    ‖h.truncation E t‖ₑ ≤ ENNReal.ofReal (π ^ 2 / 4) * C := by
  obtain ⟨h₀, hi₀, hr₀, hC₀⟩ := exists_signs κ 𝕜 E p
  refine (h₀.enorm_truncation_isUnitLaw_le hi₀ hr₀ h hi ha hν
    (by simpa using Fintype.card_congr e)).trans ?_
  gcongr
  exact (hC₀ C).2 hC

end TauCeti.BiorthogonalAt
