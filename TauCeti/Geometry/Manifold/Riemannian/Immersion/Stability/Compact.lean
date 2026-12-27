/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Ambient
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Ambient stability of maps with image in a compact set

If the image of `f : M → N` lies in a compact set, some compactly supported test on `N` is `1`
along `f`. Its gradient along `f` vanishes, so stability forces `∫ |A|² + ∫ Ric(ν, ν) ≤ 0`, where
the first integral has values in `[0, ∞]`
(`CovariantDerivative.IsAmbientStable.energy_one_add_ricci_nonpos`).
A hypersurface in a compact set with `∫ |A|² + ∫ Ric(ν, ν) > 0`, for real integrals, is not stable
(`CovariantDerivative.not_isAmbientStable_of_integral_pos`). This applies to closed hypersurfaces,
and to all hypersurfaces of a compact manifold. No integrability is assumed: the real integral of a
function that is not integrable is `0`.

The tests here are restrictions of functions on the ambient manifold, so no normal field is chosen.
This is why the criterion applies to one-sided hypersurfaces, for which the constant function is not
the normal component of a variation.
-/

public section

open Bundle MeasureTheory TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  (cov : CovariantDerivative J V (TangentSpace J : N → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {f : M → N} {μ : Measure M} {K : Set N}

/-- If the image of `f` lies in a compact set, stability tested by a function equal to `1` on this
set gives `∫ |A|² + ∫ Ric(ν, ν) ≤ 0`. -/
theorem IsAmbientStable.energy_one_add_ricci_nonpos (h : IsAmbientStable (I := I) cov f μ)
    (hK : IsCompact K) (hf : ∀ x, f x ∈ K) :
    (ambientTestSecondFundamentalEnergy (I := I) cov f μ (fun _ ↦ 1) : EReal) +
      (↑(∫ x, cov.normalRicciTrace (I := I) f x ∂μ) : EReal) ≤ 0 := by
  obtain ⟨χ, hχ, h1⟩ := hK.exists_contMDiffMap_one_nhds_hasCompactSupport J
  have hχf (x : M) : χ (f x) = 1 := h1.self_of_nhdsSet _ (hf x)
  have h₁ := (isAmbientStable_iff_add_ricci cov).1 h χ hχ
  have hgrad : mgradient I (χ ∘ f) = 0 :=
    (congrArg (mgradient I) (funext hχf)).trans (mgradient_const 1)
  rw [ambientTestSecondFundamentalEnergy_def] at h₁ ⊢
  simpa [hχf, hgrad] using h₁

/-- **An instability criterion.** A hypersurface contained in a compact set, with
`∫ |A|² + ∫ Ric(ν, ν) > 0`, is not stable. -/
theorem not_isAmbientStable_of_integral_pos (hK : IsCompact K) (hf : ∀ x, f x ∈ K)
    (hpos : 0 < (∫ x, immersionSecondFundamentalFormNormSq (I := I) cov f x ∂μ) +
      ∫ x, cov.normalRicciTrace (I := I) f x ∂μ) :
    ¬ IsAmbientStable (I := I) cov f μ := by
  intro h
  have h₁ := h.energy_one_add_ricci_nonpos cov hK hf
  by_cases hA : Integrable (immersionSecondFundamentalFormNormSq (I := I) cov f) μ
  · rw [coe_ambientTestSecondFundamentalEnergy_eq_integral cov (by simpa using hA)] at h₁
    simp only [one_pow, mul_one] at h₁
    exact hpos.not_ge (by exact_mod_cast h₁)
  · -- Now `∫ |A|² = 0` as a real integral, and the energy is nonnegative.
    rw [integral_undef hA, zero_add] at hpos
    exact hpos.not_ge (EReal.coe_nonpos.1
      ((le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)).trans h₁))

end CovariantDerivative
