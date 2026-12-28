/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Analytification
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Int
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Checks for the analytification of affine schemes

Concrete instances of `TauCeti.AffineAnalytification` from
`TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Analytification`:

* the analytification of `Spec ℤ` over `ℤ` is `M(ℤ)`, so each of its points lies on the
  archimedean branch or on a `p`-adic branch;
* the analytification of `Spec ℚ` over `ℚ`, with its usual absolute value, is a single point;
* for every prime `p` and every radius `r > 0`, the analytification of the affine line `𝔸¹_ℤ`
  contains a Gauss point over the `p`-adic absolute value, giving the coordinate the value `r`.
  Its kernel is zero, so it lies over the generic point of `𝔸¹_ℤ`, which is not a closed point:
  the analytification is not the set of closed points;
* over a nonarchimedean normed field `K`, the Gauss point `ζ(0, r)` is also `ζ(b, r)` whenever
  `‖b‖ ≤ r`, so centres of Gauss points are not unique; `ζ(0, 1)` gives the coordinate the value
  `1`, although the classical point `0` gives it the value `0`; and every point of `(𝔸¹_K / K)^an`
  with `y (T - a) ≤ r` lies below `ζ(a, r)`.
-/

public section

open Polynomial unitInterval

namespace TauCeti.AffineAnalytification.Examples

open Spectrum.Int

/-- Each point of the analytification of `Spec ℤ` over `ℤ` lies on the archimedean branch or on a
`p`-adic branch of `M(ℤ)`. -/
example (x : AffineAnalytification ℤ ℤ) :
    (∃ t, spectrumHomeomorph x = archimedean t) ∨
      ∃ (p : ℕ) (_ : Fact p.Prime) (c : I), spectrumHomeomorph x = padic p c :=
  exists_eq_archimedean_or_exists_eq_padic _

/-- The analytification of `Spec ℚ` over `ℚ` is a single point. -/
example : Subsingleton (AffineAnalytification ℚ ℚ) :=
  inferInstance

variable (p : ℕ) [Fact p.Prime]

/-- The Gauss point `ζ(0, r)` of centre `0` and radius `r` of `(𝔸¹_ℤ / ℤ)^an` over the `p`-adic
absolute value lies over it, gives the coordinate the value `r`, and has kernel zero; its image in
`𝔸¹_ℤ`, the generic point, is not a closed point. -/
example {r : ℝ} (hr : 0 < r) :
    toSpectrum (gaussPoint _ (isNonarchimedean_padic p (padicParam p)) 0 r hr) =
        padic p (padicParam p) ∧
      gaussPoint _ (isNonarchimedean_padic p (padicParam p)) 0 r hr X = r ∧
      (toPrimeSpectrum
        (gaussPoint _ (isNonarchimedean_padic p (padicParam p)) 0 r hr)).asIdeal = ⊥ ∧
      ¬(toPrimeSpectrum
        (gaussPoint _ (isNonarchimedean_padic p (padicParam p)) 0 r hr)).asIdeal.IsMaximal
    := by
  have hker : (toPrimeSpectrum
      (gaussPoint _ (isNonarchimedean_padic p (padicParam p)) 0 r hr)).asIdeal = ⊥ := by
    ext f
    simp only [mem_toPrimeSpectrum_gaussPoint_asIdeal, padic_padicParam_apply, Ideal.mem_bot,
      Rat.cast_eq_zero]
    refine ⟨fun h => ?_, fun h i => by simp [h]⟩
    ext i
    simpa using padicNorm.zero_of_padicNorm_eq_zero (h i)
  refine ⟨by simp, by simp [hr.le], hker, ?_⟩
  rw [hker, ← Ring.isField_iff_maximal_bot]
  exact Polynomial.not_isField ℤ

section NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Over a nonarchimedean normed field, the centre of a Gauss point is any point of its disc. -/
example {r : ℝ} (hr : 0 < r) {b : K} (hb : ‖b‖ ≤ r) :
    have hK : IsNonarchimedean (Spectrum.normPoint : Spectrum K) := by
      simpa using IsUltrametricDist.isNonarchimedean_norm
    gaussPoint Spectrum.normPoint hK 0 r hr = gaussPoint Spectrum.normPoint hK b r hr := by
  simpa using hb

/-- The unit Gauss point gives the coordinate the value `1`. -/
example :
    have hK : IsNonarchimedean (Spectrum.normPoint : Spectrum K) := by
      simpa using IsUltrametricDist.isNonarchimedean_norm
    gaussPoint Spectrum.normPoint hK 0 1 one_pos X = 1 := by
  simp

/-- Over a nonarchimedean normed field, every point of the analytic affine line in the closed
disc of centre `a` and radius `r` lies below the Gauss point `ζ(a, r)`. -/
example {r : ℝ} (hr : 0 < r) (a : K) (y : AffineAnalytification K K[X]) (hy : y (X - C a) ≤ r) :
    have hK : IsNonarchimedean (Spectrum.normPoint : Spectrum K) := by
      simpa using IsUltrametricDist.isNonarchimedean_norm
    y ≤ gaussPoint Spectrum.normPoint hK a r hr :=
  (le_gaussPoint_iff _ _ a hr le_top).2 hy

end NormedField

end TauCeti.AffineAnalytification.Examples
