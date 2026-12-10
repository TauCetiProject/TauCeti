/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Analytification
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Int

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
  the analytification is not the set of closed points.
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

variable (p : ℕ) [hp : Fact p.Prime]

/-- The parameter `1 / p` of the `p`-adic branch, whose point is the `p`-adic absolute value. -/
noncomputable def invPrime : I :=
  ⟨(p : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg p),
    inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)⟩

/-- The point of the `p`-adic branch with value `1 / p` at `p` is the `p`-adic absolute value. -/
theorem padic_invPrime_apply (n : ℤ) : padic p (invPrime p) n = padicNorm p n := by
  rw [padic_apply_eq_padicNorm_rpow p one_pos (by simp [invPrime, Real.rpow_neg_one]),
    Real.rpow_one]

/-- The `p`-adic absolute value of `ℤ` is nonarchimedean. -/
theorem isNonarchimedean_padic_invPrime : IsNonarchimedean (padic p (invPrime p)) := by
  intro m n
  have h := padicNorm.nonarchimedean (p := p) (q := (m : ℚ)) (r := (n : ℚ))
  rw [← Int.cast_add] at h
  simp only [padic_invPrime_apply]
  exact_mod_cast h

/-- The Gauss point of radius `r` of `(𝔸¹_ℤ / ℤ)^an` over the `p`-adic absolute value lies over
it, gives the coordinate the value `r`, and has kernel zero; its image in `𝔸¹_ℤ`, the generic
point, is not a closed point. -/
example {r : ℝ} (hr : 0 < r) :
    toSpectrum (gaussPoint _ (isNonarchimedean_padic_invPrime p) r hr) = padic p (invPrime p) ∧
      gaussPoint _ (isNonarchimedean_padic_invPrime p) r hr X = r ∧
      (toPrimeSpectrum (gaussPoint _ (isNonarchimedean_padic_invPrime p) r hr)).asIdeal = ⊥ ∧
      ¬(toPrimeSpectrum (gaussPoint _ (isNonarchimedean_padic_invPrime p) r hr)).asIdeal.IsMaximal
    := by
  have hker : (toPrimeSpectrum (gaussPoint _ (isNonarchimedean_padic_invPrime p) r hr)).asIdeal =
      ⊥ := by
    ext f
    simp only [mem_toPrimeSpectrum_gaussPoint_asIdeal, padic_invPrime_apply, Ideal.mem_bot,
      Rat.cast_eq_zero]
    refine ⟨fun h => ?_, fun h i => by simp [h]⟩
    ext i
    simpa using padicNorm.zero_of_padicNorm_eq_zero (h i)
  refine ⟨by simp, by simp, hker, ?_⟩
  rw [hker, ← Ring.isField_iff_maximal_bot]
  exact Polynomial.not_isField ℤ

end TauCeti.AffineAnalytification.Examples
