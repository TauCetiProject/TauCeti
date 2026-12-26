/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.BoundedDenominatorSpan
public import TauCeti.NumberTheory.ModularForms.WeakForm.Scale
import TauCeti.NumberTheory.ModularForms.QExpansion.Scale

/-!
# Scaling bounded-denominator generators

In the degree-doubling argument of F. Calegari, V. Dimitrov and Y. Tang,
*The unbounded denominators conjecture*, Theorems 4.3.1–4.3.2, a generator at the old
level gives a new element at a prime multiple of the level by scaling its argument.
Membership at the new level works for any positive multiplier, even one dividing the
old level. This differs from simply increasing the period, which leaves the function
unchanged and multiplies exponents by the multiplier only once.
-/

public section

open UpperHalfPlane CongruenceSubgroup

namespace TauCeti.ModularForm

open TauCeti.UpperHalfPlane

/-- If `f` is a generator of `R₂N`, then `τ ↦ f (d τ)` is a generator at level `2 d N`.
The scaled subgroup has level dividing `2 d N` and the scaled expansion has bounded
denominators. -/
theorem IsBoundedDenominatorGenerator.scaleGL {N : ℕ+} {f : ℍ → ℂ}
    (hf : IsBoundedDenominatorGenerator N f) (d : ℕ+) :
    IsBoundedDenominatorGenerator ((d : ℕ) * N) fun τ ↦ f (TauCeti.scaleGL (d : ℕ) • τ) := by
  have hexp := laurentQExpansion_scaleGL (by positivity) hf.periodic
    hf.meromorphicAt_cuspFunction d
  obtain ⟨H, _, hH, hlevel, hweak, hden⟩ := isBoundedDenominatorGenerator_iff.mp hf
  refine isBoundedDenominatorGenerator_iff.mpr
    ⟨conjGL H (TauCeti.scaleGL (d : ℕ)), inferInstance, neg_one_mem_conjGL_iff.mpr hH,
      ?_, hweak.scaleGL (d : ℕ), ?_⟩
  · rw [mul_left_comm]
    exact (H.geometricLevel_conjGL_scaleGL_dvd _).trans (mul_dvd_mul_left _ hlevel)
  · rw [Nat.cast_mul, mul_left_comm, hexp]
    exact (LaurentSeries.hasBoundedDenominators_expand_iff _).mpr hden

end TauCeti.ModularForm
