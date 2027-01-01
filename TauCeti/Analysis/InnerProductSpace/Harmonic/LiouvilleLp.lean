/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.MeasureTheory.Function.Lp.BallAverage

/-!
# Uniqueness for the Poisson equation in Lebesgue spaces

Let `E` be a nontrivial finite-dimensional real inner product space and `F` a finite-dimensional
real normed space. A function in `Lᵖ(E, F)` and a function in `L^q(E, F)`, with `1 ≤ p, q < ∞`,
that have the same distributional Laplacian are equal almost everywhere
(`MeasureTheory.MemLp.ae_eq_of_integral_laplacian_smul_eq`). The case in which one of the
functions is `0` is Liouville's theorem in `Lᵖ`: a weakly harmonic function in `Lᵖ(E, F)`
vanishes almost everywhere (`TauCeti.WeaklyHarmonicOn.ae_eq_zero_of_memLp`). The two exponents need
not be equal, so the theorem also identifies the solutions that a singular integral operator
produces in different Lebesgue spaces.

By Weyl's lemma the difference is a harmonic function, so its value at each point is its average
over the unit ball about that point. The averages of an `Lᵖ` function over the unit balls tend to
zero at infinity, and a harmonic function that tends to zero at infinity vanishes.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.2.3.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric TopologicalSpace
open scoped Distributions ENNReal Topology

namespace MeasureTheory.MemLp

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℝ≥0∞} {f g : E → F}

/-- **Uniqueness for the Poisson equation in Lebesgue spaces.** Let `E` be nontrivial and let the
real normed space `F` be finite-dimensional. Functions `f ∈ Lᵖ(E, F)` and `g ∈ L^q(E, F)`,
`1 ≤ p, q < ∞`, with the same distributional Laplacian on the whole space agree almost everywhere.
For `g = 0` this is **Liouville's theorem** for weakly harmonic functions in `Lᵖ(E, F)`. -/
theorem ae_eq_of_integral_laplacian_smul_eq [Nontrivial E] [FiniteDimensional ℝ F]
    (hp₁ : 1 ≤ p) (hp : p ≠ ∞) (hq₁ : 1 ≤ q) (hq : q ≠ ∞) (hf : MemLp f p μ) (hg : MemLp g q μ)
    (h : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, Δ (φ : E → ℝ) x • f x ∂μ = ∫ x, Δ (φ : E → ℝ) x • g x ∂μ) : f =ᵐ[μ] g := by
  have hfl := hf.locallyIntegrable hp₁
  have hgl := hg.locallyIntegrable hq₁
  obtain ⟨w, hw, hae⟩ := (weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq
    (hfl.locallyIntegrableOn _) (hgl.locallyIntegrableOn _) h).exists_harmonicOnNhd_ae_eq
  rw [Opens.coe_top, Measure.restrict_univ] at hae
  -- The value of `w` at a point is the difference of the averages of `f` and `g` over the unit
  -- ball about it, which tends to zero at infinity.
  have hint {k : E → F} (hk : LocallyIntegrable k μ) (x : E) : IntegrableOn k (ball x 1) μ :=
    (hk.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set ball_subset_closedBall
  have hw_eq : w = fun x ↦ ballAverage μ 1 f x - ballAverage μ 1 g x := by
    funext x
    rw [← ballAverage_sub (hint hfl x) (hint hgl x), ballAverage_congr_ae hae, ballAverage_apply,
      (hw.mono (by simp)).setAverage_ball_eq one_pos]
  have hw0 : w = 0 := by
    refine (hw.mono (by simp)).eq_zero_of_tendsto_cocompact ?_
    rw [hw_eq, ← sub_zero (0 : F)]
    exact (tendsto_ballAverage_cocompact hf hp₁ hp 1).sub
      (tendsto_ballAverage_cocompact hg hq₁ hq 1)
  filter_upwards [hae] with x hx
  rw [← sub_eq_zero, ← Pi.sub_apply, hx, hw0, Pi.zero_apply]

end MeasureTheory.MemLp

namespace TauCeti

/-- **Liouville's theorem in `Lᵖ`**: a weakly harmonic function on the whole space with values in a
finite-dimensional real normed space that lies in `Lᵖ`, `1 ≤ p < ∞`, vanishes almost everywhere. -/
theorem WeaklyHarmonicOn.ae_eq_zero_of_memLp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {p : ℝ≥0∞} {f : E → F}
    (h : WeaklyHarmonicOn μ ⊤ f) (hp₁ : 1 ≤ p) (hp : p ≠ ∞) (hf : MemLp f p μ) : f =ᵐ[μ] 0 :=
  hf.ae_eq_of_integral_laplacian_smul_eq hp₁ hp hp₁ hp MemLp.zero fun φ => by
    simpa using h.integral_laplacian_smul_eq_zero φ

end TauCeti
