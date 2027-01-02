/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import TauCeti.Probability.Kernel.Disintegration.Covariance

/-!
# The covariance identity of conditional mean embeddings

Let `k` and `l` be real positive-definite kernels on `X` and `Y` with canonical feature maps `Φ` and
`Ψ` into their Kolmogorov spaces, and let `ρ` be the joint law of `(x, y)`. The uncentred covariance
operators are `C_XX f = E[⟪f, Φ x⟫ Φ x]`, `C_XY g = E[⟪g, Ψ y⟫ Φ x]` and `C_YX h = E[⟪h, Φ x⟫ Ψ y]`;
they are written out as integrals here.

Assume that `Φ` and `Ψ` are square integrable under the respective marginals of `ρ` and that
`f` in the Kolmogorov space of `k` represents the conditional expectation of `g`, meaning that
`f x = E[g y | x]` for almost every `x`. Then `C_XX f = C_XY g`. For this identity alone,
Hölder-conjugate integrability exponents suffice.

For any solution `h` of `C_XX h = Φ x`, the conditional mean embedding `U = C_YX h` satisfies
`⟪g, U⟫ = f x`. If `C_XX` is injective, the solution is uniquely given by `h = C_XX⁻¹ (Φ x)`.
Choosing a solution for almost every `x` gives `⟪g, U x⟫ = E[g y | x]` almost everywhere,
even without injectivity.

The existence of `f` is a hypothesis on `g` and does not always hold: the conditional expectation of
an element of the Kolmogorov space of `l` need not lie in the Kolmogorov space of `k`.

## Main results

* `Matrix.PosSemidef.covariance_condExp_eq` gives `C_XX f = C_XY g` for a representing `f`
  and feature maps with Hölder-conjugate integrability exponents.
* `Matrix.PosSemidef.inner_integral_inner_smul_kolmogorovFeature_eq_apply` gives
  `⟪g, C_YX h⟫ = f x` for square integrable feature maps, a representing `f` and any solution
  of `C_XX h = Φ x`.
* `Matrix.PosSemidef.ae_inner_integral_inner_smul_kolmogorovFeature_eq_integral` gives
  `⟪g, C_YX (h x)⟫ = E[g y | x]` almost everywhere for square integrable feature maps,
  a representing `f` and a family satisfying `C_XX (h x) = Φ x` almost everywhere.

## References

* L. Song, J. Huang, A. Smola, K. Fukumizu, *Hilbert space embeddings of conditional
  distributions with applications to dynamical systems*, ICML 2009.
* K. Fukumizu, F. R. Bach, M. I. Jordan, *Dimensionality reduction for supervised learning with
  reproducing kernel Hilbert spaces*, J. Mach. Learn. Res. 5 (2004), 73–99.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Matrix.PosSemidef

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {k : X → X → ℝ} {l : Y → Y → ℝ}

variable {ρ : Measure (X × Y)} {κ : Kernel X Y} [ρ.IsCondKernel κ]

/-- **The covariance identity behind conditional mean embeddings.**
Let `Φ` and `Ψ` have Hölder-conjugate integrability exponents under the marginals of `ρ`.
For a finite measure this holds for continuous kernels bounded on the diagonal on second-countable
spaces with measurable open sets (`OpensMeasurableSpace X` and `OpensMeasurableSpace Y`).
If `f` in the Kolmogorov space of `k`
represents `x ↦ E[g y | x]`, then `C_XX f = C_XY g`, that is,
`E[⟪f, Φ x⟫ Φ x] = E[⟪g, Ψ y⟫ Φ x]`. -/
theorem covariance_condExp_eq (hk : Matrix.PosSemidef k) (hl : Matrix.PosSemidef l)
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hΦ : MemLp hk.kolmogorovFeature p ρ.fst) (hΨ : MemLp hl.kolmogorovFeature q ρ.snd)
    {g : hl.KolmogorovSpace} {f : hk.KolmogorovSpace}
    (hf : ∀ᵐ x ∂ρ.fst, ⟪f, hk.kolmogorovFeature x⟫_ℝ =
      ∫ y, ⟪g, hl.kolmogorovFeature y⟫_ℝ ∂κ x) :
    ∫ x, ⟪f, hk.kolmogorovFeature x⟫_ℝ • hk.kolmogorovFeature x ∂ρ.fst =
      ∫ z, ⟪g, hl.kolmogorovFeature z.2⟫_ℝ • hk.kolmogorovFeature z.1 ∂ρ :=
  ρ.integral_inner_smul_fst_eq_of_ae_eq_integral κ hΦ hΨ hf

/-- **The conditional mean embedding evaluates the representing function.** Let `Φ` and `Ψ` be
square integrable under the marginals of `ρ`, let `f` represent the conditional expectation of `g`,
and let `h` solve `C_XX h = Φ x`. Then `U = C_YX h = E[⟪h, Φ⟫ Ψ]` satisfies `⟪g, U⟫ = f x`. -/
theorem inner_integral_inner_smul_kolmogorovFeature_eq_apply (hk : Matrix.PosSemidef k)
    (hl : Matrix.PosSemidef l) (hΦ : MemLp hk.kolmogorovFeature 2 ρ.fst)
    (hΨ : MemLp hl.kolmogorovFeature 2 ρ.snd) {g : hl.KolmogorovSpace} {f h : hk.KolmogorovSpace}
    (hf : ∀ᵐ x ∂ρ.fst, f x = ∫ y, g y ∂κ x) {x : X}
    (hh : ∫ x', h x' • hk.kolmogorovFeature x' ∂ρ.fst = hk.kolmogorovFeature x) :
    ⟪g, ∫ z, h z.1 • hl.kolmogorovFeature z.2 ∂ρ⟫_ℝ = f x := by
  have hin (f' : hk.KolmogorovSpace) (x' : X) : ⟪f', hk.kolmogorovFeature x'⟫_ℝ = f' x' := by
    rw [real_inner_comm, inner_kolmogorovFeature_left]
  have hin' (y : Y) : ⟪g, hl.kolmogorovFeature y⟫_ℝ = g y := by
    rw [real_inner_comm, inner_kolmogorovFeature_left]
  have key := ρ.inner_integral_inner_smul_eq_of_ae_eq_integral κ hΦ hΨ (f := f) (g := g)
    (by simpa only [hin, hin'] using hf) h
  simpa only [hin, hh] using key

/-- **The conditional mean embedding gives conditional expectations.** Let `Φ` and `Ψ` be square
integrable under the marginals of `ρ`, let some `f` in the Kolmogorov space of `k` represent the
conditional expectation of `g`, and let `h x` solve `C_XX (h x) = Φ x` for almost every `x`. Then
`U x = C_YX (h x)` satisfies `⟪g, U x⟫ = E[g y | x]` for almost every `x`. -/
theorem ae_inner_integral_inner_smul_kolmogorovFeature_eq_integral (hk : Matrix.PosSemidef k)
    (hl : Matrix.PosSemidef l) (hΦ : MemLp hk.kolmogorovFeature 2 ρ.fst)
    (hΨ : MemLp hl.kolmogorovFeature 2 ρ.snd) {g : hl.KolmogorovSpace} {f : hk.KolmogorovSpace}
    (hf : ∀ᵐ x ∂ρ.fst, f x = ∫ y, g y ∂κ x) {h : X → hk.KolmogorovSpace}
    (hh : ∀ᵐ x ∂ρ.fst, ∫ x', h x x' • hk.kolmogorovFeature x' ∂ρ.fst = hk.kolmogorovFeature x) :
    ∀ᵐ x ∂ρ.fst, ⟪g, ∫ z, h x z.1 • hl.kolmogorovFeature z.2 ∂ρ⟫_ℝ = ∫ y, g y ∂κ x := by
  filter_upwards [hf, hh] with x hfx hhx
  rw [hk.inner_integral_inner_smul_kolmogorovFeature_eq_apply hl hΦ hΨ hf hhx, hfx]

end Matrix.PosSemidef
