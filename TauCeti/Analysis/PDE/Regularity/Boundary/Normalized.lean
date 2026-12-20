/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.GeneralData
public import TauCeti.Analysis.PDE.Regularity.Boundary.ScalarDivergence
import TauCeti.Analysis.PDE.Regularity.Boundary.Divergence
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul

/-!
# De Giorgi's boundary estimates, normalized by `λ`

Let `a` be measurable and uniformly elliptic on an open set `Ω ⊆ ℝⁿ` with constants `λ ≤ Λ`, and
let `u ∈ H¹(Ω)` be a weak solution of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` in `Ω`, `u = G` on `∂Ω`.

De Giorgi's global Hölder estimates (Gilbarg–Trudinger, Theorem 8.29) make `u` Hölder continuous
up to the boundary when the complement of `Ω` has uniform positive density at its points, in
particular on a bounded Lipschitz domain. In the forms
`TauCeti.PDE.exists_holderWith_preciseRepresentative_indicator_of_measureReal_ball_diff`,
`TauCeti.PDE.exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_divergence`,
`TauCeti.PDE.exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_add_divergence`,
`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence` and
`Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence`, the exponent `α₀` and the
constant `C` are produced after the ellipticity constants `λ` and `Λ` are fixed, so they may depend
on both of them separately.

Dividing `a`, `f` and `F` by `λ > 0` does not change the weak solutions, and turns the ellipticity
constants into `1` and `Λ / λ`. So the estimates hold with `α₀` and `C` depending on `λ` and `Λ`
only through a bound `ratio` for `Λ / λ`, uniformly over all `λ > 0`, with the data `f` and `F`
entering divided by `λ`. The boundary values `G` are not divided by `λ`: they are part of the
solution, not of the equation, and their terms scale like `u`. This file proves these normalized
forms. In the `TauCeti.PDE` namespace:

* `exists_holderWith_preciseRepresentative_indicator_of_measureReal_ball_diff_of_le_mul`: zero
  boundary values and a scalar datum, on an open set of finite measure with uniform exterior
  density;
* `exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_divergence_of_le_mul`: Lipschitz
  boundary values and a divergence datum, under the same condition;
* `exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_add_divergence_of_le_mul`: all three
  kinds of data at once, on an open subset of a ball of `ℝⁿ⁺¹` with uniform exterior density.

On a bounded Lipschitz domain:

* `Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence_of_le_mul`: all three kinds
  of data;
* `Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence_of_le_mul`: the same in the
  norm of the Hölder space `C^{0,α}(Ω)`.

The same division normalizes the local estimates at a single boundary point `x₀` that the global
ones are built from (Gilbarg–Trudinger, Theorems 8.25 and 8.27). Suppose the complement of `Ω`
fills the proportion `θ` of the balls about `x₀`, and `u` is a subsolution with `u⁺ ∈ H¹₀(Ω)` and
`u ≤ M` on `Ω ∩ B(x₀, 2R)`. Then `u` is at most `(1 - δ) M` plus a term in the datum divided by `λ`
on `Ω ∩ B(x₀, R/2)`, so for the homogeneous equation the supremum is reduced by the factor `1 - δ`.
Iterating, if `u ≤ M` on `Ω ∩ B(x₀, R)` with `M ≥ 0`, then on `Ω ∩ B(x₀, ρ)`, `0 < ρ ≤ R`, `u` is
at most a multiple of `(ρ / R)^α` times the sum of `M` and such a datum term; for the homogeneous
equation this is decay like `(ρ / R)^α`. Here `δ`, `α₀` and the constants depend on the ellipticity
only through `ratio`. In the `TauCeti.PDE` namespace, with a scalar datum `f ∈ Lʳ`:

* `exists_ae_value_le_mul_add_of_measureReal_ball_diff_of_le_mul` and, for `f = 0`,
  `exists_ae_value_le_mul_of_measureReal_ball_diff_of_le_mul`: the reduction of the supremum;
* `exists_ae_value_le_pow_mul_of_measureReal_ball_diff_of_le_mul` and
  `exists_ae_abs_value_le_pow_mul_of_measureReal_ball_diff_of_le_mul`: geometric decay along the
  balls `B(x₀, R / 4ʲ)` for `f = 0`, for subsolutions and for solutions in `H¹₀(Ω)`;
* `exists_ae_value_le_mul_rpow_mul_add_of_measureReal_ball_diff_of_le_mul` and
  `exists_ae_abs_value_le_mul_rpow_mul_add_of_measureReal_ball_diff_of_le_mul`: power decay, for
  subsolutions and for solutions in `H¹₀(Ω)`.

With a divergence datum `F ∈ L^q`, tested only near `x₀`:

* `exists_ae_value_le_mul_add_of_measureReal_ball_diff_divergence_of_le_mul`: the reduction of the
  supremum;
* `exists_ae_value_le_pow_mul_add_of_measureReal_ball_diff_divergence_of_le_mul`: geometric decay;
* `exists_ae_value_le_mul_rpow_mul_add_of_measureReal_ball_diff_divergence_of_le_mul` and
  `exists_ae_abs_value_le_mul_rpow_mul_add_of_measureReal_ball_diff_divergence_of_le_mul`: power
  decay, for subsolutions and for solutions in `H¹₀(Ω)`.

Each of these is the theorem of `TauCeti.Analysis.PDE.Regularity.Boundary.Oscillation` or
`TauCeti.Analysis.PDE.Regularity.Boundary.Divergence` whose name has `mul_measureReal_le_` before
`measureReal_ball_diff` and no suffix `_of_le_mul`; the shorter hypothesis name keeps the longest
of the normalized names within the line length.

The interior De Giorgi estimate has the same normalized form; in the `TauCeti.PDE` namespace it is
`exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence_of_isUniformlyEllipticAE`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.25, 8.27 and 8.29.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- Dividing the coefficient field by `λ` turns the hypotheses on `a` with ellipticity constants
`λ ≤ Λ ≤ ratio · λ` into those on `λ⁻¹ a` with constants `1` and `ratio`, and divides the energy
form by `λ`. -/
private theorem normalized_coefficients {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam ratio : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega)) :
    UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (lam⁻¹ • a) 1 ratio ∧
      AEStronglyMeasurable (lam⁻¹ • a) (mu.restrict Omega) ∧
      ∀ u v : W1p mu Omega 2, energyFormH1 (lam⁻¹ • a) 0 0 u v = lam⁻¹ * energyFormH1 a 0 0 u v :=
  ⟨h.inv_smul_of_le_mul hratio, ha.const_smul lam⁻¹, fun u v => by
    simpa only [smul_zero] using energyFormH1_smul_coefficients a 0 0 lam⁻¹ u v⟩

/-! ### De Giorgi's decay at a boundary point

The local estimates of `TauCeti.Analysis.PDE.Regularity.Boundary.Oscillation` and
`TauCeti.Analysis.PDE.Regularity.Boundary.Divergence` at a point `x₀` near which the complement of
`Ω` has positive density, with their constants depending on the ellipticity only through `ratio`.
-/

/-- **Reduction of the supremum at the boundary, normalized by the ellipticity constant (De
Giorgi).** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the ellipticity ratio and a
proportion `θ > 0`. There is `δ ∈ (0, 1)`, depending only on `ratio`, `θ`, the dimension and the
normalization of the additive Haar measure `mu`, and for every exponent `r > 1` with `r > n/2`
there is `K > 0`, depending only on these quantities and `r`, such that the following holds. Let
`a` be measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, and let
`u ∈ H¹(Ω)` be a weak subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) ≤ f` with `u⁺ ∈ H¹₀(Ω)` and
`f ∈ Lʳ(Ω ∩ B(x₀, 2R))`. If `u ≤ M` almost everywhere on `Ω ∩ B(x₀, 2R)` and the complement of
`Ω` fills the proportion `θ` of `B(x₀, R)`, then almost everywhere on `Ω ∩ B(x₀, R/2)`

`u ≤ (1 - δ) M + K R^(2 - n/r) ‖f‖_{Lʳ(Ω ∩ B(x₀, 2R))} / λ`.

Compare `TauCeti.PDE.exists_ae_value_le_mul_add_of_mul_measureReal_le_measureReal_ball_diff`,
whose `δ` and `K` depend on `λ` and `Λ` separately. -/
theorem exists_ae_value_le_mul_add_of_measureReal_ball_diff_of_le_mul [Nonempty ι] (ratio : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {r : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r →
    ∃ K : ℝ, 0 < K ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (2 * R))) →
      W1p.posPart (by norm_num) u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      0 < R →
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (2 * R)),
        W1p.value u x ≤ M) →
      θ * mu.real (ball x₀ R) ≤ mu.real (ball x₀ R \ (Omega : Set (EuclideanSpace ℝ ι))) →
      ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (R / 2)),
        W1p.value u x ≤ (1 - δ) * M + K * R ^ (2 - (Fintype.card ι : ℝ) / r) *
          (eLpNorm f r (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩
            ball x₀ (2 * R)))).toReal / lam := by
  obtain ⟨δ, hδ0, hδ1, H⟩ :=
    exists_ae_value_le_mul_add_of_mul_measureReal_le_measureReal_ball_diff (mu := mu) (lam := 1)
      (Lam := ratio) hθ
  refine ⟨δ, hδ0, hδ1, fun {r} hr hrn => ?_⟩
  obtain ⟨K, hK, H⟩ := H hr hrn
  refine ⟨K, hK, fun {lam Lam Omega a f u x₀ R M} h hratio ha hf hb hu hR hle hθR => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  have key := H h' ha' (hf.const_smul lam⁻¹) hb (fun v hv => by
    rw [heq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hu v hv) (inv_nonneg.2 h.pos.le)) hR hle hθR
  -- The normalized datum `λ⁻¹ f` has norm `‖f‖ / λ`.
  rwa [toReal_eLpNorm_inv_smul h.pos, div_one, ← mul_div_assoc] at key

/-- **Reduction of the supremum at the boundary for the homogeneous equation, normalized by the
ellipticity constant (De Giorgi).** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the
ellipticity ratio and a proportion `θ > 0`. There is `δ ∈ (0, 1)`, depending only on `ratio`, `θ`,
the dimension and the normalization of the additive Haar measure `mu`, such that the following
holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, and
let `u ∈ H¹(Ω)` be a weak subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) ≤ 0` with `u⁺ ∈ H¹₀(Ω)`. If `u ≤ M`
almost everywhere on `Ω ∩ B(x₀, 2R)` and the complement of `Ω` fills the proportion `θ` of
`B(x₀, R)`, then `u ≤ (1 - δ) M` almost everywhere on `Ω ∩ B(x₀, R/2)`.

Compare `TauCeti.PDE.exists_ae_value_le_mul_of_mul_measureReal_le_measureReal_ball_diff`, whose
`δ` depends on `λ` and `Λ` separately. -/
theorem exists_ae_value_le_mul_of_measureReal_ball_diff_of_le_mul [Nonempty ι] (ratio : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      W1p.posPart (by norm_num) u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) →
      0 < R →
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (2 * R)),
        W1p.value u x ≤ M) →
      θ * mu.real (ball x₀ R) ≤ mu.real (ball x₀ R \ (Omega : Set (EuclideanSpace ℝ ι))) →
      ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (R / 2)),
        W1p.value u x ≤ (1 - δ) * M := by
  obtain ⟨δ, hδ0, hδ1, H⟩ :=
    exists_ae_value_le_mul_of_mul_measureReal_le_measureReal_ball_diff (mu := mu) (lam := 1)
      (Lam := ratio) hθ
  refine ⟨δ, hδ0, hδ1, fun {lam Lam Omega a u x₀ R M} h hratio ha hb hu hR hle hθR => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  exact H h' ha' hb (fun v hv => by
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h.pos.le) (hu v hv)) hR hle hθR

/-- **Geometric decay of the supremum at the boundary, normalized by the ellipticity constant (De
Giorgi).** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the ellipticity ratio and a
proportion `θ > 0`. There is `δ ∈ (0, 1)`, depending only on `ratio`, `θ`, the dimension and the
normalization of the additive Haar measure `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, and let `u ∈ H¹(Ω)`
be a weak subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) ≤ 0` with `u⁺ ∈ H¹₀(Ω)`. If `u ≤ M` almost everywhere on
`Ω ∩ B(x₀, R)` and the complement of `Ω` fills the proportion `θ` of every ball `B(x₀, r)`,
`0 < r ≤ R`, then for every `j`

`u ≤ (1 - δ)ʲ M` almost everywhere on `Ω ∩ B(x₀, R / 4ʲ)`.

Compare `TauCeti.PDE.exists_ae_value_le_pow_mul_of_mul_measureReal_le_measureReal_ball_diff`,
whose `δ` depends on `λ` and `Λ` separately. -/
theorem exists_ae_value_le_pow_mul_of_measureReal_ball_diff_of_le_mul [Nonempty ι] (ratio : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      W1p.posPart (by norm_num) u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤ 0) →
      0 < R →
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R), W1p.value u x ≤ M) →
      (∀ r, 0 < r → r ≤ R →
        θ * mu.real (ball x₀ r) ≤ mu.real (ball x₀ r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      ∀ j : ℕ, ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (R / 4 ^ j)),
        W1p.value u x ≤ (1 - δ) ^ j * M := by
  obtain ⟨δ, hδ0, hδ1, H⟩ :=
    exists_ae_value_le_pow_mul_of_mul_measureReal_le_measureReal_ball_diff (mu := mu) (lam := 1)
      (Lam := ratio) hθ
  refine ⟨δ, hδ0, hδ1, fun {lam Lam Omega a u x₀ R M} h hratio ha hb hu hR hle hext => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  exact H h' ha' hb (fun v hv => by
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h.pos.le) (hu v hv)) hR hle hext

/-- **Geometric decay of weak solutions at the boundary, normalized by the ellipticity constant (De
Giorgi).** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the ellipticity ratio and a
proportion `θ > 0`. There is `δ ∈ (0, 1)`, depending only on `ratio`, `θ`, the dimension and the
normalization of the additive Haar measure `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, and let
`u ∈ H¹₀(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = 0`. If `|u| ≤ M` almost everywhere on
`Ω ∩ B(x₀, R)` and the complement of `Ω` fills the proportion `θ` of every ball `B(x₀, r)`,
`0 < r ≤ R`, then for every `j`

`|u| ≤ (1 - δ)ʲ M` almost everywhere on `Ω ∩ B(x₀, R / 4ʲ)`.

Compare `TauCeti.PDE.exists_ae_abs_value_le_pow_mul_of_mul_measureReal_le_measureReal_ball_diff`,
whose `δ` depends on `λ` and `Λ` separately. -/
theorem exists_ae_abs_value_le_pow_mul_of_measureReal_ball_diff_of_le_mul [Nonempty ι] (ratio : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
      0 < R →
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R),
        |W1p.value u x| ≤ M) →
      (∀ r, 0 < r → r ≤ R →
        θ * mu.real (ball x₀ r) ≤ mu.real (ball x₀ r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      ∀ j : ℕ, ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (R / 4 ^ j)),
        |W1p.value u x| ≤ (1 - δ) ^ j * M := by
  obtain ⟨δ, hδ0, hδ1, H⟩ :=
    exists_ae_abs_value_le_pow_mul_of_mul_measureReal_le_measureReal_ball_diff (mu := mu)
      (lam := 1) (Lam := ratio) hθ
  refine ⟨δ, hδ0, hδ1, fun {lam Lam Omega a u x₀ R M} h hratio ha hu0 hu hR hle hext => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  exact H h' ha' hu0 (fun v => by rw [heq, hu v, mul_zero]) hR hle hext

/-- **Hölder decay at the boundary, with a right-hand side, normalized by the ellipticity constant
(De Giorgi).** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the ellipticity ratio and a
proportion `θ > 0`. There is an exponent `α₀ > 0`, depending only on `ratio`, `θ`, the dimension
and the normalization of the additive Haar measure `mu`, with the following property. Let `r > 1`
with `r > n/2`, and let `0 < α < α₀` with `α < 2 - n/r`. There is `C > 0`, depending only on these
quantities, such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω`
with constants `λ ≤ Λ ≤ ratio · λ`, and let `u ∈ H¹(Ω)` be a weak subsolution of
`-∂ᵢ(aⁱʲ ∂ⱼu) ≤ f` with `u⁺ ∈ H¹₀(Ω)` and `f ∈ Lʳ(Ω ∩ B(x₀, R))`. If `u ≤ M` almost everywhere on
`Ω ∩ B(x₀, R)`, with `M ≥ 0`, and the complement of `Ω` fills the proportion `θ` of every ball
`B(x₀, s)`, `0 < s ≤ R`, then for `0 < ρ ≤ R`

`u ≤ C (ρ / R)^α (M + R^(2 - n/r) ‖f‖_{Lʳ(Ω ∩ B(x₀, R))} / λ)` almost everywhere on
`Ω ∩ B(x₀, ρ)`.

Compare
`TauCeti.PDE.exists_ae_value_le_mul_rpow_mul_add_of_mul_measureReal_le_measureReal_ball_diff`,
whose `α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_value_le_mul_rpow_mul_add_of_measureReal_ball_diff_of_le_mul [Nonempty ι]
    (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → ∀ {α : ℝ}, 0 < α →
    α < α₀ → α < 2 - (Fintype.card ι : ℝ) / r →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R M ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R)) →
      W1p.posPart (by norm_num) u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      0 < ρ → ρ ≤ R → 0 ≤ M →
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R), W1p.value u x ≤ M) →
      (∀ s, 0 < s → s ≤ R →
        θ * mu.real (ball x₀ s) ≤ mu.real (ball x₀ s \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ ρ),
        W1p.value u x ≤ C * (ρ / R) ^ α * (M + R ^ (2 - (Fintype.card ι : ℝ) / r) *
          (eLpNorm f r (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩
            ball x₀ R))).toReal / lam) := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_ae_value_le_mul_rpow_mul_add_of_mul_measureReal_le_measureReal_ball_diff (mu := mu)
      (lam := 1) (Lam := ratio) hθ
  refine ⟨α₀, hα₀, fun {r} hr hrn {α} hα hαα₀ hαr => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hα hαα₀ hαr
  refine ⟨C, hC, fun {lam Lam Omega a f u x₀ R M ρ} h hratio ha hf hb hu hρ hρR hM hle hext =>
    ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  have key := H h' ha' (hf.const_smul lam⁻¹) hb (fun v hv => by
    rw [heq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hu v hv) (inv_nonneg.2 h.pos.le)) hρ hρR hM hle hext
  -- The normalized datum `λ⁻¹ f` has norm `‖f‖ / λ`.
  rwa [toReal_eLpNorm_inv_smul h.pos, div_one, ← mul_div_assoc] at key

/-- **Hölder decay of weak solutions at the boundary, with a right-hand side, normalized by the
ellipticity constant (De Giorgi).** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the
ellipticity ratio and a proportion `θ > 0`. There is an exponent `α₀ > 0`, depending only on
`ratio`, `θ`, the dimension and the normalization of the additive Haar measure `mu`, with the
following property. Let `r > 1` with `r > n/2`, and let `0 < α < α₀` with `α < 2 - n/r`. There is
`C > 0`, depending only on these quantities, such that the following holds. Let `a` be measurable
and uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, and let `u ∈ H¹₀(Ω)` be a weak
solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` with `f ∈ Lʳ(Ω ∩ B(x₀, R))`. If `|u| ≤ M` almost everywhere on
`Ω ∩ B(x₀, R)` and the complement of `Ω` fills the proportion `θ` of every ball `B(x₀, s)`,
`0 < s ≤ R`, then for `0 < ρ ≤ R`

`|u| ≤ C (ρ / R)^α (M + R^(2 - n/r) ‖f‖_{Lʳ(Ω ∩ B(x₀, R))} / λ)` almost everywhere on
`Ω ∩ B(x₀, ρ)`.

Compare
`TauCeti.PDE.exists_ae_abs_value_le_mul_rpow_mul_add_of_mul_measureReal_le_measureReal_ball_diff`,
whose `α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_abs_value_le_mul_rpow_mul_add_of_measureReal_ball_diff_of_le_mul [Nonempty ι]
    (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → ∀ {α : ℝ}, 0 < α →
    α < α₀ → α < 2 - (Fintype.card ι : ℝ) / r →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R M ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R)) →
      u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      0 < ρ → ρ ≤ R →
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R),
        |W1p.value u x| ≤ M) →
      (∀ s, 0 < s → s ≤ R →
        θ * mu.real (ball x₀ s) ≤ mu.real (ball x₀ s \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ ρ),
        |W1p.value u x| ≤ C * (ρ / R) ^ α * (M + R ^ (2 - (Fintype.card ι : ℝ) / r) *
          (eLpNorm f r (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩
            ball x₀ R))).toReal / lam) := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_ae_abs_value_le_mul_rpow_mul_add_of_mul_measureReal_le_measureReal_ball_diff (mu := mu)
      (lam := 1) (Lam := ratio) hθ
  refine ⟨α₀, hα₀, fun {r} hr hrn {α} hα hαα₀ hαr => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hα hαα₀ hαr
  refine ⟨C, hC, fun {lam Lam Omega a f u x₀ R M ρ} h hratio ha hf hu0 hu hρ hρR hle hext => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  have key := H h' ha' (hf.const_smul lam⁻¹) hu0 (fun v => by
    rw [heq, hu v]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]) hρ hρR hle hext
  -- The normalized datum `λ⁻¹ f` has norm `‖f‖ / λ`.
  rwa [toReal_eLpNorm_inv_smul h.pos, div_one, ← mul_div_assoc] at key

/-- **Reduction of the supremum at the boundary with a divergence datum, normalized by the
ellipticity constant (De Giorgi).** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the
ellipticity ratio and a proportion `θ > 0`. There is `δ ∈ (0, 1)`, depending only on `ratio`, `θ`,
the dimension and the normalization of the additive Haar measure `mu`, and for every exponent
`q > 2` with `q > n` there is `K > 0`, depending only on these quantities and `q`, such that the
following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, and let `u ∈ H¹(Ω)` be a weak subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) ≤ ∂ᵢFⁱ` in
`Ω ∩ B(x₀, 2R)`, tested against the nonnegative `v ∈ H¹₀(Ω)` vanishing off `B(x₀, 2R)`, with
`u⁺ ∈ H¹₀(Ω)` and `F ∈ L^q(Ω ∩ B(x₀, 2R); ℝⁿ)`. If `u ≤ M` almost everywhere on
`Ω ∩ B(x₀, 2R)` and the complement of `Ω` fills the proportion `θ` of `B(x₀, R)`, then almost
everywhere on `Ω ∩ B(x₀, R/2)`

`u ≤ (1 - δ) M + K R^(1 - n/q) ‖F‖_{L^q(Ω ∩ B(x₀, 2R))} / λ`.

Compare
`TauCeti.PDE.exists_ae_value_le_mul_add_of_mul_measureReal_le_measureReal_ball_diff_divergence`,
whose `δ` and `K` depend on `λ` and `Λ` separately. -/
theorem exists_ae_value_le_mul_add_of_measureReal_ball_diff_divergence_of_le_mul [Nonempty ι]
    (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {q : ℝ≥0}, 2 < (q : ℝ) → (Fintype.card ι : ℝ) < q →
    ∃ K : ℝ, 0 < K ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (2 * R))) →
      W1p.posPart (by norm_num) u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        (∀ᵐ x ∂mu.restrict Omega, x ∉ ball x₀ (2 * R) → W1p.value (v : W1p mu Omega 2) x = 0) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R →
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (2 * R)),
        W1p.value u x ≤ M) →
      θ * mu.real (ball x₀ R) ≤ mu.real (ball x₀ R \ (Omega : Set (EuclideanSpace ℝ ι))) →
      ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (R / 2)),
        W1p.value u x ≤ (1 - δ) * M + K * R ^ (1 - (Fintype.card ι : ℝ) / q) *
          (eLpNorm F q (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩
            ball x₀ (2 * R)))).toReal / lam := by
  obtain ⟨δ, hδ0, hδ1, H⟩ :=
    exists_ae_value_le_mul_add_of_mul_measureReal_le_measureReal_ball_diff_divergence
      (mu := mu) (lam := 1) (Lam := ratio) hθ
  refine ⟨δ, hδ0, hδ1, fun {q} hq hqn => ?_⟩
  obtain ⟨K, hK, H⟩ := H hq hqn
  refine ⟨K, hK, fun {lam Lam Omega a F u x₀ R M} h hratio ha hF hb hu hR hle hθR => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  have key := H h' ha' (hF.const_smul lam⁻¹) hb (fun v hv hvR => by
    rw [heq]
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul]
    simpa only [mul_neg] using
      mul_le_mul_of_nonneg_left (hu v hv hvR) (inv_nonneg.2 h.pos.le)) hR hle hθR
  -- The normalized datum `λ⁻¹ F` has norm `‖F‖ / λ`.
  rwa [toReal_eLpNorm_inv_smul h.pos, div_one, ← mul_div_assoc] at key

/-- **Geometric decay of the supremum at the boundary with a divergence datum, normalized by the
ellipticity constant (De Giorgi).** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the
ellipticity ratio and a proportion `θ > 0`. There is `δ ∈ (0, 1)`, depending only on `ratio`, `θ`,
the dimension and the normalization of `mu`, with the following property. Let `q > 2` with `q > n`,
and let `τ > max (1 - δ) 4^(-(1 - n/q))`. There is `C > 0`, depending only on these quantities,
such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, and let `u ∈ H¹(Ω)` be a weak subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) ≤ ∂ᵢFⁱ` in
`Ω ∩ B(x₀, R)`, tested against the nonnegative `v ∈ H¹₀(Ω)` vanishing off `B(x₀, R)`, with
`u⁺ ∈ H¹₀(Ω)` and `F ∈ L^q(Ω ∩ B(x₀, R); ℝⁿ)`. If `u ≤ M` almost everywhere on
`Ω ∩ B(x₀, R)`, `M ≥ 0`, and the complement of `Ω` fills the proportion `θ` of every ball
`B(x₀, r)`, `0 < r ≤ R`, then for every `j`, almost everywhere on `Ω ∩ B(x₀, R / 4ʲ)`,

`u ≤ τʲ (M + C R^(1 - n/q) ‖F‖_{L^q(Ω ∩ B(x₀, R))} / λ)`.

Compare
`TauCeti.PDE.exists_ae_value_le_pow_mul_add_of_mul_measureReal_le_measureReal_ball_diff_divergence`,
whose `δ` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_value_le_pow_mul_add_of_measureReal_ball_diff_divergence_of_le_mul [Nonempty ι]
    (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {q : ℝ≥0}, 2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {τ : ℝ},
    1 - δ < τ → (4 : ℝ) ^ (-(1 - (Fintype.card ι : ℝ) / q)) < τ →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R)) →
      W1p.posPart (by norm_num) u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        (∀ᵐ x ∂mu.restrict Omega, x ∉ ball x₀ R → W1p.value (v : W1p mu Omega 2) x = 0) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → 0 ≤ M →
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R), W1p.value u x ≤ M) →
      (∀ r, 0 < r → r ≤ R →
        θ * mu.real (ball x₀ r) ≤ mu.real (ball x₀ r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      ∀ j : ℕ, ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ (R / 4 ^ j)),
        W1p.value u x ≤ τ ^ j * (M + C * R ^ (1 - (Fintype.card ι : ℝ) / q) *
          (eLpNorm F q (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩
            ball x₀ R))).toReal / lam) := by
  obtain ⟨δ, hδ0, hδ1, H⟩ :=
    exists_ae_value_le_pow_mul_add_of_mul_measureReal_le_measureReal_ball_diff_divergence
      (mu := mu) (lam := 1) (Lam := ratio) hθ
  refine ⟨δ, hδ0, hδ1, fun {q} hq hqn {τ} hτδ hτγ => ?_⟩
  obtain ⟨C, hC, H⟩ := H hq hqn hτδ hτγ
  refine ⟨C, hC, fun {lam Lam Omega a F u x₀ R M} h hratio ha hF hb hu hR hM hle hext j => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  have key := H h' ha' (hF.const_smul lam⁻¹) hb (fun v hv hvR => by
    rw [heq]
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul]
    simpa only [mul_neg] using
      mul_le_mul_of_nonneg_left (hu v hv hvR) (inv_nonneg.2 h.pos.le)) hR hM hle hext j
  -- The normalized datum `λ⁻¹ F` has norm `‖F‖ / λ`.
  rwa [toReal_eLpNorm_inv_smul h.pos, div_one, ← mul_div_assoc] at key

/-- **Power decay at the boundary with a divergence datum, normalized by the ellipticity constant
(De Giorgi).** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the ellipticity ratio and a
proportion `θ > 0`. There is an exponent `α₀ > 0`, depending only on `ratio`, `θ`, the dimension
and the normalization of `mu`, with the following property. Let `q > 2` with `q > n`, and let
`0 < α < α₀` with `α < 1 - n/q`. There is `C > 0`, depending only on these quantities, such that
the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, and let `u ∈ H¹(Ω)` be a weak subsolution of `-∂ᵢ(aⁱʲ ∂ⱼu) ≤ ∂ᵢFⁱ` in
`Ω ∩ B(x₀, R)`, tested against the nonnegative `v ∈ H¹₀(Ω)` vanishing off `B(x₀, R)`, with
`u⁺ ∈ H¹₀(Ω)` and `F ∈ L^q(Ω ∩ B(x₀, R); ℝⁿ)`. If `u ≤ M` almost everywhere on
`Ω ∩ B(x₀, R)`, `M ≥ 0`, and the complement of `Ω` fills the proportion `θ` of every ball
`B(x₀, r)`, `0 < r ≤ R`, then for `0 < ρ ≤ R`, almost everywhere on `Ω ∩ B(x₀, ρ)`,

`u ≤ C (ρ / R)^α (M + R^(1 - n/q) ‖F‖_{L^q(Ω ∩ B(x₀, R))} / λ)`.

Compare
`exists_ae_value_le_mul_rpow_mul_add_of_mul_measureReal_le_measureReal_ball_diff_divergence`,
whose `α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_value_le_mul_rpow_mul_add_of_measureReal_ball_diff_divergence_of_le_mul
    [Nonempty ι] (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {q : ℝ≥0}, 2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {α : ℝ}, 0 < α →
    α < α₀ → α < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R M ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R)) →
      W1p.posPart (by norm_num) u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        (∀ᵐ x ∂mu.restrict Omega, x ∉ ball x₀ R → W1p.value (v : W1p mu Omega 2) x = 0) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) ≤
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → 0 ≤ M →
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R), W1p.value u x ≤ M) →
      (∀ r, 0 < r → r ≤ R →
        θ * mu.real (ball x₀ r) ≤ mu.real (ball x₀ r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < ρ → ρ ≤ R →
      ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ ρ),
        W1p.value u x ≤ C * (ρ / R) ^ α * (M + R ^ (1 - (Fintype.card ι : ℝ) / q) *
          (eLpNorm F q (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩
            ball x₀ R))).toReal / lam) := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_ae_value_le_mul_rpow_mul_add_of_mul_measureReal_le_measureReal_ball_diff_divergence
      (mu := mu) (lam := 1) (Lam := ratio) hθ
  refine ⟨α₀, hα₀, fun {q} hq hqn {α} hα hαα₀ hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hq hqn hα hαα₀ hαq
  refine ⟨C, hC, fun {lam Lam Omega a F u x₀ R M ρ} h hratio ha hF hb hu hR hM hle hext hρ hρR =>
    ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  have key := H h' ha' (hF.const_smul lam⁻¹) hb (fun v hv hvR => by
    rw [heq]
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul]
    simpa only [mul_neg] using
      mul_le_mul_of_nonneg_left (hu v hv hvR) (inv_nonneg.2 h.pos.le)) hR hM hle hext hρ hρR
  -- The normalized datum `λ⁻¹ F` has norm `‖F‖ / λ`.
  rwa [toReal_eLpNorm_inv_smul h.pos, div_one, ← mul_div_assoc] at key

/-- **Power decay of weak solutions at the boundary with a divergence datum, normalized by the
ellipticity constant (De Giorgi).** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the
ellipticity ratio and a proportion `θ > 0`. There is an exponent `α₀ > 0`, depending only on
`ratio`, `θ`, the dimension and the normalization of `mu`, with the following property. Let
`q > 2` with `q > n`, and let `0 < α < α₀` with `α < 1 - n/q`. There is `C > 0`, depending only on
these quantities, such that the following holds. Let `a` be measurable and uniformly elliptic on
`Ω` with constants `λ ≤ Λ ≤ ratio · λ`, and let `u ∈ H¹₀(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω ∩ B(x₀, R)`, that is `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every
`v ∈ H¹₀(Ω)` vanishing off `B(x₀, R)`, with `F ∈ L^q(Ω ∩ B(x₀, R); ℝⁿ)`. If `|u| ≤ M` almost
everywhere on `Ω ∩ B(x₀, R)` and the complement of `Ω` fills the proportion `θ` of every ball
`B(x₀, r)`, `0 < r ≤ R`, then for `0 < ρ ≤ R`, almost everywhere on `Ω ∩ B(x₀, ρ)`,

`|u| ≤ C (ρ / R)^α (M + R^(1 - n/q) ‖F‖_{L^q(Ω ∩ B(x₀, R))} / λ)`.

Compare
`exists_ae_abs_value_le_mul_rpow_mul_add_of_mul_measureReal_le_measureReal_ball_diff_divergence`,
whose `α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_abs_value_le_mul_rpow_mul_add_of_measureReal_ball_diff_divergence_of_le_mul
    [Nonempty ι] (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {q : ℝ≥0}, 2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {α : ℝ}, 0 < α →
    α < α₀ → α < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R M ρ : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R)) →
      u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, x ∉ ball x₀ R → W1p.value (v : W1p mu Omega 2) x = 0) →
          energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R →
      (∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ R),
        |W1p.value u x| ≤ M) →
      (∀ r, 0 < r → r ≤ R →
        θ * mu.real (ball x₀ r) ≤ mu.real (ball x₀ r \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      0 < ρ → ρ ≤ R →
      ∀ᵐ x ∂mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩ ball x₀ ρ),
        |W1p.value u x| ≤ C * (ρ / R) ^ α * (M + R ^ (1 - (Fintype.card ι : ℝ) / q) *
          (eLpNorm F q (mu.restrict ((Omega : Set (EuclideanSpace ℝ ι)) ∩
            ball x₀ R))).toReal / lam) := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_ae_abs_value_le_mul_rpow_mul_add_of_mul_measureReal_le_measureReal_ball_diff_divergence
      (mu := mu) (lam := 1) (Lam := ratio) hθ
  refine ⟨α₀, hα₀, fun {q} hq hqn {α} hα hαα₀ hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hq hqn hα hαα₀ hαq
  refine ⟨C, hC, fun {lam Lam Omega a F u x₀ R M ρ} h hratio ha hF hu0 hu hR hle hext hρ hρR =>
    ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  have key := H h' ha' (hF.const_smul lam⁻¹) hu0 (fun v hvR => by
    rw [heq, hu v hvR]
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul, mul_neg]) hR hle hext hρ
    hρR
  -- The normalized datum `λ⁻¹ F` has norm `‖F‖ / λ`.
  rwa [toReal_eLpNorm_inv_smul h.pos, div_one, ← mul_div_assoc] at key

/-! ### The global Hölder estimates -/

/-- **The global Hölder estimate for the Dirichlet problem under an exterior density condition,
normalized by the ellipticity constant.** Let `n ≥ 1` be the dimension, fix a bound `ratio` for the
ellipticity ratio and a proportion `θ > 0`. There is an exponent `α₀ > 0`, depending only on
`ratio`, `θ`, `n` and the normalization of the additive Haar measure `mu`, with the following
property. Let `r > 1` with `r > n/2`, and let `0 < α < α₀` with `α < 2 - n/r`. There is `C > 0`,
depending only on these quantities, such that the following holds. Let `Ω` be open with finite
measure, let `a` be measurable and uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`,
let `f ∈ Lʳ(Ω)`, and let `u ∈ H¹₀(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f`, that is
`a(u, v) = ∫_Ω f v` for every `v ∈ H¹₀(Ω)`. Suppose that the complement of `Ω` fills the proportion
`θ` of every ball `B(z, s)` with `z ∉ Ω` and `0 < s ≤ R`. Then the precise representative of the
extension of `u` by zero is Hölder continuous on the whole space with exponent `α` and constant

`C R^(-α) (|Ω|^(2/n - 1/r) + R^(2 - n/r)) ‖f‖_{Lʳ(Ω)} / λ`.

Compare `TauCeti.PDE.exists_holderWith_preciseRepresentative_indicator_of_measureReal_ball_diff`,
whose `α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_holderWith_preciseRepresentative_indicator_of_measureReal_ball_diff_of_le_mul
    [Nonempty ι] (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → ∀ {α : ℝ≥0}, 0 < α →
    (α : ℝ) < α₀ → (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {u : W1p mu Omega 2} {R : ℝ},
      mu (Omega : Set (EuclideanSpace ℝ ι)) ≠ ∞ →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      0 < R →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ s, 0 < s → s ≤ R →
        θ * mu.real (ball z s) ≤ mu.real (ball z s \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      HolderWith (C * R ^ (-(α : ℝ)) *
          (mu.real (Omega : Set (EuclideanSpace ℝ ι)) ^
              (2 / (Fintype.card ι : ℝ) - (r : ℝ)⁻¹) + R ^ (2 - (Fintype.card ι : ℝ) / r)) *
            (eLpNorm f r (mu.restrict Omega)).toReal / lam).toNNReal α
        (preciseRepresentative mu
          ((Omega : Set (EuclideanSpace ℝ ι)).indicator (W1p.value u))) := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_holderWith_preciseRepresentative_indicator_of_measureReal_ball_diff (mu := mu)
      (lam := 1) (Lam := ratio) hθ
  refine ⟨α₀, hα₀, fun {r} hr hrn {α} hα hαα₀ hαr => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hα hαα₀ hαr
  refine ⟨C, hC, fun {lam Lam Omega a f u R} hfin h hratio ha hf hu0 hu hR hext => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  have key := H hfin h' ha' (hf.const_smul lam⁻¹) hu0 (fun v => by
    rw [heq, hu v]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]) hR hext
  -- The normalized datum `λ⁻¹ f` has norm `‖f‖ / λ`.
  rwa [toReal_eLpNorm_inv_smul h.pos, div_one, ← mul_div_assoc] at key

/-- **The global Hölder estimate for the Dirichlet problem with Lipschitz boundary values and a
divergence datum, under an exterior density condition, normalized by the ellipticity constant.**
Let `n ≥ 1` be the dimension, fix a bound `ratio` for the ellipticity ratio and a proportion
`θ > 0`. There is an exponent `α₀ > 0`, depending only on `ratio`, `θ`, `n` and the normalization
of the additive Haar measure `mu`, with the following property. Let `q > 2` with `q > n`, and let
`0 < α < α₀` with `α < 1 - n/q`. There is `C > 0`, depending only on these quantities, such that
the following holds. Let `Ω` be open with finite measure, let `a` be measurable and uniformly
elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, let `F ∈ L^q(Ω; ℝⁿ)`, and let `G` be bounded by
`K₀` and `K₁`-Lipschitz on `Ω`. Let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` with
boundary values `G`: `a(u, v) = -∫_Ω F · ∇v` for every `v ∈ H¹₀(Ω)`, and `u - g ∈ H¹₀(Ω)` for some
`g ∈ H¹(Ω)` whose value is `G` almost everywhere on `Ω`. Suppose that the complement of `Ω` fills
the proportion `θ` of every ball `B(z, s)` with `z ∉ Ω` and `0 < s ≤ R`. Then `u` agrees almost
everywhere on `Ω` with a function that is `α`-Hölder on `Ω` with constant

`C R^(-α) ((|Ω|^(1/n - 1/q) + R^(1 - n/q)) (‖F‖_{L^q(Ω)} / λ + ratio K₁ |Ω|^(1/q)) + R K₁ + K₀)`.

Compare `TauCeti.PDE.exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_divergence`, whose
`α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_divergence_of_le_mul
    [Nonempty ι] (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {q : ℝ≥0}, 2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α →
    (α : ℝ) < α₀ → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0} {R : ℝ},
      mu (Omega : Set (EuclideanSpace ℝ ι)) ≠ ∞ →
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
      0 < R →
      (∀ z ∉ (Omega : Set (EuclideanSpace ℝ ι)), ∀ s, 0 < s → s ≤ R →
        θ * mu.real (ball z s) ≤ mu.real (ball z s \ (Omega : Set (EuclideanSpace ℝ ι)))) →
      ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          ((mu.real (Omega : Set (EuclideanSpace ℝ ι)) ^
                ((Fintype.card ι : ℝ)⁻¹ - (q : ℝ)⁻¹) + R ^ (1 - (Fintype.card ι : ℝ) / q)) *
              ((eLpNorm F q (mu.restrict Omega)).toReal / lam +
                ratio * K₁ * mu.real (Omega : Set (EuclideanSpace ℝ ι)) ^ (q : ℝ)⁻¹) +
            R * K₁ + K₀)).toNNReal α v Omega := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_divergence (mu := mu) (lam := 1)
      (Lam := ratio) hθ
  refine ⟨α₀, hα₀, fun {q} hq hqn {α} hα hαα₀ hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hq hqn hα hαα₀ hαq
  refine ⟨C, hC, fun {lam Lam Omega a F u g G K₀ K₁ R} hfin h hratio ha hF hug hu hgG hG hG0 hR
    hext => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  obtain ⟨v, huv, key⟩ := H hfin h' ha' (hF.const_smul lam⁻¹) hug (fun v => by
    rw [heq, hu v]
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul, mul_neg])
    hgG hG hG0 hR hext
  refine ⟨v, huv, ?_⟩
  -- The normalized datum `λ⁻¹ F` has norm `‖F‖ / λ`.
  simp only [toReal_eLpNorm_inv_smul h.pos, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))

/-- **The global Hölder estimate for the Dirichlet problem with a scalar datum, a divergence
datum and Lipschitz boundary values, under an exterior density condition, normalized by the
ellipticity constant.** Fix a bound `ratio` for the ellipticity ratio and a proportion `θ > 0`.
There is an exponent `α₀ > 0`, depending only on `ratio`, `θ` and `n`, with the following property.
Let `R > 0` and `ρ` be radii, let `r > 1` with `2 r > n + 1`, let `q > 2` with `q > n + 1`, and let
`0 < α < α₀` with `α < 2 - (n + 1)/r` and `α < 1 - (n + 1)/q`. There is `C > 0`, depending only on
these quantities, such that the following holds on `ℝⁿ⁺¹`. Let `Ω ⊆ B(z, ρ)` be open, and suppose
that the complement of `Ω` fills the proportion `θ` of every ball `B(y, s)` with `y ∉ Ω` and
`0 < s ≤ R`. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, let `f ∈ L² ∩ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ⁺¹)`, and let `G` be bounded by `K₀`
and `K₁`-Lipschitz on `Ω`. Let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with
boundary values `G`: `a(u, v) = ∫_Ω f v - ∫_Ω F · ∇v` for every `v ∈ H¹₀(Ω)`, and
`u - g ∈ H¹₀(Ω)` for some `g ∈ H¹(Ω)` whose value is `G` almost everywhere on `Ω`. Then `u` agrees
almost everywhere on `Ω` with a function that is `α`-Hölder on `Ω` with constant

`C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)`.

Compare `TauCeti.PDE.exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_add_divergence`, whose
`α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_add_divergence_of_le_mul {n : ℕ}
    (ratio : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {R ρ : ℝ}, 0 < R → ∀ {r q : ℝ≥0}, 1 < r → (n : ℝ) + 1 < 2 * r →
    2 < (q : ℝ) → (n : ℝ) + 1 < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - ((n : ℝ) + 1) / r → (α : ℝ) < 1 - ((n : ℝ) + 1) / q →
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
        {z : EuclideanSpace ℝ (Fin (n + 1))}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {u g : W1p volume Omega 2} {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K₀ K₁ : ℝ≥0},
        (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z ρ →
        (∀ y ∉ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ s, 0 < s → s ≤ R →
          θ * volume.real (ball y s) ≤
            volume.real (ball y s \ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
        UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
        Lam ≤ ratio * lam →
        AEStronglyMeasurable a (volume.restrict Omega) →
        MemLp f 2 (volume.restrict Omega) →
        MemLp f r (volume.restrict Omega) →
        MemLp F q (volume.restrict Omega) →
        u - g ∈ w1p0Submodule volume Omega 2 →
        (∀ v : W1p0 volume Omega 2, energyFormH1 a 0 0 u (v : W1p volume Omega 2) =
          (∫ x in Omega, f x * W1p.value (v : W1p volume Omega 2) x) -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫) →
        W1p.value g =ᵐ[volume.restrict Omega] G →
        LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |G x| ≤ K₀) →
        ∃ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, W1p.value u =ᵐ[volume.restrict Omega] v ∧
          HolderOnWith (C * ((eLpNorm f r (volume.restrict Omega)).toReal / lam +
            (eLpNorm F q (volume.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal α v
            Omega := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_ae_eq_and_holderOnWith_of_measureReal_ball_diff_add_divergence (n := n) (lam := 1)
      (Lam := ratio) hθ
  refine ⟨α₀, hα₀, fun {R ρ} hR {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H (ρ := ρ) hR hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam Omega z a f F u g G K₀ K₁} hball hext h hratio ha hf2 hf hF hug hu
    hgG hG hG0 => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  obtain ⟨v, huv, key⟩ := H hball hext h' ha' (hf2.const_smul lam⁻¹) (hf.const_smul lam⁻¹)
    (hF.const_smul lam⁻¹) hug (fun v => by
      rw [heq, hu v]
      simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
        mul_sub])
    hgG hG hG0
  refine ⟨v, huv, ?_⟩
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [toReal_eLpNorm_inv_smul h.pos, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))

end PDE

end TauCeti

namespace Set.IsLipschitzDomain

open TauCeti TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The global Hölder estimate for the Dirichlet problem on a bounded Lipschitz domain,
normalized by the ellipticity constant.** Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded Lipschitz domain,
and fix a bound `ratio` for the ellipticity ratio. There is an exponent `α₀ > 0`, a boundary De
Giorgi exponent depending only on `Ω`, `ratio` and the normalization of the additive Haar measure
`mu`, with the following property. Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let
`α` be any exponent with `0 < α < min α₀ (2 - n/r) (1 - n/q)`. There is `C > 0`, depending only on
these quantities, such that the following holds. Let `a` be measurable and uniformly elliptic on
`Ω` with constants `λ ≤ Λ ≤ ratio · λ`, let `f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)`, and let `G` be
bounded by `K₀` and `K₁`-Lipschitz on `Ω`. Let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with boundary values `G`: `a(u, v) = ∫_Ω f v - ∫_Ω F · ∇v` for every
`v ∈ H¹₀(Ω)`, and `u - g ∈ H¹₀(Ω)` for some `g ∈ H¹(Ω)` whose value is `G` almost everywhere on
`Ω`. Then `u` agrees almost everywhere on `Ω` with a function that is `α`-Hölder on `Ω` with
constant `C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)`.

So the exponent and the constant are uniform over all coefficient fields whose ellipticity ratio
is at most `ratio`, whatever their ellipticity constant `λ`. Compare
`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence`, whose `α₀` and `C` depend on
`λ` and `Λ` separately. -/
theorem exists_ae_eq_and_holderOnWith_add_divergence_of_le_mul [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
      ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
        HolderOnWith (C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
          (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal α v Omega := by
  obtain ⟨α₀, hα₀, H⟩ :=
    hΩ.exists_ae_eq_and_holderOnWith_add_divergence (mu := mu) hb (lam := 1) (Lam := ratio)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam a f F u g G K₀ K₁} h hratio ha hf hF hug hu hgG hG hG0 => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  obtain ⟨v, huv, key⟩ := H h' ha' (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hug (fun v => by
      rw [heq, hu v]
      simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
        mul_sub])
    hgG hG hG0
  refine ⟨v, huv, ?_⟩
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [toReal_eLpNorm_inv_smul h.pos, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))

/-- **The global `C^{0,α}` estimate for the Dirichlet problem on a bounded Lipschitz domain,
normalized by the ellipticity constant.** Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded Lipschitz domain,
and fix a bound `ratio` for the ellipticity ratio. There is an exponent `α₀ > 0`, depending only on
`Ω`, `ratio` and the normalization of the additive Haar measure `mu`, with the following property.
Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `α` be any exponent with
`0 < α < min α₀ (2 - n/r) (1 - n/q)`. There is `C > 0`, depending only on these quantities, such
that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, and let `f`, `F`, `u`, `g` and `G` be as in
`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence_of_le_mul`, so that
`u ∈ H¹(Ω)` is a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with `u - g ∈ H¹₀(Ω)`, and the value
`G` of `g` is bounded by `K₀` and `K₁`-Lipschitz on `Ω`. Then `u` agrees almost everywhere on `Ω`
with an element `v` of the Hölder space `C^{0,α}(Ω)` with

`‖v‖_{C^{0,α}(Ω)} ≤ C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)`.

Compare `Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence`, whose `α₀` and `C`
depend on `λ` and `Λ` separately. -/
theorem exists_ae_eq_extend_and_norm_le_add_divergence_of_le_mul [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
      ∃ v : CkHolderSpaceOn 0 α Omega ℝ, W1p.value u =ᵐ[mu.restrict Omega] v.extend ∧
        ‖v‖ ≤ C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
          (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁) := by
  obtain ⟨α₀, hα₀, H⟩ :=
    hΩ.exists_ae_eq_extend_and_norm_le_add_divergence (mu := mu) hb (lam := 1) (Lam := ratio)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam a f F u g G K₀ K₁} h hratio ha hf hF hug hu hgG hG hG0 => ?_⟩
  obtain ⟨h', ha', heq⟩ := normalized_coefficients h hratio ha
  obtain ⟨v, huv, key⟩ := H h' ha' (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hug (fun v => by
      rw [heq, hu v]
      simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
        mul_sub])
    hgG hG hG0
  refine ⟨v, huv, ?_⟩
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [toReal_eLpNorm_inv_smul h.pos, div_one] at key
  exact key.trans_eq (by ring)

end Set.IsLipschitzDomain
