/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# The Poisson integral of a signed measure on the unit sphere

Let `S` be the unit sphere of `ℝⁿ`, `σ = volume.toSphere` its surface measure and
`K = TauCeti.ballPoissonKernel` the Poisson kernel of the unit ball. The *Poisson integral* of a
signed Borel measure `μ` on `S` is the function

`P[μ](x) = ∫_S K(x, y) dμ(y)`.

For the measure `g σ` with an integrable density `g` it is the Poisson integral
`TauCeti.ballPoissonIntegral g` of the function `g`. In general `μ` may be singular, for instance a
point mass, whose Poisson integral is a multiple of the Poisson kernel itself.

The function `P[μ]` is harmonic in the open unit ball, and `μ` is its boundary value in the
following sense: for every continuous function `φ` on `S`, the integrals `∫ φ(ζ) P[μ](r ζ) dσ(ζ)`
tend to `∫ φ dμ` as `r` increases to one. In particular `P[μ]` determines `μ`. This rests on the
symmetry `K(r ζ, η) = K(r η, ζ)` for `ζ`, `η` in `S`, which moves the Poisson integral from the
measure to the function `φ`.

## Main definitions

* `MeasureTheory.SignedMeasure.ballPoissonIntegral`: the Poisson integral of a signed measure on
  the unit sphere.

## Main results

* `MeasureTheory.SignedMeasure.ballPoissonIntegral_toSignedMeasure`,
  `MeasureTheory.SignedMeasure.ballPoissonIntegral_withDensityᵥ`: the Poisson integrals of a finite
  positive measure and of a measure with a density for the surface measure.
* `MeasureTheory.SignedMeasure.harmonicOnNhd_ballPoissonIntegral`: `P[μ]` is harmonic off the unit
  sphere.
* `MeasureTheory.SignedMeasure.integral_mul_ballPoissonIntegral_smul`: for `σ`-integrable `φ`,
  `∫ φ(ζ) P[μ](r ζ) dσ(ζ) = ∫ P[φ](r η) dμ(η)`.
* `MeasureTheory.SignedMeasure.integral_ballPoissonIntegral_smul`: for `|r| < 1` the integral of
  `P[μ](r ζ)` over the sphere is `μ(S)`.
* `MeasureTheory.SignedMeasure.integral_abs_ballPoissonIntegral_smul_le`: for `|r| ≤ 1` the
  integral of `|P[μ](r ζ)|` over the sphere is at most the total variation `|μ|(S)`.
* `MeasureTheory.SignedMeasure.tendsto_integral_mul_ballPoissonIntegral`: for continuous `φ`, the
  integrals `∫ φ(ζ) P[μ](r ζ) dσ(ζ)` tend to `∫ φ dμ` as `r` increases to one.
* `MeasureTheory.SignedMeasure.ext_of_ballPoissonIntegral_eqOn`: signed measures whose Poisson
  integrals agree in the open unit ball are equal.

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer, 2001, Chapter 6.
* L. C. Evans, *Partial Differential Equations*, Section 2.2.4.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set

variable {n : ℕ}

/-- The Poisson kernel is integrable on the sphere for every finite measure. -/
private theorem integrable_ballPoissonKernel
    (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure ν]
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ballPoissonKernel n x y) ν :=
  (continuous_ballPoissonKernel_on_sphere x).integrable_of_compactSpace

/-- For integrable `φ` and a finite measure `ν` on the sphere, `(ζ, η) ↦ φ(ζ) K(r ζ, η)` is
integrable for the product of the surface measure and `ν`. -/
private theorem integrable_mul_ballPoissonKernel_prod
    (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure ν]
    {φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Integrable φ volume.toSphere) (r : ℝ) :
    Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ p.1 * ballPoissonKernel n (r • (p.1 : EuclideanSpace ℝ (Fin n))) p.2)
      (volume.toSphere.prod ν) := by
  have hK : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ballPoissonKernel n (r • (p.1 : EuclideanSpace ℝ (Fin n))) p.2 := by
    by_cases hr : |r| = 1
    · have h (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          ‖r • (y : EuclideanSpace ℝ (Fin n))‖ = 1 := by simpa [norm_smul] using hr
      simpa only [ballPoissonKernel_eq_zero_of_norm_eq_one_left (h _)]
        using continuous_const
    refine (contDiffOn_ballPoissonKernel (n := n) (k := 0)).continuousOn.comp_continuous
      (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (r • (p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))))
      (by fun_prop) fun p hp ↦ hr ?_
    simpa [norm_smul] using congrArg norm hp
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (hφ.comp_fst ν).mul_bdd hK.aestronglyMeasurable (ae_of_all _ fun p ↦ hC p (mem_univ p))

/-- By the symmetry of the kernel, integrating `φ(ζ) K(r ζ, η)` over `ζ` gives the
Poisson integral of `φ` at `r η`. -/
private theorem integral_mul_ballPoissonKernel_smul
    (φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (r : ℝ)
    (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ζ * ballPoissonKernel n (r • (ζ : EuclideanSpace ℝ (Fin n))) η ∂volume.toSphere =
      ballPoissonIntegral φ (r • (η : EuclideanSpace ℝ (Fin n))) := by
  rw [ballPoissonIntegral_def]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  rw [mul_comm, ballPoissonKernel_smul_comm
    ((norm_eq_of_mem_sphere ζ).trans (norm_eq_of_mem_sphere η).symm)]

/-- The function `η ↦ P[φ](r η)` on the sphere is integrable for every finite measure. -/
private theorem integrable_ballPoissonIntegral_smul
    (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure ν]
    (φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (r : ℝ) :
    Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ballPoissonIntegral φ (r • (η : EuclideanSpace ℝ (Fin n)))) ν := by
  by_cases hφ : Integrable φ volume.toSphere
  swap
  · simp [ballPoissonIntegral_eq_zero_of_not_integrable hφ]
  simpa only [integral_mul_ballPoissonKernel_smul] using
    (integrable_mul_ballPoissonKernel_prod ν hφ r).integral_prod_right

end TauCeti

namespace MeasureTheory.SignedMeasure

open ContinuousLinearMap InnerProductSpace Metric Set Filter TauCeti

open scoped Topology

variable {n : ℕ}

/-- The Poisson integral of a signed measure `μ` on the unit sphere of `ℝⁿ`,

`P[μ](x) = ∫_S K(x, y) dμ(y)`,

where `K` is the Poisson kernel of the unit ball. -/
def ballPoissonIntegral (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ᵛ y, ballPoissonKernel n x y ∂[mul ℝ ℝ; μ]

/-- The defining formula for the Poisson integral of a signed measure. -/
theorem ballPoissonIntegral_def
    (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (x : EuclideanSpace ℝ (Fin n)) :
    μ.ballPoissonIntegral x = ∫ᵛ y, ballPoissonKernel n x y ∂[mul ℝ ℝ; μ] := by
  rw [ballPoissonIntegral]

/-- The Poisson integral of a signed measure vanishes on the unit sphere, as the Poisson kernel
does. Its boundary values are recovered as a limit from inside the ball. -/
theorem ballPoissonIntegral_eq_zero_of_norm_eq_one
    (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) : μ.ballPoissonIntegral x = 0 := by
  simp [ballPoissonIntegral_def, hx]

/-- The Poisson integral of a signed measure is the difference of the integrals of the Poisson
kernel against the two parts of its Jordan decomposition. -/
theorem ballPoissonIntegral_eq_integral_posPart_sub_integral_negPart
    (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (x : EuclideanSpace ℝ (Fin n)) :
    μ.ballPoissonIntegral x =
      ∫ y, ballPoissonKernel n x y ∂μ.toJordanDecomposition.posPart -
        ∫ y, ballPoissonKernel n x y ∂μ.toJordanDecomposition.negPart := by
  rw [ballPoissonIntegral_def]
  exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ
    (integrable_ballPoissonKernel _ x)

/-- The Poisson integral of a finite positive measure is the integral of the Poisson kernel. -/
@[simp]
theorem ballPoissonIntegral_toSignedMeasure
    (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure ν]
    (x : EuclideanSpace ℝ (Fin n)) :
    ν.toSignedMeasure.ballPoissonIntegral x = ∫ y, ballPoissonKernel n x y ∂ν := by
  rw [ballPoissonIntegral_def, VectorMeasure.integral_mul_toSignedMeasure]

/-- The Poisson integral of the measure with density `g` for the surface measure is the Poisson
integral of the function `g`. -/
@[simp]
theorem ballPoissonIntegral_withDensityᵥ
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ballPoissonIntegral (volume.toSphere.withDensityᵥ g) x = TauCeti.ballPoissonIntegral g x := by
  by_cases hg : Integrable g volume.toSphere
  · rw [ballPoissonIntegral_def, VectorMeasure.integral_mul_withDensityᵥ hg,
      TauCeti.ballPoissonIntegral_def]
  · simp [ballPoissonIntegral_def, hg]

/-- The Poisson integral is additive in the measure. -/
@[simp]
theorem ballPoissonIntegral_add
    (μ ν : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ballPoissonIntegral (μ + ν) =
      μ.ballPoissonIntegral + ν.ballPoissonIntegral := by
  ext x
  simp only [ballPoissonIntegral_def, Pi.add_apply]
  exact VectorMeasure.integral_add_vectorMeasure (integrable_ballPoissonKernel _ x)
    (integrable_ballPoissonKernel _ x)

/-- The Poisson integral commutes with real multiples of the measure. -/
@[simp]
theorem ballPoissonIntegral_smul (c : ℝ)
    (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ballPoissonIntegral (c • μ) = c • μ.ballPoissonIntegral := by
  ext x
  simp [ballPoissonIntegral_def]

/-- The Poisson integral of the zero measure is zero. -/
@[simp]
theorem ballPoissonIntegral_zero :
    ballPoissonIntegral (0 : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) =
      0 := by
  simpa using ballPoissonIntegral_smul 0
    (0 : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- The Poisson integral commutes with negation of the measure. -/
@[simp]
theorem ballPoissonIntegral_neg
    (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ballPoissonIntegral (-μ) = -μ.ballPoissonIntegral := by
  rw [← neg_one_smul ℝ μ, ballPoissonIntegral_smul, neg_one_smul]

/-- The Poisson integral of a difference of measures is the difference of the Poisson integrals. -/
@[simp]
theorem ballPoissonIntegral_sub
    (μ ν : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ballPoissonIntegral (μ - ν) =
      μ.ballPoissonIntegral - ν.ballPoissonIntegral := by
  simp [sub_eq_add_neg]

/-- The Poisson integral of a nonzero finite positive measure is positive in the open unit ball. -/
theorem ballPoissonIntegral_toSignedMeasure_pos
    {ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure ν] (hν : ν ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    0 < ν.toSignedMeasure.ballPoissonIntegral x := by
  have hK := ballPoissonKernel_pos_on_sphere x hx
  rw [ballPoissonIntegral_toSignedMeasure,
    integral_pos_iff_support_of_nonneg (fun y ↦ (hK y).le) (integrable_ballPoissonKernel ν x),
    Function.support_eq_univ fun y ↦ (hK y).ne']
  exact Measure.measure_univ_pos.2 hν

/-- **The Poisson integral of a signed measure is harmonic** off the unit sphere, in particular
in the open unit ball. -/
theorem harmonicOnNhd_ballPoissonIntegral
    (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    HarmonicOnNhd μ.ballPoissonIntegral (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
  have hU : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, x ≠ y :=
    fun x hx y hxy ↦ hx (hxy ▸ y.property)
  have h (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure ν] :
      HarmonicOnNhd (fun x ↦ ∫ y, ballPoissonKernel n x y ∂ν)
        (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
    simpa using harmonicOnNhd_integral_smul_of_contDiffOn (integrable_const (μ := ν) (1 : ℝ))
      continuous_subtypeVal (isOpen_ne_fun continuous_fst continuous_snd)
      contDiffOn_ballPoissonKernel isClosed_sphere.isOpen_compl hU fun y ↦
        (harmonicOnNhd_ballPoissonKernel_left (norm_eq_of_mem_sphere y)).mono
          fun x hx ↦ hU x hx y
  rw [funext (ballPoissonIntegral_eq_integral_posPart_sub_integral_negPart μ)]
  exact (h _).sub (h _)

/-- **Duality of the Poisson integrals of functions and of measures.** For a function `φ` integrable
for the surface measure `σ` and a signed measure `μ` on the unit sphere,
`∫ φ(ζ) P[μ](r ζ) dσ(ζ) = ∫ P[φ](r η) dμ(η)`. -/
theorem integral_mul_ballPoissonIntegral_smul
    (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    {φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Integrable φ volume.toSphere) (r : ℝ) :
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ζ * μ.ballPoissonIntegral (r • (ζ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere =
      ∫ᵛ η, TauCeti.ballPoissonIntegral φ (r • (η : EuclideanSpace ℝ (Fin n))) ∂[mul ℝ ℝ; μ] := by
  have hint (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure ν] :
      Integrable (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        φ ζ * ∫ η, ballPoissonKernel n (r • (ζ : EuclideanSpace ℝ (Fin n))) η ∂ν)
        volume.toSphere := by
    simpa only [integral_const_mul] using
      (integrable_mul_ballPoissonKernel_prod ν hφ r).integral_prod_left
  -- For a positive measure this is Fubini's theorem and the symmetry of the kernel.
  have hpos (ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure ν] :
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ζ * ∫ η, ballPoissonKernel n (r • (ζ : EuclideanSpace ℝ (Fin n))) η ∂ν
          ∂volume.toSphere =
      ∫ η, TauCeti.ballPoissonIntegral φ (r • (η : EuclideanSpace ℝ (Fin n))) ∂ν := by
    simp_rw [← integral_const_mul, ← integral_mul_ballPoissonKernel_smul]
    exact integral_integral_swap (integrable_mul_ballPoissonKernel_prod ν hφ r)
  rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ
    (integrable_ballPoissonIntegral_smul _ φ r), ← hpos,
    ← hpos, ← integral_sub (hint _) (hint _)]
  simp only [ballPoissonIntegral_eq_integral_posPart_sub_integral_negPart, mul_sub]

/-- **Preservation of mass.** For `|r| < 1` the integral of `ζ ↦ P[μ](r ζ)` over the unit sphere is
the total mass `μ(S)` of the signed measure `μ`. -/
theorem integral_ballPoissonIntegral_smul
    (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) {r : ℝ} (hr : |r| < 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      μ.ballPoissonIntegral (r • (ζ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere =
        μ univ := by
  have h := integral_mul_ballPoissonIntegral_smul μ (integrable_const (1 : ℝ)) r
  have h1 (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      TauCeti.ballPoissonIntegral (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (1 : ℝ))
        (r • (η : EuclideanSpace ℝ (Fin n))) = 1 := by
    have hn : n ≠ 0 := (pos_of_ne_euclideanSpace (ne_zero_of_mem_unit_sphere η)).ne'
    exact ballPoissonIntegral_const hn (by simpa [norm_smul] using hr) 1
  simp only [one_mul, h1] at h
  rw [h]
  simp

/-- **The Poisson integral does not increase the total variation.** For `|r| ≤ 1` the
integral of `ζ ↦ |P[μ](r ζ)|` over the unit sphere is at most the total variation of `μ`. -/
theorem integral_abs_ballPoissonIntegral_smul_le
    (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) {r : ℝ} (hr : |r| ≤ 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |μ.ballPoissonIntegral (r • (ζ : EuclideanSpace ℝ (Fin n)))| ∂volume.toSphere ≤
        μ.variation.real univ := by
  rcases hr.eq_or_lt with hr | hr
  · simp [ballPoissonIntegral_eq_zero_of_norm_eq_one, norm_smul, hr]
  -- The variation of `μ` is a positive measure whose Poisson integral dominates `|P[μ]|`.
  have hle (ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      |μ.ballPoissonIntegral (r • (ζ : EuclideanSpace ℝ (Fin n)))| ≤
        μ.variation.toSignedMeasure.ballPoissonIntegral
          (r • (ζ : EuclideanSpace ℝ (Fin n))) := by
    have h := VectorMeasure.norm_integral_le_integral_norm (B := mul ℝ ℝ) (μ := μ)
      (f := fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ballPoissonKernel n (r • (ζ : EuclideanSpace ℝ (Fin n))) y)
    rw [ballPoissonIntegral_toSignedMeasure, ballPoissonIntegral_def]
    simpa only [opNorm_mul, one_mul, Real.norm_eq_abs,
      abs_of_pos (ballPoissonKernel_pos_on_sphere (r • (ζ : EuclideanSpace ℝ (Fin n)))
        (by simpa [norm_smul] using hr) _)] using h
  have hint : Integrable (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      μ.variation.toSignedMeasure.ballPoissonIntegral
        (r • (ζ : EuclideanSpace ℝ (Fin n)))) volume.toSphere := by
    simpa only [one_mul, ballPoissonIntegral_toSignedMeasure] using
      (integrable_mul_ballPoissonKernel_prod μ.variation
        (integrable_const (1 : ℝ)) r).integral_prod_left
  calc
    _ ≤ ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        μ.variation.toSignedMeasure.ballPoissonIntegral
          (r • (ζ : EuclideanSpace ℝ (Fin n))) ∂volume.toSphere :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint (ae_of_all _ hle)
    _ = μ.variation.real univ := by
      rw [integral_ballPoissonIntegral_smul _ hr,
        Measure.toSignedMeasure_apply_measurable .univ]

/-- **Recovery of the measure from its Poisson integral.** For a continuous function `φ` on the unit
sphere, `∫ φ(ζ) P[μ](r ζ) dσ(ζ) → ∫ φ dμ` as `r` increases to one: the measures
`P[μ](r ζ) dσ(ζ)` converge weakly to the signed measure `μ`. -/
theorem tendsto_integral_mul_ballPoissonIntegral
    (μ : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    {φ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Continuous φ) :
    Tendsto (fun r : ℝ ↦ ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ζ * μ.ballPoissonIntegral (r • (ζ : EuclideanSpace ℝ (Fin n)))
          ∂volume.toSphere) (𝓝[<] 1) (𝓝 (∫ᵛ ζ, φ ζ ∂[mul ℝ ℝ; μ])) := by
  have hφi : Integrable φ volume.toSphere := hφ.integrable_of_compactSpace
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, |r| < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr using abs_lt.2 hr
  simp only [integral_mul_ballPoissonIntegral_smul μ hφi]
  refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
    (.of_forall fun r ↦ (integrable_ballPoissonIntegral_smul _ φ r).aestronglyMeasurable)
    ⟨C, ?_⟩ (ae_of_all _ fun η ↦ (tendsto_ballPoissonIntegral hφ η).comp ?_)
  · filter_upwards [hr] with r hr
    refine ae_of_all _ fun η ↦ abs_ballPoissonIntegral_le
      (pos_of_ne_euclideanSpace (ne_zero_of_mem_unit_sphere η)).ne'
      (ae_of_all _ fun ζ ↦ hC ζ (mem_univ ζ)) (by simpa [norm_smul] using hr)
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun r : ℝ ↦ r • (η : EuclideanSpace ℝ (Fin n)) := by fun_prop
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [hr] with r hr using
        mem_ball_zero_iff.2 (by simpa [norm_smul] using hr)

/-- **A signed measure on the unit sphere is determined by its Poisson integral** in the open unit
ball. -/
theorem ext_of_ballPoissonIntegral_eqOn
    {μ ν : SignedMeasure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (h : EqOn μ.ballPoissonIntegral ν.ballPoissonIntegral (ball 0 1)) :
    μ = ν := by
  refine VectorMeasure.ext_of_integral_eq_on_continuousMap (𝕜 := ℝ) fun φ ↦ ?_
  refine tendsto_nhds_unique (tendsto_integral_mul_ballPoissonIntegral μ φ.continuous)
    ((tendsto_integral_mul_ballPoissonIntegral ν φ.continuous).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  rw [h (mem_ball_zero_iff.2 (by simpa [norm_smul] using abs_lt.2 hr))]

end MeasureTheory.SignedMeasure

end
