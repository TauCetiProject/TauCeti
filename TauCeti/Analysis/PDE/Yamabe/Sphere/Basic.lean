/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Bubble.Stereographic
public import TauCeti.Analysis.PDE.Yamabe.ConformalInvariance
public import TauCeti.Analysis.PDE.Yamabe.Sphere.Constant
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.Yamabe.Bubble.SobolevQuotient
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# The conformal Laplacian and Yamabe quotient of the round sphere

Let `E` be a real inner product space of dimension `n + 1` and let `Sⁿ` be its unit sphere with the
round metric (`TauCeti.sphereRoundMetric`), whose scalar curvature is `n (n - 1)` and whose total
Riemannian volume is `|Sⁿ| = TauCeti.roundSphereVolume n`. This file develops the Yamabe operator
and functional on `Sⁿ` and on the round sphere `Sⁿ(r)` of radius `r > 0`
(`TauCeti.sphereRoundMetricOfRadius`), and connects them to Euclidean space via stereographic
projection:

* **Conformal Laplacian.** For every `u : Sⁿ → ℝ`, Lean's totalized conformal Laplacian
  `TauCeti.Yamabe.conformalLaplacian` satisfies `L u = aₙ (-Δ u) + n (n - 1) u` pointwise
  (giving the classical Yamabe operator when `n > 2` and `u` is `C²`), so `L c = n (n - 1) c` for
  a constant `c`; on the sphere `Sⁿ(r)` of radius `r > 0` (metric `r² g`),
  `L_(r² g) c = (n (n - 1) / r²) c`. For instance, on `S³` of radius `r = 2` (`4 g`),
  `L_(4 g) 1 = 6 / 4`.
* **Constant Yamabe solution.** For `n ≠ 2`, the positive constant `cₙ = |Sⁿ| ^ (-1 / pₙ)`
  satisfies the algebraic identity `L cₙ = Y(Sⁿ) cₙ ^ (pₙ - 1)` for Lean's totalized
  `criticalExponent` `pₙ = 2 n / (n - 2)` and `sphereYamabeConstant`
  `Y(Sⁿ) = n (n - 1) |Sⁿ| ^ (2 / n)` (in dimension `n = 0`, `p₀ = 0`, `1 / 0 = 0`, `c₀ = 1`, and
  both sides are `0`; in dimension `n = 1`, `p₁ = -2` and both sides are `0`). Moreover
  `∫_{Sⁿ} |cₙ| ^ pₙ dV = 1` whenever `n ≠ 0, 2` (for `n = 1` this is an identity with negative
  exponent `p₁ = -2`; for `n > 2` this is the classical unit `L^{pₙ}` norm normalization of the
  positive constant Yamabe solution).
* **Stereographic conformal covariance.** In dimension `n ≠ 2`, for `t > 0` the bubble-rescaled
  stereographic map `Φ(x) = σ⁻¹((2 / t) (x - b))` is a local Riemannian isometry from the
  metric-indexed copy of `ℝⁿ` carrying `U_{t,b} ^ (4 / (n - 2)) δ` into `Sⁿ`
  (`TauCeti.Yamabe.isLocalRiemannianIsometry_stereographic'_symm_smul_sub`), yielding
  `aₙ (-Δ (U_{t,b} · (u ∘ Φ)))(x) = U_{t,b}(x) ^ ((n + 2) / (n - 2)) (L u)(Φ(x))` whenever `u`
  is `C²` at `Φ(x)`. The case `t = 0` also holds as a degenerate zero-bubble identity
  (`U_{0,b} = 0`, so both sides vanish). At `u = 1` and `t > 0` this recovers the Euclidean bubble
  equation from `Scal(Sⁿ) = n (n - 1)`.
* **Yamabe quotient.** For Lean's totalized definitions of `yamabeQuotient` (with `0 / 0 = 0`,
  `0 ^ 0 = 1`) and `sphereYamabeConstant`, `Q(1) = Y(Sⁿ)` in every dimension `n ≥ 0`, and
  `Q(c) = Y(Sⁿ)` for every nonzero constant `c` when `n ≠ 2` (for `n = 0, 1`, both sides reduce
  to `0`; for `n > 2`, this is the classical evaluation of the Yamabe quotient on nonzero
  constants). By homothety invariance of the Yamabe quotient
  (`Bundle.ContMDiffRiemannianMetric.yamabeQuotient_rescale_const`), the round sphere `Sⁿ(r)` of
  any radius `r > 0` satisfies `Q_(r² g)(u) = Q_g(u)` for every function `u`, and in particular
  `Q_(r² g)(1) = Y(Sⁿ)` independently of `r`.

The sharp inequality `Q(u) ≥ Y(Sⁿ)` for the weak Yamabe quotient on nonzero `H¹` functions in
dimension `n > 2` (Aubin–Talenti / Obata) is not proved here.

## Main results

All declarations are in the namespace `TauCeti.Yamabe`.

* `conformalLaplacian_sphere` and `conformalLaplacian_sphereRoundMetricOfRadius_const`: the
  conformal Laplacian on `Sⁿ` and on constants for `Sⁿ(r)`.
* `conformalLaplacian_sphere_roundSphereVolume_rpow_neg_inv` and
  `integral_abs_rpow_criticalExponent_roundSphereVolume_rpow_neg_inv`: the constant
  `cₙ = |Sⁿ| ^ (-1 / pₙ)` satisfying `L cₙ = Y(Sⁿ) cₙ ^ (pₙ - 1)` for `n ≠ 2` and
  `∫_{Sⁿ} |cₙ| ^ pₙ dV = 1` for `n ≠ 0, 2` (the constant Yamabe solution of unit `L^{pₙ}` norm
  for `n > 2`).
* `conformalCoefficient_mul_neg_laplacian_bubble_mul_comp_stereographic'_symm_smul_sub`:
  pointwise conformal covariance of `L` under rescaled stereographic projection for `t > 0` (and
  zero-bubble degeneracy at `t = 0`).
* `yamabeQuotient_sphere_one`, `yamabeQuotient_sphere_const`,
  `yamabeQuotient_sphereRoundMetricOfRadius`, and
  `yamabeQuotient_sphereRoundMetricOfRadius_one`: identities for the Yamabe quotient on `Sⁿ` and
  `Sⁿ(r)`.

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §2–§3.
-/

public section

open Bundle InnerProductSpace Laplacian MeasureTheory Metric Module TauCeti.Manifold
open scoped ContDiff Gradient Manifold Topology

noncomputable section

namespace TauCeti.Yamabe

section ConformalLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- **The conformal Laplacian on the unit round sphere**:
`L u = aₙ (-Δ u) + n (n - 1) u` pointwise for every `u : Sⁿ → ℝ` (for Lean's totalized
conformal Laplacian and Laplace–Beltrami operator). -/
theorem conformalLaplacian_sphere (u : sphere (0 : E) 1 → ℝ) (p : sphere (0 : E) 1) :
    conformalLaplacian (𝓡 n) u p =
      conformalCoefficient n * -laplaceBeltrami (𝓡 n) u p + n * ((n : ℝ) - 1) * u p := by
  rw [conformalLaplacian_def, finrank_euclideanSpace_fin, scalarCurvature_sphere]

/-- **Conformal Laplacian of a constant on the round sphere of radius `r > 0`**:
`L_(r² g) c = (n (n - 1) / r²) c`. In particular, on `S³` at radius `r = 2` (`4 g`),
`L_(4 g) 1 = 6 / 4`. -/
@[simp 1100]
theorem conformalLaplacian_sphereRoundMetricOfRadius_const {r : ℝ} (hr : 0 < r) (c : ℝ)
    (p : sphere (0 : E) 1) :
    (letI : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
       ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩;
     conformalLaplacian (𝓡 n) (fun _ ↦ c) p) =
      n * ((n : ℝ) - 1) / r ^ 2 * c := by
  let _ : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
    ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩
  rw [conformalLaplacian_const, ← ContMDiffRiemannianMetric.scalarCurvature_def,
    scalarCurvature_sphereRoundMetricOfRadius]

/-- **Constant Yamabe solution on `Sⁿ`.** In dimension `n ≠ 2`, the positive constant
`cₙ = |Sⁿ| ^ (-1 / pₙ)` satisfies `L cₙ = Y(Sⁿ) cₙ ^ (pₙ - 1)` for Lean's totalized
`conformalLaplacian`, `criticalExponent`, and `sphereYamabeConstant` (in `n = 0, 1` both sides
equal `0`; in `n > 2` this is the classical constant Yamabe solution). See
`TauCeti.Yamabe.integral_abs_rpow_criticalExponent_roundSphereVolume_rpow_neg_inv` for
`∫_{Sⁿ} |cₙ| ^ pₙ dV = 1` when `n ≠ 0, 2`. -/
theorem conformalLaplacian_sphere_roundSphereVolume_rpow_neg_inv (hn : n ≠ 2)
    (p : sphere (0 : E) 1) :
    conformalLaplacian (𝓡 n)
        (fun _ : sphere (0 : E) 1 ↦ roundSphereVolume n ^ (-(1 / criticalExponent n))) p =
      sphereYamabeConstant n *
        (roundSphereVolume n ^ (-(1 / criticalExponent n))) ^ (criticalExponent n - 1) := by
  rw [conformalLaplacian_const, scalarCurvature_sphere]
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp [sphereYamabeConstant_def]
  have hn₀' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
  have hn₂' : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  rw [sphereYamabeConstant_def, mul_assoc (_ * _), ← Real.rpow_mul (roundSphereVolume_pos n).le,
    ← Real.rpow_add (roundSphereVolume_pos n)]
  congr 1
  congr 1
  rw [criticalExponent_def]
  field_simp
  ring

end ConformalLaplacian

section StereographicCovariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- **Stereographic conformal covariance of the conformal Laplacian.** In dimension `n ≠ 2`, let
`t ≥ 0` and `Φ(y) = σ⁻¹((2 / t) (y - b))`. For any `u : Sⁿ → ℝ` that is `C²` at `Φ(x)`,
`aₙ (-Δ (U_{t,b} · (u ∘ Φ)))(x) = U_{t,b}(x) ^ ((n + 2) / (n - 2)) (L u)(Φ(x))` (derived for
`t > 0` from the local Riemannian isometry onto `Sⁿ`, and holding degenerately at `t = 0` where
`U_{0,b} = 0`). -/
theorem conformalCoefficient_mul_neg_laplacian_bubble_mul_comp_stereographic'_symm_smul_sub
    (hn : n ≠ 2) (v : sphere (0 : E) 1) {t : ℝ} (ht : 0 ≤ t)
    (b x : EuclideanSpace ℝ (Fin n)) {u : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 u ((stereographic' n v).symm ((2 / t) • (x - b)))) :
    conformalCoefficient n *
        -Δ (fun y ↦ bubble t b y * u ((stereographic' n v).symm ((2 / t) • (y - b)))) x =
      bubble t b x ^ (((n : ℝ) + 2) / (n - 2)) *
        conformalLaplacian (𝓡 n) u ((stereographic' n v).symm ((2 / t) • (x - b))) := by
  have hn' : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  rcases ht.eq_or_lt with rfl | ht
  · rw [bubble_zero_left, finrank_euclideanSpace_fin, Real.zero_rpow (div_ne_zero hn' two_ne_zero)]
    simp [Real.zero_rpow (div_ne_zero (by positivity : (n : ℝ) + 2 ≠ 0) hn')]
  let Φ : EuclideanSpace ℝ (Fin n) → sphere (0 : E) 1 :=
    (stereographic' n v).symm ∘ fun y ↦ (2 / t) • (y - b)
  have hmul : (fun y ↦ bubble t b y * u ((stereographic' n v).symm ((2 / t) • (y - b)))) =
      bubble t b * (u ∘ Φ) := by
    ext y
    simp only [Φ, Pi.mul_apply, Function.comp_apply]
  have huΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ) 2 (u ∘ Φ) x :=
    hu.comp x (contMDiff_stereographic'_symm_smul_sub v t b).contMDiffAt
  have hgrad : DifferentiableAt ℝ (∇ (bubble t b * (u ∘ Φ))) x :=
    (((contDiff_bubble t b (m := 2)).contDiffAt.mul huΦ.contDiffAt).gradient_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hiso_L :
      (letI : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) y) :=
         ⟨(bubbleMetric ht b).toRiemannianMetric⟩;
       conformalLaplacian (𝓡 n) (u ∘ Φ) x) =
        conformalLaplacian (𝓡 n) u (Φ x) := by
    rw [← WithMetric.conformalLaplacian_comp_ofWithMetric (bubbleMetric ht b) huΦ]
    simpa only [Φ, Function.comp_assoc, Function.comp_apply,
      WithMetric.ofWithMetric_toWithMetric] using
      (isLocalRiemannianIsometry_stereographic'_symm_smul_sub hn v ht b).conformalLaplacian_comp
        (x := WithMetric.toWithMetric (bubbleMetric ht b) x)
        (by simpa only [Function.comp_apply, WithMetric.ofWithMetric_toWithMetric] using hu)
  have hflat :
      (letI : RiemannianBundle (fun y : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) y) :=
         ⟨((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE
           (m := ∞) le_top).toRiemannianMetric⟩;
       conformalLaplacian (𝓡 n) (bubble t b * (u ∘ Φ)) x) =
        conformalCoefficient n * -Δ (bubble t b * (u ∘ Φ)) x := by
    rw [((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞)
        le_top).conformalLaplacian_eq_of_riemannianBundle_eq
        (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm,
      conformalLaplacian_eq_conformalCoefficient_mul_neg_laplacian hgrad,
      finrank_euclideanSpace_fin]
  have hresc := conformalLaplacian_bubbleMetric hn ht b huΦ
  rw [hiso_L, hflat] at hresc
  have hU : 0 < bubble t b x := bubble_pos ht b x
  rw [hmul]
  calc
    conformalCoefficient n * -Δ (bubble t b * (u ∘ Φ)) x
      = bubble t b x ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) *
          (bubble t b x ^ (-((n : ℝ) + 2) / ((n : ℝ) - 2)) *
            (conformalCoefficient n * -Δ (bubble t b * (u ∘ Φ)) x)) := by
          rw [← mul_assoc, ← Real.rpow_add hU, ← add_div, add_neg_cancel, zero_div,
            Real.rpow_zero, one_mul]
    _ = bubble t b x ^ (((n : ℝ) + 2) / (n - 2)) * conformalLaplacian (𝓡 n) u (Φ x) := by
          rw [← hresc]

end StereographicCovariance

section YamabeQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- **Unit critical-power normalization on `Sⁿ`.** In dimension `n ≠ 0, 2`, the constant
`cₙ = |Sⁿ| ^ (-1 / pₙ)` satisfies `∫_{Sⁿ} |cₙ| ^ pₙ dV = 1` with respect to the Riemannian volume
of the unit sphere for Lean's totalized `criticalExponent` (for `n = 1`, `p₁ = -2`; for `n > 2`,
this expresses unit `L^{pₙ}` norm). -/
theorem integral_abs_rpow_criticalExponent_roundSphereVolume_rpow_neg_inv
    [LindelofSpace (sphere (0 : E) 1)]
    [MeasurableSpace (sphere (0 : E) 1)] [BorelSpace (sphere (0 : E) 1)]
    (hn₀ : n ≠ 0) (hn₂ : n ≠ 2) :
    ∫ _ : sphere (0 : E) 1,
        |roundSphereVolume n ^ (-(1 / criticalExponent n))| ^ criticalExponent n
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) = 1 := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  have hp : criticalExponent n ≠ 0 := by
    rw [criticalExponent_def]
    exact div_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn₀))
      (sub_ne_zero.mpr (by exact_mod_cast hn₂))
  rw [integral_const_riemannianVolume, riemannianTotalVolume_sphere,
    abs_of_pos (Real.rpow_pos_of_pos (roundSphereVolume_pos n) _),
    ← Real.rpow_mul (roundSphereVolume_pos n).le, neg_mul, one_div_mul_cancel hp,
    Real.rpow_neg_one, inv_mul_cancel₀ (roundSphereVolume_pos n).ne']

/-- **The Yamabe quotient of `1` on the unit round sphere is `Y(Sⁿ)`.** This identity for Lean's
totalized `yamabeQuotient` and `sphereYamabeConstant` holds in every dimension `n ≥ 0` (yielding `0`
for `n = 0, 1, 2`, and the classical quotient evaluation for `n > 2`). -/
@[simp 1100]
theorem yamabeQuotient_sphere_one
    [SigmaCompactSpace (sphere (0 : E) 1)]
    [MeasurableSpace (sphere (0 : E) 1)] [BorelSpace (sphere (0 : E) 1)] :
    yamabeQuotient (𝓡 n) (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ)) = sphereYamabeConstant n := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  rw [yamabeQuotient_one, finrank_euclideanSpace_fin]
  simp only [scalarCurvature_sphere, integral_const_riemannianVolume, riemannianTotalVolume_sphere,
    sphereYamabeConstant_eq_div]

/-- **The Yamabe quotient of any nonzero constant on `Sⁿ` (`n ≠ 2`) is `Y(Sⁿ)`.** This identity
for Lean's totalized `yamabeQuotient` and `sphereYamabeConstant` gives `0` when `n = 0, 1`, and the
classical Yamabe quotient evaluation on nonzero constants when `n > 2`. -/
theorem yamabeQuotient_sphere_const
    [SigmaCompactSpace (sphere (0 : E) 1)]
    [MeasurableSpace (sphere (0 : E) 1)] [BorelSpace (sphere (0 : E) 1)]
    (hn : n ≠ 2) {c : ℝ} (hc : c ≠ 0) :
    yamabeQuotient (𝓡 n) (fun _ : sphere (0 : E) 1 ↦ c) = sphereYamabeConstant n := by
  rcases lt_or_ge 2 n with hn' | hn'
  · have hc1 : (fun _ : sphere (0 : E) 1 ↦ c) = c • fun _ ↦ (1 : ℝ) := by
      ext
      simp
    rw [hc1, yamabeQuotient_smul (by simpa using hn') hc, yamabeQuotient_sphere_one]
  · interval_cases n
    · simp [yamabeQuotient_def, mgradient_const, sphereYamabeConstant_def]
    · simp [yamabeQuotient_def, mgradient_const, sphereYamabeConstant_def]
    · exact absurd rfl hn

/-- **Radius invariance of the Yamabe quotient on the round sphere.** For any radius `r > 0` and
any function `u : Sⁿ → ℝ`, the Yamabe quotient of `u` for the round metric of radius `r` equals its
Yamabe quotient on the unit sphere, in every dimension `n ≥ 0` (for Lean's totalized
`yamabeQuotient`). -/
theorem yamabeQuotient_sphereRoundMetricOfRadius
    [SigmaCompactSpace (sphere (0 : E) 1)]
    [MeasurableSpace (sphere (0 : E) 1)] [BorelSpace (sphere (0 : E) 1)]
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : E) 1 → ℝ) :
    (letI : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
       ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩;
     letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
       (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
       instIsContinuousRiemannianBundle
         (sphereRoundMetricOfRadius r hr).toContinuousRiemannianMetric;
     yamabeQuotient (𝓡 n) u) =
      yamabeQuotient (𝓡 n) u := by
  rw [sphereRoundMetricOfRadius_def,
    ContMDiffRiemannianMetric.yamabeQuotient_rescale_const _ (pow_pos hr 2) u,
    ((sphereRoundMetric (E := E) (n := n)).ofLE le_top).yamabeQuotient_eq_of_riemannianBundle_eq
      (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm u]

/-- **The Yamabe quotient of `1` on the round sphere of radius `r > 0` is `Y(Sⁿ)`.** This identity
for Lean's totalized `yamabeQuotient` and `sphereYamabeConstant` holds in every dimension
`n ≥ 0`. -/
@[simp 1100]
theorem yamabeQuotient_sphereRoundMetricOfRadius_one
    [SigmaCompactSpace (sphere (0 : E) 1)]
    [MeasurableSpace (sphere (0 : E) 1)] [BorelSpace (sphere (0 : E) 1)]
    {r : ℝ} (hr : 0 < r) :
    (letI : RiemannianBundle (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
       ⟨(sphereRoundMetricOfRadius r hr).toRiemannianMetric⟩;
     letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
       (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
       instIsContinuousRiemannianBundle
         (sphereRoundMetricOfRadius r hr).toContinuousRiemannianMetric;
     yamabeQuotient (𝓡 n) (fun _ : sphere (0 : E) 1 ↦ (1 : ℝ))) =
      sphereYamabeConstant n := by
  rw [yamabeQuotient_sphereRoundMetricOfRadius hr, yamabeQuotient_sphere_one]

end YamabeQuotient

end TauCeti.Yamabe
