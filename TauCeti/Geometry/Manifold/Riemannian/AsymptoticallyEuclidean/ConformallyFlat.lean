/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Kelvin
public import TauCeti.Analysis.PDE.Yamabe.ConformallyFlat
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Flux
import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.NormPow
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Conformal
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay

/-!
# Conformally flat ends and their mass

Write `x* = x / ‖x‖²` for the inversion in the unit sphere of `ℝⁿ`, `n ≥ 3`. A positive harmonic
function on the exterior of a ball which tends to `1` at infinity has the form

`1 + ‖x‖ ^ (2 - n) h(x*)`

with `h` harmonic near the origin: the second summand is the Kelvin transform
`TauCeti.kelvinTransform h`. This file studies the metrics
`(1 + ‖x‖ ^ (2 - n) h(x*)) ^ (4 / (n - 2)) δ_ij` for a function `h` which is only assumed to be
smooth at the origin. If a parametrization `φ` of the exterior of a ball in a Riemannian manifold
has these metric coefficients near infinity, then `φ` is an asymptotically Euclidean end of order
`n - 2` (`TauCeti.IsAsymptoticallyEuclideanEnd.eventually_of_pullbackMetricCoeff_eq_smul_one`),
and its mass is `2 h(0)`
(`TauCeti.tendsto_normalizedCoordinateFlux_of_pullbackMetricCoeff_eq_smul_one`). For constant `h`
this is the mass of the spatial Schwarzschild metric
(`TauCeti.tendsto_normalizedCoordinateFlux_conformal_one_add_mul_rpow`).

The expansion of the conformal factor is
`‖x‖ ^ (2 - n) h(x*) = h(0) ‖x‖ ^ (2 - n) + O₂(‖x‖ ^ (1 - n))`, by
`TauCeti.isSymbolAtInfinity_norm_rpow_smul_comp_inversion_zero_sub`.

The file also computes the coefficients of the conformally flat metric
`TauCeti.Yamabe.conformallyFlatMetric U u` in a parametrization `φ` of an open subset `U` of
Euclidean space: they are `u(φ x) ^ (4 / (n - 2)) ⟪∂ᵢφ, ∂ⱼφ⟫`
(`TauCeti.pullbackMetricCoeff_conformallyFlatMetric`).

## References

* D. R. Brill, R. W. Lindquist, *Interaction energy in geometrostatics*, Phys. Rev. 131 (1963),
  471–476.
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §8 and §9.
-/

public section

noncomputable section

open Asymptotics Bornology Bundle Filter Manifold Metric Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ}

/-! ### Coefficients of a conformally flat metric -/

/-- **Coefficients of a conformally flat metric.** In a parametrization `φ` of an open subset `U`
of a real inner product space `E`, the metric `u ^ (4 / (dim E - 2)) ⟪·, ·⟫` has coefficients
`u(φ x) ^ (4 / (dim E - 2)) ⟪∂ᵢφ, ∂ⱼφ⟫`. -/
theorem pullbackMetricCoeff_conformallyFlatMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Opens E} {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u U)
    (hpos : ∀ x ∈ U, 0 < u x) {φ : EuclideanSpace ℝ (Fin n) → U} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) φ x) :
    (letI : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E) y) :=
        ⟨(Yamabe.conformallyFlatMetric U u hu hpos).toRiemannianMetric⟩;
      pullbackMetricCoeff 𝓘(ℝ, E) φ x) =
      u (φ x) ^ (4 / ((finrank ℝ E : ℝ) - 2)) •
        Matrix.gram ℝ fun i ↦
          fderiv ℝ (fun y ↦ (φ y : E)) x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [← pullbackMetricCoeff_eq_gram_fderiv]
  let _ : RiemannianBundle (fun y : U ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨(Yamabe.conformallyFlatMetric U u hu hpos).toRiemannianMetric⟩
  ext i j
  have hval : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) (φ x) :=
    contMDiff_subtypeVal.mdifferentiableAt one_ne_zero
  have hcomp (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun y ↦ (φ y : E)) x v =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) (φ x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) φ x v) :=
    mfderiv_comp_apply x hval hφ v
  rw [Matrix.smul_apply, smul_eq_mul, pullbackMetricCoeff_apply, pullbackMetricCoeff_apply,
    (Yamabe.conformallyFlatMetric U u hu hpos).inner_riemannianBundle,
    Yamabe.conformallyFlatMetric_inner]
  exact congrArg₂ (fun v w : TangentSpace 𝓘(ℝ, E) (φ x : E) ↦
    u (φ x) ^ (4 / ((finrank ℝ E : ℝ) - 2)) * inner ℝ v w) (hcomp _).symm (hcomp _).symm

/-! ### The conformal factor -/

/-- The factor `1 + K[h]`, for the Kelvin transform `K[h](x) = ‖x‖ ^ (2 - n) h(x*)`, minus `1`, is a
symbol of order `2 - n` at infinity. -/
private theorem isSymbolAtInfinity_factor_sub_one {k : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiffAt ℝ k h 0) :
    IsSymbolAtInfinity k (2 - n : ℝ) fun x : EuclideanSpace ℝ (Fin n) ↦
      1 + kelvinTransform h x - 1 := by
  simpa [kelvinTransform_apply] using
    isSymbolAtInfinity_norm_rpow_smul_comp_inversion_zero hh (2 - n) 1

/-- **The flux of a conformally flat end.** In dimension `n ≥ 3`, let `h` be continuously
differentiable at the origin. Then the normalized flux of the coefficients
`(1 + K[h]) ^ (4 / (n - 2)) δ_ij` tends to `2 h(0)`, where `K[h](x) = ‖x‖ ^ (2 - n) h(x / ‖x‖²)` is
the Kelvin transform `TauCeti.kelvinTransform h`. -/
theorem tendsto_normalizedCoordinateFlux_one_add_kelvinTransform_rpow (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiffAt ℝ 1 h 0) :
    Tendsto (normalizedCoordinateFlux fun (x : EuclideanSpace ℝ (Fin n)) i j ↦
      if i = j then (1 + kelvinTransform h x) ^ (4 / (n - 2 : ℝ)) else 0)
      atTop (𝓝 (2 * h 0)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := isSymbolAtInfinity_factor_sub_one (k := 1) hh
  -- The gradient of the factor is `h(0) ∇(‖x‖ ^ (2 - n)) + O(‖x‖ ^ (-n))`.
  have hD : (fun x : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (fun y ↦ 1 + kelvinTransform h y) x -
        h 0 • fderiv ℝ (fun y ↦ ‖y‖ ^ (2 - n : ℝ)) x) =o[cobounded _]
      fun x ↦ ‖x‖ ^ (1 - n : ℝ) := by
    have h1 : IsSymbolAtInfinity 1 (2 - n - 1 : ℝ) fun x : EuclideanSpace ℝ (Fin n) ↦
        kelvinTransform h x - ‖x‖ ^ (2 - n : ℝ) * h 0 := by
      simpa [kelvinTransform_apply] using
        isSymbolAtInfinity_norm_rpow_smul_comp_inversion_zero_sub (k := 1) hh (2 - n) 1
    refine (h1.fderiv.isBigO.congr' ?_ EventuallyEq.rfl).trans_isLittleO
      (isLittleO_norm_rpow_norm_rpow_cobounded (by linarith))
    filter_upwards [hs.eventually_differentiableAt le_rfl,
      (isSymbolAtInfinity_norm_rpow (E := EuclideanSpace ℝ (Fin n)) 1 (2 - n)
        ).eventually_differentiableAt le_rfl] with x hx hx'
    have hx1 : DifferentiableAt ℝ (kelvinTransform h) x := by simpa using hx
    rw [fderiv_fun_sub hx1 (hx'.mul_const _), fderiv_mul_const hx', fderiv_const_add]
  have key := tendsto_normalizedCoordinateFlux_rpow_mul_sub hn (4 / (n - 2 : ℝ))
    (u := fun x ↦ 1 + kelvinTransform h x)
    (g := fun _ i j ↦ if i = j then 1 else 0) (c := h 0)
    (.of_forall fun _ _ _ ↦ differentiableAt_const _) (fun _ _ ↦ tendsto_const_nhds)
    (fun i j ↦ by simp)
    ((hs.eventually_differentiableAt le_rfl).mono fun x hx ↦ by simpa using hx)
    hs.isBigO hD
  have hc : (n - 2 : ℝ) * (4 / (n - 2 : ℝ) * h 0) / 2 = 2 * h 0 := by
    have : (n - 2 : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  simpa only [normalizedCoordinateFlux_const, sub_zero, hc, mul_ite, mul_one, mul_zero] using key

/-! ### Conformally flat ends -/

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {R : ℝ} {φ : EuclideanSpace ℝ (Fin n) → M}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Conformally flat ends are asymptotically Euclidean.** In dimension `n ≥ 3`, let `φ` be smooth
and injective with invertible differential on the exterior of a ball, and suppose that near infinity
its metric coefficients are `(1 + K[h]) ^ (4 / (n - 2)) δ_ij`, where `K[h]` is the Kelvin transform
`TauCeti.kelvinTransform h` and `h` is twice continuously differentiable at the origin. Then `φ`,
on the exterior of every sufficiently large ball, is an asymptotically Euclidean end of order
`n - 2`. -/
theorem IsAsymptoticallyEuclideanEnd.eventually_of_pullbackMetricCoeff_eq_smul_one (hn : 3 ≤ n)
    (hφ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ φ (closedBall 0 R)ᶜ)
    (hinj : InjOn φ (closedBall 0 R)ᶜ)
    (hinv : ∀ x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ,
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I φ x).IsInvertible)
    (hh : ContDiffAt ℝ 2 h 0)
    (hg : ∀ᶠ x in cobounded _, pullbackMetricCoeff I φ x =
      (1 + kelvinTransform h x) ^ (4 / (n - 2 : ℝ)) • 1) :
    ∀ᶠ r in atTop, IsAsymptoticallyEuclideanEnd I (n - 2) r φ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine IsAsymptoticallyEuclideanEnd.eventually_of_isSymbolAtInfinity (by omega) hφ hinj hinv
    fun i j ↦ ?_
  -- The factor to the power `4 / (n - 2)`, minus `1`, is again a symbol of order `2 - n`.
  have hs : IsSymbolAtInfinity 2 (2 - n : ℝ) fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 + kelvinTransform h x) ^ (4 / (n - 2 : ℝ)) - 1 := by
    simpa using (isSymbolAtInfinity_factor_sub_one (k := 2) hh).comp_sub (by linarith)
      (g := fun s : ℝ ↦ s ^ (4 / (n - 2 : ℝ)))
      (contDiffAt_id.rpow_const_of_ne one_ne_zero)
  rw [neg_sub]
  have hij := hs.mul (isSymbolAlong_const ((1 : Matrix (Fin n) (Fin n) ℝ) i j))
  rw [add_zero] at hij
  refine IsSymbolAtInfinity.congr hij ?_
  filter_upwards [hg] with x hx
  rw [hx, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, one_mul]

/-- **The mass of a conformally flat end.** In dimension `n ≥ 3`, if the metric coefficients of a
parametrization `φ` are `(1 + K[h]) ^ (4 / (n - 2)) δ_ij` near infinity, where `K[h]` is the Kelvin
transform `TauCeti.kelvinTransform h` and `h` is continuously differentiable at the origin, then the
mass of `φ`, the limit of its normalized fluxes, is `2 h(0)`. -/
theorem tendsto_normalizedCoordinateFlux_of_pullbackMetricCoeff_eq_smul_one (hn : 3 ≤ n)
    (hh : ContDiffAt ℝ 1 h 0)
    (hg : ∀ᶠ x in cobounded _, pullbackMetricCoeff I φ x =
      (1 + kelvinTransform h x) ^ (4 / (n - 2 : ℝ)) • 1) :
    Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ)) atTop (𝓝 (2 * h 0)) := by
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall
    (0 : EuclideanSpace ℝ (Fin n))).eventually_iff.1 hg
  refine (tendsto_normalizedCoordinateFlux_one_add_kelvinTransform_rpow hn hh).congr'
    (normalizedCoordinateFlux_eventuallyEq_of_eqOn (R := R) fun x hx ↦ ?_)
  rw [hR (by simpa using hx)]
  ext i j
  simp [Matrix.one_apply]

end End

end TauCeti
