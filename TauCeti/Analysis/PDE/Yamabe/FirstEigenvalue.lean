/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Subcritical
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.Strong.Elliptic
import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.GroundState
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Order.Filter.Extr

/-!
# The bottom of the spectrum of the conformal Laplacian

Let `(M, g)` be a closed smooth Riemannian manifold of dimension `n`, with conformal Laplacian
`L_g = aₙ Δ⁺_g + Scal_g` and weak energy form `E_g(w, w) = aₙ ∫ |∇w|² dV + ∫ Scal_g w² dV` on
`H¹(M)` (`TauCeti.Yamabe.energyForm`). At the exponent `q = 2` the subcritical Yamabe quotient is
the **Rayleigh quotient** of `L_g`,

`Q²(w) = E_g(w, w) / ‖w‖²_{L²}` (`TauCeti.Yamabe.subcriticalYamabeQuotient_two`),

and its infimum over nonzero `w ∈ H¹(M)` is the variational form of the first eigenvalue
`λ₁(L_g)` of `L_g` (`TauCeti.Yamabe.firstEigenvalue`), equal to the subcritical Yamabe constant at
`q = 2` (`firstEigenvalue_eq_sInf_subcriticalYamabeQuotient_two`). This file develops the
properties of `λ₁(L_g)`:

* **The Rayleigh inequality** `λ₁ ‖w‖²_{L²} ≤ E_g(w, w)` for every `w ∈ H¹(M)`
  (`firstEigenvalue_mul_le_energyForm`), and `λ₁` is the largest such constant on a nonempty `M`
  (`le_firstEigenvalue_iff`).
* **Minimizers are exactly the weak eigenfunctions.** `E_g(w, w) = λ₁ ‖w‖²_{L²}` if and only if
  `E_g(w, v) = λ₁ ⟪w, v⟫_{L²}` for every `v ∈ H¹(M)`
  (`energyForm_self_eq_firstEigenvalue_mul_iff`): for a minimizer, the quadratic
  `t ↦ E_g(w + t v, w + t v) - λ₁ ‖w + t v‖²_{L²}` is nonnegative and vanishes at `t = 0`.
* **Positive eigenfunctions.** If a smooth positive `u` solves `L_g u = c u`, then `c = λ₁`
  (`firstEigenvalue_eq_of_conformalLaplacian_eq_mul`). Writing a smooth `φ` as
  `u v`, the pointwise identity `|∇(u v)|² = ⟪∇(u v²), ∇u⟫ + u² |∇v|²` gives
  `E_g(φ, φ) ≥ E_g(u v², u) = c ‖φ‖²_{L²}`, and density of smooth functions extends this to
  `H¹(M)`.
* **The mean scalar curvature bounds `λ₁`.** On a nonempty `M`, testing with the constant function
  gives `λ₁ ≤ ∫ Scal_g dV / Vol(M, g)`
  (`firstEigenvalue_le_integral_scalarCurvature_div`), with equality exactly when
  `Scal_g` is constant (`firstEigenvalue_eq_integral_scalarCurvature_div_iff`).
  If `Scal_g` is constant, then the constant function is a positive eigenfunction. Conversely, in
  the equality case the constant function is a minimizer, hence a weak eigenfunction, and
  `L_g 1 = Scal_g`.
* **The sign of the Yamabe invariant.** In dimension `n > 2`, the Yamabe invariant
  `Y = inf {Q_g(w) | w ≠ 0}` has the sign of `λ₁(L_g)` (`sign_sInf_weakYamabeQuotient_eq`), by
  `TauCeti.Yamabe.sign_sInf_subcriticalYamabeQuotient_eq` at the exponents `pₙ` and `2`.
* **The infimum is attained.** In dimension `n > 2` on a nonempty `M`, `λ₁` is the least Rayleigh
  quotient (`isLeast_firstEigenvalue`), by the subcritical direct method at the exponent `2`.
* **The first eigenfunction.** On a connected `M` of dimension `n > 2`, `λ₁` has a smooth
  eigenfunction `φ` that is positive everywhere, and `λ₁` is simple: the smooth solutions of
  `L_g u = λ₁ u` and the weak eigenfunctions in `H¹(M)` are exactly the multiples of `φ`
  (`exists_pos_conformalLaplacian_eq_firstEigenvalue_mul`). Since
  `L_g = aₙ (Δ⁺ + Scal_g / aₙ)`, this is the principal eigenfunction of the Schrödinger operator
  `Δ⁺ + Scal_g / aₙ` (`TauCeti.Manifold.exists_pos_eigenfunction_neg_laplaceBeltrami_add`), and
  `λ₁ = aₙ μ₁(Δ⁺ + Scal_g / aₙ)`. Elliptic regularity makes every weak eigenfunction of `L_g`
  smooth (`exists_eq_ofSmooth_and_conformalLaplacian_eq_mul`).
* **The maximum principle when `λ₁ > 0`.** On a connected `M` of dimension `n > 2` with `λ₁ > 0`,
  a `C²` function `u` with `L_g u ≥ 0` is nonnegative
  (`nonneg_of_conformalLaplacian_nonneg`), and positive everywhere unless it vanishes
  identically (`pos_of_conformalLaplacian_nonneg`). If `t` is the least value of `u / φ` and
  `t < 0`, then `u - t φ ≥ 0` vanishes somewhere while `L_g (u - t φ) > 0`, which the strong
  maximum principle `TauCeti.Manifold.pos_of_laplaceBeltrami_le_mul` excludes.
* **The positive case of the Yamabe trichotomy.** On a connected closed manifold of dimension
  `n > 2`, the Yamabe invariant `Y(M, [g])` of a smooth metric `g` is positive if and only if
  `[g]` contains a metric of positive scalar curvature
  (`sInf_weakYamabeQuotient_pos_iff_exists_mem_conformalClass_hasPositiveScalarCurvature`); the
  implication from positive scalar curvature needs only `M` nonempty
  (`sInf_weakYamabeQuotient_pos_of_exists_mem_conformalClass_hasPositiveScalarCurvature`). If
  `Y(M, [g]) > 0`, then `λ₁ > 0`, and for the positive first eigenfunction `φ` the metric
  `φ ^ (4 / (n - 2)) g` has scalar curvature `λ₁ φ ^ (-4 / (n - 2)) > 0`.

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), 37–91.
* L. C. Evans, *Partial Differential Equations*, Section 6.5.1 (the variational principle for the
  principal eigenvalue).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 3.5 (the strong maximum principle).
-/

public section

open Bundle MeasureTheory Module Set TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
/-- **The Rayleigh quotient of the conformal Laplacian.** At the exponent `2`, the subcritical
Yamabe quotient of `w ∈ H¹(M)` is `E_g(w, w) / ‖w‖²_{L²}`. -/
theorem subcriticalYamabeQuotient_two (w : SobolevH1 I M) :
    subcriticalYamabeQuotient I 2 w = energyForm I w w / ‖SobolevH1.toLp w‖ ^ 2 := by
  rw [subcriticalYamabeQuotient_def, div_self two_ne_zero, Real.rpow_one]
  simp only [Real.rpow_two, sq_abs, SobolevH1.integral_toLp_sq_eq_norm_sq]

variable (I M) in
/-- The **first eigenvalue** `λ₁(L_g)` of the conformal Laplacian `L_g = aₙ Δ⁺_g + Scal_g`: the
infimum of its Rayleigh quotient `E_g(w, w) / ‖w‖²_{L²}` over nonzero `w ∈ H¹(M)`. -/
def firstEigenvalue : ℝ :=
  sInf ((fun w : SobolevH1 I M ↦ energyForm I w w / ‖SobolevH1.toLp w‖ ^ 2) '' {w | w ≠ 0})

omit [I.Boundaryless] in
variable (I M) in
/-- Unfolding lemma for `TauCeti.Yamabe.firstEigenvalue`. -/
theorem firstEigenvalue_def :
    firstEigenvalue I M =
      sInf ((fun w : SobolevH1 I M ↦ energyForm I w w / ‖SobolevH1.toLp w‖ ^ 2) '' {w | w ≠ 0}) :=
  (rfl)

omit [I.Boundaryless] in
variable (I M) in
/-- The first eigenvalue of the conformal Laplacian is the subcritical Yamabe constant at the
exponent `2`. -/
theorem firstEigenvalue_eq_sInf_subcriticalYamabeQuotient_two :
    firstEigenvalue I M = sInf (subcriticalYamabeQuotient I 2 '' {w : SobolevH1 I M | w ≠ 0}) := by
  rw [firstEigenvalue_def]
  simp only [subcriticalYamabeQuotient_two]

/-- **The Rayleigh inequality.** On a closed manifold, the first eigenvalue `λ₁` of the conformal
Laplacian satisfies `λ₁ ‖w‖²_{L²} ≤ E_g(w, w)` for every `w ∈ H¹(M)`. -/
theorem firstEigenvalue_mul_le_energyForm (w : SobolevH1 I M) :
    firstEigenvalue I M * ‖SobolevH1.toLp w‖ ^ 2 ≤ energyForm I w w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  -- The Rayleigh quotients are bounded below by `-K` whenever `Scal_g ≥ -K`.
  obtain ⟨K, -, hS⟩ :=
    (CovariantDerivative.leviCivitaConnection I M).exists_nonneg_forall_neg_le_scalarCurvature
  rw [firstEigenvalue_def, ← le_div_iff₀ (pow_pos (SobolevH1.norm_toLp_pos_iff.2 hw) 2)]
  refine csInf_le ⟨-K, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (le_div_iff₀ (pow_pos (SobolevH1.norm_toLp_pos_iff.2 hv) 2)).2
    (neg_mul_norm_toLp_sq_le_energyForm hS v)

/-- **The variational characterization of the first eigenvalue.** On a nonempty closed manifold, a
real number `c` is at most the first eigenvalue `λ₁` of the conformal Laplacian if and only if
`c ‖w‖²_{L²} ≤ E_g(w, w)` for every `w ∈ H¹(M)`. -/
theorem le_firstEigenvalue_iff [Nonempty M] {c : ℝ} :
    c ≤ firstEigenvalue I M ↔
      ∀ w : SobolevH1 I M, c * ‖SobolevH1.toLp w‖ ^ 2 ≤ energyForm I w w := by
  refine ⟨fun h w ↦ (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
    (firstEigenvalue_mul_le_energyForm w), fun h ↦ ?_⟩
  rw [firstEigenvalue_def]
  exact le_csInf ⟨_, _, SobolevH1.ofSmooth_one_ne_zero, rfl⟩ fun _ ⟨w, hw, hw'⟩ ↦ hw' ▸
    (le_div_iff₀ (pow_pos (SobolevH1.norm_toLp_pos_iff.2 hw) 2)).2 (h w)

/-- **Rayleigh minimizers are exactly the weak eigenfunctions.** On a closed manifold,
`w ∈ H¹(M)` attains the first eigenvalue `λ₁` of the conformal Laplacian,
`E_g(w, w) = λ₁ ‖w‖²_{L²}`, if and only if it weakly solves `L_g w = λ₁ w`, that is
`E_g(w, v) = λ₁ ⟪w, v⟫_{L²}` for every `v ∈ H¹(M)`. -/
theorem energyForm_self_eq_firstEigenvalue_mul_iff {w : SobolevH1 I M} :
    energyForm I w w = firstEigenvalue I M * ‖SobolevH1.toLp w‖ ^ 2 ↔
      ∀ v : SobolevH1 I M,
        energyForm I w v = firstEigenvalue I M * inner ℝ (SobolevH1.toLp w) (SobolevH1.toLp v) := by
  refine ⟨fun hw v ↦ ?_, fun h ↦ by rw [h, real_inner_self_eq_norm_sq]⟩
  set l := firstEigenvalue I M
  set a := energyForm I v v - l * ‖SobolevH1.toLp v‖ ^ 2
  set b := 2 * (energyForm I w v - l * inner ℝ (SobolevH1.toLp w) (SobolevH1.toLp v))
  -- The Rayleigh inequality along the line `w + t v` is a nonnegative quadratic in `t` that
  -- vanishes at `t = 0`, so its linear coefficient vanishes.
  have hquad (t : ℝ) : 0 ≤ a * (t * t) + b * t + 0 := by
    have h := firstEigenvalue_mul_le_energyForm (w + t • v)
    rw [← real_inner_self_eq_norm_sq] at h hw
    simp only [a, b, ← real_inner_self_eq_norm_sq, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (SobolevH1.toLp v), energyForm_comm v w] at h ⊢
    nlinarith [h, hw]
  have hb : b = 0 := by
    have h := discrim_le_zero hquad
    rw [discrim, mul_zero, sub_zero] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg b))
  simp only [b, mul_eq_zero, two_ne_zero, false_or, sub_eq_zero] at hb
  exact hb

/-! ### Positive eigenfunctions -/

/-- If `L_g u = c u`, then `E_g(v, u) = c ⟪v, u⟫_{L²}` for every `v ∈ H¹(M)`. -/
private theorem energyForm_ofSmooth_eq_mul_inner {u : C^∞⟮I, M; ℝ⟯} {c : ℝ}
    (hc : ∀ x, conformalLaplacian I u x = c * u x) (v : SobolevH1 I M) :
    energyForm I v (SobolevH1.ofSmooth u) =
      c * inner ℝ (SobolevH1.toLp v) (SobolevH1.toLp (SobolevH1.ofSmooth u)) := by
  rw [energyForm_ofSmooth_right, SobolevH1.inner_toLp_ofSmooth_right, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [hc]
  ring

/-- **Positive eigenfunctions bound the energy below.** If `u` is smooth and positive with
`L_g u = c u`, then `c ‖φ‖²_{L²} ≤ E_g(φ, φ)` for every smooth `φ`. -/
private theorem mul_norm_toLp_sq_le_energyForm_ofSmooth {u : C^∞⟮I, M; ℝ⟯} (hu : ∀ x, 0 < u x)
    {c : ℝ} (hc : ∀ x, conformalLaplacian I u x = c * u x) (φ : C^∞⟮I, M; ℝ⟯) :
    c * ‖SobolevH1.toLp (SobolevH1.ofSmooth φ)‖ ^ 2 ≤
      energyForm I (SobolevH1.ofSmooth φ) (SobolevH1.ofSmooth φ) := by
  set S := (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
  set a := conformalCoefficient (finrank ℝ E)
  have hv : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ φ x / u x :=
    φ.contMDiff.div₀ u.contMDiff fun x ↦ (hu x).ne'
  let v : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ φ x / u x, hv⟩
  have hφ : φ = u * v := ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coeFn_mk, mul_div_cancel₀ _ (hu x).ne']
  have hd (f : C^∞⟮I, M; ℝ⟯) : MDifferentiable I 𝓘(ℝ) f := f.contMDiff.mdifferentiable (by simp)
  have hint (f g : C^∞⟮I, M; ℝ⟯) : Integrable (fun x ↦ a * inner ℝ (mgradient I f x)
      (mgradient I g x) + S x * (f x * g x)) (riemannianVolume I M) :=
    ((continuous_const.mul (continuous_inner_mgradient (f.contMDiff.of_le (by simp))
      (g.contMDiff.of_le (by simp)))).add
      ((CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature.mul
        ((map_continuous f).mul (map_continuous g)))).integrable_of_compactSpace
  -- Write `φ = u v`. Then `E_g(u v², u) = c ∫ u² v² dV`, and pointwise
  -- `|∇(u v)|² = ⟪∇(u v²), ∇u⟫ + u² |∇v|²`, so `E_g(u v², u) ≤ E_g(φ, φ)`.
  calc c * ‖SobolevH1.toLp (SobolevH1.ofSmooth φ)‖ ^ 2 =
      energyForm I (SobolevH1.ofSmooth (u * (v * v))) (SobolevH1.ofSmooth u) := by
        rw [energyForm_ofSmooth_eq_mul_inner hc, SobolevH1.inner_toLp_ofSmooth,
          ← real_inner_self_eq_norm_sq, SobolevH1.inner_toLp_ofSmooth, hφ]
        simp only [ContMDiffMap.coe_mul, Pi.mul_apply]
        congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by ring)
    _ ≤ energyForm I (SobolevH1.ofSmooth φ) (SobolevH1.ofSmooth φ) := by
        rw [energyForm_ofSmooth, energyForm_ofSmooth]
        refine integral_mono (hint _ _) (hint _ _) fun x ↦ ?_
        rw [hφ]
        simp only [ContMDiffMap.coe_mul]
        rw [mgradient_mul (hd u) ((hd v).mul (hd v)), mgradient_mul (hd v) (hd v),
          mgradient_mul (hd u) (hd v)]
        simp only [Pi.mul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (mgradient I u x),
          norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        nlinarith [mul_nonneg (conformalCoefficient_nonneg (finrank ℝ E))
          (mul_nonneg (sq_nonneg (u x)) (sq_nonneg ‖mgradient I v x‖))]

/-- **The eigenvalue of a positive eigenfunction is the first eigenvalue.** On a nonempty closed
manifold, if a smooth positive function `u` satisfies `L_g u = c u`, then `c` is the first
eigenvalue `λ₁` of the conformal Laplacian. -/
theorem firstEigenvalue_eq_of_conformalLaplacian_eq_mul [Nonempty M] {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    {c : ℝ} (hc : ∀ x, conformalLaplacian I u x = c * u x) :
    firstEigenvalue I M = c := by
  let U : C^∞⟮I, M; ℝ⟯ := ⟨u, hu⟩
  -- By density of smooth functions, `c ‖w‖²_{L²} ≤ E_g(w, w)` on all of `H¹(M)`.
  have hle (w : SobolevH1 I M) : c * ‖SobolevH1.toLp w‖ ^ 2 ≤ energyForm I w w := by
    induction w using SobolevH1.induction_on with
    | hp => exact isClosed_le (by fun_prop) ((energyForm I).continuous₂.comp
        (continuous_id.prodMk continuous_id))
    | h φ => exact mul_norm_toLp_sq_le_energyForm_ofSmooth (u := U) hu_pos hc φ
  have hU0 : SobolevH1.ofSmooth U ≠ 0 := SobolevH1.ofSmooth_eq_zero_iff.not.2
    fun h ↦ (hu_pos (Classical.arbitrary M)).ne' <| by
      simpa [U] using congrArg (· (Classical.arbitrary M)) h
  refine le_antisymm ?_ (le_firstEigenvalue_iff.2 hle)
  have h := firstEigenvalue_mul_le_energyForm (SobolevH1.ofSmooth U)
  rw [energyForm_ofSmooth_eq_mul_inner (u := U) hc, real_inner_self_eq_norm_sq] at h
  exact le_of_mul_le_mul_right h (pow_pos (SobolevH1.norm_toLp_pos_iff.2 hU0) 2)

/-! ### The mean scalar curvature -/

omit [I.Boundaryless] in
/-- The weak energy of the constant function `1` is the total scalar curvature. -/
private theorem energyForm_ofSmooth_one_self :
    energyForm I (SobolevH1.ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) (SobolevH1.ofSmooth 1) =
      ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x
        ∂riemannianVolume I M := by
  rw [energyForm_ofSmooth_self]
  simp [ContMDiffMap.coe_one, Pi.one_def, mgradient_const]

/-- **The mean scalar curvature bounds the bottom of the spectrum.** On a nonempty closed manifold,
the first eigenvalue `λ₁` of the conformal Laplacian is at most the mean scalar curvature
`∫ Scal_g dV / Vol(M, g)`. -/
theorem firstEigenvalue_le_integral_scalarCurvature_div [Nonempty M] :
    firstEigenvalue I M ≤
      (∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x
        ∂riemannianVolume I M) / riemannianTotalVolume I M := by
  rw [le_div_iff₀ riemannianTotalVolume_pos, ← SobolevH1.norm_toLp_ofSmooth_one_sq,
    ← energyForm_ofSmooth_one_self]
  exact firstEigenvalue_mul_le_energyForm _

/-- **Equality case of the mean scalar curvature bound.** On a nonempty closed manifold, the first
eigenvalue `λ₁` of the conformal Laplacian equals the mean scalar curvature
`∫ Scal_g dV / Vol(M, g)` if and only if `Scal_g` is constant. -/
theorem firstEigenvalue_eq_integral_scalarCurvature_div_iff [Nonempty M] :
    firstEigenvalue I M =
        (∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x
          ∂riemannianVolume I M) / riemannianTotalVolume I M ↔
      ∃ c : ℝ, ∀ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = c := by
  set S := (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
  set l := firstEigenvalue I M
  have hV := riemannianTotalVolume_pos (I := I) (M := M)
  have hS : Continuous S :=
    (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature
  constructor
  · intro h
    -- The constant function `1` attains `λ₁`, so it is a weak eigenfunction: `∫ Scal φ = λ₁ ∫ φ`.
    have h1 : energyForm I (SobolevH1.ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) (SobolevH1.ofSmooth 1) =
        l * ‖SobolevH1.toLp (SobolevH1.ofSmooth (1 : C^∞⟮I, M; ℝ⟯))‖ ^ 2 := by
      rw [energyForm_ofSmooth_one_self, SobolevH1.norm_toLp_ofSmooth_one_sq, h,
        div_mul_cancel₀ _ hV.ne']
    have hcont : Continuous fun x ↦ S x - l := hS.sub continuous_const
    have hae : ∀ᵐ x ∂riemannianVolume I M, S x - l = 0 := by
      refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hcont.locallyIntegrable
        fun φ hφ _ ↦ ?_
      let φ' : C^∞⟮I, M; ℝ⟯ := ⟨φ, hφ⟩
      have he := energyForm_self_eq_firstEigenvalue_mul_iff.1 h1 (SobolevH1.ofSmooth φ')
      rw [energyForm_ofSmooth, SobolevH1.inner_toLp_ofSmooth] at he
      simp only [φ', ContMDiffMap.coe_one, Pi.one_def, mgradient_const, Pi.zero_apply,
        inner_zero_left, mul_zero, zero_add, one_mul, ContMDiffMap.coeFn_mk] at he
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub (f := fun x ↦ φ x * S x) (g := fun x ↦ φ x * l)
        (hφ.continuous.mul hS).integrable_of_compactSpace
        (hφ.continuous.mul continuous_const).integrable_of_compactSpace, integral_mul_const,
        sub_eq_zero, mul_comm _ l]
      simpa only [mul_comm (φ _)] using he
    exact ⟨l, fun x ↦ sub_eq_zero.1 (congrFun ((hcont.ae_eq_iff_eq _ continuous_zero).1 hae) x)⟩
  · rintro ⟨c, hc⟩
    have hmean : (∫ x, S x ∂riemannianVolume I M) / riemannianTotalVolume I M = c := by
      simp only [hc, integral_const_riemannianVolume, mul_div_cancel_right₀ _ hV.ne']
    -- The constant function `1` is a positive eigenfunction: `L_g 1 = Scal_g = c`.
    rw [hmean]
    exact firstEigenvalue_eq_of_conformalLaplacian_eq_mul contMDiff_const
      (fun _ ↦ one_pos) fun x ↦ by rw [conformalLaplacian_const, mul_one, mul_one]; exact hc x

/-- **The sign of the Yamabe invariant is the sign of the first eigenvalue.** On a closed manifold
of dimension `n > 2`, the Yamabe invariant `Y = inf {Q_g(w) | w ≠ 0}` has the same sign as the
first eigenvalue `λ₁` of the conformal Laplacian. -/
theorem sign_sInf_weakYamabeQuotient_eq (hn : 2 < finrank ℝ E) :
    SignType.sign (sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0})) =
      SignType.sign (firstEigenvalue I M) := by
  have hp := two_lt_criticalExponent hn
  rw [firstEigenvalue_eq_sInf_subcriticalYamabeQuotient_two,
    ← funext (subcriticalYamabeQuotient_criticalExponent (I := I) (M := M))]
  exact sign_sInf_subcriticalYamabeQuotient_eq hp.le le_rfl le_rfl hp.le

/-! ### The first eigenfunction -/

/-- **The first eigenvalue is the least Rayleigh quotient.** On a nonempty closed manifold of
dimension `n > 2`, the infimum `λ₁` of the Rayleigh quotient `E_g(w, w) / ‖w‖²_{L²}` of the
conformal Laplacian over nonzero `w ∈ H¹(M)` is attained. -/
theorem isLeast_firstEigenvalue [Nonempty M] (hn : 2 < finrank ℝ E) :
    IsLeast ((fun w : SobolevH1 I M ↦ energyForm I w w / ‖SobolevH1.toLp w‖ ^ 2) '' {w | w ≠ 0})
      (firstEigenvalue I M) := by
  have hp := two_lt_criticalExponent hn
  -- The Rayleigh quotient is the subcritical Yamabe quotient at the exponent `2`, whose infimum
  -- is attained by the direct method.
  obtain ⟨w, -, hwN, hmin⟩ := exists_isMinOn_subcriticalYamabeQuotient (I := I) (M := M) le_rfl hp
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hwN
  have hY := (isMinOn_iff_eq_csInf hw (bddBelow_image_subcriticalYamabeQuotient le_rfl hp.le)).1
    hmin
  rw [← firstEigenvalue_eq_sInf_subcriticalYamabeQuotient_two, subcriticalYamabeQuotient_two]
    at hY
  refine ⟨⟨w, hw, hY⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (le_div_iff₀ (pow_pos (SobolevH1.norm_toLp_pos_iff.2 hv) 2)).2
    (firstEigenvalue_mul_le_energyForm v)

/-- **Elliptic regularity for eigenfunctions of the conformal Laplacian.** On a closed manifold of
dimension `n > 2`, if `w ∈ H¹(M)` weakly solves `L_g w = c w` against smooth test functions, that
is `E_g(w, ψ) = c ⟪w, ψ⟫_{L²}` for every smooth `ψ`, then `w` is a smooth function `u` with
`L_g u = c u` everywhere. -/
theorem exists_eq_ofSmooth_and_conformalLaplacian_eq_mul (hn : 2 < finrank ℝ E) {c : ℝ}
    {w : SobolevH1 I M}
    (hw : ∀ ψ : C^∞⟮I, M; ℝ⟯, energyForm I w (SobolevH1.ofSmooth ψ) =
      c * inner ℝ (SobolevH1.toLp w) (SobolevH1.toLp (SobolevH1.ofSmooth ψ))) :
    ∃ u : C^∞⟮I, M; ℝ⟯, w = SobolevH1.ofSmooth u ∧ ∀ x, conformalLaplacian I u x = c * u x := by
  set a := conformalCoefficient (finrank ℝ E)
  have ha : a ≠ 0 := (conformalCoefficient_pos hn).ne'
  set S := (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
  -- Divided by `aₙ`, the weak equation is that of the Schrödinger operator `Δ⁺ + Scal_g / aₙ`
  -- with eigenvalue `c / aₙ`, to which elliptic regularity applies.
  have hV : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ S x / a :=
    (CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature.div_const a
  have hmem := hV.continuous.memLp_top_of_hasCompactSupport (.of_compactSpace _)
    (riemannianVolume I M)
  obtain ⟨u, rfl, hu⟩ := exists_ofSmooth_of_weakSchrodingerEigenfunction hV _ hmem.coeFn_toLp
    (lam := c / a) fun ψ ↦ by
      have hP : SobolevH1.potentialForm (hmem.toLp _) w (SobolevH1.ofSmooth ψ) =
          a⁻¹ * ∫ x, S x * SobolevH1.toLp w x * SobolevH1.toLp (SobolevH1.ofSmooth ψ) x
            ∂riemannianVolume I M := by
        rw [SobolevH1.potentialForm_apply, ← integral_const_mul]
        exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by
          dsimp only at hx ⊢
          rw [hx]
          ring)
      have h := hw ψ
      rw [energyForm_apply] at h
      rw [hP]
      field_simp
      linear_combination h
  refine ⟨u, rfl, fun x ↦ ?_⟩
  have h := hu x
  rw [conformalLaplacian_def]
  field_simp at h
  linear_combination h

/-- **The first eigenfunction of the conformal Laplacian.** On a closed connected manifold of
dimension `n > 2`, the first eigenvalue `λ₁` of the conformal Laplacian `L_g` has a smooth
eigenfunction `φ` which is positive everywhere, and `λ₁` is simple: the smooth solutions of
`L_g u = λ₁ u` are the constant multiples of `φ`, and so are the weak solutions `w ∈ H¹(M)`,
those with `E_g(w, v) = λ₁ ⟪w, v⟫_{L²}` for every `v ∈ H¹(M)`. -/
theorem exists_pos_conformalLaplacian_eq_firstEigenvalue_mul [ConnectedSpace M]
    (hn : 2 < finrank ℝ E) :
    ∃ φ : C^∞⟮I, M; ℝ⟯, (∀ x, 0 < φ x) ∧
      (∀ x, conformalLaplacian I φ x = firstEigenvalue I M * φ x) ∧
      (∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u →
        (∀ x, conformalLaplacian I u x = firstEigenvalue I M * u x) → ∃ c : ℝ, u = c • ⇑φ) ∧
      ∀ w : SobolevH1 I M,
        (∀ v : SobolevH1 I M, energyForm I w v =
            firstEigenvalue I M * inner ℝ (SobolevH1.toLp w) (SobolevH1.toLp v)) ↔
          ∃ c : ℝ, w = c • SobolevH1.ofSmooth φ := by
  set a := conformalCoefficient (finrank ℝ E)
  have ha : 0 < a := conformalCoefficient_pos hn
  have hL := conformalLaplacian_eq_mul_neg_laplaceBeltrami_add I (M := M) hn
  -- `L_g = aₙ (Δ⁺ + Scal_g / aₙ)`, so the principal eigenfunction of `Δ⁺ + Scal_g / aₙ`, with
  -- eigenvalue `μ`, is a positive eigenfunction of `L_g` with eigenvalue `aₙ μ = λ₁`.
  obtain ⟨μ, φ, hφs, hφpos, hφ, hsimple, -⟩ := exists_pos_eigenfunction_neg_laplaceBeltrami_add
    (I := I) ((CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature.div_const a)
  have hLφ (x : M) : conformalLaplacian I φ x = a * μ * φ x := by
    rw [hL, hφ x, mul_assoc]
  have hlam : firstEigenvalue I M = a * μ :=
    firstEigenvalue_eq_of_conformalLaplacian_eq_mul hφs hφpos hLφ
  have hsmooth (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
      (hLu : ∀ x, conformalLaplacian I u x = firstEigenvalue I M * u x) :
      ∃ c : ℝ, u = c • φ :=
    hsimple u hu fun x ↦ mul_left_cancel₀ ha.ne' <| by rw [← hL, hLu x, hlam, mul_assoc]
  let Φ : C^∞⟮I, M; ℝ⟯ := ⟨φ, hφs⟩
  refine ⟨Φ, hφpos, fun x ↦ hlam ▸ hLφ x, hsmooth, fun w ↦ ⟨fun hw ↦ ?_, ?_⟩⟩
  · -- A weak eigenfunction is smooth by elliptic regularity, and then a multiple of `φ`.
    obtain ⟨u, rfl, hu⟩ := exists_eq_ofSmooth_and_conformalLaplacian_eq_mul hn fun ψ ↦ hw _
    obtain ⟨c, hc⟩ := hsmooth u u.contMDiff hu
    refine ⟨c, ?_⟩
    rw [← map_smul]
    exact congrArg _ (ContMDiffMap.ext fun x ↦ congrFun hc x)
  · -- `E_g(c φ, v) = c ∫ v L_g φ dV = c λ₁ ⟪φ, v⟫_{L²}`.
    rintro ⟨c, rfl⟩ v
    simp only [map_smul, smul_apply, smul_eq_mul, inner_smul_left, conj_trivial]
    rw [energyForm_comm, energyForm_ofSmooth_eq_mul_inner (u := Φ) (fun x ↦ hlam ▸ hLφ x),
      real_inner_comm]
    ring

/-- **The maximum principle for the conformal Laplacian.** On a closed connected manifold of
dimension `n > 2` whose first eigenvalue `λ₁` is positive, a `C²` function `u` with `L_g u ≥ 0`
is nonnegative. -/
theorem nonneg_of_conformalLaplacian_nonneg [ConnectedSpace M] (hn : 2 < finrank ℝ E)
    (hlam : 0 < firstEigenvalue I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hLu : ∀ x, 0 ≤ conformalLaplacian I u x) (x : M) : 0 ≤ u x := by
  set S := (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
  have hc : Continuous fun y ↦ S y / conformalCoefficient (finrank ℝ E) :=
    (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature.div_const _
  obtain ⟨φ, hφpos, hφ, -, -⟩ :=
    exists_pos_conformalLaplacian_eq_firstEigenvalue_mul (I := I) (M := M) hn
  have hφ2 : ContMDiff I 𝓘(ℝ) 2 φ := φ.contMDiff.of_le (by simp)
  -- Let `t` be the least value of `u / φ`, so that `t φ ≤ u`. It suffices that `t ≥ 0`.
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hu.continuous.div (map_continuous φ) fun y ↦ (hφpos y).ne').continuousOn
  set t := u x₀ / φ x₀
  have hle (y : M) : t * φ y ≤ u y :=
    (le_div_iff₀ (hφpos y)).1 (isMinOn_iff.1 hx₀ y (mem_univ y))
  refine (mul_nonneg ?_ (hφpos x).le).trans (hle x)
  by_contra! ht
  -- Otherwise `w = u - t φ ≥ 0` vanishes at `x₀` and has `L_g w = L_g u - t λ₁ φ > 0`.
  set w : M → ℝ := u - t • ⇑φ
  have hw2 : ContMDiff I 𝓘(ℝ) 2 w := hu.sub (hφ2.const_smul t)
  have hw0 (y : M) : 0 ≤ w y := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
    exact hle y
  have hLw (y : M) : conformalLaplacian I w y =
      conformalLaplacian I u y - t * firstEigenvalue I M * φ y := by
    have hw : w = u + (-t) • ⇑φ := by simp [w, sub_eq_add_neg]
    rw [hw, conformalLaplacian_add I hu (hφ2.const_smul _), conformalLaplacian_smul I _ hφ2, hφ y]
    ring
  have hLw_pos (y : M) : 0 < conformalLaplacian I w y := by
    rw [hLw]
    nlinarith [hLu y, mul_pos (mul_pos (neg_pos.2 ht) hlam) (hφpos y)]
  have hwx₀ : w x₀ = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t, div_mul_cancel₀ _ (hφpos x₀).ne',
      sub_self]
  -- By the strong maximum principle `w` vanishes identically, contradicting `L_g w > 0`.
  have hwz : w = 0 := funext fun y ↦ le_antisymm (not_lt.1 fun hy ↦
    (pos_of_laplaceBeltrami_le_mul hw2 hc hw0
      (fun z ↦ laplaceBeltrami_le_of_conformalLaplacian_nonneg hn (hLw_pos z).le) hy x₀).ne'
      hwx₀) (hw0 y)
  have h := hLw_pos x₀
  rw [hwz, conformalLaplacian_zero] at h
  exact lt_irrefl 0 h

/-- **The strong maximum principle for the conformal Laplacian.** On a closed connected manifold
of dimension `n > 2` whose first eigenvalue `λ₁` is positive, a `C²` function `u` with
`L_g u ≥ 0` that does not vanish identically is positive everywhere. -/
theorem pos_of_conformalLaplacian_nonneg [ConnectedSpace M] (hn : 2 < finrank ℝ E)
    (hlam : 0 < firstEigenvalue I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hLu : ∀ x, 0 ≤ conformalLaplacian I u x) {p : M} (hp : u p ≠ 0) (x : M) : 0 < u x := by
  have hnonneg := nonneg_of_conformalLaplacian_nonneg hn hlam hu hLu
  exact pos_of_laplaceBeltrami_le_mul hu
    ((CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature.div_const _) hnonneg
    (fun y ↦ laplaceBeltrami_le_of_conformalLaplacian_nonneg hn (hLu y))
    ((hnonneg p).lt_of_ne' hp) x

end TauCeti.Yamabe

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]

/-! ### Positive Yamabe invariant and positive scalar curvature

Here the metric `g` is an ordinary (implicit) argument rather than a `RiemannianBundle` instance,
acting through the copy `TauCeti.WithMetric g` of `M`, so no Riemannian metric instance is fixed
on `M` itself. -/

/-- **A positive scalar curvature metric in the conformal class makes the Yamabe invariant
positive.** On a nonempty closed manifold of dimension `n > 2`, if the conformal class of a smooth
metric `g` contains a metric of positive scalar curvature, then `Y(M, [g]) > 0`. -/
theorem sInf_weakYamabeQuotient_pos_of_exists_mem_conformalClass_hasPositiveScalarCurvature
    [Nonempty M] (hn : 2 < finrank ℝ E)
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (h : ∃ g' ∈ g.conformalClass, g'.HasPositiveScalarCurvature) :
    0 < sInf (weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g) | w ≠ 0}) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨g', hg', hS⟩ := h
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    instIsContMDiffRiemannianBundle g'
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric
  rw [← sInf_weakYamabeQuotient_eq_of_mem_conformalClass (by omega) hg',
    sInf_weakYamabeQuotient_eq_of_riemannianIsometry (WithMetric.riemannianIsometry g')]
  exact sInf_weakYamabeQuotient_pos_of_scalarCurvature_pos hn fun x ↦ by
    rw [← g'.scalarCurvature_def x]
    exact (ContMDiffRiemannianMetric.hasPositiveScalarCurvature_iff g').1 hS x

/-- **The positive case of the Yamabe trichotomy.** On a connected closed manifold of dimension
`n > 2`, the Yamabe invariant `Y(M, [g])` of a smooth metric `g` is positive if and only if the
conformal class of `g` contains a metric of positive scalar curvature. -/
theorem sInf_weakYamabeQuotient_pos_iff_exists_mem_conformalClass_hasPositiveScalarCurvature
    [ConnectedSpace M] (hn : 2 < finrank ℝ E)
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} :
    0 < sInf (weakYamabeQuotient I '' {w : SobolevH1 I (WithMetric g) | w ≠ 0}) ↔
      ∃ g' ∈ g.conformalClass, g'.HasPositiveScalarCurvature := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  constructor
  · intro hY
    -- Install `g` on `M`, where the Yamabe invariant is the one of `WithMetric g`.
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      instIsContMDiffRiemannianBundle g
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    rw [sInf_weakYamabeQuotient_eq_of_riemannianIsometry (WithMetric.riemannianIsometry g)] at hY
    -- The first eigenvalue of `L_g` has the sign of the Yamabe invariant.
    have hlam : 0 < firstEigenvalue I M := by
      have hsign := sign_sInf_weakYamabeQuotient_eq (I := I) (M := M) hn
      rw [sign_pos hY] at hsign
      exact sign_eq_one_iff.1 hsign.symm
    obtain ⟨φ, hφ_pos, hφ, -⟩ := exists_pos_conformalLaplacian_eq_firstEigenvalue_mul (I := I)
      (M := M) hn
    let p := 4 / ((finrank ℝ E : ℝ) - 2)
    refine ⟨g.rescale (fun x ↦ φ x ^ p)
      (φ.contMDiff.rpow_const_of_ne (fun x ↦ (hφ_pos x).ne') p)
      (fun x ↦ Real.rpow_pos_of_pos (hφ_pos x) p), g.rescale_mem_conformalClass,
      (ContMDiffRiemannianMetric.hasPositiveScalarCurvature_iff _).2 fun x ↦ ?_⟩
    rw [g.scalarCurvature_rescale_of_conformalLaplacian_eq_mul hφ_pos (hφ x)]
    exact mul_pos hlam (Real.rpow_pos_of_pos (hφ_pos x) _)
  · exact sInf_weakYamabeQuotient_pos_of_exists_mem_conformalClass_hasPositiveScalarCurvature hn

end TauCeti.Yamabe
