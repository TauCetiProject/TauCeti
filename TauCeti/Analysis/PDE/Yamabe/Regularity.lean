/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Compactness
import TauCeti.Geometry.Manifold.ContMDiff.RPow
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.Strong.Elliptic
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.BrezisKato
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Semilinear
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Integral.AbsRpow
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Regularity of weak solutions of the Yamabe equation, and Theorem A

On a closed smooth Riemannian manifold `(M, g)` of dimension `n > 2`, let `w ∈ H¹(M)` weakly solve
the Yamabe equation `L_g w = μ |w| ^ (pₙ - 2) w`, where `L_g = aₙ Δ⁺_g + Scal_g` is the conformal
Laplacian and `pₙ = 2 n / (n - 2)`; that is,
`E_g(w, v) = μ ∫ |w| ^ (pₙ - 2) w v dV` for every `v ∈ H¹(M)` (`TauCeti.Yamabe.energyForm`).

Since `w ∈ L^{pₙ}` by the Sobolev embedding, the equation reads `Δ⁺ w = V w` for the potential
`V = aₙ⁻¹ (μ |w| ^ (pₙ - 2) - Scal_g)`, and `|w| ^ (pₙ - 2) ∈ L^{n/2}` because
`(pₙ - 2) · n / 2 = pₙ`. This is exactly the critical integrability of the Brezis–Kato theorem
(`TauCeti.Manifold.SobolevH1.memLp_toLp_of_dirichletForm_eq`), which gives `w ∈ L^q` for every
`q < ∞`. That is the integrability improvement which starts the critical regularity bootstrap of
Lee–Parker, Theorem 4.1. Once `w ∈ L^q` for large `q`, the right-hand side `V w` lies in `Lⁿ`, and
De Giorgi's theorem (`TauCeti.Manifold.SobolevH1.exists_continuous_ae_eq_of_dirichletForm_eq`)
shows that `w` has a continuous representative.

If moreover `w ≥ 0` is nonzero and `M` is connected, then `w` is smooth and positive. The
nonlinearity `w ^ (pₙ - 1)` is `C¹` across zero, since `pₙ - 1 > 1`, so `w` is `C²`; the strong
maximum principle makes it positive, and where `w > 0` the right-hand side is as regular as `w`, so
`w` is smooth. This part only needs a continuous representative and works for the equations
`L_g w = μ w ^ (q - 1)` with any `q ≥ 2`, which include the subcritical ones. Applied to the weak
minimizer of the Yamabe quotient, it proves Theorem A of Yamabe, Trudinger and Aubin: below the
sphere constant, the Yamabe quotient attains its infimum at a smooth positive function.

## Main results

* `TauCeti.Yamabe.memLp_toLp_of_energyForm_eq`: a weak solution of the Yamabe equation lies in
  `L^q(M)` for every `q < ∞`.
* `TauCeti.Yamabe.exists_continuous_ae_eq_of_energyForm_eq`: a weak solution of the Yamabe equation
  agrees almost everywhere with a continuous function.
* `TauCeti.Yamabe.exists_weakYamabeQuotient_eq_sInf_and_continuous_of_lt`: if `Y(M, [g])` is
  below the sphere constant, the weak Yamabe quotient attains its infimum at a nonnegative weak
  solution of the Yamabe equation with a continuous representative.
* `TauCeti.Yamabe.exists_eq_ofSmooth_pos_conformalLaplacian_eq_of_energyForm_eq`: on a connected
  manifold, a nonzero nonnegative weak solution of `L_g w = μ w ^ (q - 1)`, `q ≥ 2`, with a
  continuous representative is smooth and positive and solves the equation at every point.
* `TauCeti.Yamabe.exists_pos_yamabeQuotient_eq_sInf_and_conformalLaplacian_eq_of_lt`: **Theorem A**,
  a smooth positive minimizer of the Yamabe quotient with `∫ u ^ pₙ dV = 1` which solves the Yamabe
  equation, if `Y(M, [g])` is below the sphere constant.
* `TauCeti.Yamabe.exists_isMinOn_yamabeQuotient_of_lt`: Theorem A among smooth positive functions.

## References

* H. Brezis and T. Kato, *Remarks on the Schrödinger operator with singular complex potentials*,
  J. Math. Pures Appl. 58 (1979), 137–151.
* N. S. Trudinger, *Remarks concerning the conformal deformation of Riemannian structures on
  compact manifolds*, Ann. Scuola Norm. Sup. Pisa 22 (1968), 265–274.
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §4,
  Theorems 4.1 and 4.5.
* T. Aubin, *Équations différentielles non linéaires et problème de Yamabe concernant la courbure
  scalaire*, J. Math. Pures Appl. 55 (1976), 269–296.
-/

public section

open Bundle MeasureTheory Module TauCeti.Manifold
open scoped ContDiff ENNReal NNReal Manifold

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
/-- The Yamabe potential `aₙ⁻¹ (μ |u| ^ (pₙ - 2) - Scal_g)` of a function `u ∈ L^q` lies in
`L^{q / (pₙ - 2)}`. -/
private theorem memLp_yamabePotential (hn : 2 < finrank ℝ E) (μ₀ : ℝ) {u : M → ℝ}
    {q : ℝ≥0∞} (hu : MemLp u q (riemannianVolume I M)) :
    MemLp (fun x ↦ (conformalCoefficient (finrank ℝ E))⁻¹ *
      (μ₀ * |u x| ^ (criticalExponent (finrank ℝ E) - 2) -
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x))
      (q / ENNReal.ofReal (criticalExponent (finrank ℝ E) - 2)) (riemannianVolume I M) := by
  have hP := two_lt_criticalExponent hn
  have h1 := hu.norm_rpow_div (q := ENNReal.ofReal (criticalExponent (finrank ℝ E) - 2))
    (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at h1
  simp only [Real.norm_eq_abs] at h1
  have hS := (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature
  exact ((h1.const_mul μ₀).sub (hS.memLp_of_hasCompactSupport (.of_compactSpace _))).const_mul _

/-- A weak solution of the Yamabe equation `L_g w = μ |w| ^ (pₙ - 2) w` weakly solves
`Δ⁺ w = V w` for the Yamabe potential `V = aₙ⁻¹ (μ |w| ^ (pₙ - 2) - Scal_g)`. -/
private theorem dirichletForm_eq_of_energyForm_eq (hn : 2 < finrank ℝ E) {μ₀ : ℝ}
    {w : SobolevH1 I M}
    (hw : ∀ v : SobolevH1 I M, energyForm I w v =
      μ₀ * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
        SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M)
    (v : SobolevH1 I M) :
    SobolevH1.dirichletForm w v =
      ∫ x, (conformalCoefficient (finrank ℝ E))⁻¹ *
        (μ₀ * |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) -
          (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) *
        SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M := by
  have hP := two_lt_criticalExponent hn
  have ha := (conformalCoefficient_pos hn).ne'
  have hq : ENNReal.ofReal (criticalExponent (finrank ℝ E)) ≤
      ENNReal.ofReal (2 * finrank ℝ E / (finrank ℝ E - 2)) :=
    ENNReal.ofReal_le_ofReal (criticalExponent_def _).le
  have h1 := (SobolevH1.memLp_toLp hn hq w).integrable_abs_rpow_sub_two_mul_mul
    (SobolevH1.memLp_toLp hn hq v) (by linarith)
  have hS := (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  have h2 : Integrable (fun x ↦ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
      SobolevH1.toLp w x * SobolevH1.toLp v x) (riemannianVolume I M) := by
    simpa only [mul_assoc, Pi.mul_apply] using
      ((Lp.memLp (SobolevH1.toLp w)).integrable_mul (Lp.memLp (SobolevH1.toLp v))).bdd_mul
        hS.aestronglyMeasurable
        (.of_forall fun x ↦ hC x (Set.mem_univ x))
  have h := hw v
  rw [energyForm_apply] at h
  calc SobolevH1.dirichletForm w v
      = (conformalCoefficient (finrank ℝ E))⁻¹ *
          (μ₀ * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
            SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M -
          ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
            SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M) := by
        rw [← h]; field_simp; ring
    _ = _ := by
        rw [← integral_const_mul, ← integral_sub (h1.const_mul _) h2, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

/-- **Integrability improvement for the Yamabe equation.** On a closed manifold of dimension
`n > 2` with a smooth Riemannian metric, every weak solution `w ∈ H¹(M)` of the Yamabe equation
`L_g w = μ |w| ^ (pₙ - 2) w`, that is `E_g(w, v) = μ ∫ |w| ^ (pₙ - 2) w v dV` for every
`v ∈ H¹(M)`, lies in `L^q(M)` for every `q < ∞`. -/
theorem memLp_toLp_of_energyForm_eq (hn : 2 < finrank ℝ E) {μ₀ : ℝ} {w : SobolevH1 I M}
    (hw : ∀ v : SobolevH1 I M, energyForm I w v =
      μ₀ * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
        SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M)
    {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    MemLp (SobolevH1.toLp w) q (riemannianVolume I M) := by
  have hn' : (2 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  have hP := two_lt_criticalExponent hn
  have hV := memLp_yamabePotential (I := I) hn μ₀
    (SobolevH1.memLp_toLp hn (ENNReal.ofReal_le_ofReal (criticalExponent_def _).le) w)
  -- `pₙ / (pₙ - 2) = n / 2`.
  have hexp : ENNReal.ofReal (criticalExponent (finrank ℝ E)) /
      ENNReal.ofReal (criticalExponent (finrank ℝ E) - 2) =
      ENNReal.ofReal ((finrank ℝ E : ℝ) / 2) := by
    rw [← ENNReal.ofReal_div_of_pos (by linarith), criticalExponent_def]
    congr 1
    field_simp
    ring
  rw [hexp] at hV
  exact SobolevH1.memLp_toLp_of_dirichletForm_eq hn hV
    (by simpa only [mul_assoc] using dirichletForm_eq_of_energyForm_eq hn hw) hq

/-- **Continuity of weak solutions of the Yamabe equation.** On a closed manifold of dimension
`n > 2` with a smooth Riemannian metric, every weak solution `w ∈ H¹(M)` of the Yamabe equation
`L_g w = μ |w| ^ (pₙ - 2) w` agrees almost everywhere with a continuous function. -/
theorem exists_continuous_ae_eq_of_energyForm_eq (hn : 2 < finrank ℝ E) {μ₀ : ℝ}
    {w : SobolevH1 I M}
    (hw : ∀ v : SobolevH1 I M, energyForm I w v =
      μ₀ * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
        SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M) :
    ∃ u : M → ℝ, Continuous u ∧ SobolevH1.toLp w =ᵐ[riemannianVolume I M] u := by
  have hP := two_lt_criticalExponent hn
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (criticalExponent (finrank ℝ E) - 2) :=
    ENNReal.ofReal_pos.2 (by linarith)
  have h2n : (2 * finrank ℝ E : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)
  -- The potential `V` lies in `L^{2n}` and `w` lies in `L^{2n}`, so `V w ∈ Lⁿ`.
  have hV := memLp_yamabePotential (I := I) hn μ₀ (memLp_toLp_of_energyForm_eq hn hw
    (q := 2 * finrank ℝ E * ENNReal.ofReal (criticalExponent (finrank ℝ E) - 2))
    (ENNReal.mul_ne_top h2n ENNReal.ofReal_ne_top))
  rw [ENNReal.mul_div_cancel_right hpos.ne' ENNReal.ofReal_ne_top] at hV
  have hw2 := memLp_toLp_of_energyForm_eq hn hw (q := 2 * finrank ℝ E) h2n
  have : ENNReal.HolderTriple (2 * finrank ℝ E) (2 * finrank ℝ E)
      ((finrank ℝ E : ℝ≥0) : ℝ≥0∞) := ⟨by
    rw [ENNReal.coe_natCast, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  refine SobolevH1.exists_continuous_ae_eq_of_dirichletForm_eq (r := finrank ℝ E)
    (by exact_mod_cast hn.le) (by push_cast; linarith [(by exact_mod_cast hn : (2 : ℝ) <
      finrank ℝ E)]) (hV.fun_mul hw2) fun φ ↦ ?_
  rw [dirichletForm_eq_of_energyForm_eq hn hw]
  exact integral_congr_ae ((SobolevH1.toLp_ofSmooth_ae_eq φ).mono fun x hx ↦ by
    dsimp only; rw [hx])

/-- **A continuous minimizer of the Yamabe quotient.** If the infimum `Y` of the weak Yamabe
quotient on a closed manifold of dimension `n > 2` satisfies `Y < Y(Sⁿ)`, there is a nonnegative
`w ∈ H¹(M)` with `∫ w ^ pₙ dV = 1` and `Q_g(w) = Y` which weakly solves the Yamabe equation
`L_g w = Y w ^ (pₙ - 1)` and agrees almost everywhere with a continuous function. -/
theorem exists_weakYamabeQuotient_eq_sInf_and_continuous_of_lt [Nonempty M]
    (hn : 2 < finrank ℝ E)
    (hY : sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) <
      sphereYamabeConstant (finrank ℝ E)) :
    ∃ w : SobolevH1 I M, (∀ᵐ x ∂riemannianVolume I M, 0 ≤ SobolevH1.toLp w x) ∧
      ∫ x, SobolevH1.toLp w x ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M = 1 ∧
      weakYamabeQuotient I w = sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) ∧
      (∀ v : SobolevH1 I M, energyForm I w v =
        sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) *
          ∫ x, SobolevH1.toLp w x ^ (criticalExponent (finrank ℝ E) - 1) * SobolevH1.toLp v x
            ∂riemannianVolume I M) ∧
      ∃ u : M → ℝ, Continuous u ∧ SobolevH1.toLp w =ᵐ[riemannianVolume I M] u := by
  have hP := two_lt_criticalExponent hn
  obtain ⟨w, hw0, hwN, hwY, hw⟩ := exists_weakYamabeQuotient_eq_sInf_and_energyForm_eq_of_lt hn hY
  refine ⟨w, hw0, hwN, hwY, hw, exists_continuous_ae_eq_of_energyForm_eq hn
    (μ₀ := sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0})) fun v ↦ ?_⟩
  rw [hw v]
  congr 1
  refine integral_congr_ae (hw0.mono fun x hx ↦ ?_)
  dsimp only
  rw [abs_of_nonneg hx, ← Real.rpow_add_one' hx (by linarith)]
  ring_nf

/-! ### Smoothness and positivity -/

omit [I.Boundaryless] in
/-- A weak solution of `L_g w = μ w ^ (q - 1)` with a continuous nonnegative representative `u`
weakly solves `Δ⁺ w = aₙ⁻¹ (μ u ^ (q - 1) - Scal_g u)`. -/
private theorem dirichletForm_ofSmooth_eq_of_energyForm_eq (hn : 2 < finrank ℝ E) {μ₀ q : ℝ}
    (hq : 1 ≤ q) {w : SobolevH1 I M} {u : M → ℝ} (hu : Continuous u)
    (hwu : SobolevH1.toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ v : SobolevH1 I M, energyForm I w v =
      μ₀ * ∫ x, SobolevH1.toLp w x ^ (q - 1) * SobolevH1.toLp v x ∂riemannianVolume I M)
    (φ : C^∞⟮I, M; ℝ⟯) :
    SobolevH1.dirichletForm w (SobolevH1.ofSmooth φ) =
      ∫ x, (conformalCoefficient (finrank ℝ E))⁻¹ * (μ₀ * u x ^ (q - 1) -
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * u x) * φ x
        ∂riemannianVolume I M := by
  have ha := (conformalCoefficient_pos hn).ne'
  have hS := (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature
  have hφ := SobolevH1.toLp_ofSmooth_ae_eq (I := I) φ
  have h1 : Integrable (fun x ↦ u x ^ (q - 1) * φ x) (riemannianVolume I M) :=
    ((hu.rpow_const fun _ ↦ .inr (by linarith)).mul (map_continuous φ)).integrable_of_compactSpace
  have h2 : Integrable (fun x ↦ (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
      u x * φ x) (riemannianVolume I M) :=
    ((hS.mul hu).mul (map_continuous φ)).integrable_of_compactSpace
  have hI1 : ∫ x, SobolevH1.toLp w x ^ (q - 1) * SobolevH1.toLp (SobolevH1.ofSmooth φ) x
      ∂riemannianVolume I M = ∫ x, u x ^ (q - 1) * φ x ∂riemannianVolume I M :=
    integral_congr_ae (by filter_upwards [hwu, hφ] with x h₁ h₂; rw [h₁, h₂])
  have hI2 : ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x *
      SobolevH1.toLp w x * SobolevH1.toLp (SobolevH1.ofSmooth φ) x ∂riemannianVolume I M =
      ∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * u x * φ x
        ∂riemannianVolume I M :=
    integral_congr_ae (by filter_upwards [hwu, hφ] with x h₁ h₂; rw [h₁, h₂])
  have h := hw (SobolevH1.ofSmooth φ)
  rw [energyForm_apply, hI1, hI2] at h
  calc SobolevH1.dirichletForm w (SobolevH1.ofSmooth φ)
      = (conformalCoefficient (finrank ℝ E))⁻¹ * (μ₀ * ∫ x, u x ^ (q - 1) * φ x
          ∂riemannianVolume I M - ∫ x, (CovariantDerivative.leviCivitaConnection
            I M).scalarCurvature x * u x * φ x ∂riemannianVolume I M) := by
        rw [← h]; field_simp; ring
    _ = _ := by
        rw [← integral_const_mul, ← integral_sub (h1.const_mul _) h2, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The right-hand side `aₙ⁻¹ (μ u ^ (q - 1) - Scal_g u)` is as regular as `u` and `u ^ (q - 1)`. -/
private theorem contMDiff_yamabeForcing {μ₀ q : ℝ} {u : M → ℝ} {k : ℕ}
    (hu : ContMDiff I 𝓘(ℝ) k u) (hpow : ContMDiff I 𝓘(ℝ) k fun x ↦ u x ^ (q - 1)) :
    ContMDiff I 𝓘(ℝ) k fun x ↦ (conformalCoefficient (finrank ℝ E))⁻¹ * (μ₀ * u x ^ (q - 1) -
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * u x) :=
  have hS := (CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)
  contMDiff_const.mul ((contMDiff_const.mul hpow).sub
    ((hS.of_le (by exact_mod_cast le_top)).mul hu))

/-- A continuous nonnegative function `u`, not identically zero, which weakly solves
`Δ⁺ u = aₙ⁻¹ (μ u ^ (q - 1) - Scal_g u)` for some `q ≥ 2` is positive everywhere: it is `C²`, since
the nonlinearity is `C¹` across zero, and the strong maximum principle applies. -/
private theorem pos_of_dirichletForm_ofSmooth_eq [PreconnectedSpace M] {μ₀ q : ℝ} (hq : 2 ≤ q)
    {w : SobolevH1 I M} {u : M → ℝ} (hu : Continuous u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hwu : SobolevH1.toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, SobolevH1.dirichletForm w (SobolevH1.ofSmooth φ) =
      ∫ x, (conformalCoefficient (finrank ℝ E))⁻¹ * (μ₀ * u x ^ (q - 1) -
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * u x) * φ x
        ∂riemannianVolume I M) {p : M} (hp : u p ≠ 0) (x : M) : 0 < u x := by
  have hpow {k : ℕ} (hk1 : (k : ℝ) ≤ q - 1) (hk : ContMDiff I 𝓘(ℝ) k u) :
      ContMDiff I 𝓘(ℝ) k fun x ↦ u x ^ (q - 1) :=
    (Real.contDiff_rpow_const_of_le hk1).contMDiff.comp hk
  have hu0 : ContMDiff I 𝓘(ℝ) (0 : ℕ) u := contMDiff_zero_iff.2 hu
  have hu1 : ContMDiff I 𝓘(ℝ) (1 : ℕ) u := by
    exact_mod_cast SobolevH1.contMDiff_succ_of_dirichletForm_eq
      (contMDiff_yamabeForcing hu0 (hpow (by push_cast; linarith) hu0)) hu hwu hw
  have hf1 := contMDiff_yamabeForcing (μ₀ := μ₀) hu1 (hpow (by push_cast; linarith) hu1)
  have hu2 : ContMDiff I 𝓘(ℝ) 2 u := by
    exact_mod_cast SobolevH1.contMDiff_succ_of_dirichletForm_eq hf1 hu hwu hw
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hΔ := SobolevH1.neg_laplaceBeltrami_eq_of_dirichletForm_eq hu2 hf1.continuous hwu hw
  -- The equation reads `Δu = aₙ⁻¹ (Scal_g - μ u ^ (q - 2)) u`.
  refine pos_of_laplaceBeltrami_le_mul (c := fun x ↦ (conformalCoefficient (finrank ℝ E))⁻¹ *
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x - μ₀ * u x ^ (q - 2))) hu2
    (continuous_const.mul
      ((CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature.sub
        (continuous_const.mul (hu.rpow_const fun _ ↦ .inr (by linarith))))) hu_nonneg
    (fun x ↦ le_of_eq ?_) ((hu_nonneg p).lt_of_ne' hp) x
  have hx : u x ^ (q - 1) = u x ^ (q - 2) * u x := by
    rw [← Real.rpow_add_one' (hu_nonneg x) (by linarith)]
    ring_nf
  linear_combination -(hΔ x) - (conformalCoefficient (finrank ℝ E))⁻¹ * μ₀ * hx

/-- **Smoothness and positivity of weak solutions of Yamabe-type equations.** On a closed connected
manifold of dimension `n > 2` with a smooth Riemannian metric, let `w ∈ H¹(M)` be nonzero and
nonnegative, agree almost everywhere with a continuous function, and solve `L_g w = μ w ^ (q - 1)`
weakly for an exponent `q ≥ 2`. Then `w` is a smooth function `u`, positive everywhere, which
solves `L_g u = μ u ^ (q - 1)` at every point. -/
theorem exists_eq_ofSmooth_pos_conformalLaplacian_eq_of_energyForm_eq [PreconnectedSpace M]
    (hn : 2 < finrank ℝ E) {μ₀ q : ℝ} (hq : 2 ≤ q) {w : SobolevH1 I M} (hw₀ : w ≠ 0)
    (hw_nonneg : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ SobolevH1.toLp w x)
    (hw_cont : ∃ u : M → ℝ, Continuous u ∧ SobolevH1.toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ v : SobolevH1 I M, energyForm I w v =
      μ₀ * ∫ x, SobolevH1.toLp w x ^ (q - 1) * SobolevH1.toLp v x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯, w = SobolevH1.ofSmooth u ∧ (∀ x, 0 < u x) ∧
      ∀ x, conformalLaplacian I u x = μ₀ * u x ^ (q - 1) := by
  obtain ⟨u, hu, hwu⟩ := hw_cont
  have hu_nonneg (x : M) : 0 ≤ u x := by
    have h : u = fun x ↦ |u x| := Measure.eq_of_ae_eq (μ := riemannianVolume I M)
      (by filter_upwards [hwu, hw_nonneg] with x h₁ h₂; rw [← h₁, abs_of_nonneg h₂]) hu hu.abs
    exact congrFun h x ▸ abs_nonneg _
  obtain ⟨p, hp⟩ : ∃ p, u p ≠ 0 := by
    by_contra! h
    exact hw₀ (((SobolevH1.toLp_ae_eq_iff_eq_ofSmooth (u := 0)).1
      (hwu.trans (.of_forall fun x ↦ by simp [h x]))).trans (map_zero _))
  have hw' := dirichletForm_ofSmooth_eq_of_energyForm_eq hn (by linarith) hu hwu hw
  have hpos := pos_of_dirichletForm_ofSmooth_eq hq hu hu_nonneg hwu hw' hp
  -- Where `u > 0` the nonlinearity is as regular as `u`, so the bootstrap runs.
  obtain ⟨hu_smooth, hΔ⟩ :=
    SobolevH1.contMDiff_and_neg_laplaceBeltrami_eq_of_forall_contMDiff_imp hu hwu hw'
      fun k hk ↦ contMDiff_yamabeForcing hk (hk.rpow_const_of_ne (fun x ↦ (hpos x).ne') _)
  refine ⟨⟨u, hu_smooth⟩, SobolevH1.toLp_ae_eq_iff_eq_ofSmooth.1 hwu, hpos, fun x ↦ ?_⟩
  rw [conformalLaplacian_def, ContMDiffMap.coeFn_mk, hΔ x,
    mul_inv_cancel_left₀ (conformalCoefficient_pos hn).ne', sub_add_cancel]

/-- **Theorem A of Yamabe, Trudinger and Aubin.** On a closed connected manifold of dimension
`n > 2` with a smooth Riemannian metric whose Yamabe invariant `Y` is below the sphere constant
`Y(Sⁿ)`, there is a smooth function `u`, positive everywhere, with `∫ u ^ pₙ dV = 1` and
`Q_g(u) = Y`, which solves the Yamabe equation `L_g u = Y u ^ (pₙ - 1)` at every point. -/
theorem exists_pos_yamabeQuotient_eq_sInf_and_conformalLaplacian_eq_of_lt [ConnectedSpace M]
    (hn : 2 < finrank ℝ E)
    (hY : sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) <
      sphereYamabeConstant (finrank ℝ E)) :
    ∃ u : C^∞⟮I, M; ℝ⟯, (∀ x, 0 < u x) ∧
      ∫ x, u x ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M = 1 ∧
      yamabeQuotient I u = sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) ∧
      ∀ x, conformalLaplacian I u x =
        sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) *
          u x ^ (criticalExponent (finrank ℝ E) - 1) := by
  obtain ⟨w, hw_nonneg, hwN, hwY, hw, hw_cont⟩ :=
    exists_weakYamabeQuotient_eq_sInf_and_continuous_of_lt hn hY
  have hw₀ : w ≠ 0 := by
    rintro rfl
    rw [map_zero, integral_eq_zero_of_ae] at hwN
    · exact zero_ne_one hwN
    · filter_upwards [Lp.coeFn_zero ℝ 2 (riemannianVolume I M)] with x hx
      rw [hx, Pi.zero_apply, Real.zero_rpow (criticalExponent_pos hn).ne']
  obtain ⟨u, rfl, hu_pos, hu⟩ := exists_eq_ofSmooth_pos_conformalLaplacian_eq_of_energyForm_eq hn
    (two_lt_criticalExponent hn).le hw₀ hw_nonneg hw_cont hw
  refine ⟨u, hu_pos, ?_, by rw [← hwY, weakYamabeQuotient_ofSmooth], hu⟩
  rw [← hwN]
  refine integral_congr_ae ?_
  filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq (I := I) u] with x hx
  rw [hx]

/-- **Theorem A, as a minimization problem.** On a closed connected manifold of dimension `n > 2`
with a smooth Riemannian metric, if some smooth positive function has Yamabe quotient below the
sphere constant `Y(Sⁿ)`, then some smooth positive function minimizes the Yamabe quotient among
all smooth positive functions. -/
theorem exists_isMinOn_yamabeQuotient_of_lt [ConnectedSpace M] (hn : 2 < finrank ℝ E)
    (h : ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v ∧ (∀ x, 0 < v x) ∧
      yamabeQuotient I v < sphereYamabeConstant (finrank ℝ E)) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, 0 < u x) ∧
      IsMinOn (yamabeQuotient I) {v | ContMDiff I 𝓘(ℝ) ∞ v ∧ ∀ x, 0 < v x} u := by
  obtain ⟨v₀, hv₀, hv₀_pos, hv₀Y⟩ := h
  have hle {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ x, 0 < v x) :
      sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) ≤ yamabeQuotient I v := by
    refine (csInf_le (bddBelow_image_weakYamabeQuotient hn)
      ⟨SobolevH1.ofSmooth ⟨v, hv⟩, fun h0 ↦ ?_, rfl⟩).trans_eq (weakYamabeQuotient_ofSmooth _)
    obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
    exact (hv_pos x).ne'
      (congrArg (fun g : C^∞⟮I, M; ℝ⟯ ↦ g x) (SobolevH1.ofSmooth_eq_zero_iff.1 h0))
  obtain ⟨u, hu_pos, -, huY, -⟩ :=
    exists_pos_yamabeQuotient_eq_sInf_and_conformalLaplacian_eq_of_lt hn
      ((hle hv₀ hv₀_pos).trans_lt hv₀Y)
  exact ⟨u, u.contMDiff, hu_pos, isMinOn_iff.2 fun v hv ↦ huY.trans_le (hle hv.1 hv.2)⟩

end TauCeti.Yamabe
