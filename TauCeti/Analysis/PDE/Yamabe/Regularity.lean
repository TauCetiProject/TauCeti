/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Compactness
import TauCeti.Analysis.SpecialFunctions.Pow.PowSign
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.BrezisKato
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Positivity
import TauCeti.MeasureTheory.Integral.AbsRpow

/-!
# Integrability, continuity and positivity of weak solutions of the Yamabe equation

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
shows that `w` has a continuous representative `u`.

With `u` continuous, the equation reads `Δ⁺ w + V w = 0` for the continuous potential
`V = aₙ⁻¹ (Scal_g - μ |u| ^ (pₙ - 2))`. On a connected manifold the strong maximum principle for
weak solutions (`TauCeti.Manifold.SobolevH1.eq_zero_or_forall_pos_of_dirichletForm_add_eq`)
then shows that a nonnegative `u` is either identically zero or positive everywhere; this is the
positivity part of Lee–Parker, Theorem 4.1.

## Main results

* `TauCeti.Yamabe.memLp_toLp_of_energyForm_eq`: a weak solution of the Yamabe equation lies in
  `L^q(M)` for every `q < ∞`.
* `TauCeti.Yamabe.exists_continuous_ae_eq_of_energyForm_eq`: a weak solution of the Yamabe equation
  agrees almost everywhere with a continuous function.
* `TauCeti.Yamabe.exists_weakYamabeQuotient_eq_sInf_and_continuous_of_lt`: if `Y(M, [g])` is
  below the sphere constant, the weak Yamabe quotient attains its infimum at a nonnegative weak
  solution of the Yamabe equation with a continuous representative.
* `TauCeti.Yamabe.eq_zero_or_forall_pos_of_energyForm_eq`: on a connected manifold, a continuous
  nonnegative representative of a weak solution of the Yamabe equation is identically zero or
  everywhere positive.
* `TauCeti.Yamabe.exists_weakYamabeQuotient_eq_sInf_and_pos_of_lt`: if `Y(M, [g])` is below the
  sphere constant and `M` is connected, the weak Yamabe quotient attains its infimum at a weak
  solution of the Yamabe equation with a continuous, everywhere positive representative.

## References

* H. Brezis and T. Kato, *Remarks on the Schrödinger operator with singular complex potentials*,
  J. Math. Pures Appl. 58 (1979), 137–151.
* N. S. Trudinger, *Remarks concerning the conformal deformation of Riemannian structures on
  compact manifolds*, Ann. Scuola Norm. Sup. Pisa 22 (1968), 265–274.
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §4,
  Theorem 4.1.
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

omit [I.Boundaryless] in
/-- For nonnegative `w`, the Yamabe equation `L_g w = μ w ^ (pₙ - 1)` is the equation
`L_g w = μ |w| ^ (pₙ - 2) w`. -/
private theorem energyForm_eq_abs_rpow_of_nonneg (hn : 2 < finrank ℝ E) {μ₀ : ℝ}
    {w : SobolevH1 I M} (hw0 : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ SobolevH1.toLp w x)
    (hw : ∀ v : SobolevH1 I M, energyForm I w v =
      μ₀ * ∫ x, SobolevH1.toLp w x ^ (criticalExponent (finrank ℝ E) - 1) * SobolevH1.toLp v x
        ∂riemannianVolume I M)
    (v : SobolevH1 I M) :
    energyForm I w v =
      μ₀ * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
        SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M := by
  have hP := two_lt_criticalExponent hn
  rw [hw v]
  congr 1
  refine integral_congr_ae (hw0.mono fun x hx ↦ ?_)
  dsimp only
  rw [Real.abs_rpow_sub_two_mul_of_nonneg (one_lt_two.trans hP).ne' hx]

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
  obtain ⟨w, hw0, hwN, hwY, hw⟩ := exists_weakYamabeQuotient_eq_sInf_and_energyForm_eq_of_lt hn hY
  exact ⟨w, hw0, hwN, hwY, hw,
    exists_continuous_ae_eq_of_energyForm_eq hn (energyForm_eq_abs_rpow_of_nonneg hn hw0 hw)⟩

/-- **Positivity of nonnegative weak solutions of the Yamabe equation.** On a connected closed
manifold of dimension `n > 2` with a smooth Riemannian metric, let `w ∈ H¹(M)` weakly solve the
Yamabe equation `L_g w = μ |w| ^ (pₙ - 2) w` and agree almost everywhere with a continuous
nonnegative function `u`. Then either `u` vanishes identically or `u` is positive everywhere. -/
theorem eq_zero_or_forall_pos_of_energyForm_eq [PreconnectedSpace M] (hn : 2 < finrank ℝ E)
    {μ₀ : ℝ} {w : SobolevH1 I M}
    (hw : ∀ v : SobolevH1 I M, energyForm I w v =
      μ₀ * ∫ x, |SobolevH1.toLp w x| ^ (criticalExponent (finrank ℝ E) - 2) *
        SobolevH1.toLp w x * SobolevH1.toLp v x ∂riemannianVolume I M)
    {u : M → ℝ} (hu : Continuous u) (hwu : SobolevH1.toLp w =ᵐ[riemannianVolume I M] u)
    (hu0 : ∀ x, 0 ≤ u x) :
    u = 0 ∨ ∀ x, 0 < u x := by
  have hP := two_lt_criticalExponent hn
  have hS := (CovariantDerivative.leviCivitaConnection I M).continuous_scalarCurvature
  -- `w` weakly solves `Δ⁺ w + V w = 0` for the continuous potential
  -- `V = aₙ⁻¹ (Scal_g - μ |u| ^ (pₙ - 2))`.
  refine SobolevH1.eq_zero_or_forall_pos_of_dirichletForm_add_eq
    (V := fun x ↦ (conformalCoefficient (finrank ℝ E))⁻¹ *
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x -
        μ₀ * |u x| ^ (criticalExponent (finrank ℝ E) - 2))) (f := 0)
    (continuous_const.mul (hS.sub (continuous_const.mul
      (hu.abs.rpow_const fun _ ↦ .inr (by linarith))))) MemLp.zero (fun _ ↦ le_rfl) hu hwu hu0
    fun φ ↦ ?_
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [dirichletForm_eq_of_energyForm_eq hn hw, add_eq_zero_iff_eq_neg, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hwu, SobolevH1.toLp_ofSmooth_ae_eq φ] with x hx hφ
  rw [hx, hφ]
  ring

/-- **A positive continuous minimizer of the Yamabe quotient.** If the infimum `Y` of the weak
Yamabe quotient on a connected closed manifold of dimension `n > 2` satisfies `Y < Y(Sⁿ)`, there is
`w ∈ H¹(M)` with `∫ w ^ pₙ dV = 1` and `Q_g(w) = Y` which weakly solves the Yamabe equation
`L_g w = Y w ^ (pₙ - 1)` and agrees almost everywhere with a continuous function that is positive
everywhere. -/
theorem exists_weakYamabeQuotient_eq_sInf_and_pos_of_lt [PreconnectedSpace M] [Nonempty M]
    (hn : 2 < finrank ℝ E)
    (hY : sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) <
      sphereYamabeConstant (finrank ℝ E)) :
    ∃ w : SobolevH1 I M,
      ∫ x, SobolevH1.toLp w x ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M = 1 ∧
      weakYamabeQuotient I w = sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) ∧
      (∀ v : SobolevH1 I M, energyForm I w v =
        sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) *
          ∫ x, SobolevH1.toLp w x ^ (criticalExponent (finrank ℝ E) - 1) * SobolevH1.toLp v x
            ∂riemannianVolume I M) ∧
      ∃ u : M → ℝ, Continuous u ∧ (∀ x, 0 < u x) ∧
        SobolevH1.toLp w =ᵐ[riemannianVolume I M] u := by
  have hP := two_lt_criticalExponent hn
  obtain ⟨w, hw0, hwN, hwY, hw, u, hu, hwu⟩ :=
    exists_weakYamabeQuotient_eq_sInf_and_continuous_of_lt hn hY
  -- Since `w ≥ 0`, the continuous function `max u 0` still represents `w`.
  have hwu' : SobolevH1.toLp w =ᵐ[riemannianVolume I M] fun x ↦ max (u x) 0 := by
    filter_upwards [hw0, hwu] with x h0 h1
    rw [← h1, max_eq_left h0]
  refine ⟨w, hwN, hwY, hw, _, hu.max continuous_const, ?_, hwu'⟩
  rcases eq_zero_or_forall_pos_of_energyForm_eq hn (energyForm_eq_abs_rpow_of_nonneg hn hw0 hw)
    (hu.max continuous_const) hwu' fun x ↦ le_max_right _ _ with h | h
  · -- A representative vanishing identically contradicts `∫ w ^ pₙ dV = 1`.
    rw [integral_congr_ae (g := fun _ ↦ 0) (hwu'.mono fun x hx ↦ by
      rw [hx, h, Pi.zero_apply, Real.zero_rpow (by linarith)]), integral_zero] at hwN
    exact absurd hwN zero_ne_one
  · exact h

end TauCeti.Yamabe
