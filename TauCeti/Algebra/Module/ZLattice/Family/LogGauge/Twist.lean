/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.LogGauge.Regluing
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Changing the lattice vector of a logarithmic gauge

Let `P : D_t → (Λ →ₗ[ℤ] E)` be a family of periods over the disc `D_t` of radius `r ^ m`, with
family of tori `Y = (D_t × E)/Λ`, and let `X` be its pullback along `z ↦ z ^ m`. A pure
translation of order dividing `m` on `X` determines its lattice vector `l : Λ` only modulo `mΛ`:
another vector lift of the translation changes `l` by an element of `mΛ`
(`TauCeti.eq_add_nsmul_of_birkhoffSum_eq_period`). This file compares the constructions of the
logarithmic transform for `l` and for `l + m • μ`.

The normalized pure translation actions of `l` and of `l + m • μ` on `X` are equal
(`TauCeti.logTranslationMulAction_add_nsmul`): the rotation by `ζ` translates by
`(log ζ / 2πi) • P (z ^ m) (l + m • μ)`, which differs from the translation for `l` by
`(m log ζ / 2πi) • P (z ^ m) μ`, an integer multiple of a period since `ζ ^ m = 1`. So the cyclic
quotient `Q = X / C_m`, its freeness and its atlas do not depend on the representative of
`l` modulo `mΛ`.

The logarithmic gauges `Q* ≃ Y*` of `l` and `l + m • μ` do depend on it. They differ by the
*logarithmic twist* `TauCeti.torusFamilyLogTwist`,
`τ_μ [t, e] = [t, e - (log t / 2πi) • P t μ]`,
an automorphism of `Y` over `D_t` which over `t ≠ 0` does not depend on the branch of the logarithm
(`TauCeti.torusFamilyLogTwist_mk_of_exp_eq`): the gauge of `l + m • μ` is the gauge of `l` followed
by `τ_μ` (`TauCeti.torusFamilyLogGauge_add_nsmul`,
`TauCeti.torusFamilyLogGaugeEquiv_add_nsmul_mk`), since `m log z` is a logarithm of `t = z ^ m`.
The twists form an action of `Λ` on `Y` (`TauCeti.torusFamilyLogTwist_trans`,
`TauCeti.torusFamilyLogTwist_symm`), and for `C^n` periods each restricts to a `C^n`
diffeomorphism of the punctured family `Y*` (`TauCeti.torusFamilyLogTwistDiffeomorph`), a
biholomorphism for holomorphic periods. Accordingly the regluing maps of the logarithmic
transforms of `l` and of `l + m • μ` glue the same cyclic quotient along overlap identifications
that differ by `τ_μ` (`TauCeti.coe_torusFamilyLogTransformPartialDiffeomorph_add_nsmul_mk`).

## Main definitions

* `TauCeti.torusFamilyLogTwist`: the logarithmic twist `[t, e] ↦ [t, e - (log t / 2πi) • P t μ]`.
* `TauCeti.torusFamilyLogTwistDiffeomorph`: the logarithmic twist as a `C^n` diffeomorphism of the
  punctured family.

## Main results

* `TauCeti.logTranslationMulAction_add_nsmul`: the normalized actions of `l` and `l + m • μ` agree.
* `TauCeti.torusFamilyLogGauge_add_nsmul`, `TauCeti.torusFamilyLogGaugeEquiv_add_nsmul_mk`: the
  logarithmic gauges of `l` and `l + m • μ` differ by the twist `τ_μ`.
* `TauCeti.coe_torusFamilyLogTransformPartialDiffeomorph_add_nsmul_mk`: so do the regluing maps
  of the logarithmic transforms.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*, second
  edition, Springer (2004), Chapter V, section *Logarithmic transformations*.
-/

public section

open MulAction Complex Function TopologicalSpace
open scoped Manifold ContDiff Real

namespace TauCeti

section Twist

variable {s : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E] [Module ℂ E]
  (P : Metric.ball (0 : ℂ) s → Λ →ₗ[ℤ] E)

/-- **The logarithmic twist** by `μ : Λ` of a family of tori over a disc:
`[t, e] ↦ [t, e - (log t / 2πi) • P t μ]`. It is the translation gauge
`TauCeti.torusFamilyGauge` by `-(log t / 2πi) • P t μ`, so an automorphism over the disc. Over
`t ≠ 0` it may be computed with any logarithm of `t`
(`TauCeti.torusFamilyLogTwist_mk_of_exp_eq`); over `t = 0` it uses `log 0 = 0`. -/
noncomputable def torusFamilyLogTwist (μ : Λ) :
    letI := periodAddAction P
    AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) ≃
      AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) :=
  torusFamilyGauge P fun t ↦ -((log (t : ℂ) / (2 * π * I)) • P t μ)

/-- The logarithmic twist on representatives, with the principal logarithm. -/
@[simp] theorem torusFamilyLogTwist_mk (μ : Λ) (t : Metric.ball (0 : ℂ) s) (e : E) :
    letI := periodAddAction P
    torusFamilyLogTwist P μ (Quotient.mk _ (t, e)) =
      Quotient.mk _ (t, e - (log (t : ℂ) / (2 * π * I)) • P t μ) := by
  rw [torusFamilyLogTwist, torusFamilyGauge_mk, sub_eq_add_neg, add_comm e]

/-- **Independence of the branch.** Over `t ≠ 0` the logarithmic twist may be computed with any
logarithm `L` of `t`: replacing `L` by `L + 2πi k` changes the representative by the period
`-k • P t μ`. -/
theorem torusFamilyLogTwist_mk_of_exp_eq (μ : Λ) {t : Metric.ball (0 : ℂ) s} {L : ℂ}
    (hL : exp L = (t : ℂ)) (e : E) :
    letI := periodAddAction P
    torusFamilyLogTwist P μ (Quotient.mk _ (t, e)) =
      Quotient.mk _ (t, e - (L / (2 * π * I)) • P t μ) := by
  let _ := periodAddAction P
  have ht : (t : ℂ) ≠ 0 := hL ▸ exp_ne_zero L
  obtain ⟨k, hk⟩ := exists_div_two_pi_I_smul_eq_add_zsmul (hL.trans (exp_log ht).symm) (P t μ)
  rw [torusFamilyLogTwist_mk, Quotient.eq, AddAction.orbitRel_apply,
    mem_orbit_periodAddAction_iff]
  refine ⟨rfl, k • μ, ?_⟩
  rw [hk, map_zsmul, sub_sub_sub_cancel_left, add_sub_cancel_left]

/-- The logarithmic twist lies over the identity of the disc. -/
@[simp] theorem torusFamilyProjection_torusFamilyLogTwist (μ : Λ)
    (y : letI := periodAddAction P
      AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E)) :
    torusFamilyProjection P (torusFamilyLogTwist P μ y) = torusFamilyProjection P y :=
  torusFamilyProjection_gauge _ _ y

/-- The twist by `0` is the identity. -/
@[simp] theorem torusFamilyLogTwist_zero : torusFamilyLogTwist P 0 = Equiv.refl _ := by
  simp only [torusFamilyLogTwist, map_zero, smul_zero, neg_zero]
  exact torusFamilyGauge_zero P

/-- Successive logarithmic twists add their lattice vectors. -/
@[simp] theorem torusFamilyLogTwist_trans (μ ν : Λ) :
    (torusFamilyLogTwist P μ).trans (torusFamilyLogTwist P ν) = torusFamilyLogTwist P (μ + ν) := by
  rw [torusFamilyLogTwist, torusFamilyLogTwist, torusFamilyGauge_trans, torusFamilyLogTwist]
  congr 1
  ext t
  simp only [Pi.add_apply, map_add, smul_add, neg_add]

/-- The inverse of the twist by `μ` is the twist by `-μ`. -/
@[simp] theorem torusFamilyLogTwist_symm (μ : Λ) :
    (torusFamilyLogTwist P μ).symm = torusFamilyLogTwist P (-μ) := by
  rw [torusFamilyLogTwist, torusFamilyGauge_symm, torusFamilyLogTwist]
  congr 1
  ext t
  simp only [Pi.neg_apply, map_neg, smul_neg]

end Twist

section ChangeOfLatticeVector

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E]
  [Module ℂ E] (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l μ : Λ)

/-- **The normalized action depends on `l` only modulo `mΛ`.** The normalized pure translation
actions of `l` and of `l + m • μ` on the pulled-back family are equal: their translations by the
rotation `ζ` differ by `(m log ζ / 2πi) • P (z ^ m) μ`, an integer multiple of a period since
`ζ ^ m = 1`. -/
theorem logTranslationMulAction_add_nsmul :
    logTranslationMulAction P (l + m • μ) = logTranslationMulAction P l := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  refine MulAction.ext <| funext₂ fun ζ x ↦ ?_
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨z, e⟩ := p
    have hζ : exp (log ((ζ : ℂˣ) : ℂ) * m) = exp 0 := by
      rw [mul_comm, exp_natCast_mul, exp_log (ζ : ℂˣ).ne_zero, exp_zero,
        ← Units.val_pow_eq_pow_val, (_root_.mem_rootsOfUnity m _).1 ζ.property, Units.val_one]
    obtain ⟨k, hk⟩ := exists_div_two_pi_I_smul_eq_add_zsmul hζ
      (P (rootsOfUnityBall.powMap m r z) μ)
    rw [zero_div, zero_smul, zero_add, ← div_mul_eq_mul_div, ← smul_smul,
      Nat.cast_smul_eq_nsmul, ← map_nsmul] at hk
    refine (logTranslationMulAction_smul_mk P (l + m • μ) ζ z e).trans
      (Eq.trans ?_ (logTranslationMulAction_smul_mk P l ζ z e).symm)
    rw [Quotient.eq, AddAction.orbitRel_apply, mem_orbit_periodAddAction_iff]
    refine ⟨rfl, k • μ, ?_⟩
    rw [add_sub_add_left_eq_sub, ← smul_sub, map_add, add_sub_cancel_left, hk, map_zsmul,
      powPullbackPeriod_apply]
    simp only [rootsOfUnityBall.powMap_smul]

/-- **Freeness depends on `l` only modulo `mΛ`.** The normalized pure translation action of
`l + m • μ` is free exactly when that of `l` is. -/
theorem isCancelSMul_logTranslationMulAction_add_nsmul_iff :
    letI := periodAddAction (powPullbackPeriod m r P)
    (letI := logTranslationMulAction P (l + m • μ); IsCancelSMul (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))) ↔
      letI := logTranslationMulAction P l; IsCancelSMul (rootsOfUnity m ℂ)
        (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) := by
  rw [logTranslationMulAction_add_nsmul]

/-- **Changing the lattice vector changes the gauge by a twist.** The logarithmic gauge of
`l + m • μ` is the logarithmic gauge of `l` followed by the logarithmic twist by `μ`: over `z ≠ 0`
the extra term `(log z / 2πi) • P (z ^ m) (m • μ)` is `(L / 2πi) • P t μ` for the logarithm
`L = m log z` of `t = z ^ m`, and over `z = 0` all three maps are the identity on representatives,
through `log 0 = 0`. -/
theorem torusFamilyLogGauge_add_nsmul
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) :
    torusFamilyLogGauge P (l + m • μ) x = torusFamilyLogTwist P μ (torusFamilyLogGauge P l x) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨z, e⟩ := p
    rcases eq_or_ne (z : ℂ) 0 with hz | hz
    · have ht : ((rootsOfUnityBall.powMap m r z : _) : ℂ) = 0 := by
        rw [rootsOfUnityBall.coe_powMap, hz, zero_pow (NeZero.ne m)]
      simp only [torusFamilyLogGauge_mk, torusFamilyLogTwist_mk, hz, ht, log_zero, zero_div,
        zero_smul, sub_zero]
    have hL : exp (log (z : ℂ) * m) = ((rootsOfUnityBall.powMap m r z : _) : ℂ) := by
      rw [mul_comm, exp_natCast_mul, exp_log hz, rootsOfUnityBall.coe_powMap]
    rw [torusFamilyLogGauge_mk, torusFamilyLogGauge_mk, torusFamilyLogTwist_mk_of_exp_eq P μ hL,
      map_add, smul_add, sub_add_eq_sub_sub, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      div_mul_eq_mul_div]

variable (hr : 0 ≤ r)

/-- **Changing the lattice vector changes the gauge equivalence by a twist.** On the class of a
point over `z ≠ 0`, the logarithmic gauge `Q* ≃ Y*` of `l + m • μ` is that of `l` followed by the
logarithmic twist by `μ`. Both cyclic quotients are the quotient by the same action
(`TauCeti.logTranslationMulAction_add_nsmul`). -/
theorem torusFamilyLogGaugeEquiv_add_nsmul_mk
    (x : letI := periodAddAction (powPullbackPeriod m r P)
      AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) (hx hx') :
    letI := periodAddAction P
    letI := periodAddAction (powPullbackPeriod m r P)
    (torusFamilyLogGaugeEquiv P (l + m • μ) hr ⟨Quotient.mk _ x, hx⟩ :
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E)) =
      torusFamilyLogTwist P μ (torusFamilyLogGaugeEquiv P l hr ⟨Quotient.mk _ x, hx'⟩) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  let _ := logTranslationMulAction P l
  rw [torusFamilyLogGaugeEquiv_mk, torusFamilyLogGaugeEquiv_mk, torusFamilyLogGauge_add_nsmul]

end ChangeOfLatticeVector

section Regularity

variable {s : ℝ} {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) s → Λ →ₗ[ℤ] E) {n : ℕ∞ω}
  (hP : ∀ l, ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) n fun t ↦ P t l)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hinj : ∀ t, Function.Injective (P t))

/-- The logarithmic twist is `C^n` at every point over `t ≠ 0`, hence holomorphic there for
holomorphic periods, including on the branch cut of the principal logarithm. -/
theorem contMDiffAt_torusFamilyLogTwist (μ : Λ)
    {y : letI := periodAddAction P
      AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E)}
    (hy : ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ, E)) (𝓘(ℂ).prod 𝓘(ℂ, E)) n (torusFamilyLogTwist P μ) y := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  obtain ⟨⟨t₀, e₀⟩, rfl⟩ := Quotient.exists_rep y
  have ht₀ : (t₀ : ℂ) ≠ 0 := by rwa [torusFamilyProjection_mk] at hy
  have hq := isLocalDiffeomorph_torusFamily_mk P hinj hP
  rw [← (hq (t₀, e₀)).contMDiffAt_comp_iff le_rfl]
  -- A branch centred at `t₀` is holomorphic even if `t₀` lies on the principal branch cut.
  let L : ℂ → ℂ := fun t ↦ log t₀ + log (t / t₀)
  have hL {t : ℂ} (ht : t ≠ 0) : exp (L t) = t := by
    simp only [L]
    rw [Complex.exp_add, exp_log ht₀, exp_log (div_ne_zero ht ht₀), mul_div_cancel₀ _ ht₀]
  have hLc : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ, E)) 𝓘(ℂ) n
      (fun p : Metric.ball (0 : ℂ) s × E ↦ L p.1) (t₀, e₀) := by
    apply contMDiffAt_const.add
    exact (Complex.contDiffAt_log (x := 1) one_mem_slitPlane).contMDiffAt.comp_of_eq
      ((contDiff_id.div_const (t₀ : ℂ)).contMDiff.comp
        (contMDiff_subtypeVal_ball.comp contMDiff_fst)).contMDiffAt
      (by simp [ht₀])
  have hs := hq.contMDiff.contMDiffAt.comp (t₀, e₀)
    (contMDiffAt_fst.prodMk
      (contMDiffAt_snd.sub ((hLc.div_const (2 * π * I)).smul
        ((hP μ).comp contMDiff_fst).contMDiffAt)))
  apply hs.congr_of_eventuallyEq
  have hopen : IsOpen {p : Metric.ball (0 : ℂ) s × E | (p.1 : ℂ) ≠ 0} :=
    isOpen_ne_fun (continuous_subtypeVal.comp continuous_fst) continuous_const
  filter_upwards [hopen.mem_nhds ht₀] with p hp
  exact torusFamilyLogTwist_mk_of_exp_eq P μ (hL hp) p.2

/-- The logarithmic twist as an equivalence of the punctured family `Y* = {t ≠ 0}`. -/
private noncomputable def torusFamilyLogTwistPunctured (μ : Λ) :
    letI := periodAddAction P
    {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} ≃
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
  (torusFamilyLogTwist P μ).subtypeEquiv fun y ↦ by
    rw [torusFamilyProjection_torusFamilyLogTwist]

/-- The restriction of the logarithmic twist to the punctured family is `C^n`. -/
private theorem contMDiff_torusFamilyLogTwistPunctured (μ : Λ) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI : ChartedSpace (ModelProd ℂ E)
        {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
          ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
      Opens.instChartedSpace ⟨_, isOpen_ne_fun
        (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, E)) (𝓘(ℂ).prod 𝓘(ℂ, E)) n
      (torusFamilyLogTwistPunctured P μ) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  let U : Opens (AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E)) :=
    ⟨{y | ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0},
      isOpen_ne_fun (continuous_subtypeVal.comp (continuous_torusFamilyProjection P))
        continuous_const⟩
  let _ : ChartedSpace (ModelProd ℂ E) U := Opens.instChartedSpace U
  refine (ContMDiff.subtypeVal_comp_iff U _).1 fun y ↦ ?_
  exact (contMDiffAt_subtype_iff (U := U) (x := y)).2
    (contMDiffAt_torusFamilyLogTwist P hP hinj μ y.property)

/-- **The logarithmic twist is a diffeomorphism of the punctured family.** For a `C^n` family of
full lattices over a disc, the logarithmic twist `[t, e] ↦ [t, e - (log t / 2πi) • P t μ]`
restricts to a `C^n` diffeomorphism of the punctured family `Y* = {t ≠ 0}`, for its open-subset
atlas, with inverse the twist by `-μ`. For holomorphic periods and `n = ω` it is a biholomorphism
over the punctured disc. -/
noncomputable def torusFamilyLogTwistDiffeomorph (μ : Λ) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI : ChartedSpace (ModelProd ℂ E)
        {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
          ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
      Opens.instChartedSpace ⟨_, isOpen_ne_fun
        (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
    Diffeomorph (𝓘(ℂ).prod 𝓘(ℂ, E)) (𝓘(ℂ).prod 𝓘(ℂ, E))
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0}
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} n :=
  letI := periodAddAction P
  letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  letI : ChartedSpace (ModelProd ℂ E)
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
    Opens.instChartedSpace ⟨_, isOpen_ne_fun
      (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
  { toEquiv := torusFamilyLogTwistPunctured P μ
    contMDiff_toFun := contMDiff_torusFamilyLogTwistPunctured P hP hinj μ
    contMDiff_invFun := by
      convert contMDiff_torusFamilyLogTwistPunctured P hP hinj (-μ) using 1
      ext y
      exact congrArg (· y.val) (torusFamilyLogTwist_symm P μ) }

/-- The diffeomorphism is the logarithmic twist on underlying points. -/
@[simp] theorem coe_torusFamilyLogTwistDiffeomorph_apply (μ : Λ)
    (y : letI := periodAddAction P
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0}) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI : ChartedSpace (ModelProd ℂ E)
        {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
          ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
      Opens.instChartedSpace ⟨_, isOpen_ne_fun
        (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
    (torusFamilyLogTwistDiffeomorph P hP hinj μ y :
        AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E)) =
      torusFamilyLogTwist P μ y :=
  (rfl)

/-- The inverse of the twist diffeomorphism by `μ` is the twist diffeomorphism by `-μ`. -/
@[simp] theorem torusFamilyLogTwistDiffeomorph_symm (μ : Λ) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI : ChartedSpace (ModelProd ℂ E)
        {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
          ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
      Opens.instChartedSpace ⟨_, isOpen_ne_fun
        (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
    (torusFamilyLogTwistDiffeomorph P hP hinj μ).symm =
      torusFamilyLogTwistDiffeomorph P hP hinj (-μ) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
  let _ : ChartedSpace (ModelProd ℂ E)
      {y : AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) s × E) //
        ((torusFamilyProjection P y : Metric.ball (0 : ℂ) s) : ℂ) ≠ 0} :=
    Opens.instChartedSpace ⟨_, isOpen_ne_fun
      (continuous_subtypeVal.comp (continuous_torusFamilyProjection P)) continuous_const⟩
  refine Diffeomorph.ext fun y ↦ Subtype.ext ?_
  exact congrArg (· y.val) (torusFamilyLogTwist_symm P μ)

end Regularity

section Regluing

universe u

variable {m : ℕ} [NeZero m] {r : ℝ} {Λ : Type*} [AddCommGroup Λ]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (P : Metric.ball (0 : ℂ) (r ^ m) → Λ →ₗ[ℤ] E) (l μ : Λ) (hr : 0 < r) {n : ℕ∞ω}
  (hP : ∀ l, ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) n fun t ↦ P t l)
  [∀ t, DiscreteTopology (LinearMap.range (P t))]
  [∀ t, IsZLattice ℝ (LinearMap.range (P t))]
  (hinj : ∀ t, Injective (P t))
  (hfree : letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P (l + m • μ)
    IsCancelSMul (rootsOfUnity m ℂ) (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)))
  {M : Type u} [TopologicalSpace M] [ChartedSpace (ModelProd ℂ E) M] [T2Space M]
  (ι : letI := periodAddAction P
    AddAction.orbitRel.Quotient Λ (Metric.ball (0 : ℂ) (r ^ m) × E) → M)
  (hι : letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    IsLocalDiffeomorph (𝓘(ℂ).prod 𝓘(ℂ, E)) (𝓘(ℂ).prod 𝓘(ℂ, E)) n ι)
  (hιinj : Injective ι)

/-- **Changing the lattice vector changes the regluing map by a twist.** On the class of a point
`(z, e)` with `z ≠ 0`, the regluing map of the logarithmic transform built from `l + m • μ` is
`ι ∘ τ_μ` applied to the logarithmic gauge of `l`, where `τ_μ` is the logarithmic twist. The two
transforms glue the same cyclic quotient (`TauCeti.logTranslationMulAction_add_nsmul`) along
overlap identifications differing by `τ_μ`. -/
theorem coe_torusFamilyLogTransformPartialDiffeomorph_add_nsmul_mk {z : rootsOfUnityBall m r}
    (hz : (z : ℂ) ≠ 0) (e : E) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := ℂ) P (fun l ↦ (hP l).continuous) hinj
    letI := periodAddAction (powPullbackPeriod m r P)
    letI := logTranslationMulAction P (l + m • μ)
    letI := torusFamilyCyclicQuotientChartedSpace P hP hinj (l + m • μ) hfree
    (torusFamilyLogTransformPartialDiffeomorph P (l + m • μ) hr hP hinj hfree ι hι hιinj
        (Quotient.mk _ (Quotient.mk _ (z, e))) : M) =
      ι (torusFamilyLogTwist P μ (torusFamilyLogGauge P l (Quotient.mk _ (z, e)))) := by
  let _ := periodAddAction (powPullbackPeriod m r P)
  rw [coe_torusFamilyLogTransformPartialDiffeomorph_mk P (l + m • μ) hr hP hinj hfree ι hι hιinj
    hz e, ← torusFamilyLogGauge_mk, torusFamilyLogGauge_add_nsmul]

end Regluing

end TauCeti
