/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Data.Set.Function
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The first inner variation of a gradient energy

Let `E` and `G` be finite-dimensional real normed spaces, `F` a `C¹` function on the linear maps
`E → G`, and `u : E → G` a map with energy `∫_D F(Du)`. An *inner variation* of `u` moves the
independent variable: for a compactly supported `C¹` vector field `ξ` on `E` one compares `u` with
`u ∘ Ψ_t`, where `Ψ_t x = x + t ξ(x)`. For small `|t|` the map `Ψ_t` is a diffeomorphism of `E`
which carries every set containing the support of `ξ` onto itself, so the values of `u` are only
rearranged.

This file computes the first inner variation

`d/dt|_{t = 0} ∫_D F(D(u ∘ Ψ_t)) = ∫_D (∂F(Du)[Du ∘ Dξ] - F(Du) div ξ)`,

where `div ξ` is the trace of `Dξ`. The integrand is minus the pairing of `Dξ` with the
energy–momentum tensor `F(Du) I - Duᵀ ∂F(Du)`. The variation is taken along `u ∘ Ψ_t`; along
`u ∘ Ψ_t⁻¹`, which is also used in the literature, the derivative has the opposite sign.

The substitution `y = Ψ_t x` moves the dependence on `t` from the argument of `Du`, where nothing
is differentiable, to `DΨ_t`: the energy becomes
`∫_D F(Du(y) ∘ DΨ_t(Ψ_t⁻¹ y)) |det DΨ_t(Ψ_t⁻¹ y)|⁻¹ dy`, which can be differentiated under the
integral sign.

## Main results

* `TauCeti.eventually_forall_fderiv_comp_innerVariation`: the chain rule
  `D(u ∘ Ψ_t) x = Du(Ψ_t x) ∘ (1 + t Dξ(x))` holds for small `|t|`, at every `x` and for every `u`.
* `TauCeti.hasDerivAt_integral_pullback_innerVariation`: the variational formula for a measurable
  field `M` of linear maps, bounded on the support of `ξ`, in place of `Du`.
* `TauCeti.hasDerivAt_integral_comp_innerVariation_of_integrableOn`: the first inner variation for
  a locally Lipschitz `u` of finite energy.
* `TauCeti.hasDerivAt_integral_comp_innerVariation`: the first inner variation for a Lipschitz `u`
  on an open set of finite measure.

## References

* H. Chan, X. Fernández-Real, A. Figalli, J. Serra, *Global stable solutions to the free boundary
  Allen–Cahn and Bernoulli problems in 3D are one-dimensional*, J. Amer. Math. Soc. 39 (2026),
  arXiv:2503.21245, Section 3.1.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ξ : E → E} {F : (E →L[ℝ] G) → ℝ}

/-! ### The variation as a family of diffeomorphisms -/

/-- For small `|t|` the maps `x ↦ x + t • ξ x` are diffeomorphisms of `E` with derivative within
`1 / 2` of the identity. They are members of a family `Φ` indexed by all `t`, whose inverses are
jointly continuous, are the identity at `t = 0`, and fix the zeros of `ξ`. -/
private theorem exists_diffeomorph_family (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) :
    ∃ ε > 0, ∃ Φ : ℝ → E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ t, |t| < ε → ∀ x, Φ t x = x + t • ξ x ∧ ‖t • fderiv ℝ ξ x‖ ≤ 1 / 2) ∧
      (Continuous fun q : ℝ × E ↦ (Φ q.1).symm q.2) ∧ (∀ y, (Φ 0).symm y = y) ∧
      ∀ t y, ξ y = 0 → (Φ t).symm y = y := by
  obtain ⟨L, hL⟩ := hξ.lipschitzWith_of_hasCompactSupport hξc one_ne_zero
  set ε : ℝ≥0 := (2 * (L + 1))⁻¹
  have hε : 0 < ε := by positivity
  have hLε : ε * L ≤ 1 / 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity), ← mul_assoc]
    simp
  -- For `|t| ≤ ε` the map `x ↦ x + t • ξ x` is a perturbation of the identity by the
  -- `1 / 2`-Lipschitz map `(t / ε) • (ε • ξ)`; the ratio is clamped to `[-1, 1]` for other `t`.
  have hlip : LipschitzWith (1 / 2) fun x ↦ (ε : ℝ) • ξ x :=
    ((lipschitzWith_smul (ε : ℝ)).comp hL).weaken (by simpa using hLε)
  let w (t : ℝ) : ℝ := projIcc (-1) 1 (by norm_num) (t / ε)
  have hw (t : ℝ) : ‖w t‖ ≤ 1 := abs_le.2 (projIcc (-1 : ℝ) 1 (by norm_num) (t / ε)).property
  have hwt {t : ℝ} (ht : |t| < ε) : w t = t / ε := by
    have : t / ε ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_div, NNReal.abs_eq]
      exact (div_le_one (by exact_mod_cast hε)).2 ht.le
    simp only [w, projIcc_of_mem _ this]
  have h2 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  let Φ (t : ℝ) := (hlip.const_smul_of_norm_le_one (hw t)).idAddDiffeomorph h2
    (contDiff_const.smul (contDiff_const.smul hξ)) le_rfl
  have hΦ (t : ℝ) (x : E) : Φ t x = x + w t • (ε : ℝ) • ξ x := by
    simp only [Φ, LipschitzWith.coe_idAddDiffeomorph]
  have hfix (t : ℝ) (y : E) (h : w t • (ε : ℝ) • ξ y = 0) : (Φ t).symm y = y := by
    conv_lhs => rw [← add_zero y, ← h, ← hΦ t y, Diffeomorph.symm_apply_apply]
  refine ⟨ε, hε, Φ, fun t ht x ↦ ⟨?_, ?_⟩, ?_, fun y ↦ hfix 0 y ?_, fun t y hy ↦ hfix t y ?_⟩
  · rw [hΦ, hwt ht, smul_smul, div_mul_cancel₀ _ (by exact_mod_cast hε.ne')]
  · rw [norm_smul, Real.norm_eq_abs]
    calc |t| * ‖fderiv ℝ ξ x‖ ≤ ε * L := by
          gcongr
          exact norm_fderiv_le_of_lipschitz ℝ hL
      _ ≤ 1 / 2 := by exact_mod_cast hLε
  · simpa only [Φ, LipschitzWith.idAddDiffeomorph_symm_apply,
      LipschitzWith.idAddSmulHomeomorph_def] using
      hlip.continuous_idAddSmulHomeomorph_symm h2 (by fun_prop : Continuous w) hw
  · rw [hwt (by simpa using hε), zero_div, zero_smul]
  · rw [hy, smul_zero, smul_zero]

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_id_add_smul (hξ : ContDiff ℝ 1 ξ) (t : ℝ) (x : E) :
    HasFDerivAt (fun x ↦ x + t • ξ x) (1 + t • fderiv ℝ ξ x) x :=
  (hasFDerivAt_id x).add ((hξ.differentiable one_ne_zero x).hasFDerivAt.const_smul t)

/-- **The chain rule for inner variations.** For a compactly supported `C¹` vector field `ξ` and
all small `t`, the derivative of `u ∘ Ψ_t`, where `Ψ_t x = x + t • ξ x`, is
`Du(Ψ_t x) ∘ (1 + t • Dξ(x))` at every point `x`. No differentiability of `u` is assumed: if `u` is
not differentiable at `Ψ_t x`, then `u ∘ Ψ_t` is not differentiable at `x`, and both sides are
zero. -/
theorem eventually_forall_fderiv_comp_innerVariation (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) : ∀ᶠ t : ℝ in 𝓝 0, ∀ (u : E → G) (x : E),
      fderiv ℝ (u ∘ fun y ↦ y + t • ξ y) x =
        (fderiv ℝ u (x + t • ξ x)).comp (1 + t • fderiv ℝ ξ x) := by
  obtain ⟨ε, hε, Φ, hΦ, -⟩ := exists_diffeomorph_family hξ hξc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht u x
  have hcoe : ⇑(Φ t) = fun x ↦ x + t • ξ x := funext fun x ↦ (hΦ t (by simpa using ht) x).1
  have h := ((Φ t).isLocalDiffeomorph x).mfderiv_comp (I' := 𝓘(ℝ, G)) one_ne_zero u
  rwa [mfderiv_eq_fderiv, mfderiv_eq_fderiv, mfderiv_eq_fderiv, hcoe,
    (hasFDerivAt_id_add_smul hξ t x).fderiv] at h

/-! ### The transformed energy density -/

/-- The energy density of `M ∘ (1 + A)` divided by the Jacobian of `1 + A`. -/
private noncomputable def density (F : (E →L[ℝ] G) → ℝ) (M : E →L[ℝ] G) (A : E →L[ℝ] E) : ℝ :=
  F (M.comp (1 + A)) * |(1 + A).det|⁻¹

omit [FiniteDimensional ℝ E] in
private theorem density_zero (M : E →L[ℝ] G) : density F M 0 = F M := by
  simp [density, ContinuousLinearMap.one_def]

omit [FiniteDimensional ℝ E] in
private theorem contDiff_det_one_add :
    ContDiff ℝ 1 fun A : E →L[ℝ] E ↦ (1 + A).det :=
  ContinuousLinearMap.contDiff_det.comp (contDiff_const.add contDiff_id)

private theorem contDiffAt_density (hF : ContDiff ℝ 1 F) {p : (E →L[ℝ] G) × (E →L[ℝ] E)}
    (hp : ‖p.2‖ < 1) :
    ContDiffAt ℝ 1 (fun p : (E →L[ℝ] G) × (E →L[ℝ] E) ↦ density F p.1 p.2) p := by
  have hp0 : (1 + p.2).det ≠ 0 := ContinuousLinearMap.det_one_add_ne_zero hp
  have habs : ContDiffAt ℝ 1 (fun p : (E →L[ℝ] G) × (E →L[ℝ] E) ↦ |(1 + p.2).det|) p :=
    (contDiffAt_abs hp0).fun_comp p (contDiff_det_one_add.comp contDiff_snd).contDiffAt
  exact (hF.comp (contDiff_fst.clm_comp (contDiff_const.add contDiff_snd))).contDiffAt.mul
    (habs.inv (abs_ne_zero.2 hp0))

/-- For `‖M‖ ≤ K` and `‖A‖ ≤ 1 / 2` the transformed density `density F M A` differs from `F M` by
at most `C * ‖A‖`, with a constant `C` which depends only on `F` and `K`. -/
private theorem exists_norm_density_sub_le [FiniteDimensional ℝ G] (hF : ContDiff ℝ 1 F) (K : ℝ) :
    ∃ C : ℝ≥0, ∀ (M : E →L[ℝ] G) (A : E →L[ℝ] E), ‖M‖ ≤ K → ‖A‖ ≤ 1 / 2 →
      ‖density F M A - F M‖ ≤ C * ‖A‖ := by
  obtain ⟨C, hC⟩ := ContDiffOn.exists_lipschitzOnWith (n := 1)
    (f := fun p : (E →L[ℝ] G) × (E →L[ℝ] E) ↦ density F p.1 p.2)
    (s := Metric.closedBall 0 K ×ˢ Metric.closedBall 0 (1 / 2))
    (fun p hp ↦ (contDiffAt_density hF ((mem_closedBall_zero_iff.1 hp.2).trans_lt
      (by norm_num))).contDiffWithinAt) one_ne_zero
    ((convex_closedBall _ _).prod (convex_closedBall _ _))
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine ⟨C, fun M A hM hA ↦ ?_⟩
  simpa [density_zero, Prod.norm_mk] using
    hC.norm_sub_le (x := (M, A)) (y := (M, 0)) (by simpa [hM] using hA) (by simp [hM])

private theorem hasDerivAt_density (hF : ContDiff ℝ 1 F) (M : E →L[ℝ] G)
    {B : ℝ → E →L[ℝ] E} (hB : ContinuousAt B 0) :
    HasDerivAt (fun t ↦ density F M (t • B t))
      (fderiv ℝ F M (M.comp (B 0)) - F M * LinearMap.trace ℝ E (B 0).toLinearMap) 0 := by
  have hA : HasDerivAt (fun t ↦ 1 + t • B t) (B 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_of_eq_zero hB rfl).const_add 1
  have hA0 : (1 : E →L[ℝ] E) = 1 + (0 : ℝ) • B 0 := by simp
  have hdet0 : (1 + (0 : ℝ) • B 0).det = 1 := by simp
  have hdet : HasDerivAt (fun t ↦ (1 + t • B t).det) (LinearMap.trace ℝ E (B 0).toLinearMap) 0 := by
    simpa only [Function.comp_def, traceCLM_apply] using
      ContinuousLinearMap.hasFDerivAt_det_one.comp_hasDerivAt_of_eq 0 hA hA0
  have hinv : HasDerivAt (fun t ↦ |(1 + t • B t).det|⁻¹)
      (-LinearMap.trace ℝ E (B 0).toLinearMap) 0 := by
    have habs := (hasDerivAt_abs_pos (by rw [hdet0]; exact one_pos)).comp (0 : ℝ) hdet
    exact (habs.inv (by simp)).congr_deriv (by simp)
  have hFM : HasDerivAt (fun t ↦ F (M.comp (1 + t • B t))) (fderiv ℝ F M (M.comp (B 0))) 0 :=
    (hF.differentiable one_ne_zero M).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((ContinuousLinearMap.compL ℝ E E G M).hasFDerivAt.comp_hasDerivAt 0 hA)
      (by simp [ContinuousLinearMap.one_def])
  exact (hFM.mul hinv).congr_deriv (by simp [ContinuousLinearMap.one_def, sub_eq_add_neg])

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {D : Set E} {M : E → E →L[ℝ] G}

private theorem aestronglyMeasurable_density (hF : Continuous F)
    (hM : AEStronglyMeasurable M (μ.restrict D)) {A : E → E →L[ℝ] E} (hA : Continuous A) :
    AEStronglyMeasurable (fun y ↦ density F (M y) (A y)) (μ.restrict D) := by
  have h1 : Continuous fun p : (E →L[ℝ] G) × (E →L[ℝ] E) ↦ F (p.1.comp (1 + p.2)) := by fun_prop
  have h2 : Continuous fun y ↦ |(1 + A y).det| := (contDiff_det_one_add.continuous.comp hA).abs
  exact (h1.comp_aestronglyMeasurable (hM.prodMk hA.aestronglyMeasurable)).mul
    h2.measurable.inv.aestronglyMeasurable

variable [μ.IsAddHaarMeasure]

/-- The change of variables `y = x + t • ξ x`, which preserves `D`. -/
private theorem setIntegral_pullback_eq_setIntegral_density (hD : MeasurableSet D)
    (hξ : ContDiff ℝ 1 ξ) (hξD : support ξ ⊆ D) {t : ℝ} (Φ : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hΦ : ∀ x, Φ x = x + t • ξ x ∧ ‖t • fderiv ℝ ξ x‖ ≤ 1 / 2) :
    ∫ x in D, F ((M (x + t • ξ x)).comp (1 + t • fderiv ℝ ξ x)) ∂μ =
      ∫ y in D, density F (M y) (t • fderiv ℝ ξ (Φ.symm y)) ∂μ := by
  have hcoe : ⇑Φ = fun x ↦ x + t • ξ x := funext fun x ↦ (hΦ x).1
  have hmem : ∀ x, Φ x ∈ D ↔ x ∈ D :=
    (EquivLike.injective Φ).apply_mem_iff_of_eq_self (K := support ξ)
      (fun x hx ↦ by simp [hcoe, notMem_support.1 hx]) hξD
  have himage : Φ '' D = D :=
    (image_subset_iff.2 fun x hx ↦ (hmem x).2 hx).antisymm fun y hy ↦
      ⟨Φ.symm y, (hmem _).1 (by simpa using hy), Φ.apply_symm_apply y⟩
  conv_rhs => rw [← himage]
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hD (fun x _ ↦ by
    simpa only [hcoe] using (hasFDerivAt_id_add_smul hξ t x).hasFDerivWithinAt)
    (EquivLike.injective Φ).injOn]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hdet : (1 + t • fderiv ℝ ξ x).det ≠ 0 :=
    ContinuousLinearMap.det_one_add_ne_zero ((hΦ x).2.trans_lt (by norm_num))
  simp only [density, Diffeomorph.symm_apply_apply, smul_eq_mul, ← (hΦ x).1]
  field_simp

/-! ### The first inner variation -/

variable [FiniteDimensional ℝ G]

/-- **The first inner variation of the energy of a field of linear maps.** Let `F` be a `C¹`
function on the linear maps `E → G`, `ξ` a compactly supported `C¹` vector field with support in a
measurable set `D`, and `M` a measurable field of linear maps `E → G`, bounded almost everywhere on
the topological support of `ξ`, for which `F ∘ M` is integrable on `D`. With `Ψ_t x = x + t • ξ x`,
the energy `∫_D F(M(Ψ_t x) ∘ DΨ_t(x)) dx` of the pullback of `M` by `Ψ_t` is differentiable at
`t = 0`, with derivative `∫_D (∂F(M)[M ∘ Dξ] - F(M) div ξ)`. -/
theorem hasDerivAt_integral_pullback_innerVariation (hD : MeasurableSet D) (hF : ContDiff ℝ 1 F)
    (hM : AEStronglyMeasurable M (μ.restrict D)) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (hξD : support ξ ⊆ D) {K : ℝ}
    (hMK : ∀ᵐ y ∂μ.restrict D, y ∈ tsupport ξ → ‖M y‖ ≤ K)
    (hint : IntegrableOn (fun x ↦ F (M x)) D μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in D, F ((M (x + t • ξ x)).comp (1 + t • fderiv ℝ ξ x)) ∂μ)
      (∫ x in D, (fderiv ℝ F (M x) ((M x).comp (fderiv ℝ ξ x)) -
        F (M x) * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) ∂μ) 0 := by
  obtain ⟨ε, hε, Φ, hΦ, hΦc, hΦ0, hΦfix⟩ := exists_diffeomorph_family hξ hξc
  have hξ' : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  obtain ⟨S, hS⟩ := (hξc.fderiv ℝ).exists_bound_of_continuous hξ'
  obtain ⟨C, hC⟩ := exists_norm_density_sub_le hF K
  let g (t : ℝ) (y : E) : ℝ := density F (M y) (t • fderiv ℝ ξ ((Φ t).symm y))
  let g' (y : E) : ℝ := fderiv ℝ F (M y) ((M y).comp (fderiv ℝ ξ y)) -
    F (M y) * LinearMap.trace ℝ E (fderiv ℝ ξ y).toLinearMap
  have hg0 : g 0 = fun y ↦ F (M y) := funext fun y ↦ by simp only [g, zero_smul, density_zero]
  have hint0 : Integrable (g 0) (μ.restrict D) := hg0 ▸ hint
  have hdom : ∀ᵐ y ∂μ.restrict D, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖g t y - g 0 y‖ ≤ (tsupport ξ).indicator (fun _ ↦ C * S) y * ‖t - 0‖ := by
    filter_upwards [hMK] with y hy t ht
    rw [hg0, sub_zero]
    by_cases hyξ : y ∈ tsupport ξ
    · refine (hC _ _ (hy hyξ) (hΦ t (by simpa using ht) _).2).trans ?_
      rw [indicator_of_mem hyξ, norm_smul, mul_assoc, mul_comm S]
      gcongr
      exact hS _
    · -- Off the support of `ξ` the variation is the identity, so the integrand does not move.
      simp [g, hΦfix t y (image_eq_zero_of_notMem_tsupport hyξ),
        fderiv_of_notMem_tsupport ℝ hyξ, hyξ, density_zero]
  have hg' (y : E) : HasDerivAt (g · y) (g' y) 0 := by
    have hB : Continuous fun t : ℝ ↦ fderiv ℝ ξ ((Φ t).symm y) :=
      hξ'.comp (hΦc.comp (Continuous.prodMk_left y))
    simpa only [hΦ0] using hasDerivAt_density hF (M y) hB.continuousAt
  have hmeas' : AEStronglyMeasurable g' (μ.restrict D) := by
    have h : Continuous fun p : (E →L[ℝ] G) × (E →L[ℝ] E) ↦
        fderiv ℝ F p.1 (p.1.comp p.2) - F p.1 * traceCLM ℝ E p.2 := by
      have := hF.continuous_fderiv one_ne_zero
      fun_prop
    simpa only [traceCLM_apply] using
      h.comp_aestronglyMeasurable (hM.prodMk hξ'.aestronglyMeasurable)
  obtain ⟨hint', hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' (F := g)
    (Metric.ball_mem_nhds (0 : ℝ) hε)
    (fun t _ ↦ aestronglyMeasurable_density hF.continuous hM
      ((hξ'.comp (hΦc.comp (Continuous.prodMk_right t))).const_smul t))
    hint0
    (ContinuousLinearMap.toSpanSingletonCLE.continuous.comp_aestronglyMeasurable hmeas') hdom
    ((integrable_indicator_iff (isClosed_tsupport ξ).measurableSet).2
      (integrableOn_const hξc.measure_lt_top.ne)).restrict
    (Eventually.of_forall fun y ↦ (hg' y).hasFDerivAt)
  refine (hderiv.hasDerivAt.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [ContinuousLinearMap.integral_apply hint']
    simp [g']
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    exact setIntegral_pullback_eq_setIntegral_density hD hξ hξD (Φ t) (hΦ t (by simpa using ht))

variable {u : E → G}

/-- **The first inner variation of `∫ F(Du)`, for a locally Lipschitz map of finite energy.** Let
`F` be a `C¹` function on the linear maps `E → G`, `u` a locally Lipschitz map on an open set `D`
for which `F(Du)` is integrable on `D`, and `ξ` a `C¹` vector field with compact support in `D`.
Then `t ↦ ∫_D F(D(u ∘ Ψ_t))`, where `Ψ_t x = x + t • ξ x`, is differentiable at `0`, with derivative
`∫_D (∂F(Du)[Du ∘ Dξ] - F(Du) div ξ)`. -/
theorem hasDerivAt_integral_comp_innerVariation_of_integrableOn (hD : IsOpen D)
    (hF : ContDiff ℝ 1 F) (hu : LocallyLipschitzOn D u)
    (hint : IntegrableOn (fun x ↦ F (fderiv ℝ u x)) D μ) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (hξD : tsupport ξ ⊆ D) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in D, F (fderiv ℝ (u ∘ fun y ↦ y + t • ξ y) x) ∂μ)
      (∫ x in D, (fderiv ℝ F (fderiv ℝ u x) ((fderiv ℝ u x).comp (fderiv ℝ ξ x)) -
        F (fderiv ℝ u x) * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) ∂μ) 0 := by
  -- `u` is Lipschitz on a neighborhood of the support of `ξ`, so `Du` is bounded there.
  obtain ⟨δ, hδ, hδD⟩ := hξc.isCompact.exists_cthickening_subset_open hD hξD
  obtain ⟨K, hK⟩ := (hu.mono hδD).exists_lipschitzOnWith_of_compact hξc.isCompact.cthickening
  have hbound (y : E) (hy : y ∈ tsupport ξ) : ‖fderiv ℝ u y‖ ≤ K :=
    norm_fderiv_le_of_lipschitzOn ℝ (mem_of_superset
      (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ _ hy))
      (Metric.thickening_subset_cthickening _ _)) hK
  refine (hasDerivAt_integral_pullback_innerVariation hD.measurableSet hF
    (measurable_fderiv ℝ u).aestronglyMeasurable hξ hξc ((subset_tsupport ξ).trans hξD)
    (Eventually.of_forall hbound) hint).congr_of_eventuallyEq ?_
  filter_upwards [eventually_forall_fderiv_comp_innerVariation (G := G) hξ hξc] with t ht
  simp only [ht u]

/-- **The first inner variation of `∫ F(Du)`.** Let `F` be a `C¹` function on the linear maps
`E → G`, `u` a Lipschitz map on an open set `D` of finite measure, and `ξ` a `C¹` vector field with
compact support in `D`. Then `t ↦ ∫_D F(D(u ∘ Ψ_t))`, where `Ψ_t x = x + t • ξ x`, is differentiable
at `0`, with derivative `∫_D (∂F(Du)[Du ∘ Dξ] - F(Du) div ξ)`. -/
theorem hasDerivAt_integral_comp_innerVariation (hD : IsOpen D) (hμD : μ D ≠ ⊤)
    (hF : ContDiff ℝ 1 F) {K : ℝ≥0} (hu : LipschitzOnWith K u D) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (hξD : tsupport ξ ⊆ D) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in D, F (fderiv ℝ (u ∘ fun y ↦ y + t • ξ y) x) ∂μ)
      (∫ x in D, (fderiv ℝ F (fderiv ℝ u x) ((fderiv ℝ u x).comp (fderiv ℝ ξ x)) -
        F (fderiv ℝ u x) * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) ∂μ) 0 := by
  -- `Du` takes values in a closed ball on `D`, on which the continuous `F` is bounded.
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E →L[ℝ] G) K).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  refine hasDerivAt_integral_comp_innerVariation_of_integrableOn hD hF
    (fun _ _ ↦ ⟨K, D, self_mem_nhdsWithin, hu⟩)
    (Measure.integrableOn_of_bounded hμD
      (hF.continuous.measurable.comp (measurable_fderiv ℝ u)).aestronglyMeasurable (M := C) ?_)
    hξ hξc hξD
  filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
  exact hC _ (mem_closedBall_zero_iff.2 (norm_fderiv_le_of_lipschitzOn ℝ (hD.mem_nhds hy) hu))

end TauCeti
