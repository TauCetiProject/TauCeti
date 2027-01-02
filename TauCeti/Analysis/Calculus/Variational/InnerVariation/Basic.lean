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
import TauCeti.Analysis.Calculus.FDeriv.Lipschitz.Compact
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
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

* `TauCeti.eventually_forall_fderiv_comp_innerVariation`: for a Lipschitz `C¹` field `ξ` on a Banach
  space, the chain rule `D(u ∘ Ψ_t) x = Du(Ψ_t x) ∘ (1 + t Dξ(x))` holds for small `|t|`, at every
  `x` and for every `u`.
* `TauCeti.hasDerivAt_integral_pullback_innerVariation`: the variational formula for a field
  `M` of linear maps, measurable and bounded on the support of `ξ`, in place of `Du`, and with a
  real weight transported by `Ψ_t`.
* `MeasureTheory.IntegrableOn.hasDerivAt_setIntegral_comp_add_smul`: the derivative of
  `∫_D h(Ψ_t x) dx` at `t = 0` is `-∫_D h div ξ`, for every `h` integrable on `D`.
* `TauCeti.hasDerivAt_integral_comp_innerVariation_of_integrableOn`: the first inner variation for
  a locally Lipschitz `u` of finite energy.
* `TauCeti.hasDerivAt_integral_comp_innerVariation`: the first inner variation for a Lipschitz `u`
  on an open set of finite measure.
* `TauCeti.eventually_integrableOn_pullback_innerVariation`,
  `MeasureTheory.IntegrableOn.eventually_comp_add_smul`,
  `TauCeti.eventually_integrableOn_comp_innerVariation`: under the same hypotheses, the integrands
  above are integrable for all small `t`.

## References

* H. Chan, X. Fernández-Real, A. Figalli, J. Serra, *Global stable solutions to the free boundary
  Allen–Cahn and Bernoulli problems in 3D are one-dimensional*, J. Amer. Math. Soc. 39 (2026),
  arXiv:2503.21245, Section 3.1.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ξ : E → E} {L : ℝ≥0} {F : (E →L[ℝ] G) → ℝ}

/-! ### The variation as a family of diffeomorphisms -/

/-- `LipschitzWith.exists_diffeomorph_family_add_smul` for a Lipschitz `C¹` field `ξ`, with a
range of `t` in which `t • ξ` is `1 / 2`-Lipschitz, and with the points fixed by the diffeomorphisms
expressed through their inverses. -/
private theorem exists_diffeomorph_family [CompleteSpace E] (hξ : ContDiff ℝ 1 ξ)
    (hL : LipschitzWith L ξ) :
    ∃ ε > 0, ∃ Φ : ℝ → E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ t : ℝ, |t| < ε → LipschitzWith (1 / 2) (t • ξ) ∧ ∀ x, Φ t x = x + t • ξ x) ∧
      (Continuous fun q : ℝ × E ↦ (Φ q.1).symm q.2) ∧ (∀ y, (Φ 0).symm y = y) ∧
      ∀ t y, ξ y = 0 → (Φ t).symm y = y := by
  set ε : ℝ≥0 := (2 * (L + 1))⁻¹
  have hLε : ε * L ≤ 1 / 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity), ← mul_assoc]
    simp
  obtain ⟨Φ, hΦ, hΦc, hΦfix⟩ :=
    hL.exists_diffeomorph_family_add_smul hξ le_rfl (hLε.trans_lt (by norm_num))
  have hsymm {t : ℝ} {y : E} (h : Φ t y = y) : (Φ t).symm y = y := by
    conv_lhs => rw [← h, Diffeomorph.symm_apply_apply]
  refine ⟨ε, by positivity, Φ, fun t ht ↦ ⟨?_, hΦ t ht.le⟩, hΦc,
    fun y ↦ hsymm (by simp [hΦ 0]), fun t y hy ↦ hsymm (hΦfix t y hy)⟩
  refine ((lipschitzWith_smul t).comp hL).weaken (le_trans ?_ hLε)
  gcongr
  exact ht.le

private theorem hasFDerivAt_id_add_smul (hξ : ContDiff ℝ 1 ξ) (t : ℝ) (x : E) :
    HasFDerivAt (fun x ↦ x + t • ξ x) (1 + t • fderiv ℝ ξ x) x :=
  (hasFDerivAt_id x).add ((hξ.differentiable one_ne_zero x).hasFDerivAt.const_smul t)

private theorem norm_smul_fderiv_le (hξ : ContDiff ℝ 1 ξ) {t : ℝ}
    (hlip : LipschitzWith (1 / 2) (t • ξ)) (x : E) : ‖t • fderiv ℝ ξ x‖ ≤ 1 / 2 := by
  rw [← fderiv_const_smul (hξ.differentiable one_ne_zero x)]
  simpa using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)

/-- The substitution `y = x + t • ξ x` preserves every set containing the support of `ξ`. -/
private theorem image_diffeomorph_eq {D : Set E} (hξD : support ξ ⊆ D) {t : ℝ}
    (Φ : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (hΦ : ∀ x, Φ x = x + t • ξ x) : Φ '' D = D :=
  image_perm (σ := Φ.toEquiv) fun x hx ↦ hξD fun h ↦ hx ((hΦ x).trans (by simp [h]))

private theorem hasFDerivWithinAt_diffeomorph {D : Set E} (hξ : ContDiff ℝ 1 ξ) {t : ℝ}
    (Φ : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (hΦ : ∀ x, Φ x = x + t • ξ x) (x : E) :
    HasFDerivWithinAt Φ (1 + t • fderiv ℝ ξ x) D x := by
  simpa only [(funext hΦ : ⇑Φ = fun x ↦ x + t • ξ x)] using
    (hasFDerivAt_id_add_smul hξ t x).hasFDerivWithinAt

/-- **The chain rule for inner variations.** For a Lipschitz `C¹` vector field `ξ` on a real Banach
space, for instance a compactly supported one (`ContDiff.lipschitzWith_of_hasCompactSupport`), and
all small `t`, the derivative of `u ∘ Ψ_t`, where `Ψ_t x = x + t • ξ x`, is
`Du(Ψ_t x) ∘ (1 + t • Dξ(x))` at every point `x`. No differentiability of `u` is assumed: if `u` is
not differentiable at `Ψ_t x`, then `u ∘ Ψ_t` is not differentiable at `x`, and both sides are
zero. -/
theorem eventually_forall_fderiv_comp_innerVariation [CompleteSpace E] (hξ : ContDiff ℝ 1 ξ)
    (hL : LipschitzWith L ξ) : ∀ᶠ t : ℝ in 𝓝 0, ∀ (u : E → G) (x : E),
      fderiv ℝ (u ∘ fun y ↦ y + t • ξ y) x =
        (fderiv ℝ u (x + t • ξ x)).comp (1 + t • fderiv ℝ ξ x) := by
  obtain ⟨ε, hε, Φ, hΦ, -⟩ := exists_diffeomorph_family hξ hL
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht u x
  have hcoe : ⇑(Φ t) = fun x ↦ x + t • ξ x := funext fun x ↦ (hΦ t (by simpa using ht)).2 x
  have h := ((Φ t).isLocalDiffeomorph x).mfderiv_comp (I' := 𝓘(ℝ, G)) one_ne_zero u
  rwa [mfderiv_eq_fderiv, mfderiv_eq_fderiv, mfderiv_eq_fderiv, hcoe,
    (hasFDerivAt_id_add_smul hξ t x).fderiv] at h

/-! ### The transformed energy density -/

/-- The energy density of `M ∘ (1 + A)` divided by the Jacobian of `1 + A`. -/
private noncomputable def density (F : (E →L[ℝ] G) → ℝ) (M : E →L[ℝ] G) (A : E →L[ℝ] E) : ℝ :=
  F (M.comp (1 + A)) * |(1 + A).det|⁻¹

private theorem density_zero (M : E →L[ℝ] G) : density F M 0 = F M := by
  simp [density, ContinuousLinearMap.one_def]

/-- Off the support of `ξ` the inner variation is the identity, and the density does not move. -/
private theorem density_smul_fderiv_of_notMem_tsupport {M : E →L[ℝ] G} {t : ℝ} {y z : E}
    (hy : y ∉ tsupport ξ) (hz : ξ y = 0 → z = y) :
    density F M (t • fderiv ℝ ξ z) = F M := by
  rw [hz (image_eq_zero_of_notMem_tsupport hy), fderiv_of_notMem_tsupport ℝ hy, smul_zero,
    density_zero]

private theorem contDiff_det_one_add :
    ContDiff ℝ 1 fun A : E →L[ℝ] E ↦ (1 + A).det :=
  ContinuousLinearMap.contDiff_det.comp (contDiff_const.add contDiff_id)

variable [FiniteDimensional ℝ E]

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

/-- The integrand of the substitution `y = x + t • ξ x`: the Jacobian of the substitution cancels
the one in `density`. -/
private theorem mul_comp_eq_abs_det_smul_density (hξ : ContDiff ℝ 1 ξ) (w : E → ℝ)
    (M : E → E →L[ℝ] G) {t : ℝ} (Φ : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hlip : LipschitzWith (1 / 2) (t • ξ)) (hΦ : ∀ x, Φ x = x + t • ξ x) (x : E) :
    w (x + t • ξ x) * F ((M (x + t • ξ x)).comp (1 + t • fderiv ℝ ξ x)) =
      |(1 + t • fderiv ℝ ξ x).det| •
        (w (Φ x) * density F (M (Φ x)) (t • fderiv ℝ ξ (Φ.symm (Φ x)))) := by
  have hdet : (1 + t • fderiv ℝ ξ x).det ≠ 0 :=
    ContinuousLinearMap.det_one_add_ne_zero ((norm_smul_fderiv_le hξ hlip x).trans_lt (by norm_num))
  simp only [density, Diffeomorph.symm_apply_apply, smul_eq_mul, ← hΦ x]
  field_simp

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
private theorem setIntegral_pullback_eq_setIntegral_density
    (hξ : ContDiff ℝ 1 ξ) (hξD : support ξ ⊆ D) (w : E → ℝ) {t : ℝ}
    (Φ : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hlip : LipschitzWith (1 / 2) (t • ξ)) (hΦ : ∀ x, Φ x = x + t • ξ x) :
    ∫ x in D, w (x + t • ξ x) * F ((M (x + t • ξ x)).comp (1 + t • fderiv ℝ ξ x)) ∂μ =
      ∫ y in D, w y * density F (M y) (t • fderiv ℝ ξ (Φ.symm y)) ∂μ := by
  wlog hD : MeasurableSet D generalizing D with H
  · simpa only [Measure.restrict_toMeasurable_of_sfinite, IntegrableOn] using
      H (hξD.trans (subset_toMeasurable μ D)) (measurableSet_toMeasurable μ D)
  conv_rhs => rw [← image_diffeomorph_eq hξD Φ hΦ]
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hD
    (fun x _ ↦ hasFDerivWithinAt_diffeomorph hξ Φ hΦ x) (EquivLike.injective Φ).injOn]
  exact integral_congr_ae
    (Eventually.of_forall (mul_comp_eq_abs_det_smul_density hξ w M Φ hlip hΦ))

/-- The change of variables `y = x + t • ξ x` preserves integrability on `D`. -/
private theorem integrableOn_pullback_iff_integrableOn_density
    (hξ : ContDiff ℝ 1 ξ) (hξD : support ξ ⊆ D) (w : E → ℝ) {t : ℝ}
    (Φ : E ≃ₘ^1⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hlip : LipschitzWith (1 / 2) (t • ξ)) (hΦ : ∀ x, Φ x = x + t • ξ x) :
    IntegrableOn (fun x ↦ w (x + t • ξ x) *
        F ((M (x + t • ξ x)).comp (1 + t • fderiv ℝ ξ x))) D μ ↔
      IntegrableOn (fun y ↦ w y * density F (M y) (t • fderiv ℝ ξ (Φ.symm y))) D μ := by
  wlog hD : MeasurableSet D generalizing D with H
  · simpa only [Measure.restrict_toMeasurable_of_sfinite, IntegrableOn] using
      H (hξD.trans (subset_toMeasurable μ D)) (measurableSet_toMeasurable μ D)
  conv_rhs => rw [← image_diffeomorph_eq hξD Φ hΦ]
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hD
    (fun x _ ↦ hasFDerivWithinAt_diffeomorph hξ Φ hΦ x) (EquivLike.injective Φ).injOn]
  exact integrable_congr
    (Eventually.of_forall (mul_comp_eq_abs_det_smul_density hξ w M Φ hlip hΦ))

/-! ### The first inner variation -/

variable [FiniteDimensional ℝ G] {w : E → ℝ}

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The transformed integrand moves by at most a multiple of `|t| |w|` on the support of `ξ`, and
not at all off it. -/
private theorem exists_norm_mul_density_sub_le (hF : ContDiff ℝ 1 F) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) {K : ℝ} (hMK : ∀ᵐ y ∂μ.restrict D, y ∈ tsupport ξ → ‖M y‖ ≤ K) :
    ∃ C : ℝ, ∀ᵐ y ∂μ.restrict D, ∀ (t : ℝ) (z : E), LipschitzWith (1 / 2) (t • ξ) →
      (ξ y = 0 → z = y) →
        ‖w y * density F (M y) (t • fderiv ℝ ξ z) - w y * F (M y)‖ ≤
          (tsupport ξ).indicator (fun y ↦ C * ‖w y‖) y * |t| := by
  obtain ⟨S, hS⟩ := (hξc.fderiv ℝ).exists_bound_of_continuous (hξ.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := exists_norm_density_sub_le hF K
  refine ⟨C * S, ?_⟩
  filter_upwards [hMK] with y hy t z ht hz
  by_cases hyξ : y ∈ tsupport ξ
  · rw [indicator_of_mem hyξ, ← mul_sub, norm_mul]
    calc ‖w y‖ * ‖density F (M y) (t • fderiv ℝ ξ z) - F (M y)‖
        ≤ ‖w y‖ * (C * (|t| * S)) := by
          gcongr
          refine (hC _ _ (hy hyξ) (norm_smul_fderiv_le hξ ht z)).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact hS z
      _ = C * S * ‖w y‖ * |t| := by ring
  · simp [density_smul_fderiv_of_notMem_tsupport hyξ hz, hyξ]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private theorem integrable_indicator_const_mul_norm (hw : IntegrableOn w (D ∩ tsupport ξ) μ)
    (C : ℝ) : Integrable ((tsupport ξ).indicator fun y ↦ C * ‖w y‖) (μ.restrict D) := by
  rw [integrable_indicator_iff (isClosed_tsupport ξ).measurableSet, IntegrableOn,
    Measure.restrict_restrict (isClosed_tsupport ξ).measurableSet, inter_comm]
  exact hw.norm.const_mul C

omit [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure] in
/-- The transformed integrand is measurable on `D`: off the support of `ξ` it is the original one,
so the field `M` and the weight `w` have to be measurable only on the support. -/
private theorem aestronglyMeasurable_mul_density (hF : Continuous F)
    (hM : AEStronglyMeasurable M (μ.restrict (D ∩ tsupport ξ)))
    (hw : AEStronglyMeasurable w (μ.restrict (D ∩ tsupport ξ)))
    (hwF : AEStronglyMeasurable (fun x ↦ w x * F (M x)) (μ.restrict D))
    (hξ : Continuous (fderiv ℝ ξ)) {σ : E → E} (hσ : Continuous σ)
    (hσξ : ∀ y, ξ y = 0 → σ y = y) (t : ℝ) :
    AEStronglyMeasurable (fun y ↦ w y * density F (M y) (t • fderiv ℝ ξ (σ y)))
      (μ.restrict D) := by
  refine .of_restrict_of_ae_compl_eq (s := tsupport ξ) ?_ hwF (Eventually.of_forall fun y hy ↦ ?_)
  · rw [Measure.restrict_restrict (isClosed_tsupport ξ).measurableSet, inter_comm]
    exact hw.mul (aestronglyMeasurable_density hF hM ((hξ.comp hσ).const_smul t))
  · rw [density_smul_fderiv_of_notMem_tsupport hy (hσξ y)]

/-- **Inner variations preserve finiteness of the energy.** Under the hypotheses of
`TauCeti.hasDerivAt_integral_pullback_innerVariation`, the energy density of the pullback by
`Ψ_t x = x + t • ξ x` is integrable on `D` for all small `t`. -/
theorem eventually_integrableOn_pullback_innerVariation (hF : ContDiff ℝ 1 F)
    (hM : AEStronglyMeasurable M (μ.restrict (D ∩ tsupport ξ)))
    (hw : IntegrableOn w (D ∩ tsupport ξ) μ)
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hξD : support ξ ⊆ D) {K : ℝ}
    (hMK : ∀ᵐ y ∂μ.restrict D, y ∈ tsupport ξ → ‖M y‖ ≤ K)
    (hint : IntegrableOn (fun x ↦ w x * F (M x)) D μ) :
    ∀ᶠ t : ℝ in 𝓝 0, IntegrableOn (fun x ↦ w (x + t • ξ x) *
      F ((M (x + t • ξ x)).comp (1 + t • fderiv ℝ ξ x))) D μ := by
  obtain ⟨L, hL⟩ := hξ.lipschitzWith_of_hasCompactSupport hξc one_ne_zero
  obtain ⟨ε, hε, Φ, hΦ, -, -, hΦfix⟩ := exists_diffeomorph_family hξ hL
  obtain ⟨C, hC⟩ := exists_norm_mul_density_sub_le (w := w) hF hξ hξc hMK
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  obtain ⟨hlip, hΦt⟩ := hΦ t (by simpa using ht)
  rw [integrableOn_pullback_iff_integrableOn_density hξ hξD w (Φ t) hlip hΦt]
  have hmeas := aestronglyMeasurable_mul_density hF.continuous hM hw.aestronglyMeasurable
    hint.aestronglyMeasurable (hξ.continuous_fderiv one_ne_zero) (Φ t).symm.continuous (hΦfix t) t
  refine (((integrable_indicator_const_mul_norm hw C).mul_const |t|).mono'
    (hmeas.sub hint.aestronglyMeasurable) ?_).add hint |>.congr (Eventually.of_forall fun y ↦ ?_)
  · filter_upwards [hC] with y hy using hy t _ hlip (hΦfix t y)
  · simp

/-- **The first inner variation of the energy of a field of linear maps.** Let `F` be a `C¹`
function on the linear maps `E → G`, `ξ` a compactly supported `C¹` vector field with support in a
set `D`, `M` a field of linear maps `E → G`, measurable and almost everywhere bounded on the part of
`D` in the topological support of `ξ`, and `w` a real weight, integrable there, for which `w F(M)`
is integrable on `D`. With `Ψ_t x = x + t • ξ x`, the energy
`∫_D w(Ψ_t x) F(M(Ψ_t x) ∘ DΨ_t(x)) dx` of the pullback of `M` and `w` by `Ψ_t` is differentiable
at `t = 0`, with derivative `∫_D w (∂F(M)[M ∘ Dξ] - F(M) div ξ)`. No regularity of `w` is needed:
it may be the indicator function of a set, whose volume is then varied. -/
theorem hasDerivAt_integral_pullback_innerVariation (hF : ContDiff ℝ 1 F)
    (hM : AEStronglyMeasurable M (μ.restrict (D ∩ tsupport ξ)))
    (hw : IntegrableOn w (D ∩ tsupport ξ) μ)
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hξD : support ξ ⊆ D) {K : ℝ}
    (hMK : ∀ᵐ y ∂μ.restrict D, y ∈ tsupport ξ → ‖M y‖ ≤ K)
    (hint : IntegrableOn (fun x ↦ w x * F (M x)) D μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in D, w (x + t • ξ x) *
        F ((M (x + t • ξ x)).comp (1 + t • fderiv ℝ ξ x)) ∂μ)
      (∫ x in D, w x * (fderiv ℝ F (M x) ((M x).comp (fderiv ℝ ξ x)) -
        F (M x) * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap) ∂μ) 0 := by
  obtain ⟨L, hL⟩ := hξ.lipschitzWith_of_hasCompactSupport hξc one_ne_zero
  obtain ⟨ε, hε, Φ, hΦ, hΦc, hΦ0, hΦfix⟩ := exists_diffeomorph_family hξ hL
  have hξ' : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := exists_norm_mul_density_sub_le (w := w) hF hξ hξc hMK
  let g (t : ℝ) (y : E) : ℝ := w y * density F (M y) (t • fderiv ℝ ξ ((Φ t).symm y))
  let g' (y : E) : ℝ := w y * (fderiv ℝ F (M y) ((M y).comp (fderiv ℝ ξ y)) -
    F (M y) * LinearMap.trace ℝ E (fderiv ℝ ξ y).toLinearMap)
  have hg0 : g 0 = fun y ↦ w y * F (M y) :=
    funext fun y ↦ by simp only [g, zero_smul, density_zero]
  have hdom : ∀ᵐ y ∂μ.restrict D, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖g t y - g 0 y‖ ≤ (tsupport ξ).indicator (fun y ↦ C * ‖w y‖) y * ‖t - 0‖ := by
    filter_upwards [hC] with y hy t ht
    rw [hg0, sub_zero, Real.norm_eq_abs t]
    exact hy t _ (hΦ t (by simpa using ht)).1 (hΦfix t y)
  have hg' (y : E) : HasDerivAt (g · y) (g' y) 0 := by
    have hB : Continuous fun t : ℝ ↦ fderiv ℝ ξ ((Φ t).symm y) :=
      hξ'.comp (hΦc.comp (Continuous.prodMk_left y))
    simpa only [hΦ0] using (hasDerivAt_density hF (M y) hB.continuousAt).const_mul (w y)
  have hmeas' : AEStronglyMeasurable g' (μ.restrict D) := by
    have h : Continuous fun p : (E →L[ℝ] G) × (E →L[ℝ] E) ↦
        fderiv ℝ F p.1 (p.1.comp p.2) - F p.1 * traceCLM ℝ E p.2 := by
      have := hF.continuous_fderiv one_ne_zero
      fun_prop
    refine .of_restrict_of_ae_compl_eq (v := 0) (s := tsupport ξ) ?_ aestronglyMeasurable_const
      (Eventually.of_forall fun y hy ↦ by simp [g', fderiv_of_notMem_tsupport ℝ hy])
    rw [Measure.restrict_restrict (isClosed_tsupport ξ).measurableSet, inter_comm]
    simpa only [g', traceCLM_apply, Pi.mul_def] using hw.aestronglyMeasurable.mul
      (h.comp_aestronglyMeasurable (hM.prodMk hξ'.aestronglyMeasurable))
  obtain ⟨hint', hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' (F := g)
    (Metric.ball_mem_nhds (0 : ℝ) hε)
    (fun t _ ↦ aestronglyMeasurable_mul_density hF.continuous hM hw.aestronglyMeasurable
      hint.aestronglyMeasurable hξ' (Φ t).symm.continuous (hΦfix t) t)
    (hg0 ▸ hint)
    (ContinuousLinearMap.toSpanSingletonCLE.continuous.comp_aestronglyMeasurable hmeas') hdom
    (integrable_indicator_const_mul_norm hw C)
    (Eventually.of_forall fun y ↦ (hg' y).hasFDerivAt)
  refine (hderiv.hasDerivAt.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [ContinuousLinearMap.integral_apply hint']
    simp [g']
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    have h := hΦ t (by simpa using ht)
    exact setIntegral_pullback_eq_setIntegral_density hξ hξD w (Φ t) h.1 h.2

/-! ### The first variation of an integral under transport of the integrand -/

section Transport

variable {h : E → ℝ}

/-- If `h` is integrable on a set `D` containing the support of a compactly supported
`C¹` vector field `ξ`, then so is `x ↦ h (x + t • ξ x)`, for all small `t`. -/
theorem _root_.MeasureTheory.IntegrableOn.eventually_comp_add_smul (hint : IntegrableOn h D μ)
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hξD : support ξ ⊆ D) :
    ∀ᶠ t : ℝ in 𝓝 0, IntegrableOn (fun x ↦ h (x + t • ξ x)) D μ := by
  simpa using eventually_integrableOn_pullback_innerVariation (F := fun _ : E →L[ℝ] ℝ ↦ (1 : ℝ))
    (M := 0) (w := h) (K := 0) contDiff_const aestronglyMeasurable_const
    (hint.mono_set inter_subset_left) hξ hξc hξD (by simp)
    (by simpa using hint)

/-- **The first variation of an integral under transport of the integrand.** Let `h` be integrable
on a set `D` and `ξ` a compactly supported `C¹` vector field with support in `D`. Then
`t ↦ ∫_D h (x + t • ξ x) dx` is differentiable at `0`, with derivative `-∫_D h div ξ`. No
regularity of `h` is assumed; for the indicator function of a set `A` this is the first variation
of the volume of the preimages of `A`. -/
theorem _root_.MeasureTheory.IntegrableOn.hasDerivAt_setIntegral_comp_add_smul
    (hint : IntegrableOn h D μ)
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (hξD : support ξ ⊆ D) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in D, h (x + t • ξ x) ∂μ)
      (-∫ x in D, h x * LinearMap.trace ℝ E (fderiv ℝ ξ x).toLinearMap ∂μ) 0 := by
  simpa [integral_neg] using hasDerivAt_integral_pullback_innerVariation
    (F := fun _ : E →L[ℝ] ℝ ↦ (1 : ℝ))
    (M := 0) (w := h) (K := 0) contDiff_const aestronglyMeasurable_const
    (hint.mono_set inter_subset_left) hξ hξc hξD (by simp)
    (by simpa using hint)

end Transport

/-! ### Energies of maps -/

variable {u : E → G}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The constant weight of the energies of maps is integrable on the support of `ξ`. -/
private theorem integrableOn_one_inter_tsupport [IsFiniteMeasureOnCompacts μ]
    (hξc : HasCompactSupport ξ) : IntegrableOn (fun _ ↦ (1 : ℝ)) (D ∩ tsupport ξ) μ :=
  integrableOn_const ((measure_mono inter_subset_right).trans_lt hξc.measure_lt_top).ne

/-- **Inner variations of a locally Lipschitz map of finite energy have finite energy.** Under the
hypotheses of `TauCeti.hasDerivAt_integral_comp_innerVariation_of_integrableOn`, the energy density
`F(D(u ∘ Ψ_t))`, where `Ψ_t x = x + t • ξ x`, is integrable on `D` for all small `t`. -/
theorem eventually_integrableOn_comp_innerVariation (hD : IsOpen D)
    (hF : ContDiff ℝ 1 F) (hu : LocallyLipschitzOn D u)
    (hint : IntegrableOn (fun x ↦ F (fderiv ℝ u x)) D μ) (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (hξD : tsupport ξ ⊆ D) :
    ∀ᶠ t : ℝ in 𝓝 0,
      IntegrableOn (fun x ↦ F (fderiv ℝ (u ∘ fun y ↦ y + t • ξ y) x)) D μ := by
  obtain ⟨L, hL⟩ := hξ.lipschitzWith_of_hasCompactSupport hξc one_ne_zero
  obtain ⟨K, hK⟩ := hu.exists_forall_norm_fderiv_le_of_isCompact (𝕜 := ℝ) hD hξc.isCompact hξD
  filter_upwards [eventually_forall_fderiv_comp_innerVariation (G := G) hξ hL,
    eventually_integrableOn_pullback_innerVariation (w := fun _ ↦ 1)
      hF (measurable_fderiv ℝ u).aestronglyMeasurable
      (integrableOn_one_inter_tsupport hξc) hξ hξc ((subset_tsupport ξ).trans hξD)
      (Eventually.of_forall hK)
      (by simpa only [one_mul] using hint)] with t ht h
  simpa only [ht u, one_mul] using h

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
  obtain ⟨L, hL⟩ := hξ.lipschitzWith_of_hasCompactSupport hξc one_ne_zero
  obtain ⟨K, hK⟩ := hu.exists_forall_norm_fderiv_le_of_isCompact (𝕜 := ℝ) hD hξc.isCompact hξD
  refine HasDerivAt.congr_of_eventuallyEq (by
    simpa only [one_mul] using hasDerivAt_integral_pullback_innerVariation (w := fun _ ↦ 1)
      hF (measurable_fderiv ℝ u).aestronglyMeasurable
      (integrableOn_one_inter_tsupport hξc) hξ hξc ((subset_tsupport ξ).trans hξD)
      (Eventually.of_forall hK)
      (by simpa only [one_mul] using hint)) ?_
  filter_upwards [eventually_forall_fderiv_comp_innerVariation (G := G) hξ hL] with t ht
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
