/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.VortexSlice.Cutoff
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.MeasureTheory.Integral.Bochner.UniformLimit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Dilated slices of converging pairs approach the dilated vortex slices

In Taubes's analysis of Seiberg–Witten solutions near a pseudoholomorphic curve, the slices of the
cutoff current `Θ = i F_a + d(χ(|α|²) τ)` on the normal discs of the curve, dilated by the normal
scale `a`, are compared with the slices of plane vortices dilated by the ratio `ε = h / a` of the
vortex scale `h` to `a` (`TauCeti.SeibergWitten.vortexCutoffSliceDensity`). Read at the vortex
scale, the fields of a solution converge, modulo gauge, to a pulled-back plane vortex. This file
turns such convergence into the closeness in `L¹` of the dilated slices to the dilated vortex
slices, and hence into the vanishing of their Newton variance, the input of the compact moment
lemma (`TauCeti.SeibergWitten.exists_forall_abs_setIntegral_mul_sub_sum_roots_le`).

* **Convergence of the cutoff current.** On a fixed pair of vectors `(v, w)`,
  `Θ(v, w) = -(1 - χ(s)) db(v, w) + 2 χ'(s) Im (conj (∇_v α) ∇_w α)` with `s = |α|²`
  (`TauCeti.SeibergWitten.cutoffCurrent_apply_pair`) is a continuous function of the one-jet
  `(α, dα, b, db)`. So if the pairs `(b i, α i)` converge to `(b₀, α₀)` with their first
  derivatives, locally uniformly, so do their cutoff currents on `(v, w)`
  (`TauCeti.SeibergWitten.tendstoLocallyUniformly_cutoffCurrent_apply`), and their slice densities
  along every affine disc `w ↦ c + L w`
  (`TauCeti.SeibergWitten.tendstoLocallyUniformly_sliceDensity_const_add`).
* **Dilation.** Along the dilated disc `W ↦ σ(ε⁻¹ W)` the slice density is the undilated one at
  `ε⁻¹ W` divided by `ε²` (`TauCeti.SeibergWitten.sliceDensity_comp_smul`), so the integral of the
  difference of two dilated slices over a set `S` is the integral of the difference of the
  undilated slices over `ε⁻¹ S`, by Mathlib's `MeasureTheory.Measure.setIntegral_comp_smul_of_pos`.
* **Closeness in `L¹`.** If moreover the slices along `w ↦ c + L w` eventually agree with the
  limit slice off a fixed disc, and the limit slice is the cutoff-current slice
  `w ↦ Θ_w(1, i)` of a plane vortex `x`, then for any positive scales `ε i` the dilated slices
  along `W ↦ c + L(ε i⁻¹ W)` approach the dilated vortex slices
  `vortexCutoffSliceDensity χ x (ε i)` in `L¹`, over arbitrary sets
  (`tendsto_setIntegral_abs_sliceDensity_comp_smul_sub_vortexCutoffSliceDensity`, in the
  namespace `TauCeti.SeibergWitten`).
  No rate in the scales is needed: the `L¹` distance does not change under dilation, and the
  locally uniform convergence takes place on the fixed disc carrying the differences.
* **Newton variance.** The dilated vortex slices have total variation at most `|D|`
  (`TauCeti.SeibergWitten.inv_mul_setIntegral_abs_vortexCutoffSliceDensity_le`) and Newton
  variance `O(ε²)`, which tends to zero with `ε`
  (`TauCeti.SeibergWitten.tendsto_newtonVariance_vortexCutoffSliceDensity`). So when `ε i → 0`,
  the Newton variance of the dilated slices of the pairs tends to zero on every disc `B_R`
  (`TauCeti.SeibergWitten.tendsto_newtonVariance_sliceDensity_comp_smul`).

In the confined regime, the blown-up fields of solutions converge to a gauge transform of a
pulled-back vortex (`exists_strictMono_vortex_tendstoLocallyUniformly_radialGauge_rescale`, in the
namespace `TauCeti.SeibergWitten`), and the cutoff current is gauge invariant
(`TauCeti.SeibergWitten.cutoffCurrent_sub_phaseForm_mul`). Applying the results here to those
fields, with the support hypothesis supplied on the dilated discs by localization and confinement,
is not done in this file.

## Main results

* `TauCeti.SeibergWitten.tendstoLocallyUniformly_cutoffCurrent_apply`: locally uniform convergence
  of cutoff currents on a pair of vectors.
* `tendsto_setIntegral_abs_sliceDensity_comp_smul_sub_vortexCutoffSliceDensity`, in the namespace
  `TauCeti.SeibergWitten`: the dilated slices approach the dilated vortex slices in `L¹`.
* `TauCeti.SeibergWitten.tendsto_newtonVariance_vortexCutoffSliceDensity`: the Newton variance of
  dilated vortex slices tends to zero with the scale.
* `TauCeti.SeibergWitten.tendsto_newtonVariance_sliceDensity_comp_smul`: so does that of the
  dilated slices of the pairs.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex ComplexConjugate Filter Metric MeasureTheory Set Polynomial
open scoped Topology Real ContDiff Pointwise

namespace TauCeti.SeibergWitten

open Vortex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : ℝ → ℝ} {ι : Type*}
  {l : Filter ι} {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E → ℂ}
  {b₀ : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α₀ : E → ℂ}

/-! ### Convergence of the cutoff current -/

/-- **Convergence of cutoff currents.** If `C²` sections `α i` and differentiable connection forms
`b i` converge locally uniformly to `α₀` and `b₀`, together with the derivatives `dα i` and the
exterior derivatives `db i`, then their cutoff currents on a fixed pair of vectors converge
locally uniformly, for a `C¹` cutoff vanishing near `0`. -/
theorem tendstoLocallyUniformly_cutoffCurrent_apply (hα : ∀ i, ContDiff ℝ 2 (α i))
    (hb : ∀ i, Differentiable ℝ (b i)) (hα₀ : ContDiff ℝ 2 α₀) (hb₀ : ContDiff ℝ 1 b₀)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hαl : TendstoLocallyUniformly α α₀ l)
    (hdαl : TendstoLocallyUniformly (fun i ↦ fderiv ℝ (α i)) (fderiv ℝ α₀) l)
    (hbl : TendstoLocallyUniformly b b₀ l)
    (hdbl : TendstoLocallyUniformly (fun i ↦ extDeriv (b i)) (extDeriv b₀) l) (v w : E) :
    TendstoLocallyUniformly (fun i y ↦ cutoffCurrent χ (b i) (α i) y ![v, w])
      (fun y ↦ cutoffCurrent χ b₀ α₀ y ![v, w]) l := by
  -- The cutoff current on `(v, w)` as a function of the one-jet `(α, dα, b, db)`.
  set Φ : ℂ × (E →L[ℝ] ℂ) × (E [⋀^Fin 1]→L[ℝ] ℝ) × (E [⋀^Fin 2]→L[ℝ] ℝ) → ℝ := fun p ↦
    -(1 - χ (normSq p.1)) * p.2.2.2 ![v, w] + 2 * deriv χ (normSq p.1) *
      (conj (p.2.1 v + p.2.2.1 (fun _ ↦ v) • I • p.1) *
        (p.2.1 w + p.2.2.1 (fun _ ↦ w) • I • p.1)).im
  have hform {c : E → E [⋀^Fin 1]→L[ℝ] ℝ} {β : E → ℂ} (hβ : ContDiff ℝ 2 β)
      (hc : Differentiable ℝ c) (y : E) :
      cutoffCurrent χ c β y ![v, w] = Φ (β y, fderiv ℝ β y, c y, extDeriv c y) := by
    rw [cutoffCurrent_apply_pair hβ.contDiffAt (hc y) ((hχ.differentiable one_ne_zero) _) hχ₀,
      covariantDeriv_apply, covariantDeriv_apply]
  have hΦc : Continuous Φ := by
    have hχc : Continuous χ := hχ.continuous
    fun_prop
  have hcb₀ : Continuous (extDeriv b₀) := (contDiff_extDeriv hb₀ (r := 0) (by simp)).continuous
  have hcont : Continuous fun y ↦ Φ (α₀ y, fderiv ℝ α₀ y, b₀ y, extDeriv b₀ y) :=
    hΦc.comp (hα₀.continuous.prodMk ((hα₀.continuous_fderiv (by simp)).prodMk
      (hb₀.continuous.prodMk hcb₀)))
  have hlim : (fun y ↦ cutoffCurrent χ b₀ α₀ y ![v, w]) =
      fun y ↦ Φ (α₀ y, fderiv ℝ α₀ y, b₀ y, extDeriv b₀ y) :=
    funext (hform hα₀ (hb₀.differentiable one_ne_zero))
  rw [hlim]
  refine tendstoLocallyUniformlyOn_univ.1
    ((isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
      hcont.continuousOn).2 fun x _ ↦ ?_)
  -- The one-jets converge jointly in the index and the point.
  refine ((hΦc.tendsto _).comp
    (((hαl.comp_tendsto tendsto_fst).tendsto_comp hα₀.continuous.continuousAt
        tendsto_snd).prodMk_nhds
    (((hdαl.comp_tendsto tendsto_fst).tendsto_comp
        (hα₀.continuous_fderiv (by simp)).continuousAt tendsto_snd).prodMk_nhds
      (((hbl.comp_tendsto tendsto_fst).tendsto_comp hb₀.continuous.continuousAt
          tendsto_snd).prodMk_nhds
        ((hdbl.comp_tendsto tendsto_fst).tendsto_comp hcb₀.continuousAt tendsto_snd))))).congr
    fun p ↦ ?_
  exact (hform (hα p.1) (hb p.1) p.2).symm

/-- **Convergence of slices along an affine disc.** Under the hypotheses of
`TauCeti.SeibergWitten.tendstoLocallyUniformly_cutoffCurrent_apply`, the slice densities of the
cutoff currents along an affine disc `w ↦ c + L w` converge locally uniformly. -/
theorem tendstoLocallyUniformly_sliceDensity_const_add (hα : ∀ i, ContDiff ℝ 2 (α i))
    (hb : ∀ i, Differentiable ℝ (b i)) (hα₀ : ContDiff ℝ 2 α₀) (hb₀ : ContDiff ℝ 1 b₀)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hαl : TendstoLocallyUniformly α α₀ l)
    (hdαl : TendstoLocallyUniformly (fun i ↦ fderiv ℝ (α i)) (fderiv ℝ α₀) l)
    (hbl : TendstoLocallyUniformly b b₀ l)
    (hdbl : TendstoLocallyUniformly (fun i ↦ extDeriv (b i)) (extDeriv b₀) l) (c : E)
    (L : ℂ →L[ℝ] E) :
    TendstoLocallyUniformly (fun i ↦ sliceDensity χ (b i) (α i) fun w ↦ c + L w)
      (sliceDensity χ b₀ α₀ fun w ↦ c + L w) l := by
  have h := (tendstoLocallyUniformly_cutoffCurrent_apply hα hb hα₀ hb₀ hχ hχ₀ hαl hdαl hbl hdbl
    (L 1) (L I)).comp (fun w ↦ c + L w) (continuous_const.add L.continuous)
  simp only [Function.comp_def, ← sliceDensity_const_add_apply] at h
  exact h

/-! ### Dilated slices -/

/-- For `ε > 0`, the integral over `S` of a density `F` on the plane dilated by `ε`,
`W ↦ F(ε⁻¹ W) / ε²` as for slice densities, is the integral of `F` over `ε⁻¹ S`. -/
private theorem setIntegral_comp_inv_smul_div_sq (F : ℂ → ℝ) (S : Set ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ W in S, F (ε⁻¹ • W) / ε ^ 2 = ∫ w in ε⁻¹ • S, F w := by
  rw [integral_div, Measure.setIntegral_comp_smul_of_pos _ _ _ (inv_pos.2 hε),
    Complex.finrank_real_complex, smul_eq_mul, inv_pow, inv_inv,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hε.ne')]

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- **Dilated slices approach dilated vortex slices in `L¹`.** Let the pairs `(b i, α i)` converge
to `(b₀, α₀)` as in `TauCeti.SeibergWitten.tendstoLocallyUniformly_cutoffCurrent_apply`, let the
slice of `(b₀, α₀)` along the affine disc `w ↦ c + L w` be the cutoff-current slice `Θ_w(1, i)` of
a plane vortex `x`, and let the slices of `(b i, α i)` along that disc eventually agree with it off
the closed disc of radius `K`. Then for any positive scales `ε i` and sets `S i`, the slices along
the dilated discs `W ↦ c + L(ε i⁻¹ W)` approach the dilated vortex slices in `L¹(S i)`. -/
theorem tendsto_setIntegral_abs_sliceDensity_comp_smul_sub_vortexCutoffSliceDensity
    (hα : ∀ i, ContDiff ℝ 2 (α i)) (hb : ∀ i, Differentiable ℝ (b i)) (hα₀ : ContDiff ℝ 2 α₀)
    (hb₀ : ContDiff ℝ 1 b₀) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hαl : TendstoLocallyUniformly α α₀ l)
    (hdαl : TendstoLocallyUniformly (fun i ↦ fderiv ℝ (α i)) (fderiv ℝ α₀) l)
    (hbl : TendstoLocallyUniformly b b₀ l)
    (hdbl : TendstoLocallyUniformly (fun i ↦ extDeriv (b i)) (extDeriv b₀) l) (c : E)
    (L : ℂ →L[ℝ] E)
    (hvortex : ∀ w, sliceDensity χ b₀ α₀ (fun w ↦ c + L w) w =
      cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I])
    {K : ℝ} (hK : ∀ᶠ i in l, ∀ w ∉ closedBall (0 : ℂ) K,
      sliceDensity χ (b i) (α i) (fun w ↦ c + L w) w = sliceDensity χ b₀ α₀ (fun w ↦ c + L w) w)
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (S : ι → Set ℂ) :
    Tendsto (fun i ↦ ∫ W in S i, |sliceDensity χ (b i) (α i) (fun W ↦ c + L ((ε i)⁻¹ • W)) W -
      vortexCutoffSliceDensity χ x (ε i) W|) l (𝓝 0) := by
  set f : ι → ℂ → ℝ := fun i ↦ sliceDensity χ (b i) (α i) fun w ↦ c + L w
  set f₀ : ℂ → ℝ := sliceDensity χ b₀ α₀ fun w ↦ c + L w
  have hσ (w : ℂ) : DifferentiableAt ℝ (fun w ↦ c + L w) w :=
    (differentiableAt_const c).add L.differentiableAt
  -- Undo the dilation: the integrand is the undilated difference at `ε⁻¹ W`, divided by `ε²`.
  have heq (i : ι) : ∫ W in S i, |sliceDensity χ (b i) (α i) (fun W ↦ c + L ((ε i)⁻¹ • W)) W -
      vortexCutoffSliceDensity χ x (ε i) W| = ∫ w in (ε i)⁻¹ • S i, ‖f i w - f₀ w‖ := by
    rw [← setIntegral_comp_inv_smul_div_sq _ _ (hε i)]
    refine integral_congr_ae (.of_forall fun W ↦ ?_)
    dsimp only
    have hv : vortexCutoffSliceDensity χ x (ε i) W = f₀ ((ε i)⁻¹ • W) / ε i ^ 2 := by
      rw [vortexCutoffSliceDensity_def, sliceDensity_comp_smul (σ := fun w ↦ w) _ _ _ _
        differentiableAt_id, sliceDensity_def, fderiv_fun_id, compContinuousLinearMap_apply,
        ContinuousLinearMap.coe_id', Function.id_comp, hvortex]
    rw [sliceDensity_comp_smul (σ := fun w ↦ c + L w) _ _ _ _ (hσ _), hv, Real.norm_eq_abs,
      ← sub_div, abs_div, abs_of_pos (pow_pos (hε i) 2)]
  simp only [heq]
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : ℂ) K)).1 (tendstoLocallyUniformly_sliceDensity_const_add hα hb hα₀
      hb₀ hχ hχ₀ hαl hdαl hbl hdbl c L).tendstoLocallyUniformlyOn
  exact hu.tendsto_setIntegral_norm_sub_of_eqOn_compl measurableSet_closedBall
    (measure_closedBall_lt_top (x := (0 : ℂ))).ne (hK.mono fun i hi w hw ↦ hi w hw) _

/-! ### Dilated vortex slices -/

/-- **The total variation of a dilated vortex slice.** For a framed plane vortex `x` with zero
divisor `D`, a nondecreasing `C¹` cutoff vanishing near `0` and equal to `1` on `(c₀, ∞)` with
`c₀ < 1`, and `ε > 0`, the normalized total variation of the dilated cutoff-current slice on any
set `S` is at most `|D|`. -/
theorem inv_mul_setIntegral_abs_vortexCutoffSliceDensity_le (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (sectionValue x) (D.count ·)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχm : Monotone χ) {c₀ : ℝ} (hc₀ : c₀ < 1) (hχ₁ : EqOn χ 1 (Ioi c₀))
    {ε : ℝ} (hε : 0 < ε) (S : Set ℂ) :
    (2 * π)⁻¹ * ∫ W in S, |vortexCutoffSliceDensity χ x ε W| ≤ Multiset.card D := by
  set Θ : ℂ → ℝ := fun w ↦ cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I]
  have hΘ₀ (w : ℂ) : 0 ≤ Θ w := cutoffCurrent_connectionForm_apply_one_I_nonneg hx hsol hlim
    (hχ.differentiable one_ne_zero) hχ₀ hχm hχ₁ w
  have hv (W : ℂ) : |vortexCutoffSliceDensity χ x ε W| = |Θ (ε⁻¹ • W)| / ε ^ 2 := by
    obtain ⟨w, rfl⟩ : ∃ w, W = ε • w := ⟨ε⁻¹ • W, (smul_inv_smul₀ hε.ne' W).symm⟩
    rw [vortexCutoffSliceDensity_smul hε.ne', inv_smul_smul₀ hε.ne', abs_div,
      abs_of_pos (pow_pos hε 2)]
  rw [integral_congr_ae (.of_forall hv), setIntegral_comp_inv_smul_div_sq (fun w ↦ |Θ w|) _ hε,
    inv_mul_le_iff₀ (by positivity)]
  simp_rw [abs_of_nonneg (hΘ₀ _)]
  calc _ ≤ ∫ w, Θ w := setIntegral_le_integral
        (integrable_cutoffCurrent_connectionForm_apply_one_I hx hlim hχ hχ₀ hc₀ hχ₁)
        (.of_forall hΘ₀)
    _ = 2 * π * Multiset.card D :=
      integral_cutoffCurrent_connectionForm_apply_one_I hx hsol hlim hD hχ hχ₀ hc₀ hχ₁

/-- **The Newton variance of dilated vortex slices tends to zero.** For a smooth framed degree-`m`
plane vortex `x` with zero divisor `D`, a nondecreasing `C¹` cutoff vanishing near `0` and equal
to `1` on `(c₀, ∞)` with `c₀ < 1`, and positive scales `ε i → 0`, the Newton variance
`∫ |P|² dμ⁺` of the dilated cutoff-current slices on the closed disc of radius `R > 0` tends to
zero. -/
theorem tendsto_newtonVariance_vortexCutoffSliceDensity (m : ℕ) {R : ℝ} (hR : 0 < R)
    (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) (D.count ·))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχm : Monotone χ) {c₀ : ℝ} (hc₀ : c₀ < 1)
    (hχ₁ : EqOn χ 1 (Ioi c₀)) {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₀ : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ W, ‖(newtonPolynomial (fun k ↦
      ∫ W, W ^ k ∂posSliceMeasure (vortexCutoffSliceDensity χ x (ε i)) R -
        ∫ W, W ^ k ∂negSliceMeasure (vortexCutoffSliceDensity χ x (ε i)) R) m).eval W‖ ^ 2
      ∂posSliceMeasure (vortexCutoffSliceDensity χ x (ε i)) R) l (𝓝 0) := by
  -- The Newton variance is at most `C ε²` once `ε ≤ ε₀` and the dilated zeros lie in `B_{R/2}`.
  obtain ⟨ε₀, hε₀pos, C, -, hC⟩ :=
    exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_vortexCutoffSliceDensity_le m
      (R := R) (R₀ := R / 2) (by linarith) hc₀
  set M := (D.map fun a ↦ ‖a‖).sum
  have hM (a : ℂ) (ha : a ∈ D) : ‖a‖ ≤ M :=
    Multiset.single_le_sum (fun _ h ↦ by
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.1 h
      exact norm_nonneg _) _ (Multiset.mem_map_of_mem _ ha)
  have hεM : Tendsto (fun i ↦ ε i * M) l (𝓝 0) := by simpa using hε₀.mul_const M
  have hCε : Tendsto (fun i ↦ C * ε i ^ 2) l (𝓝 0) := by simpa using (hε₀.pow 2).const_mul C
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity) ?_ hCε
  filter_upwards [hε₀.eventually (eventually_le_nhds hε₀pos),
    hεM.eventually (eventually_le_nhds (half_pos hR))] with i hi₀ hiM
  exact hC χ hχ hχ₀ hχm hχ₁ x D hx hsol hframe hD (ε i) (hε i) hi₀ fun a ha ↦
    (mul_le_mul_of_nonneg_left (hM a ha) (hε i).le).trans hiM

/-- **The Newton variance of dilated slices tends to zero.** Under the hypotheses of
`tendsto_setIntegral_abs_sliceDensity_comp_smul_sub_vortexCutoffSliceDensity`, with `C¹`
connection forms `b i`, a smooth framed degree-`m` plane vortex `x` with zero divisor `D`, a
nondecreasing cutoff equal to `1` on `(c₀, ∞)` with `c₀ < 1`, and positive scales `ε i → 0`, the
Newton variance `∫ |P|² dμ⁺` of the slices along the dilated discs `W ↦ c + L(ε i⁻¹ W)` on the
closed disc of radius `R > 0` tends to zero. -/
theorem tendsto_newtonVariance_sliceDensity_comp_smul (m : ℕ) {R : ℝ} (hR : 0 < R)
    (hα : ∀ i, ContDiff ℝ 2 (α i)) (hb : ∀ i, ContDiff ℝ 1 (b i)) (hα₀ : ContDiff ℝ 2 α₀)
    (hb₀ : ContDiff ℝ 1 b₀) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχm : Monotone χ)
    {c₀ : ℝ} (hc₀ : c₀ < 1) (hχ₁ : EqOn χ 1 (Ioi c₀)) (hαl : TendstoLocallyUniformly α α₀ l)
    (hdαl : TendstoLocallyUniformly (fun i ↦ fderiv ℝ (α i)) (fderiv ℝ α₀) l)
    (hbl : TendstoLocallyUniformly b b₀ l)
    (hdbl : TendstoLocallyUniformly (fun i ↦ extDeriv (b i)) (extDeriv b₀) l) (c : E)
    (L : ℂ →L[ℝ] E) (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) (D.count ·))
    (hvortex : ∀ w, sliceDensity χ b₀ α₀ (fun w ↦ c + L w) w =
      cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I])
    {K : ℝ} (hK : ∀ᶠ i in l, ∀ w ∉ closedBall (0 : ℂ) K,
      sliceDensity χ (b i) (α i) (fun w ↦ c + L w) w = sliceDensity χ b₀ α₀ (fun w ↦ c + L w) w)
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₀ : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ W, ‖(newtonPolynomial (fun k ↦
      ∫ W, W ^ k ∂posSliceMeasure
          (sliceDensity χ (b i) (α i) fun W ↦ c + L ((ε i)⁻¹ • W)) R -
        ∫ W, W ^ k ∂negSliceMeasure
          (sliceDensity χ (b i) (α i) fun W ↦ c + L ((ε i)⁻¹ • W)) R) m).eval W‖ ^ 2
      ∂posSliceMeasure (sliceDensity χ (b i) (α i) fun W ↦ c + L ((ε i)⁻¹ • W)) R) l (𝓝 0) := by
  have hx₂ : ContDiff ℝ 2 x := hx.of_le (by simp)
  have hlim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hσ₂ (i : ι) : ContDiff ℝ 2 fun W ↦ c + L ((ε i)⁻¹ • W) :=
    contDiff_const.add (L.contDiff.comp (contDiff_const_smul _))
  -- Compare with the dilated vortex slices, whose Newton variance tends to zero.
  exact tendsto_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure m hR.le
    (V := Multiset.card D)
    (fun i ↦ (continuous_sliceDensity (hα i) (hb i) hχ hχ₀
      (hσ₂ i)).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (fun i ↦ (continuous_vortexCutoffSliceDensity hx₂ hχ hχ₀
      (ε i)).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (.of_forall fun i ↦ inv_mul_setIntegral_abs_vortexCutoffSliceDensity_le hx₂ hsol hlim hD hχ
      hχ₀ hχm hc₀ hχ₁ (hε i) _)
    (tendsto_setIntegral_abs_sliceDensity_comp_smul_sub_vortexCutoffSliceDensity hα
      (fun i ↦ (hb i).differentiable one_ne_zero) hα₀ hb₀ hχ hχ₀ hαl hdαl hbl hdbl c L hvortex hK
      hε _)
    (tendsto_newtonVariance_vortexCutoffSliceDensity m hR hx hsol hframe hD hχ hχ₀ hχm hc₀ hχ₁ hε
      hε₀)

end TauCeti.SeibergWitten
