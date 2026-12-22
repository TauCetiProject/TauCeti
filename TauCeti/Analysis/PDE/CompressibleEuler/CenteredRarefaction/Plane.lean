/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.CenteredRarefaction.Basic
public import TauCeti.Analysis.PDE.CompressibleEuler.PlaneRarefaction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Calculus

/-!
# The plane-symmetric wave as a family of centered rarefaction waves

Let `ν` be the first unit vector of `ℝⁿ`, `n = m + 1`, and `U_r` the constant state of sound speed
`c_r > 0` and velocity `v_r ν` of a polytropic law `P = k ρ ^ γ`, `γ > 1`. Put `λ_r = v_r + c_r`
and `w_r = c_r / (γ - 1) - v_r / 2`. For `0 < u* < λ_r + 2 w_r` the plane-symmetric rarefaction
wave `planeRarefaction` on the wedge `{0 < t < t*, (λ_r - u*) t ≤ x¹ ≤ λ_r t}`, with the chart
`X(t, u, ϑ) = (t, (λ_r - u) t, ϑ)`, is a family of centered rarefaction waves connected to `U_r`.
The domain of the right state is `𝒟₀ = {x¹ > λ_r t}`, the acoustical function is
`u′ = λ_r - x¹ / t`, the spacing of the fronts is `κ′ = t`, and their null generator is
`L = ∂ₜ + (x¹ / t) ∂₁`.

The normalisation `κ′ / t → 1` depends on the choice of the acoustical function: the function
`u = λ_r t - x¹`, an acoustical function of the constant state `U_r`, has spacing `1`, and
`1 / t → ∞` as `t → 0`. So this parametrisation of the plane fronts of `U_r` does not satisfy it.

The main results are:

* `TauCeti.CompressibleEuler.rightDomain_const` and `TauCeti.CompressibleEuler.rightFront_const`:
  the domain `𝒟₀` and the front `C₀` of a constant state;
* `TauCeti.CompressibleEuler.isAcousticalFunction_planeRarefaction`,
  `TauCeti.CompressibleEuler.frontSpacing_planeChartSymm` and
  `TauCeti.CompressibleEuler.nullGenerator_planeRarefaction`: `u′`, `κ′` and `L`;
* `TauCeti.CompressibleEuler.isCenteredRarefaction_planeRarefaction`: the plane wave is a family
  of centered rarefaction waves;
* `TauCeti.CompressibleEuler.tendsto_frontSpacing_const_div_atTop`: the spacing `κ` of the
  function `σ t - x¹` satisfies `κ / t → ∞` as `t → 0`.

See Tian-Wen Luo and Pin Yu, *On the stability of multi-dimensional rarefaction waves I: the
energy estimates*, Ann. of Math. 202 (2025), §1 (arXiv:2302.09714), and part *II: existence of
solutions and applications to the Riemann problem* (arXiv:2305.06308), Definition 2.13.
-/

public section

open Set Filter Topology EuclideanSpace
open scoped ContDiff RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {m : ℕ}

/-- The inner product with the first unit vector is the first coordinate. -/
private theorem inner_single_zero (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪single (0 : Fin (m + 1)) (1 : ℝ), x⟫ = x 0 := by
  simp

private theorem norm_single_zero : ‖single (0 : Fin (m + 1)) (1 : ℝ)‖ = 1 := by simp

/-- The norm of the spatial gradient `-t⁻¹ ν` of `σ - x¹ / t`. -/
private theorem norm_neg_inv_smul_single_zero {t : ℝ} (ht : 0 < t) :
    ‖-t⁻¹ • single (0 : Fin (m + 1)) (1 : ℝ)‖ = t⁻¹ := by
  simp [norm_smul, abs_of_pos ht]

/-- The first coordinate of the velocity `v ν`. -/
private theorem smul_single_zero_apply (v : ℝ) : (v • single (0 : Fin (m + 1)) (1 : ℝ)) 0 = v := by
  simp

private theorem uniqueDiffOn_slab (t₀ t₁ : ℝ) :
    UniqueDiffOn ℝ (Ico t₀ t₁ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
  UniqueDiffOn.prod (uniqueDiffOn_Ico t₀ t₁) uniqueDiffOn_univ

/-- The first spatial coordinate is a smooth function on spacetime. -/
private theorem contDiff_snd_apply_zero {n : ℕ∞ω} :
    ContDiff ℝ n fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ q.2 0 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (m + 1))))).contDiff

/-! ### Constant right states -/

section Const

variable {e : EquationOfState} {ρ s tstar : ℝ} {w : EuclideanSpace ℝ (Fin (m + 1))}

private theorem acousticalCone_const (e : EquationOfState) (ρ s : ℝ)
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    e.acousticalCone (fun _ ↦ (ρ, w, s)) = fun _ ↦ (e.soundSpeed (ρ, s), w) :=
  funext fun _ ↦ e.acousticalCone_apply _ _

/-- The acoustical function `(w¹ + c) t - x¹` of a constant state of velocity `w`. -/
private theorem isAcousticalFunction_const_single (W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))))
    (hW : UniqueDiffOn ℝ W) (e : EquationOfState) (ρ : ℝ) (w : EuclideanSpace ℝ (Fin (m + 1)))
    (s : ℝ) :
    IsAcousticalFunction (e.acousticalCone fun _ ↦ (ρ, w, s)) W
      (fun q ↦ (w 0 + e.soundSpeed (ρ, s)) * q.1 - q.2 0) := by
  have h := isAcousticalFunction_const hW (e.soundSpeed (ρ, s)) w norm_single_zero 0
  simpa [real_inner_comm w, inner_single_zero, acousticalCone_const] using h

/-- For a constant right state of velocity `w` and sound speed `c > 0` the domain `𝒟₀` is
`{x¹ > (w¹ + c) t}`. -/
theorem rightDomain_const (hc : 0 < e.soundSpeed (ρ, s)) :
    rightDomain e tstar (fun _ ↦ (ρ, w, s)) =
      {p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) | p ∈ Ico 0 tstar ×ˢ univ ∧
        (w 0 + e.soundSpeed (ρ, s)) * p.1 < p.2 0} := by
  have hu := isAcousticalFunction_const_single (m := m) _ (uniqueDiffOn_slab 0 tstar) e ρ w s
  rw [acousticalCone_const] at hu
  have h := futureDomainOfDependence_eq_setOf_neg hu
    ((contDiff_const.mul contDiff_fst).sub contDiff_snd_apply_zero).contDiffOn contDiffOn_const
    contDiffOn_const (fun _ _ ↦ hc) fun _ _ ↦
      ⟨max (e.soundSpeed (ρ, s)) ‖w‖, fun _ _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩⟩
  rw [rightDomain_def, acousticalCone_const]
  convert h using 2
  · ext y
    simp only [mul_zero, zero_sub, neg_neg_iff_pos]
  · ext p
    simp only [sub_neg]

/-- For a constant right state of velocity `w` and sound speed `c > 0` the front `C₀` is
`{x¹ = (w¹ + c) t, 0 < t < t*}`. -/
theorem rightFront_const (hc : 0 < e.soundSpeed (ρ, s)) :
    rightFront e tstar (fun _ ↦ (ρ, w, s)) =
      {p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) | p ∈ Ioo 0 tstar ×ˢ univ ∧
        (w 0 + e.soundSpeed (ρ, s)) * p.1 = p.2 0} := by
  have hu := isAcousticalFunction_const_single (m := m) _ (uniqueDiffOn_slab 0 tstar) e ρ w s
  have h := characteristicBoundary_setOf_neg hu
  simp only [sub_neg, sub_eq_zero] at h
  rw [rightFront_def, rightDomain_const hc, h]

/-- **The spacing of parallel plane fronts.** The function `u = σ t - x¹` has spacing `κ = 1` within
any set `W` of unique differentiability, so `κ / t → ∞` as `t → 0` along every curve `x` with
`(t, x(t)) ∈ W`. For `σ = w¹ + c` it is an acoustical function of the constant state with velocity
`w` and sound speed `c`, and its level sets are plane fronts; this parametrisation of them does not
satisfy the condition `κ / t → 1` of `TauCeti.CompressibleEuler.IsCenteredRarefaction`. -/
theorem tendsto_frontSpacing_const_div_atTop {W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
    (hW : UniqueDiffOn ℝ W) (σ : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    (hx : ∀ᶠ t in 𝓝[>] 0, (t, x t) ∈ W) :
    Tendsto (fun t ↦ frontSpacing W (fun q ↦ σ * q.1 - q.2 0) (t, x t) / t) (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.congr' ?_
  filter_upwards [hx] with t ht
  set φ : ℝ × EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    σ • ContinuousLinearMap.fst ℝ ℝ _ - (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have hd : fderivWithin ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ σ * q.1 - q.2 0) W
      (t, x t) = φ := φ.hasFDerivWithinAt.fderivWithin (hW _ ht)
  rw [frontSpacing_eq_inv_norm (g := -single (0 : Fin (m + 1)) (1 : ℝ)) fun w ↦ ?_, norm_neg,
    norm_single_zero, inv_one, one_div]
  rw [hd, inner_neg_left, inner_single_zero]
  simp [φ]

end Const

/-! ### The plane wave -/

section Plane

/-- The wedge `{0 < t < t*, (σ - u*) t ≤ x¹ ≤ σ t}` filled by the plane rarefaction wave. -/
def planeWedge (m : ℕ) (σ tstar ustar : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
  {q | 0 < q.1 ∧ q.1 < tstar ∧ (σ - ustar) * q.1 ≤ q.2 0 ∧ q.2 0 ≤ σ * q.1}

/-- Membership in the wedge of the plane rarefaction wave. -/
@[simp]
theorem mem_planeWedge {σ tstar ustar : ℝ} {q : ℝ × EuclideanSpace ℝ (Fin (m + 1))} :
    q ∈ planeWedge m σ tstar ustar ↔
      0 < q.1 ∧ q.1 < tstar ∧ (σ - ustar) * q.1 ≤ q.2 0 ∧ q.2 0 ≤ σ * q.1 := Iff.rfl

/-- The chart `X(t, u, ϑ) = (t, (σ - u) t, ϑ)` of the plane rarefaction wave, `σ = v_r + c_r`. -/
noncomputable def planeChart (σ : ℝ) (q : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) :
    ℝ × EuclideanSpace ℝ (Fin (m + 1)) :=
  (q.1, consEquivL ℝ m ((σ - q.2.1) * q.1, q.2.2))

/-- The formula for the chart of the plane rarefaction wave. -/
theorem planeChart_apply (σ : ℝ) (q : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) :
    planeChart σ q = (q.1, consEquivL ℝ m ((σ - q.2.1) * q.1, q.2.2)) := (rfl)

/-- The inverse `(t, x¹, ϑ) ↦ (t, σ - x¹ / t, ϑ)` of the chart of the plane rarefaction wave. Its
second component is the acoustical function `u′ = σ - x¹ / t`. -/
noncomputable def planeChartSymm (σ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    ℝ × ℝ × EuclideanSpace ℝ (Fin m) :=
  (p.1, σ - p.2 0 / p.1, ((consEquivL ℝ m).symm p.2).2)

/-- The formula for the inverse of the chart of the plane rarefaction wave. -/
theorem planeChartSymm_apply (σ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    planeChartSymm σ p = (p.1, σ - p.2 0 / p.1, ((consEquivL ℝ m).symm p.2).2) := (rfl)

variable {e : EquationOfState} {k γ c_r v_r s₀ tstar ustar σ : ℝ}

/-- The chart of the plane rarefaction wave is a bijection onto the wedge. -/
private theorem bijOn_planeChart :
    BijOn (planeChart (m := m) σ) (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ)
        (planeWedge m σ tstar ustar) ∧
      LeftInvOn (planeChartSymm σ) (planeChart (m := m) σ)
        (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) := by
  have hleft : LeftInvOn (planeChartSymm σ) (planeChart (m := m) σ)
      (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) := fun q hq ↦ by
    have ht : q.1 ≠ 0 := hq.1.1.ne'
    rw [planeChart_apply, planeChartSymm_apply]
    simp [ht]
  refine ⟨⟨fun q hq ↦ ?_, hleft.injOn, fun p hp ↦ ?_⟩, hleft⟩
  · obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩, -⟩ := hq
    simp only [mem_planeWedge, planeChart_apply, consEquivL_apply_zero]
    exact ⟨h0, h1, by gcongr, by gcongr; linarith⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hp
    refine ⟨planeChartSymm σ p, ⟨⟨h0, h1⟩, ⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
    · rw [planeChartSymm_apply, sub_nonneg, div_le_iff₀ h0]
      exact h3
    · rw [planeChartSymm_apply, sub_le_comm, le_div_iff₀ h0]
      exact h2
    · rw [planeChart_apply, planeChartSymm_apply]
      refine Prod.ext rfl ?_
      have : (σ - (σ - p.2 0 / p.1)) * p.1 = ((consEquivL ℝ m).symm p.2).1 := by
        rw [consEquivL_symm_apply_fst]
        field_simp
        ring
      simp only [this, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]

/-- The differential of `u′ = σ - x¹ / t`. -/
private theorem fderivWithin_planeChartSymm {W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
    {q : ℝ × EuclideanSpace ℝ (Fin (m + 1))} (hW : UniqueDiffWithinAt ℝ W q) (ht : q.1 ≠ 0)
    (y : ℝ × EuclideanSpace ℝ (Fin (m + 1))) :
    fderivWithin ℝ (fun p ↦ (planeChartSymm σ p).2.1) W q y =
      -((y.2 0 - q.2 0 / q.1 * y.1) / q.1) := by
  have h := (hasFDerivAt_inner_snd_div_fst (single (0 : Fin (m + 1)) (1 : ℝ)) ht).const_sub σ
  simp only [inner_single_zero] at h
  have h' : fderivWithin ℝ (fun p ↦ (planeChartSymm σ p).2.1) W q = _ :=
    h.hasFDerivWithinAt.fderivWithin hW
  rw [h']
  simp [div_eq_inv_mul]

/-- The spatial gradient of `u′ = σ - x¹ / t` is `-t⁻¹ ν`. -/
private theorem fderivWithin_planeChartSymm_inr {W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
    {q : ℝ × EuclideanSpace ℝ (Fin (m + 1))} (hW : UniqueDiffWithinAt ℝ W q) (ht : q.1 ≠ 0)
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    fderivWithin ℝ (fun p ↦ (planeChartSymm σ p).2.1) W q (0, w) =
      ⟪-q.1⁻¹ • single (0 : Fin (m + 1)) (1 : ℝ), w⟫ := by
  rw [fderivWithin_planeChartSymm hW ht, real_inner_smul_left, inner_single_zero]
  simp [div_eq_inv_mul]

/-- **The spacing of the fronts of the plane rarefaction wave** is `κ′ = t`. -/
theorem frontSpacing_planeChartSymm {W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))}
    {q : ℝ × EuclideanSpace ℝ (Fin (m + 1))} (hW : UniqueDiffWithinAt ℝ W q) (ht : 0 < q.1) :
    frontSpacing W (fun p ↦ (planeChartSymm σ p).2.1) q = q.1 := by
  rw [frontSpacing_eq_inv_norm (fderivWithin_planeChartSymm_inr hW ht.ne'),
    norm_neg_inv_smul_single_zero ht, inv_inv]

/-- The acoustical cone field of the plane rarefaction wave where its sound speed is positive. -/
private theorem acousticalCone_planeRarefaction (hdom : ∀ ρ, 0 < ρ → (ρ, s₀) ∈ e.domain)
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s₀) = k * ρ ^ γ) (hγ : 1 < γ)
    {ν : EuclideanSpace ℝ (Fin (m + 1))} {q : ℝ × EuclideanSpace ℝ (Fin (m + 1))}
    (hc : 0 < planeRarefactionSoundSpeed γ c_r v_r ν q) :
    e.acousticalCone (planeRarefaction k γ c_r v_r s₀ ν) q =
      (planeRarefactionSoundSpeed γ c_r v_r ν q,
        (⟪ν, q.2⟫ / q.1 - planeRarefactionSoundSpeed γ c_r v_r ν q) • ν) := by
  rw [EquationOfState.acousticalCone_apply, e.soundSpeed_planeRarefaction hdom hP hc.ne',
    abs_of_pos hc, planeRarefaction_snd_fst_eq_sub_smul hγ.ne' (by linarith)]

/-- **The null generator of the fronts of the plane rarefaction wave** is
`L = ∂ₜ + (x¹ / t) ∂₁`. -/
theorem nullGenerator_planeRarefaction (hdom : ∀ ρ, 0 < ρ → (ρ, s₀) ∈ e.domain)
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s₀) = k * ρ ^ γ) (hγ : 1 < γ)
    {W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))} {q : ℝ × EuclideanSpace ℝ (Fin (m + 1))}
    (hW : UniqueDiffWithinAt ℝ W q) (ht : 0 < q.1)
    (hc : 0 < planeRarefactionSoundSpeed γ c_r v_r (single 0 1) q) :
    nullGenerator (e.acousticalCone (planeRarefaction k γ c_r v_r s₀ (single 0 1))) W
        (fun p ↦ (planeChartSymm σ p).2.1) q =
      (1, (q.2 0 / q.1) • single (0 : Fin (m + 1)) (1 : ℝ)) := by
  rw [nullGenerator_eq (fderivWithin_planeChartSymm_inr hW ht.ne'),
    acousticalCone_planeRarefaction hdom hP hγ hc, norm_neg_inv_smul_single_zero ht, inv_inv,
    smul_smul, ← sub_smul, inner_single_zero]
  congr 2
  field_simp
  ring

/-- **The acoustical function `u′ = σ - x¹ / t` of the plane rarefaction wave**, on every set of
unique differentiability in `{t > 0}` on which the sound speed of the wave is positive. -/
theorem isAcousticalFunction_planeRarefaction (hdom : ∀ ρ, 0 < ρ → (ρ, s₀) ∈ e.domain)
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s₀) = k * ρ ^ γ) (hγ : 1 < γ)
    {W : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1)))} (hW : UniqueDiffOn ℝ W)
    (ht : ∀ q ∈ W, 0 < q.1)
    (hc : ∀ q ∈ W, 0 < planeRarefactionSoundSpeed γ c_r v_r (single 0 1) q) :
    IsAcousticalFunction (e.acousticalCone (planeRarefaction k γ c_r v_r s₀ (single 0 1))) W
      (fun p ↦ (planeChartSymm σ p).2.1) := by
  have hspacing (q) (hq : q ∈ W) := frontSpacing_planeChartSymm (σ := σ) (hW q hq) (ht q hq)
  simp only [frontSpacing_def, inv_eq_iff_eq_inv] at hspacing
  refine ⟨?_, fun q hq h0 ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [planeChartSymm_apply]
    exact contDiffOn_const.sub (ContDiffOn.div contDiff_snd_apply_zero.contDiffOn contDiffOn_fst
      fun q hq ↦ (ht q hq).ne')
  · have := hspacing q hq
    rw [h0, norm_zero] at this
    exact (inv_pos.2 (ht q hq)).ne this
  · rw [hspacing q hq, acousticalCone_planeRarefaction hdom hP hγ (hc q hq),
      fderivWithin_planeChartSymm (hW q hq) (ht q hq).ne']
    have h1 : (single (0 : Fin (m + 1)) (1 : ℝ)) 0 = 1 := by simp
    simp only [inner_single_zero, PiLp.smul_apply, h1, smul_eq_mul]
    ring

/-- The sound speed of the wave on the wedge is positive. -/
private theorem soundSpeed_pos_of_mem_planeWedge (hγ : 1 < γ)
    (hustar' : ustar < v_r + c_r + 2 * (c_r / (γ - 1) - v_r / 2))
    {q : ℝ × EuclideanSpace ℝ (Fin (m + 1))} (hq : q ∈ planeWedge m (v_r + c_r) tstar ustar) :
    0 < planeRarefactionSoundSpeed γ c_r v_r (single 0 1) q :=
  planeRarefactionSoundSpeed_pos hγ hustar' hq.1 (by rw [inner_single_zero]; exact hq.2.2.1)

/-- The sound speed of the constant right state is `c_r`. -/
private theorem soundSpeed_rightState (hdom : ∀ ρ, 0 < ρ → (ρ, s₀) ∈ e.domain)
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s₀) = k * ρ ^ γ) (hγ : 1 < γ) (hc_r : 0 < c_r) :
    e.soundSpeed ((c_r ^ 2 / (k * γ)) ^ (γ - 1)⁻¹, s₀) = c_r := by
  have hkγ := e.mul_pos_of_pressure_eq hdom hP
  have hρ : 0 < c_r ^ 2 / (k * γ) := div_pos (pow_pos hc_r 2) hkγ
  rw [EquationOfState.soundSpeed_def,
    e.densityDerivative_of_pressure_eq hP (Real.rpow_pos_of_pos hρ _),
    Real.rpow_inv_rpow hρ.le (by linarith), mul_div_cancel₀ _ hkγ.ne', Real.sqrt_sq hc_r.le]

/-- The state of the wave on the front `x¹ / t = σ - u` as a function of `u`: it is smooth on
`[0, u*]`. -/
private theorem exists_extension_planeRarefaction (hkγ : 0 < k * γ) (hγ : 1 < γ)
    (hustar' : ustar < v_r + c_r + 2 * (c_r / (γ - 1) - v_r / 2)) (N : ℕ∞) :
    ∃ V : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin (m + 1)) × ℝ,
      ContDiffOn ℝ N V (Ico 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) ∧
      EqOn V (planeRarefaction k γ c_r v_r s₀ (single 0 1) ∘ planeChart (v_r + c_r))
        (Ioo 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) := by
  set C : ℝ × ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun q ↦
    (γ - 1) / (γ + 1) * (v_r + c_r - q.2.1 + 2 * (c_r / (γ - 1) - v_r / 2))
  have hCs : ContDiff ℝ N C := by fun_prop
  have hCpos (q) (hq : q ∈ Ico 0 tstar ×ˢ Icc 0 ustar ×ˢ univ) : 0 < C q :=
    mul_pos (div_pos (by linarith) (by linarith)) (by linarith [hq.2.1.2])
  refine ⟨fun q ↦ ((C q ^ 2 / (k * γ)) ^ (γ - 1)⁻¹,
    (2 * C q / (γ - 1) - 2 * (c_r / (γ - 1) - v_r / 2)) • single 0 1, s₀), ?_, fun q hq ↦ ?_⟩
  · refine ContDiffOn.prodMk ?_ (ContDiff.contDiffOn (by fun_prop))
    refine ContDiffOn.rpow_const_of_ne (((hCs.pow 2).div_const _).contDiffOn) fun q hq ↦ ?_
    have := hCpos q hq
    positivity
  · have hc : planeRarefactionSoundSpeed γ c_r v_r (single 0 1) (planeChart (v_r + c_r) q) =
        C q := by
      rw [planeRarefactionSoundSpeed_def, inner_single_zero, planeChart_apply,
        consEquivL_apply_zero, mul_div_cancel_right₀ _ hq.1.1.ne']
    refine Prod.ext ?_ (Prod.ext ?_ (planeRarefaction_snd_snd ..).symm)
    · rw [Function.comp_apply, planeRarefaction_fst, hc]
    · rw [Function.comp_apply, planeRarefaction_snd_fst, hc]

/-- The wedge lies outside the domain of the right state, and its front `{x¹ = (v_r + c_r) t}` is
the front `C₀` of the right state. -/
private theorem planeWedge_subset_and_setOf_eq_zero (hustar : 0 ≤ ustar) {ρ : ℝ}
    (hc : e.soundSpeed (ρ, s₀) = c_r) (hc_r : 0 < c_r) :
    planeWedge m (v_r + c_r) tstar ustar ⊆ (Ioo 0 tstar ×ˢ univ) \
        rightDomain e tstar (fun _ ↦ (ρ, v_r • single (0 : Fin (m + 1)) (1 : ℝ), s₀)) ∧
      {p ∈ planeWedge m (v_r + c_r) tstar ustar | (planeChartSymm (v_r + c_r) p).2.1 = 0} =
        rightFront e tstar (fun _ ↦ (ρ, v_r • single (0 : Fin (m + 1)) (1 : ℝ), s₀)) := by
  subst hc
  rw [rightDomain_const hc_r, rightFront_const hc_r, smul_single_zero_apply]
  refine ⟨fun p hp ↦ ⟨⟨⟨hp.1, hp.2.1⟩, mem_univ _⟩, fun h ↦ h.2.not_ge hp.2.2.2⟩, ?_⟩
  ext p
  simp only [mem_ofPred_eq, mem_planeWedge, planeChartSymm_apply, sub_eq_zero]
  constructor
  · rintro ⟨⟨h0, h1, -⟩, h⟩
    exact ⟨⟨⟨h0, h1⟩, mem_univ _⟩, (eq_div_iff h0.ne').1 h⟩
  · rintro ⟨⟨⟨h0, h1⟩, -⟩, h⟩
    exact ⟨⟨h0, h1, by nlinarith, h.ge⟩, (eq_div_iff h0.ne').2 h⟩

/-- The velocity of the chart of the plane wave along `t` is its null generator. -/
private theorem hasDerivAt_planeChart (u t : ℝ) (ht : t ≠ 0) (ϑ : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun s ↦ planeChart σ (s, u, ϑ))
      (1, ((planeChart σ (t, u, ϑ)).2 0 / t) • single (0 : Fin (m + 1)) (1 : ℝ)) t := by
  have h : HasDerivAt (fun s ↦ ((σ - u) * s, ϑ)) (σ - u, 0) t := by
    simpa using ((hasDerivAt_id t).const_mul (σ - u)).prodMk (hasDerivAt_const t ϑ)
  have h' := (hasDerivAt_id t).prodMk ((consEquivL ℝ m).hasFDerivAt.comp_hasDerivAt t h)
  refine h'.congr_deriv (Prod.ext rfl ?_)
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [planeChart_apply, ht]

/-- The chart of the plane wave is smooth. -/
private theorem contDiff_planeChart {n : ℕ∞ω} : ContDiff ℝ n (planeChart (m := m) σ) :=
  contDiff_fst.prodMk ((consEquivL ℝ m).contDiff.comp (by fun_prop))

/-- The inverse of the chart of the plane wave is smooth on the wedge. -/
private theorem contDiffOn_planeChartSymm {n : ℕ∞ω} :
    ContDiffOn ℝ n (planeChartSymm σ) (planeWedge m σ tstar ustar) := by
  refine contDiffOn_fst.prodMk (ContDiffOn.prodMk ?_ ?_)
  · exact contDiffOn_const.sub (ContDiffOn.div contDiff_snd_apply_zero.contDiffOn contDiffOn_fst
      fun q hq ↦ hq.1.ne')
  · exact ((consEquivL ℝ m).symm.contDiff.comp contDiff_snd).snd.contDiffOn

/-- The chart of the plane wave commutes with angular translations. -/
private theorem planeChart_add (t u : ℝ) (ϑ a : EuclideanSpace ℝ (Fin m)) :
    planeChart σ (t, u, ϑ + a) = planeChart σ (t, u, ϑ) + (0, consEquivL ℝ m (0, a)) := by
  rw [planeChart_apply, planeChart_apply, Prod.mk_add_mk, ← map_add, Prod.mk_add_mk, add_zero,
    add_zero]

/-- The plane wave is invariant under angular translations. -/
private theorem planeRarefaction_add (p : ℝ × EuclideanSpace ℝ (Fin (m + 1)))
    (a : EuclideanSpace ℝ (Fin m)) :
    planeRarefaction k γ c_r v_r s₀ (single 0 1) (p + (0, consEquivL ℝ m (0, a))) =
      planeRarefaction k γ c_r v_r s₀ (single 0 1) p := by
  have h : planeRarefactionSoundSpeed γ c_r v_r (single 0 1) (p + (0, consEquivL ℝ m (0, a))) =
      planeRarefactionSoundSpeed γ c_r v_r (single 0 1) p := by
    simp [planeRarefactionSoundSpeed_def]
  refine Prod.ext ?_ (Prod.ext ?_ (by simp))
  · rw [planeRarefaction_fst, planeRarefaction_fst, h]
  · rw [planeRarefaction_snd_fst, planeRarefaction_snd_fst, h]

/-- **The plane rarefaction wave is a family of centered rarefaction waves.** For a pressure law
`k ρ ^ γ`, `γ > 1`, at entropy `s₀` with every positive density admissible, a constant right state
of sound speed `c_r > 0` and velocity `v_r ν`, `ν` the first unit vector, and
`0 < u* < v_r + c_r + 2 w_r` with `w_r = c_r / (γ - 1) - v_r / 2`, the plane-symmetric wave on the
wedge `{0 < t < t*, (v_r + c_r - u*) t ≤ x¹ ≤ (v_r + c_r) t}` with the chart
`X(t, u, ϑ) = (t, (v_r + c_r - u) t, ϑ)` satisfies conditions 1–4 for every `N`. -/
theorem isCenteredRarefaction_planeRarefaction (hdom : ∀ ρ, 0 < ρ → (ρ, s₀) ∈ e.domain)
    (hP : ∀ ρ, 0 < ρ → e.pressure (ρ, s₀) = k * ρ ^ γ) (hγ : 1 < γ) (hc_r : 0 < c_r)
    (htstar : 0 < tstar) (hustar : 0 < ustar)
    (hustar' : ustar < v_r + c_r + 2 * (c_r / (γ - 1) - v_r / 2)) (N : ℕ∞) :
    IsCenteredRarefaction e N tstar ustar
      (fun _ ↦ ((c_r ^ 2 / (k * γ)) ^ (γ - 1)⁻¹, v_r • single (0 : Fin (m + 1)) (1 : ℝ), s₀))
      (planeWedge m (v_r + c_r) tstar ustar) (planeRarefaction k γ c_r v_r s₀ (single 0 1))
      (planeChart (v_r + c_r)) (planeChartSymm (v_r + c_r)) := by
  have hkγ := e.mul_pos_of_pressure_eq hdom hP
  have hsound := soundSpeed_rightState hdom hP hγ hc_r
  have hsol : e.IsSolution (planeWedge m (v_r + c_r) tstar ustar)
      (planeRarefaction k γ c_r v_r s₀ (single 0 1)) := by
    have h := EquationOfState.isSolution_planeRarefaction (e := e) (c_r := c_r) (v_r := v_r)
      (tstar := tstar) hdom hP (norm_single_zero (m := m)) hγ hustar hustar'
    simp only [inner_single_zero] at h
    exact h
  have hcpos (q) (hq : q ∈ planeWedge m (v_r + c_r) tstar ustar) :=
    soundSpeed_pos_of_mem_planeWedge hγ hustar' hq
  obtain ⟨hsub, hzero⟩ := planeWedge_subset_and_setOf_eq_zero (m := m) (tstar := tstar)
    (v_r := v_r) hustar.le hsound hc_r
  obtain ⟨hbij, hleft⟩ := bijOn_planeChart (m := m) (σ := v_r + c_r) (tstar := tstar)
    (ustar := ustar)
  exact
  { isRightState := .const (hdom _ (by positivity)) _
    tstar_pos := htstar
    ustar_pos := hustar
    isSolution := hsol
    subset := hsub
    periodic := fun p _ j ↦ planeRarefaction_add p _
    chart_periodic := fun t _ u _ ϑ j ↦ planeChart_add t u ϑ _
    chart_fst := fun _ _ _ _ _ ↦ by rw [planeChart_apply]
    contDiffOn_chart := contDiff_planeChart.contDiffOn
    bijOn_chart := hbij
    leftInvOn := hleft
    contDiffOn_symm := contDiffOn_planeChartSymm
    isAcousticalFunction := isAcousticalFunction_planeRarefaction hdom hP hγ hsol.uniqueDiffOn
      (fun _ hq ↦ hq.1) hcpos
    setOf_eq_zero := hzero
    hasDerivAt_chart := fun t ht u hu ϑ ↦ by
      have hq := hbij.mapsTo (show (t, u, ϑ) ∈ _ from ⟨ht, hu, mem_univ _⟩)
      rw [nullGenerator_planeRarefaction hdom hP hγ (hsol.uniqueDiffOn _ hq) hq.1 (hcpos _ hq)]
      exact hasDerivAt_planeChart u t ht.1.ne' ϑ
    continuousOn_chart := (contDiff_planeChart (n := 0)).continuous.continuousOn
    chart_zero := fun u _ ϑ ↦ by simp [planeChart_apply]
    exists_extension := exists_extension_planeRarefaction hkγ hγ hustar' N
    eqOn_rightFront := fun p hp ↦ by
      rw [rightFront_const (hc_r.trans_eq hsound.symm), hsound, smul_single_zero_apply] at hp
      exact planeRarefaction_of_inner_eq hγ.ne' (by linarith) hp.1.1.1.ne'
        ((inner_single_zero _).trans hp.2.symm)
    tendsto_frontSpacing := fun u hu ϑ ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT htstar] with t ht
      have hq := hbij.mapsTo (show (t, u, ϑ) ∈ _ from ⟨ht, hu, mem_univ _⟩)
      rw [frontSpacing_planeChartSymm (hsol.uniqueDiffOn _ hq) hq.1, planeChart_apply,
        div_self ht.1.ne'] }

end Plane

end TauCeti.CompressibleEuler
