/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gibbs.Potential
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Prod
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.Probability.Distributions.Gaussian.Integrable

/-!
# The invariant measure and the velocity part of the Langevin dynamics

The Langevin dynamics moves a particle with position `x`, velocity `ω`, potential `Φ`, friction `α`
and inverse temperature `β`. It is described by functions `f (x, ω)` on phase space
`X × EuclideanSpace ℝ ι`. This file defines

* its invariant measure `μ_{Φ,β} = μ_Φ ⊗ N(0, β⁻¹ I)`, the product of the Gibbs law
  `e^{-Φ} dx / Z` of the position and the centred Gaussian law of covariance `β⁻¹ I` of the
  velocity;
* the average `f_S(x) = ∫ f(x, v) dN(0, β⁻¹ I)(v)` of a function over the velocity;
* the part `S f = (α / β) Δ_ω f - α ω · ∇_ω f` of the generator that acts on the velocity alone and
  comes from friction and noise. It is the symmetric part of the generator in `L²(μ_{Φ,β})`.

The operator `S` differentiates only in the velocity, so it vanishes on functions of the position.
Dissipation in the velocity therefore cannot give convergence to equilibrium by itself, which is why
the dynamics is hypocoercive rather than coercive.

## Main definitions

* `TauCeti.langevinMeasure Φ β`: the invariant measure `μ_{Φ,β}` on phase space.
* `TauCeti.velocityAverage β f`: the velocity average `f_S`.
* `TauCeti.langevinSym α β f`: the function `S f`.

## Main results

* `MeasureTheory.AEStronglyMeasurable.integrable_langevinMeasure_of_norm_le`: almost everywhere
  strongly measurable functions of polynomial growth in the velocity, uniformly in the position,
  are integrable against the invariant measure.
* `MeasureTheory.AEStronglyMeasurable.integrable_clm_apply_langevinMeasure`: the same for the
  pairing of a field of continuous linear maps with a vector field, both almost everywhere strongly
  measurable.
* `TauCeti.integral_velocityAverage`: averaging over the velocity preserves the integral.
* `Continuous.velocityAverage`, `HasCompactSupport.velocityAverage`: the velocity average of a
  continuous function with compact support is continuous with compact support.
* `TauCeti.langevinSym_clm_apply`, `TauCeti.velocityAverage_clm_apply`: for `f (x, ω) = L x ω`
  linear in the velocity, `S f = -α f` and `f_S = 0`.
* `TauCeti.langevinSym_eq_sum`: `S f` in terms of the derivatives of `f` on phase space.
* `ContDiff.langevinSym`, `ContDiff.continuous_langevinSym`, `ContDiff.measurable_langevinSym`,
  `HasCompactSupport.langevinSym`: `S f` is of class `Cⁿ` for `f` of class `C^{n+2}`, in particular
  continuous for `f` of class `C²`, measurable for `f` of class `C¹`, and has compact support if `f`
  has.

## References

* M. Grothaus and P. Stilgenbauer, *Hilbert space hypocoercivity for the Langevin dynamics
  revisited*, Methods Funct. Anal. Topology 22 (2016), 152–168,
  [arXiv:1608.07889](https://arxiv.org/abs/1608.07889), §3.
-/

public section

open Filter MeasureTheory ProbabilityTheory InnerProductSpace Laplacian
open scoped Topology

namespace TauCeti

variable {X ι : Type*} [Fintype ι]

section Measure

variable [DecidableEq ι]

/-- The invariant measure `μ_Φ ⊗ N(0, β⁻¹ I)` of the Langevin dynamics with potential `Φ` at inverse
temperature `β`, on the phase space of pairs of a position and a velocity. The position has the
Gibbs law of `Φ`, and the whole measure is zero when `exp (-Φ)` is not integrable. The formula is
meant for `β > 0`; for `β ≤ 0` the velocity is `0` almost surely. -/
noncomputable def langevinMeasure [MeasureSpace X] (Φ : X → ℝ) (β : ℝ) :
    Measure (X × EuclideanSpace ℝ ι) :=
  (gibbsMeasure Φ).prod (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)))

/-- The invariant measure of the Langevin dynamics is the product of the Gibbs law of the position
and the Gaussian law of the velocity. -/
theorem langevinMeasure_def [MeasureSpace X] (Φ : X → ℝ) (β : ℝ) :
    langevinMeasure (ι := ι) Φ β =
      (gibbsMeasure Φ).prod (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) := (rfl)

/-- The invariant measure of the Langevin dynamics is finite, for every potential. -/
instance [MeasureSpace X] (Φ : X → ℝ) (β : ℝ) : IsFiniteMeasure (langevinMeasure (ι := ι) Φ β) := by
  rw [langevinMeasure_def]
  infer_instance

/-- The invariant measure of the Langevin dynamics is a probability measure when the Gibbs law of
the position is one. -/
theorem isProbabilityMeasure_langevinMeasure [MeasureSpace X] [NeZero (volume : Measure X)]
    {Φ : X → ℝ} (hΦ : Integrable fun x ↦ Real.exp (-Φ x)) (β : ℝ) :
    IsProbabilityMeasure (langevinMeasure (ι := ι) Φ β) := by
  have := isProbabilityMeasure_gibbsMeasure hΦ
  rw [langevinMeasure_def]
  infer_instance

/-- An almost everywhere strongly measurable function on phase space with polynomial growth in the
velocity, uniformly in the position, is integrable against the invariant measure of the Langevin
dynamics. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integrable_langevinMeasure_of_norm_le
    [MeasureSpace X] {F : Type*} [NormedAddCommGroup F] {Φ : X → ℝ} {β : ℝ}
    {f : X × EuclideanSpace ℝ ι → F}
    (hf : AEStronglyMeasurable f (langevinMeasure Φ β)) {C : ℝ} {m : ℕ}
    (hC : ∀ᵐ z ∂langevinMeasure Φ β, ‖f z‖ ≤ C * (1 + ‖z.2‖) ^ m) :
    Integrable f (langevinMeasure Φ β) := by
  rw [langevinMeasure_def] at hf hC ⊢
  have h : Integrable (fun v : EuclideanSpace ℝ ι ↦ (1 + ‖v‖) ^ m)
      (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) :=
    IsGaussian.integrable_one_add_norm_pow m
  exact ((h.const_mul C).comp_snd (gibbsMeasure Φ)).mono' hf hC

/-- The pairing of a field `F` of continuous linear maps with a vector field `Y`, both almost
everywhere strongly measurable and of polynomial growth in the velocity, uniformly for positions in
a set `K`, is integrable against the invariant measure of the Langevin dynamics if `F` vanishes for
positions outside `K`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integrable_clm_apply_langevinMeasure
    [MeasureSpace X] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {Φ : X → ℝ} {β : ℝ} {F : X × EuclideanSpace ℝ ι → V →L[ℝ] W}
    {Y : X × EuclideanSpace ℝ ι → V} (hF : AEStronglyMeasurable F (langevinMeasure Φ β))
    (hY : AEStronglyMeasurable Y (langevinMeasure Φ β)) {K : Set X}
    (hFK : ∀ᵐ z ∂langevinMeasure Φ β, z.1 ∉ K → F z = 0) {C B : ℝ} {m k : ℕ}
    (hFC : ∀ᵐ z ∂langevinMeasure Φ β, z.1 ∈ K → ‖F z‖ ≤ C * (1 + ‖z.2‖) ^ m)
    (hYB : ∀ᵐ z ∂langevinMeasure Φ β, z.1 ∈ K → ‖Y z‖ ≤ B * (1 + ‖z.2‖) ^ k) :
    Integrable (fun z ↦ F z (Y z)) (langevinMeasure Φ β) := by
  refine ((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).aestronglyMeasurable_comp₂ hF
    hY).integrable_langevinMeasure_of_norm_le (C := |C * B|) (m := m + k) ?_
  filter_upwards [hFK, hFC, hYB] with z h₀ hC hB
  by_cases hz : z.1 ∈ K
  · calc ‖F z (Y z)‖ ≤ ‖F z‖ * ‖Y z‖ := (F z).le_opNorm _
      _ ≤ C * (1 + ‖z.2‖) ^ m * (B * (1 + ‖z.2‖) ^ k) :=
          mul_le_mul (hC hz) (hB hz) (norm_nonneg _) ((norm_nonneg _).trans (hC hz))
      _ = C * B * (1 + ‖z.2‖) ^ (m + k) := by ring
      _ ≤ |C * B| * (1 + ‖z.2‖) ^ (m + k) := by gcongr; exact le_abs_self _
  · simp only [h₀ hz, ContinuousLinearMap.id_apply, zero_apply, norm_zero]
    positivity

/-- The velocity average `f_S(x) = ∫ f(x, v) dN(0, β⁻¹ I)(v)` of a function on phase space. -/
noncomputable def velocityAverage (β : ℝ) (f : X × EuclideanSpace ℝ ι → ℝ) (x : X) : ℝ :=
  ∫ v, f (x, v) ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))

/-- The velocity average is the integral over the Gaussian law of the velocity. -/
theorem velocityAverage_def (β : ℝ) (f : X × EuclideanSpace ℝ ι → ℝ) (x : X) :
    velocityAverage β f x =
      ∫ v, f (x, v) ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)) := (rfl)

/-- A function of the position is its own velocity average. -/
@[simp]
theorem velocityAverage_comp_fst (β : ℝ) (g : X → ℝ) :
    velocityAverage (ι := ι) β (fun z ↦ g z.1) = g := by
  ext x
  simp [velocityAverage_def]

/-- The velocity average is additive on functions with integrable fibres. -/
theorem velocityAverage_add {β : ℝ} {f g : X × EuclideanSpace ℝ ι → ℝ} {x : X}
    (hf : Integrable (fun v ↦ f (x, v)) (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))))
    (hg : Integrable (fun v ↦ g (x, v)) (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)))) :
    velocityAverage β (f + g) x = velocityAverage β f x + velocityAverage β g x :=
  integral_add hf hg

/-- The velocity average commutes with multiplication by a constant. -/
@[simp]
theorem velocityAverage_smul (β c : ℝ) (f : X × EuclideanSpace ℝ ι → ℝ) :
    velocityAverage β (c • f) = c • velocityAverage β f := by
  ext x
  exact integral_const_mul c _

/-- The velocity average of a function `f (x, ω) = L x ω` that is linear in the velocity is zero. -/
theorem velocityAverage_clm_apply (β : ℝ) (L : X → EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    velocityAverage β (fun z ↦ L z.1 z.2) = 0 := by
  ext x
  exact ((L x).integral_comp_comm IsGaussian.integrable_id).trans (by simp)

/-- Averaging over the velocity preserves the integral: the integral of `f_S` against the Gibbs law
of the position is the integral of `f` against the invariant measure. -/
theorem integral_velocityAverage [MeasureSpace X] {Φ : X → ℝ} {β : ℝ}
    {f : X × EuclideanSpace ℝ ι → ℝ} (hf : Integrable f (langevinMeasure Φ β)) :
    ∫ x, velocityAverage β f x ∂gibbsMeasure Φ = ∫ z, f z ∂langevinMeasure Φ β :=
  (integral_prod f hf).symm

/-- The velocity average of a bounded continuous function is continuous. -/
theorem _root_.Continuous.velocityAverage [TopologicalSpace X] [FirstCountableTopology X] {β : ℝ}
    {f : X × EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    Continuous (velocityAverage β f) :=
  continuous_of_dominated (fun _ ↦ (hf.comp (.prodMk_right _)).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ hC _) (integrable_const C)
    (ae_of_all _ fun _ ↦ hf.comp (.prodMk_left _))

/-- The velocity average of a function with compact support has compact support. -/
theorem _root_.HasCompactSupport.velocityAverage [TopologicalSpace X] [R1Space X] {β : ℝ}
    {f : X × EuclideanSpace ℝ ι → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (velocityAverage β f) :=
  hasCompactSupport_integral_of_hasCompactSupport_uncurry (f := fun x v ↦ f (x, v)) hf

end Measure

/-! ### The velocity part of the generator -/

/-- The symmetric part `S f = (α / β) Δ_ω f - α ω · ∇_ω f` of the generator of the Langevin dynamics
with friction `α` at inverse temperature `β`, evaluated at the pair `z = (x, ω)`. The derivatives
are those of `f` in the velocity, at fixed position. -/
noncomputable def langevinSym (α β : ℝ) (f : X × EuclideanSpace ℝ ι → ℝ)
    (z : X × EuclideanSpace ℝ ι) : ℝ :=
  α / β * Δ (fun w ↦ f (z.1, w)) z.2 - α * fderiv ℝ (fun w ↦ f (z.1, w)) z.2 z.2

/-- The defining formula of the symmetric part of the Langevin generator. -/
theorem langevinSym_def (α β : ℝ) (f : X × EuclideanSpace ℝ ι → ℝ)
    (z : X × EuclideanSpace ℝ ι) :
    langevinSym α β f z =
      α / β * Δ (fun w ↦ f (z.1, w)) z.2 - α * fderiv ℝ (fun w ↦ f (z.1, w)) z.2 z.2 := (rfl)

/-- The symmetric part of the Langevin generator vanishes on functions of the position. -/
@[simp]
theorem langevinSym_comp_fst (α β : ℝ) (g : X → ℝ) :
    langevinSym α β (fun z : X × EuclideanSpace ℝ ι ↦ g z.1) = 0 := by
  ext z
  simp [langevinSym_def]

/-- The symmetric part of the Langevin generator is additive at `z = (x, ω)` on functions that are
of class `C²` in the velocity at `ω`, for fixed position `x`. -/
theorem langevinSym_add (α β : ℝ) {f g : X × EuclideanSpace ℝ ι → ℝ} {z : X × EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 (fun w ↦ f (z.1, w)) z.2) (hg : ContDiffAt ℝ 2 (fun w ↦ g (z.1, w)) z.2) :
    langevinSym α β (f + g) z = langevinSym α β f z + langevinSym α β g z := by
  have hΔ := hf.laplacian_add hg
  have hD := fderiv_add (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero)
  simp only [Pi.add_def] at hΔ hD
  simp only [langevinSym_def, Pi.add_apply, hΔ, hD, add_apply]
  ring

/-- The symmetric part of the Langevin generator commutes with multiplication by a constant. -/
@[simp]
theorem langevinSym_smul (α β c : ℝ) (f : X × EuclideanSpace ℝ ι → ℝ) :
    langevinSym α β (c • f) = c • langevinSym α β f := by
  ext z
  have hD : fderiv ℝ (fun w ↦ c * f (z.1, w)) = c • fderiv ℝ fun w ↦ f (z.1, w) :=
    fderiv_const_smul_field c
  simp only [langevinSym_def, laplacian_eq_traceL, Pi.smul_apply, smul_eq_mul, hD,
    fderiv_const_smul_field, map_smul, smul_apply]
  ring

/-- On a function `f (x, ω) = L x ω` that is linear in the velocity, `S f = -α f`. -/
theorem langevinSym_clm_apply (α β : ℝ) (L : X → EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    langevinSym α β (fun z ↦ L z.1 z.2) = fun z ↦ -α * L z.1 z.2 := by
  ext z
  simp [langevinSym_def, ContinuousLinearMap.laplacian]

/-- `S f z` depends only on the values of `f` near `z`. -/
theorem langevinSym_congr [TopologicalSpace X] (α β : ℝ) {f g : X × EuclideanSpace ℝ ι → ℝ}
    {z : X × EuclideanSpace ℝ ι} (h : f =ᶠ[𝓝 z] g) : langevinSym α β f z = langevinSym α β g z := by
  have hz : (fun w ↦ f (z.1, w)) =ᶠ[𝓝 z.2] fun w ↦ g (z.1, w) :=
    (Continuous.prodMk_right z.1).continuousAt.eventually h
  rw [langevinSym_def, langevinSym_def, (laplacian_congr_nhds hz).eq_of_nhds, hz.fderiv_eq]

/-- If `f` has compact support, so has `S f`. -/
theorem _root_.HasCompactSupport.langevinSym [TopologicalSpace X] (α β : ℝ)
    {f : X × EuclideanSpace ℝ ι → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (langevinSym α β f) := by
  refine hf.mono' fun z hz ↦ ?_
  by_contra h
  rw [notMem_tsupport_iff_eventuallyEq] at h
  exact hz ((langevinSym_congr α β h).trans
    (congrFun (langevinSym_comp_fst (ι := ι) α β fun _ : X ↦ (0 : ℝ)) z))

section Normed

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The symmetric part of the Langevin generator in terms of the derivatives of `f` on phase space:
`S f (x, ω) = (α / β) ∑ᵢ D²f (x, ω) (0, eᵢ) (0, eᵢ) - α Df (x, ω) (0, ω)` for `f` of class `C²` at
`(x, ω)`. -/
theorem langevinSym_eq_sum [DecidableEq ι] (α β : ℝ) {f : X × EuclideanSpace ℝ ι → ℝ}
    {z : X × EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f z) :
    langevinSym α β f z =
      α / β * ∑ i, fderiv ℝ (fderiv ℝ f) z (0, EuclideanSpace.single i 1)
        (0, EuclideanSpace.single i 1) - α * fderiv ℝ f z (0, z.2) := by
  have hD := fderiv_slice_right (a := z.1) (b := z.2) (hf.differentiableAt two_ne_zero)
  rw [langevinSym_def, hf.laplacian_comp_prodMk_eq_sum (EuclideanSpace.basisFun ι ℝ), hD]
  simp

/-- `S f` is of class `Cⁿ` for `f` of class `C^{n+2}`. -/
theorem _root_.ContDiff.langevinSym {n : WithTop ℕ∞} (α β : ℝ) {f : X × EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ (n + 2) f) : ContDiff ℝ n (langevinSym α β f) := by
  classical
  have h₁ : ContDiff ℝ (n + 1) (fderiv ℝ f) :=
    hf.fderiv_right (by rw [add_assoc, one_add_one_eq_two])
  have : ContDiff ℝ n (fderiv ℝ f) := h₁.of_le le_self_add
  have : ContDiff ℝ n (fderiv ℝ (fderiv ℝ f)) := h₁.fderiv_right le_rfl
  have h : TauCeti.langevinSym α β f = fun z ↦ _ :=
    funext fun z ↦ langevinSym_eq_sum α β (hf.of_le le_add_self).contDiffAt
  rw [h]
  fun_prop

/-- `S f` is continuous for `f` of class `C²`. -/
theorem _root_.ContDiff.continuous_langevinSym (α β : ℝ) {f : X × EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (langevinSym α β f) :=
  (ContDiff.langevinSym (n := 0) α β (by simpa using hf)).continuous

/-- `S f` is measurable for `f` of class `C¹`. The Laplacian in the velocity is then defined with
junk values where the second derivatives do not exist. -/
theorem _root_.ContDiff.measurable_langevinSym [MeasurableSpace X] [OpensMeasurableSpace X]
    (α β : ℝ) {f : X × EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f) :
    Measurable (langevinSym α β f) := by
  -- The derivative in the velocity is jointly continuous, so its own derivative is measurable.
  have hD : Continuous fun z : X × EuclideanSpace ℝ ι ↦ fderiv ℝ (fun w ↦ f (z.1, w)) z.2 := by
    simp_rw [fun z : X × EuclideanSpace ℝ ι ↦
      fderiv_slice_right (a := z.1) (b := z.2) (hf.differentiable one_ne_zero z)]
    exact (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hD₂ := measurable_fderiv_with_param ℝ (f := fun x w ↦ fderiv ℝ (fun w ↦ f (x, w)) w) hD
  simp only [funext (langevinSym_def α β f), laplacian_eq_traceL]
  exact ((ContinuousLinearMap.continuous _).measurable.comp hD₂ |>.const_mul _).sub
    ((hD.clm_apply continuous_snd).measurable.const_mul _)

end Normed

end TauCeti
