/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.PDE.Kinetic.Langevin.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth.Prod
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.PDE.FokkerPlanck.Generator.Basic
import TauCeti.Probability.OrnsteinUhlenbeck.Isotropic

/-!
# The transport part of the Langevin dynamics

The generator of the Langevin dynamics with potential `Φ`, friction `α` and inverse temperature `β`
is `L = S - A`, where `S` (`TauCeti.langevinSym`) acts on the velocity alone and

`A f = β⁻¹ ∇Φ · ∇_ω f - ω · ∇_x f`

for differentiable `f`. This is the derivative of `f` along the vector field `(-ω, β⁻¹ ∇Φ(x))` on
phase space, up to sign the Hamiltonian vector field of the energy. This file defines `A f` by the
derivative of `f` on phase space, which gives the formula above at every point where `f` is jointly
differentiable in `(x, ω)`, and is zero at all other points. It proves that for `Φ` of class `C¹`
and `β ≥ 0` the operator `A` is antisymmetric in `L²(μ_{Φ,β})`, where `μ_{Φ,β}` is the invariant
measure `TauCeti.langevinMeasure Φ β`.

The operator `A` exchanges position and velocity: it maps a function of the position to a function
that is linear in the velocity. If the function of the position has compact support, its image
vanishes for positions outside a compact set, but in general does not have compact support in the
velocity. Antisymmetry is therefore proved for functions whose derivative grows polynomially in the
velocity, one of class `C¹` that vanishes for positions outside a compact set `K`, and the other of
class `C¹` at the points over `K`.

## Main definitions

* `TauCeti.langevinAnti Φ β f`: the function `A f`.

## Main results

* `DifferentiableAt.langevinAnti_mul`: `A (f g) = f A g + g A f` at every point where `f` and `g`
  are differentiable.
* `TauCeti.langevinAnti_comp_fst`: `A` on functions of the position, without regularity.
* `TauCeti.langevinAnti_clm_apply`: `A` on functions `L x ω` that are linear in the velocity, at the
  points `(x, ω)` such that `L` is differentiable at `x`.
* `TauCeti.integral_langevinAnti_eq_zero`,
  `TauCeti.integral_langevinAnti_eq_zero_of_hasCompactSupport`: `∫ A f dμ_{Φ,β} = 0` for `Φ` of
  class `C¹` and `β ≥ 0`, so the measure `μ_{Φ,β}` is infinitesimally invariant under the transport.
* `TauCeti.integral_mul_langevinAnti`,
  `TauCeti.integral_mul_langevinAnti_of_hasCompactSupport`: `A` is antisymmetric for `Φ` of class
  `C¹` and `β ≥ 0`.

## References

* M. Grothaus and P. Stilgenbauer, *Hilbert space hypocoercivity for the Langevin dynamics
  revisited*, Methods Funct. Anal. Topology 22 (2016), 152–168,
  [arXiv:1608.07889](https://arxiv.org/abs/1608.07889), §3.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Gradient Topology

namespace TauCeti

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Φ : E → ℝ} {β : ℝ} {f g : E × E → ℝ} {z : E × E}

/-- The transport part `A` of the generator of the Langevin dynamics with potential `Φ` at inverse
temperature `β`: the value of `A f` at `z = (x, ω)` is `β⁻¹ Df(z) (0, ∇Φ(x)) - Df(z) (ω, 0)`, where
`Df` is the derivative of `f` on phase space. If `f` is differentiable at `z`, this is
`β⁻¹ ∇Φ · ∇_ω f - ω · ∇_x f`, in terms of the gradients of the functions `f (x, ·)` and `f (·, ω)`.
If `f` is not differentiable at `z`, it is zero, even if these gradients exist. The generator is
`S - A` with `S = TauCeti.langevinSym α β`. -/
noncomputable def langevinAnti (Φ : E → ℝ) (β : ℝ) (f : E × E → ℝ) (z : E × E) : ℝ :=
  β⁻¹ * fderiv ℝ f z (0, ∇ Φ z.1) - fderiv ℝ f z (z.2, 0)

/-- The defining formula of the transport part of the Langevin generator. -/
theorem langevinAnti_def (Φ : E → ℝ) (β : ℝ) (f : E × E → ℝ) (z : E × E) :
    langevinAnti Φ β f z = β⁻¹ * fderiv ℝ f z (0, ∇ Φ z.1) - fderiv ℝ f z (z.2, 0) := (rfl)

/-- `A f` is the derivative `Df` of `f` on phase space applied to the vector field
`(x, ω) ↦ (-ω, β⁻¹ ∇Φ(x))`. No regularity is needed. -/
theorem langevinAnti_eq_fderiv_apply (Φ : E → ℝ) (β : ℝ) (f : E × E → ℝ) (z : E × E) :
    langevinAnti Φ β f z = fderiv ℝ f z (-z.2, β⁻¹ • ∇ Φ z.1) := by
  have h : ((-z.2, β⁻¹ • ∇ Φ z.1) : E × E) = β⁻¹ • (0, ∇ Φ z.1) - (z.2, 0) := by simp
  rw [h, map_sub, map_smul, langevinAnti_def, smul_eq_mul]

/-- The transport part of the Langevin generator annihilates constants. -/
@[simp]
theorem langevinAnti_const (Φ : E → ℝ) (β c : ℝ) : langevinAnti Φ β (fun _ ↦ c) = 0 := by
  ext z
  simp [langevinAnti_def]

/-- Adding a constant to a function does not change its image under the transport part. -/
@[simp]
theorem langevinAnti_add_const (Φ : E → ℝ) (β : ℝ) (f : E × E → ℝ) (c : ℝ) :
    langevinAnti Φ β (fun w ↦ f w + c) = langevinAnti Φ β f := by
  ext z
  simp [langevinAnti_def, fderiv_add_const]

/-- The transport part of the Langevin generator is additive: `A (f + g) = A f + A g` at every point
where `f` and `g` are differentiable. -/
theorem _root_.DifferentiableAt.langevinAnti_add (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    langevinAnti Φ β (f + g) z = langevinAnti Φ β f z + langevinAnti Φ β g z := by
  simp only [langevinAnti_eq_fderiv_apply, fderiv_add hf hg, add_apply]

/-- The transport part of the Langevin generator commutes with multiplication by a constant. -/
@[simp]
theorem langevinAnti_smul (Φ : E → ℝ) (β c : ℝ) (f : E × E → ℝ) :
    langevinAnti Φ β (c • f) = c • langevinAnti Φ β f := by
  ext z
  simp only [langevinAnti_eq_fderiv_apply, fderiv_const_smul_field, smul_apply, Pi.smul_apply]

/-- **The transport part of the Langevin generator is a derivation**: `A (f g) = f A g + g A f` at
every point where `f` and `g` are differentiable. -/
theorem _root_.DifferentiableAt.langevinAnti_mul (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    langevinAnti Φ β (fun w ↦ f w * g w) z =
      f z * langevinAnti Φ β g z + g z * langevinAnti Φ β f z := by
  simp only [langevinAnti_eq_fderiv_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]

/-- On a function `g` of the position, `A g (x, ω) = -Dg(x) ω`. In particular `A g` is linear in the
velocity and does not depend on the potential. No regularity is needed. -/
theorem langevinAnti_comp_fst (Φ : E → ℝ) (β : ℝ) (g : E → ℝ) :
    langevinAnti Φ β (fun z ↦ g z.1) = fun z ↦ -fderiv ℝ g z.1 z.2 := by
  ext z
  simp [langevinAnti_def, fderiv_comp_fst]

/-- On a function `f (x, ω) = L x ω` that is linear in the velocity,
`A f (x, ω) = β⁻¹ L x (∇Φ x) - DL(x) ω ω` at every point `(x, ω)` such that `L` is differentiable at
`x`. -/
theorem langevinAnti_clm_apply (Φ : E → ℝ) (β : ℝ) {L : E → E →L[ℝ] ℝ}
    (hL : DifferentiableAt ℝ L z.1) :
    langevinAnti Φ β (fun w ↦ L w.1 w.2) z =
      β⁻¹ * L z.1 (∇ Φ z.1) - fderiv ℝ L z.1 z.2 z.2 := by
  have h := (hL.hasFDerivAt.comp z hasFDerivAt_fst).clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  simp only [Function.comp_def] at h
  simp [langevinAnti_def, h.fderiv]

/-- `A f z` depends only on the values of `f` near `z`. -/
theorem langevinAnti_congr (Φ : E → ℝ) (β : ℝ) (h : f =ᶠ[𝓝 z] g) :
    langevinAnti Φ β f z = langevinAnti Φ β g z := by
  rw [langevinAnti_def, langevinAnti_def, h.fderiv_eq]

/-- The products `f · A g` and `g · A f` do not change at `z` if `g` is replaced by a function that
agrees with it near `z`, or by any function where `f` vanishes near `z`. -/
private theorem mul_langevinAnti_congr (Φ : E → ℝ) (β : ℝ) {g' : E × E → ℝ}
    (h : g' =ᶠ[𝓝 z] g ∨ f =ᶠ[𝓝 z] 0) :
    f z * langevinAnti Φ β g z = f z * langevinAnti Φ β g' z ∧
      g z * langevinAnti Φ β f z = g' z * langevinAnti Φ β f z := by
  obtain h | h := h
  · rw [langevinAnti_congr Φ β h, h.eq_of_nhds]
    exact ⟨rfl, rfl⟩
  · have h₀ : langevinAnti Φ β f z = 0 := by simp [langevinAnti_def, h.fderiv_eq]
    simp [h₀, h.eq_of_nhds]

/-- If `f` has compact support, so has `A f`. -/
theorem _root_.HasCompactSupport.langevinAnti (Φ : E → ℝ) (β : ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (langevinAnti Φ β f) := by
  refine hf.mono' fun z hz ↦ ?_
  by_contra h
  exact hz (by simp [langevinAnti_def, fderiv_of_notMem_tsupport ℝ h])

/-- `A f` is of class `Cⁿ` for `Φ` and `f` of class `C^{n+1}`. -/
theorem _root_.ContDiff.langevinAnti {n : WithTop ℕ∞} (β : ℝ) (hΦ : ContDiff ℝ (n + 1) Φ)
    (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (langevinAnti Φ β f) := by
  have hΦ' : ContDiff ℝ n (∇ Φ) := hΦ.gradient_right le_rfl
  have hf' : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right le_rfl
  rw [funext (langevinAnti_eq_fderiv_apply Φ β f)]
  exact hf'.clm_apply (contDiff_snd.neg.prodMk ((hΦ'.comp contDiff_fst).const_smul β⁻¹))

/-- `A f` is continuous for `Φ` and `f` of class `C¹`. -/
theorem _root_.ContDiff.continuous_langevinAnti (β : ℝ) (hΦ : ContDiff ℝ 1 Φ)
    (hf : ContDiff ℝ 1 f) : Continuous (langevinAnti Φ β f) :=
  (ContDiff.langevinAnti (n := 0) β (by simpa using hΦ) (by simpa using hf)).continuous

end Defs

section PhaseSpace

variable {ι : Type*} [Fintype ι] {Φ : EuclideanSpace ℝ ι → ℝ} {β : ℝ}
  {f g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}

variable [DecidableEq ι]

/-- `A` maps functions of the position to functions with velocity average zero: `P A P = 0` for the
velocity average `P`. -/
@[simp]
theorem velocityAverage_langevinAnti_comp_fst (Φ : EuclideanSpace ℝ ι → ℝ) (β : ℝ)
    (g : EuclideanSpace ℝ ι → ℝ) : velocityAverage β (langevinAnti Φ β fun z ↦ g z.1) = 0 := by
  rw [langevinAnti_comp_fst]
  exact velocityAverage_clm_apply β fun x ↦ -fderiv ℝ g x

omit [DecidableEq ι] in
/-- The gradient of a potential of class `C¹` is bounded on a compact set. -/
private theorem exists_norm_gradient_le (hΦ : ContDiff ℝ 1 Φ) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, z.1 ∈ K → ‖∇ Φ z.1‖ ≤ B * (1 + ‖z.2‖) ^ 1 := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hΦ.continuous_gradient one_ne_zero).continuousOn
  refine ⟨|B|, abs_nonneg B, fun z hz ↦ ((hB _ hz).trans (le_abs_self B)).trans ?_⟩
  exact le_mul_of_one_le_right (abs_nonneg B) (by simp)

/-- For `Φ`, `f` and `g` of class `C¹`, the function `f · A g` is integrable against the invariant
measure if `f Dg` vanishes for positions outside a compact set `K` and has polynomial growth in the
velocity, uniformly for positions in `K`. -/
private theorem integrable_mul_langevinAnti (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (hK₀ : ∀ z, z.1 ∉ K → f z • fderiv ℝ g z = 0) {C : ℝ} {m : ℕ}
    (hC : ∀ z, z.1 ∈ K → ‖f z • fderiv ℝ g z‖ ≤ C * (1 + ‖z.2‖) ^ m) :
    Integrable (fun z ↦ f z * langevinAnti Φ β g z) (langevinMeasure Φ β) := by
  have hΦ' : Continuous (∇ Φ) := hΦ.continuous_gradient one_ne_zero
  obtain ⟨B, hB₀, hB⟩ := exists_norm_gradient_le hΦ hK
  simp_rw [langevinAnti_eq_fderiv_apply]
  refine (hf.continuous.smul
    (hg.continuous_fderiv one_ne_zero)).aestronglyMeasurable.integrable_clm_apply_langevinMeasure
    (by fun_prop) (.of_forall hK₀) (.of_forall hC) (B := 1 + |β⁻¹| * B) (k := 1)
    (.of_forall fun z hz ↦ ?_)
  have := mul_le_mul_of_nonneg_left (hB z hz) (abs_nonneg β⁻¹)
  rw [pow_one] at this ⊢
  have : 0 ≤ |β⁻¹| * B * (1 + ‖z.2‖) := by positivity
  rw [Prod.norm_mk, norm_neg, norm_smul, Real.norm_eq_abs, max_le_iff]
  constructor <;> linarith [norm_nonneg z.2]

/-- Integration by parts in the velocity along `∇Φ`, for `β ≥ 0` and a function of class `C¹` whose
derivative has polynomial growth in the velocity at every position, if the two integrands are
integrable. -/
private theorem inv_mul_integral_fderiv_apply_zero_mk (hβ : 0 ≤ β) (hf : ContDiff ℝ 1 f) {m : ℕ}
    (hC : ∀ x, ∃ C : ℝ, ∀ v, ‖fderiv ℝ f (x, v)‖ ≤ C * (1 + ‖v‖) ^ m)
    (h₂ : Integrable (fun z ↦ fderiv ℝ f z (0, ∇ Φ z.1)) (langevinMeasure Φ β))
    (h₃ : Integrable (fun z ↦ f z * ⟪∇ Φ z.1, z.2⟫_ℝ) (langevinMeasure Φ β)) :
    β⁻¹ * ∫ z, fderiv ℝ f z (0, ∇ Φ z.1) ∂langevinMeasure Φ β =
      ∫ z, f z * ⟪∇ Φ z.1, z.2⟫_ℝ ∂langevinMeasure Φ β := by
  have hd := hf.differentiable one_ne_zero
  rw [langevinMeasure_def] at h₂ h₃ ⊢
  rw [integral_prod _ h₂, integral_prod _ h₃, ← integral_const_mul]
  congr 1 with x
  obtain ⟨C, hC⟩ := hC x
  simp_rw [fun v ↦ (hd (x, v)).fderiv_apply_zero_mk (∇ Φ x)]
  refine .symm <| Probability.integral_mul_inner_multivariateGaussian (inv_nonneg.2 hβ)
    (f := fun v ↦ f (x, v)) ((hf.comp (contDiff_prodMk_right x)).differentiable one_ne_zero)
    (C := C) (m := m) (fun v ↦ ?_) _
  rw [fderiv_slice_right (hd _)]
  exact (ContinuousLinearMap.opNorm_comp_inr_le _).trans (hC v)

/-- **The transport part of the Langevin generator has integral zero**: `∫ A f dμ_{Φ,β} = 0` for
`β ≥ 0`, `Φ` of class `C¹`, and `f` of class `C¹` that vanishes for positions outside a compact set
`K` and whose derivative grows at most polynomially in the velocity, uniformly for positions in
`K`. -/
theorem integral_langevinAnti_eq_zero (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hfK : ∀ z, z.1 ∉ K → f z = 0) {C : ℝ} {m : ℕ}
    (hC : ∀ z, z.1 ∈ K → ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z.2‖) ^ m) :
    ∫ z, langevinAnti Φ β f z ∂langevinMeasure Φ β = 0 := by
  have hd := hf.differentiable one_ne_zero
  have hf' := hf.continuous_fderiv one_ne_zero
  have hf₀ := hf.continuous
  have hΦ' : Continuous (∇ Φ) := hΦ.continuous_gradient one_ne_zero
  obtain ⟨D, hD⟩ := hK.exists_norm_le_mul_one_add_norm_snd_pow_succ (fun z _ ↦ hd z) hC
  obtain ⟨B, -, hB⟩ := exists_norm_gradient_le hΦ hK
  have hf'K (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (hz : z.1 ∉ K) :
      fderiv ℝ f z = 0 :=
    fderiv_eq_zero_of_eqOn_const ℝ (hK.isClosed.isOpen_compl.preimage continuous_fst) (c := 0)
      (fun w hw ↦ hfK w hw) hz
  have hm := hf'.aestronglyMeasurable (μ := langevinMeasure Φ β)
  -- The three functions in the two integrations by parts are integrable.
  have h₁ : Integrable (fun z ↦ fderiv ℝ f z (z.2, 0)) (langevinMeasure Φ β) :=
    hm.integrable_clm_apply_langevinMeasure (by fun_prop) (.of_forall hf'K) (.of_forall hC)
      (B := 1) (k := 1) (by simp)
  have h₂ : Integrable (fun z ↦ fderiv ℝ f z (0, ∇ Φ z.1)) (langevinMeasure Φ β) :=
    hm.integrable_clm_apply_langevinMeasure (by fun_prop) (.of_forall hf'K) (.of_forall hC)
      (B := B) (k := 1) (.of_forall fun z hz ↦ by simpa using hB z hz)
  have h₃ : Integrable (fun z ↦ f z * ⟪∇ Φ z.1, z.2⟫_ℝ) (langevinMeasure Φ β) := by
    refine (AEStronglyMeasurable.integrable_clm_apply_langevinMeasure
      (F := fun z ↦ f z • innerSL ℝ z.2) (Y := fun z ↦ ∇ Φ z.1) (by fun_prop) (by fun_prop) (K := K)
      (.of_forall fun z hz ↦ by simp [hfK z hz]) (C := D) (m := m + 2) (.of_forall fun z hz ↦ ?_)
      (.of_forall hB)).congr (.of_forall fun z ↦ by simp)
    rw [norm_smul, innerSL_apply_norm, pow_succ, ← mul_assoc]
    exact mul_le_mul (hD z hz) (by linarith) (norm_nonneg _) ((norm_nonneg _).trans (hD z hz))
  have hx : ∫ z, fderiv ℝ f z (z.2, 0) ∂langevinMeasure Φ β =
      ∫ z, f z * ⟪∇ Φ z.1, z.2⟫_ℝ ∂langevinMeasure Φ β := by
    rw [langevinMeasure_def] at h₁ h₃ ⊢
    rw [integral_prod_symm _ h₁, integral_prod_symm _ h₃]
    congr 1 with v
    simp_rw [fun x ↦ (hd (x, v)).fderiv_apply_mk_zero v]
    exact hΦ.integral_fderiv_apply_gibbsMeasure (hf.comp (contDiff_prodMk_left v))
      (.intro hK fun x hx ↦ hfK (x, v) hx) v
  have hC' (x : EuclideanSpace ℝ ι) : ∃ C : ℝ, ∀ v, ‖fderiv ℝ f (x, v)‖ ≤ C * (1 + ‖v‖) ^ m := by
    by_cases hx : x ∈ K
    · exact ⟨C, fun v ↦ hC (x, v) hx⟩
    · exact ⟨0, fun v ↦ by simp [hf'K (x, v) hx]⟩
  simp_rw [langevinAnti_def]
  rw [integral_sub (h₂.const_mul _) h₁, integral_const_mul,
    inv_mul_integral_fderiv_apply_zero_mk hβ hf hC' h₂ h₃, hx, sub_self]

/-- **The transport part of the Langevin generator has integral zero**: `∫ A f dμ_{Φ,β} = 0` for
`β ≥ 0`, `Φ` of class `C¹`, and `f` of class `C¹` with compact support on phase space. -/
theorem integral_langevinAnti_eq_zero_of_hasCompactSupport (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ z, langevinAnti Φ β f z ∂langevinMeasure Φ β = 0 := by
  obtain ⟨C, hC⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  exact integral_langevinAnti_eq_zero hβ hΦ hf (hfc.isCompact.image continuous_fst)
    (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hz' ↦ hz ⟨z, hz', rfl⟩) (C := C) (m := 0)
    (fun z _ ↦ by simpa using hC z)

/-- **The transport part of the Langevin generator is antisymmetric** in `L²(μ_{Φ,β})`:
`∫ f · A g dμ_{Φ,β} = -∫ g · A f dμ_{Φ,β}` for `β ≥ 0`, `Φ` of class `C¹`, `f` of class `C¹` that
vanishes for positions outside a compact set `K`, and `g` of class `C¹` at every point with position
in `K`, if the derivatives of `f` and `g` grow at most polynomially in the velocity, uniformly for
positions in `K`. No condition is imposed on `g` for positions outside `K`. -/
theorem integral_mul_langevinAnti (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hfK : ∀ z, z.1 ∉ K → f z = 0)
    {C₁ : ℝ} {m₁ : ℕ} (hfC : ∀ z, z.1 ∈ K → ‖fderiv ℝ f z‖ ≤ C₁ * (1 + ‖z.2‖) ^ m₁)
    (hg : ∀ z, z.1 ∈ K → ContDiffAt ℝ 1 g z) {C₂ : ℝ} {m₂ : ℕ}
    (hgC : ∀ z, z.1 ∈ K → ‖fderiv ℝ g z‖ ≤ C₂ * (1 + ‖z.2‖) ^ m₂) :
    ∫ z, f z * langevinAnti Φ β g z ∂langevinMeasure Φ β =
      -∫ z, g z * langevinAnti Φ β f z ∂langevinMeasure Φ β := by
  have hfd := hf.differentiable one_ne_zero
  -- Both sides depend only on `g` near the closed set of points with position in `K`, so `g` can be
  -- replaced by a function of class `C¹` that agrees with it there.
  wlog hg₁ : ContDiff ℝ 1 g generalizing g
  · obtain ⟨U, hU, hKU, hgU⟩ := exists_isOpen_superset_contDiffOn (s := Prod.fst ⁻¹' K) (by simp) hg
    obtain ⟨g', hg', -, -, heq⟩ := hgU.exists_contDiff_eventuallyEq_on_isClosed (n := 1)
      (hK.isClosed.preimage continuous_fst) hU hKU
    have h (z) := mul_langevinAnti_congr Φ β (f := f) (g := g) (g' := g') (z := z) <|
      (em (z.1 ∈ K)).imp (heq z) fun hz ↦ by
        filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hz] with w hw
        exact hfK w hw
    simp_rw [fun z ↦ (h z).1, fun z ↦ (h z).2]
    exact this (fun z _ ↦ hg'.contDiffAt)
      (fun z hz ↦ by rw [(heq z hz).fderiv_eq]; exact hgC z hz) hg'
  have hgd := hg₁.differentiable one_ne_zero
  obtain ⟨D₁, hD₁⟩ := hK.exists_norm_le_mul_one_add_norm_snd_pow_succ (fun z _ ↦ hfd z) hfC
  obtain ⟨D₂, hD₂⟩ := hK.exists_norm_le_mul_one_add_norm_snd_pow_succ (fun z _ ↦ hgd z) hgC
  have hf'K (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (hz : z.1 ∉ K) :
      fderiv ℝ f z = 0 :=
    fderiv_eq_zero_of_eqOn_const ℝ (hK.isClosed.isOpen_compl.preimage continuous_fst) (c := 0)
      (fun w hw ↦ hfK w hw) hz
  have hfg (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (hz : z.1 ∈ K) :
      ‖f z • fderiv ℝ g z‖ ≤ D₁ * C₂ * (1 + ‖z.2‖) ^ (m₁ + 1 + m₂) := by
    rw [norm_smul]
    exact (mul_le_mul (hD₁ z hz) (hgC z hz) (norm_nonneg _)
      ((norm_nonneg _).trans (hD₁ z hz))).trans_eq (by ring)
  have hgf (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (hz : z.1 ∈ K) :
      ‖g z • fderiv ℝ f z‖ ≤ D₂ * C₁ * (1 + ‖z.2‖) ^ (m₁ + 1 + m₂) := by
    rw [norm_smul]
    exact (mul_le_mul (hD₂ z hz) (hfC z hz) (norm_nonneg _)
      ((norm_nonneg _).trans (hD₂ z hz))).trans_eq (by ring)
  have h₁ := integrable_mul_langevinAnti (β := β) hΦ hf hg₁ hK (fun z hz ↦ by simp [hfK z hz]) hfg
  have h₂ := integrable_mul_langevinAnti (β := β) hΦ hg₁ hf hK (fun z hz ↦ by simp [hf'K z hz]) hgf
  have h := integral_langevinAnti_eq_zero hβ hΦ (hf.mul hg₁) hK (fun z hz ↦ by simp [hfK z hz])
    (C := D₁ * C₂ + D₂ * C₁) (m := m₁ + 1 + m₂) fun z hz ↦ by
      rw [fderiv_fun_mul (hfd z) (hgd z), add_mul]
      exact norm_add_le_of_le (hfg z hz) (hgf z hz)
  simp_rw [fun z ↦ (hfd z).langevinAnti_mul (Φ := Φ) (β := β) (hgd z)] at h
  rw [integral_add h₁ h₂] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The transport part of the Langevin generator is antisymmetric**, for `β ≥ 0`, `Φ` of class
`C¹`, `f` of class `C¹` with compact support on phase space, and `g` of class `C¹` at every point of
the support of `f`. No condition is imposed on `g` elsewhere. -/
theorem integral_mul_langevinAnti_of_hasCompactSupport (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hg : ∀ z ∈ tsupport f, ContDiffAt ℝ 1 g z) :
    ∫ z, f z * langevinAnti Φ β g z ∂langevinMeasure Φ β =
      -∫ z, g z * langevinAnti Φ β f z ∂langevinMeasure Φ β := by
  -- Replace `g` by a function of class `C¹` that agrees with it near the support of `f`.
  obtain ⟨g', hg', hgc', heq⟩ := hfc.isCompact.exists_contDiff_eventuallyEq 1 hg
  have h (z) := mul_langevinAnti_congr Φ β (f := f) (g := g) (g' := g') (z := z) <|
    (em (z ∈ tsupport f)).imp (heq z) notMem_tsupport_iff_eventuallyEq.1
  simp_rw [fun z ↦ (h z).1, fun z ↦ (h z).2]
  obtain ⟨C₁, hC₁⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  obtain ⟨C₂, hC₂⟩ := (hgc'.fderiv ℝ).exists_bound_of_continuous (hg'.continuous_fderiv one_ne_zero)
  exact integral_mul_langevinAnti hβ hΦ hf (hfc.isCompact.image continuous_fst)
    (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hz' ↦ hz ⟨z, hz', rfl⟩) (C₁ := C₁) (m₁ := 0)
    (fun z _ ↦ by simpa using hC₁ z) (fun _ _ ↦ hg'.contDiffAt) (C₂ := C₂) (m₂ := 0)
    (fun z _ ↦ by simpa using hC₂ z)

end PhaseSpace

end TauCeti
