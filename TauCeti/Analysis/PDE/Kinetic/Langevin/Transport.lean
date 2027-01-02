/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Kinetic.Langevin.Generator
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth.Prod
import TauCeti.Analysis.PDE.FokkerPlanck.Generator.Basic
import TauCeti.Analysis.PDE.Kinetic.Langevin.MicroscopicCoercivity
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# The transport part of the Langevin dynamics

The generator of the Langevin dynamics with potential `Φ`, friction `α` and inverse temperature `β`
is `L = S - A`, where `S` (`TauCeti.langevinSym`) acts on the velocity alone and

`A f = β⁻¹ ∇Φ · ∇_ω f - ω · ∇_x f`

for differentiable `f`. This is the derivative of `f` along the vector field `(-ω, β⁻¹ ∇Φ(x))` on
phase space, up to sign the Hamiltonian vector field of the energy. The operator
`TauCeti.langevinAnti` is defined, by the derivatives of the two slices of `f`, in
`TauCeti.Analysis.PDE.Kinetic.Langevin.Generator`, together with its basic algebra. This file proves
that for `Φ` of class `C¹` and `β ≥ 0` the operator `A` is antisymmetric in
`L²(μ_{Φ,β})`, where `μ_{Φ,β}` is the invariant measure `TauCeti.langevinMeasure Φ β`.

The operator `A` exchanges position and velocity: it maps a function of the position to a function
that is linear in the velocity. If the function of the position has compact support, its image
vanishes for positions outside a compact set, but in general does not have compact support in the
velocity. Antisymmetry is therefore proved for functions whose derivative grows polynomially in the
velocity, one of class `C¹` that vanishes for positions outside a compact set `K`, and the other of
class `C¹` at the points over `K`.

It follows that the measure `μ_{Φ,β}` is infinitesimally invariant under the whole dynamics,
`∫ L f dμ_{Φ,β} = 0`, and that only the symmetric part dissipates,
`∫ (L f) f dμ_{Φ,β} = ∫ (S f) f dμ_{Φ,β}`, for `f` of class `C²` with compact support.

## Main results

* `DifferentiableAt.langevinAnti_eq_fderiv_apply`: `A f` as the derivative of `f` along the vector
  field `(-ω, β⁻¹ ∇Φ(x))`.
* `DifferentiableAt.langevinAnti_mul`: `A (f g) = f A g + g A f` at every point where `f` and `g`
  are differentiable.
* `TauCeti.langevinAnti_clm_apply`: `A` on functions `L x ω` that are linear in the velocity, at the
  points `(x, ω)` such that `L` is differentiable at `x`.
* `ContDiff.langevinAnti`, `ContDiff.langevinOp`: `A f` is of class `Cⁿ` for `Φ` and `f` of class
  `C^{n+1}`, and `L f` is of class `Cⁿ` for `Φ` of class `C^{n+1}` and `f` of class `C^{n+2}`.
* `TauCeti.langevinSym_langevinAnti_comp_fst`: `S (A g) = -α A g` for a function `g` of the
  position.
* `TauCeti.integral_langevinAnti_eq_zero`,
  `TauCeti.integral_langevinAnti_eq_zero_of_hasCompactSupport`: `∫ A f dμ_{Φ,β} = 0` for `Φ` of
  class `C¹` and `β ≥ 0`, so the measure `μ_{Φ,β}` is infinitesimally invariant under the transport.
* `TauCeti.integral_mul_langevinAnti`,
  `TauCeti.integral_mul_langevinAnti_of_hasCompactSupport`: `A` is antisymmetric for `Φ` of class
  `C¹` and `β ≥ 0`.
* `TauCeti.integral_langevinOp_eq_zero`, `TauCeti.integral_langevinOp_mul_self`:
  `∫ L f dμ_{Φ,β} = 0` and `∫ (L f) f dμ_{Φ,β} = ∫ (S f) f dμ_{Φ,β}`.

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

/-- `A f` is the derivative `Df` of `f` on phase space applied to the vector field
`(x, ω) ↦ (-ω, β⁻¹ ∇Φ(x))`, at every point where `f` is differentiable. -/
theorem _root_.DifferentiableAt.langevinAnti_eq_fderiv_apply (hf : DifferentiableAt ℝ f z) :
    langevinAnti Φ β f z = fderiv ℝ f z (-z.2, β⁻¹ • ∇ Φ z.1) := by
  have h : ((-z.2, β⁻¹ • ∇ Φ z.1) : E × E) = β⁻¹ • (0, ∇ Φ z.1) - (z.2, 0) := by simp
  rw [h, map_sub, map_smul, hf.langevinAnti_eq_fderiv, smul_eq_mul]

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
  simp only [(hf.add hg).langevinAnti_eq_fderiv_apply, hf.langevinAnti_eq_fderiv_apply,
    hg.langevinAnti_eq_fderiv_apply, fderiv_add hf hg, add_apply]

/-- **The transport part of the Langevin generator is a derivation**: `A (f g) = f A g + g A f` at
every point where `f` and `g` are differentiable. -/
theorem _root_.DifferentiableAt.langevinAnti_mul (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    langevinAnti Φ β (fun w ↦ f w * g w) z =
      f z * langevinAnti Φ β g z + g z * langevinAnti Φ β f z := by
  simp only [(hf.fun_mul hg).langevinAnti_eq_fderiv_apply, hf.langevinAnti_eq_fderiv_apply,
    hg.langevinAnti_eq_fderiv_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]

/-- On a function `f (x, ω) = L x ω` that is linear in the velocity,
`A f (x, ω) = β⁻¹ L x (∇Φ x) - DL(x) ω ω` at every point `(x, ω)` such that `L` is differentiable at
`x`. -/
theorem langevinAnti_clm_apply (Φ : E → ℝ) (β : ℝ) {L : E → E →L[ℝ] ℝ}
    (hL : DifferentiableAt ℝ L z.1) :
    langevinAnti Φ β (fun w ↦ L w.1 w.2) z =
      β⁻¹ * L z.1 (∇ Φ z.1) - fderiv ℝ L z.1 z.2 z.2 := by
  have h := (hL.hasFDerivAt.comp z hasFDerivAt_fst).clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  simp only [Function.comp_def] at h
  simp [h.differentiableAt.langevinAnti_eq_fderiv, h.fderiv]

/-- The products `f · A g` and `g · A f` do not change at `z` if `g` is replaced by a function that
agrees with it near `z`, or by any function where `f` vanishes near `z`. -/
private theorem mul_langevinAnti_congr (Φ : E → ℝ) (β : ℝ) {g' : E × E → ℝ}
    (h : g' =ᶠ[𝓝 z] g ∨ f =ᶠ[𝓝 z] 0) :
    f z * langevinAnti Φ β g z = f z * langevinAnti Φ β g' z ∧
      g z * langevinAnti Φ β f z = g' z * langevinAnti Φ β f z := by
  obtain h | h := h
  · rw [langevinAnti_congr Φ β h, h.eq_of_nhds]
    exact ⟨rfl, rfl⟩
  · have h₀ : langevinAnti Φ β f z = 0 :=
      (langevinAnti_congr Φ β h).trans (congrFun (langevinAnti_const Φ β 0) z)
    simp [h₀, h.eq_of_nhds]

/-- `A f` is of class `Cⁿ` for `Φ` and `f` of class `C^{n+1}`. -/
theorem _root_.ContDiff.langevinAnti {n : WithTop ℕ∞} (β : ℝ) (hΦ : ContDiff ℝ (n + 1) Φ)
    (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (langevinAnti Φ β f) := by
  have hΦ' : ContDiff ℝ n (∇ Φ) := hΦ.gradient_right le_rfl
  have hf' : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right le_rfl
  rw [funext fun z ↦ (hf.differentiable (by simp) z).langevinAnti_eq_fderiv_apply (Φ := Φ)
    (β := β)]
  exact hf'.clm_apply (contDiff_snd.neg.prodMk ((hΦ'.comp contDiff_fst).const_smul β⁻¹))

end Defs

section PhaseSpace

variable {ι : Type*} [Fintype ι] {Φ : EuclideanSpace ℝ ι → ℝ} {β : ℝ}
  {f g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}

/-- `L f` is of class `Cⁿ` for `Φ` of class `C^{n+1}` and `f` of class `C^{n+2}`. -/
theorem _root_.ContDiff.langevinOp {n : WithTop ℕ∞} (α β : ℝ) (hΦ : ContDiff ℝ (n + 1) Φ)
    (hf : ContDiff ℝ (n + 2) f) : ContDiff ℝ n (langevinOp Φ α β f) := by
  rw [funext (langevinOp_def Φ α β f)]
  exact (hf.langevinSym α β).sub (hΦ.langevinAnti β (hf.of_le (add_le_add_right (by norm_num) n)))

/-- On the image under `A` of a function of the position, `S` acts as multiplication by `-α`. -/
theorem langevinSym_langevinAnti_comp_fst (Φ : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (g : EuclideanSpace ℝ ι → ℝ) :
    langevinSym α β (langevinAnti Φ β fun z ↦ g z.1) = -α • langevinAnti Φ β fun z ↦ g z.1 := by
  rw [langevinAnti_comp_fst]
  exact langevinSym_clm_apply α β fun x ↦ -fderiv ℝ g x

variable [DecidableEq ι]

/-- `A` maps functions of the position to functions with velocity average zero: `P A P = 0` for the
velocity average `P`. -/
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
  simp_rw [fun z ↦ (hg.differentiable one_ne_zero z).langevinAnti_eq_fderiv_apply (Φ := Φ)
    (β := β)]
  refine (hf.continuous.smul
    (hg.continuous_fderiv one_ne_zero)).aestronglyMeasurable.integrable_clm_apply_langevinMeasure
    (by fun_prop) (.of_forall hK₀) (.of_forall hC) (B := 1 + |β⁻¹| * B) (k := 1)
    (.of_forall fun z hz ↦ ?_)
  have := mul_le_mul_of_nonneg_left (hB z hz) (abs_nonneg β⁻¹)
  rw [pow_one] at this ⊢
  have : 0 ≤ |β⁻¹| * B * (1 + ‖z.2‖) := by positivity
  rw [Prod.norm_mk, norm_neg, norm_smul, Real.norm_eq_abs, max_le_iff]
  constructor <;> linarith [norm_nonneg z.2]

/-- Integration by parts in the velocity along `∇Φ`, for `β ≥ 0` and a differentiable function, if
the two integrands are integrable. -/
private theorem inv_mul_integral_fderiv_apply_zero_mk (hβ : 0 ≤ β) (hd : Differentiable ℝ f)
    (h₂ : Integrable (fun z ↦ fderiv ℝ f z (0, ∇ Φ z.1)) (langevinMeasure Φ β))
    (h₃ : Integrable (fun z ↦ f z * ⟪∇ Φ z.1, z.2⟫_ℝ) (langevinMeasure Φ β)) :
    β⁻¹ * ∫ z, fderiv ℝ f z (0, ∇ Φ z.1) ∂langevinMeasure Φ β =
      ∫ z, f z * ⟪∇ Φ z.1, z.2⟫_ℝ ∂langevinMeasure Φ β := by
  rw [langevinMeasure_def] at h₂ h₃ ⊢
  rw [integral_prod _ h₂, integral_prod _ h₃, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h₂.prod_right_ae, h₃.prod_right_ae] with x hx₂ hx₃
  simp_rw [fun v ↦ (hd (x, v)).fderiv_apply_zero_mk (∇ Φ x)] at hx₂ ⊢
  simpa [mul_comm] using (Probability.integral_inner_sub_smul_multivariateGaussian
    (inv_nonneg.2 hβ) (m := 0) (∇ Φ x) (f := fun v ↦ f (x, v))
    (by fun_prop) (by simpa [mul_comm] using hx₃) hx₂).symm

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
  simp_rw [fun z ↦ (hd z).langevinAnti_eq_fderiv (Φ := Φ) (β := β)]
  rw [integral_sub (h₂.const_mul _) h₁, integral_const_mul,
    inv_mul_integral_fderiv_apply_zero_mk hβ hd h₂ h₃, hx, sub_self]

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

/-- The transport does not contribute to the dissipation: `∫ A f · f dμ_{Φ,β} = 0` for `β ≥ 0`, `Φ`
of class `C¹` and `f` of class `C¹` with compact support. -/
theorem integral_langevinAnti_mul_self (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) : ∫ z, langevinAnti Φ β f z * f z ∂langevinMeasure Φ β = 0 := by
  have h := integral_mul_langevinAnti_of_hasCompactSupport hβ hΦ hf hfc fun _ _ ↦ hf.contDiffAt
  simp_rw [mul_comm (f _)] at h
  linarith

/-- **The invariant measure is infinitesimally invariant** under the Langevin dynamics: for `β ≥ 0`,
`Φ` of class `C¹` and `f` of class `C²` with compact support, `∫ L f dμ_{Φ,β} = 0`. -/
theorem integral_langevinOp_eq_zero (α : ℝ) (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ z, langevinOp Φ α β f z ∂langevinMeasure Φ β = 0 := by
  have hA := (hf.of_le one_le_two).continuous_langevinAnti β (hΦ.continuous_gradient one_ne_zero)
  simp_rw [langevinOp_def]
  rw [integral_sub
    ((hf.continuous_langevinSym α β).integrable_of_hasCompactSupport (hfc.langevinSym α β))
    (hA.integrable_of_hasCompactSupport (hfc.langevinAnti Φ β)),
    integral_langevinSym_eq_zero α hβ Φ hf hfc,
    integral_langevinAnti_eq_zero_of_hasCompactSupport hβ hΦ (hf.of_le one_le_two) hfc, sub_zero]

/-- Only the symmetric part of the Langevin generator dissipates: `∫ L f · f dμ_{Φ,β} =
∫ S f · f dμ_{Φ,β}` for `β ≥ 0`, `Φ` of class `C¹` and `f` of class `C²` with compact support. -/
theorem integral_langevinOp_mul_self (α : ℝ) (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ z, langevinOp Φ α β f z * f z ∂langevinMeasure Φ β =
      ∫ z, langevinSym α β f z * f z ∂langevinMeasure Φ β := by
  have hA := (hf.of_le one_le_two).continuous_langevinAnti β (hΦ.continuous_gradient one_ne_zero)
  simp_rw [langevinOp_def, sub_mul]
  rw [integral_sub (f := fun z ↦ langevinSym α β f z * f z)
    (g := fun z ↦ langevinAnti Φ β f z * f z)
    (((hf.continuous_langevinSym α β).mul hf.continuous).integrable_of_hasCompactSupport
      hfc.mul_left)
    ((hA.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left),
    integral_langevinAnti_mul_self hβ hΦ (hf.of_le one_le_two) hfc, sub_zero]

end PhaseSpace

end TauCeti
