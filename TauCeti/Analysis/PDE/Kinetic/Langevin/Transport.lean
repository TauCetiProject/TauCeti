/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.PDE.FokkerPlanck.Generator.Basic
public import TauCeti.Analysis.PDE.Kinetic.Langevin.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.Kinetic.Langevin.MicroscopicCoercivity
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments
import TauCeti.Probability.OrnsteinUhlenbeck.Isotropic
import TauCeti.Topology.Algebra.Support

/-!
# The transport part of the Langevin dynamics

The Langevin dynamics of a particle with position `x`, velocity `ω`, potential `Φ`, friction `α`
and inverse temperature `β` has the generator `L = S - A` on functions `f (x, ω)` on phase space,
where `S f = (α / β) Δ_ω f - α ω · ∇_ω f` (`TauCeti.langevinSym`) comes from friction and noise and

`A f = -ω · ∇_x f + β⁻¹ ∇Φ(x) · ∇_ω f`

(`TauCeti.langevinAnti`) is the Hamiltonian transport. This file defines `A` and `L` and proves
the identities in `L²(μ_{Φ,β})`, for the invariant measure `μ_{Φ,β} = μ_Φ ⊗ N(0, β⁻¹ I)`, that
the abstract hypocoercivity method of Dolbeault, Mouhot and Schmeiser consumes, with `P` the
projection `f ↦ f_S` onto functions of the position:

* `A` is antisymmetric, `∫ g · A f = -∫ A g · f`, and `∫ A f = 0`; so `∫ L f = 0`, which says
  that `μ_{Φ,β}` is infinitesimally invariant, and `∫ (L f) f = ∫ (S f) f`.
* `PAP = 0`: on a function `g (x)` of the position, `A g = -Dg(x) ω` is linear in the velocity,
  so its velocity average vanishes. Moreover `S (A g) = -α A g`.
* `‖A P f‖² = β⁻¹ ‖∇ f_S‖²`: `∫ (A g)² dμ_{Φ,β} = β⁻¹ ∫ ‖Dg‖² dμ_Φ`.
* `P A² P = β⁻¹ (Δ - ∇Φ · ∇)`: the velocity average of `A (A g)` is `β⁻¹` times the generator
  `TauCeti.gibbsGenerator Φ g` of the Gibbs law of the position.
* `P A S = -α P A` in weak form: `∫ A (S f) · g (x) = -α ∫ A f · g (x)`.

The velocity integrals are Gaussian integrations by parts and the position integrals are
integrations by parts against the Gibbs law; the functions are assumed to have compact support.

## Main definitions

* `TauCeti.langevinAnti Φ β f`: the function `A f`.
* `TauCeti.langevinOp Φ α β f`: the function `L f = S f - A f`.

## Main results

* `TauCeti.integral_langevinAnti_eq_zero`, `TauCeti.integral_mul_langevinAnti`: `∫ A f = 0` and
  the antisymmetry of `A`.
* `TauCeti.integral_langevinOp_eq_zero`, `TauCeti.integral_langevinOp_mul_self`: `∫ L f = 0` and
  `∫ (L f) f = ∫ (S f) f`.
* `TauCeti.velocityAverage_langevinAnti_comp_fst`: `PAP = 0`.
* `TauCeti.integral_langevinAnti_comp_fst_sq`: `‖A g‖² = β⁻¹ ‖Dg‖²`.
* `TauCeti.velocityAverage_langevinAnti_langevinAnti_comp_fst`: `P A² P = β⁻¹ (Δ - ∇Φ · ∇)`.
* `TauCeti.integral_langevinAnti_langevinSym_mul_comp_fst`: `P A S = -α P A`.

## References

* J. Dolbeault, C. Mouhot and C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015), 3807–3828,
  [arXiv:1005.1495](https://arxiv.org/abs/1005.1495).
* M. Grothaus and P. Stilgenbauer, *Hilbert space hypocoercivity for the Langevin dynamics
  revisited*, Methods Funct. Anal. Topology 22 (2016), 152–168,
  [arXiv:1608.07889](https://arxiv.org/abs/1608.07889), §3. The identity `P A S = -α P A` is
  their Proposition 3.11, where it is printed with `+α`.
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace Laplacian TauCeti.Probability
open scoped Gradient RealInnerProductSpace Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The antisymmetric part `A f = -ω · ∇_x f + β⁻¹ ∇Φ(x) · ∇_ω f` of the generator of the Langevin
dynamics with potential `Φ` at inverse temperature `β`, evaluated at the pair `z = (x, ω)`: the
derivative of `f` along the vector field `(x, ω) ↦ (-ω, β⁻¹ ∇Φ(x))`. -/
noncomputable def langevinAnti (Φ : EuclideanSpace ℝ ι → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ f z (-z.2, β⁻¹ • ∇ Φ z.1)

/-- The generator `L f = S f - A f` of the Langevin dynamics with potential `Φ`, friction `α` and
inverse temperature `β`, that is
`L f = ω · ∇_x f - α ω · ∇_ω f - β⁻¹ ∇Φ · ∇_ω f + (α / β) Δ_ω f`. -/
noncomputable def langevinOp (Φ : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  langevinSym α β f z - langevinAnti Φ β f z

variable {Φ : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
  {f g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- The defining formula of the antisymmetric part of the Langevin generator. -/
theorem langevinAnti_def (Φ : EuclideanSpace ℝ ι → ℝ) (β : ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    langevinAnti Φ β f z = fderiv ℝ f z (-z.2, β⁻¹ • ∇ Φ z.1) := (rfl)

/-- The defining formula of the Langevin generator. -/
theorem langevinOp_def (Φ : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    langevinOp Φ α β f z = langevinSym α β f z - langevinAnti Φ β f z := (rfl)

/-- For `f` differentiable at `z = (x, ω)`, `A f z = -Dₓf(x, ω) ω + β⁻¹ D_ω f(x, ω) ∇Φ(x)`, in terms
of the derivatives of the two slices of `f` through `z`. -/
theorem langevinAnti_eq_fderiv_slices (hf : DifferentiableAt ℝ f z) :
    langevinAnti Φ β f z =
      -fderiv ℝ (fun y ↦ f (y, z.2)) z.1 z.2 +
        β⁻¹ * fderiv ℝ (fun w ↦ f (z.1, w)) z.2 (∇ Φ z.1) := by
  rw [langevinAnti_def, fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hf]
  simp

/-- The antisymmetric part of the Langevin generator vanishes on constants. -/
@[simp]
theorem langevinAnti_const (c : ℝ) :
    langevinAnti Φ β (fun _ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ c) = 0 := by
  ext z
  simp [langevinAnti_def]

/-- On a function `g (x)` of the position, `A g (x, ω) = -Dg(x) ω`, which is linear in the
velocity. -/
@[simp]
theorem langevinAnti_comp_fst (g : EuclideanSpace ℝ ι → ℝ) :
    langevinAnti Φ β (fun z ↦ g z.1) = fun z ↦ -fderiv ℝ g z.1 z.2 := by
  ext z
  simp [langevinAnti_def]

/-- The antisymmetric part of the Langevin generator is additive at `z` on functions
differentiable at `z`. -/
theorem langevinAnti_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    langevinAnti Φ β (f + g) z = langevinAnti Φ β f z + langevinAnti Φ β g z := by
  simp [langevinAnti_def, fderiv_add hf hg]

/-- The antisymmetric part of the Langevin generator commutes with multiplication by a constant. -/
@[simp]
theorem langevinAnti_smul (c : ℝ) (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) :
    langevinAnti Φ β (c • f) = c • langevinAnti Φ β f := by
  ext z
  simp [langevinAnti_def, fderiv_const_smul_field]

/-- The Leibniz rule `A (f g) = f A g + A f g` at a point where `f` and `g` are differentiable. -/
theorem langevinAnti_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    langevinAnti Φ β (fun z ↦ f z * g z) z =
      f z * langevinAnti Φ β g z + langevinAnti Φ β f z * g z := by
  simp [langevinAnti_def, fderiv_fun_mul hf hg, mul_comm]

/-- `A f z` depends only on the values of `f` near `z`. -/
theorem langevinAnti_congr (h : f =ᶠ[𝓝 z] g) : langevinAnti Φ β f z = langevinAnti Φ β g z := by
  rw [langevinAnti_def, langevinAnti_def, h.fderiv_eq]

/-- If `f` has compact support, so has `A f`. -/
theorem _root_.HasCompactSupport.langevinAnti (Φ : EuclideanSpace ℝ ι → ℝ) (β : ℝ)
    (hf : HasCompactSupport f) : HasCompactSupport (langevinAnti Φ β f) :=
  (hf.fderiv ℝ).mono fun z hz h ↦ hz (by simp [langevinAnti_def, h])

/-- `A f` is of class `Cⁿ` for `Φ` and `f` of class `Cⁿ⁺¹`. -/
theorem _root_.ContDiff.langevinAnti {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f)
    (hΦ : ContDiff ℝ (n + 1) Φ) : ContDiff ℝ n (langevinAnti Φ β f) :=
  (hf.fderiv_right le_rfl).clm_apply
    (contDiff_snd.neg.prodMk (((hΦ.gradient_right le_rfl).comp contDiff_fst).const_smul β⁻¹))

/-- `A f` is continuous for `Φ` and `f` of class `C¹`. -/
theorem _root_.ContDiff.continuous_langevinAnti (hf : ContDiff ℝ 1 f) (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (langevinAnti Φ β f) :=
  (ContDiff.langevinAnti (n := 0) (by simpa using hf) (by simpa using hΦ)).continuous

/-- The Langevin generator vanishes on constants. -/
@[simp]
theorem langevinOp_const (α c : ℝ) :
    langevinOp Φ α β (fun _ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ c) = 0 := by
  ext z
  simp [langevinOp_def, langevinSym_def]

/-- On a function `g (x)` of the position, `L g (x, ω) = Dg(x) ω`. -/
@[simp]
theorem langevinOp_comp_fst (α : ℝ) (g : EuclideanSpace ℝ ι → ℝ) :
    langevinOp Φ α β (fun z ↦ g z.1) = fun z ↦ fderiv ℝ g z.1 z.2 := by
  ext z
  simp [langevinOp_def]

/-- The Langevin generator is additive at `z` on functions of class `C²` at `z`. -/
theorem langevinOp_add (α : ℝ) (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    langevinOp Φ α β (f + g) z = langevinOp Φ α β f z + langevinOp Φ α β g z := by
  have hslice {h : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hh : ContDiffAt ℝ 2 h z) :
      ContDiffAt ℝ 2 (fun w ↦ h (z.1, w)) z.2 :=
    hh.comp z.2 (contDiff_prodMk_right z.1).contDiffAt
  rw [langevinOp_def, langevinSym_add α β (hslice hf) (hslice hg),
    langevinAnti_add (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero),
    langevinOp_def, langevinOp_def]
  ring

/-- The Langevin generator commutes with multiplication by a constant. -/
@[simp]
theorem langevinOp_smul (α c : ℝ) (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) :
    langevinOp Φ α β (c • f) = c • langevinOp Φ α β f := by
  ext z
  simp [langevinOp_def, mul_sub]

/-- `L f z` depends only on the values of `f` near `z`. -/
theorem langevinOp_congr (α : ℝ) (h : f =ᶠ[𝓝 z] g) :
    langevinOp Φ α β f z = langevinOp Φ α β g z := by
  rw [langevinOp_def, langevinOp_def, langevinSym_congr α β h, langevinAnti_congr h]

/-- If `f` has compact support, so has `L f`. -/
theorem _root_.HasCompactSupport.langevinOp (Φ : EuclideanSpace ℝ ι → ℝ) (α β : ℝ)
    (hf : HasCompactSupport f) : HasCompactSupport (langevinOp Φ α β f) :=
  (hf.langevinSym α β).sub (hf.langevinAnti Φ β)

/-- `L f` is of class `Cⁿ` for `f` of class `Cⁿ⁺²` and `Φ` of class `Cⁿ⁺¹`. -/
theorem _root_.ContDiff.langevinOp (α : ℝ) {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 2) f)
    (hΦ : ContDiff ℝ (n + 1) Φ) : ContDiff ℝ n (langevinOp Φ α β f) :=
  (hf.langevinSym α β).sub ((hf.of_le (add_le_add_right (by norm_num) n)).langevinAnti hΦ)

/-- `L f` is continuous for `f` of class `C²` and `Φ` of class `C¹`. -/
theorem _root_.ContDiff.continuous_langevinOp (α : ℝ) (hf : ContDiff ℝ 2 f)
    (hΦ : ContDiff ℝ 1 Φ) : Continuous (langevinOp Φ α β f) :=
  (ContDiff.langevinOp α (n := 0) (by simpa using hf) (by simpa using hΦ)).continuous

/-! ### The macroscopic identities -/

/-- On the image under `A` of a function of the position, `S` acts as multiplication by `-α`. -/
theorem langevinSym_langevinAnti_comp_fst (α : ℝ) (g : EuclideanSpace ℝ ι → ℝ) :
    langevinSym α β (langevinAnti Φ β fun z ↦ g z.1) = -α • langevinAnti Φ β fun z ↦ g z.1 := by
  ext z
  simpa using congrFun (langevinSym_clm_apply (ι := ι) α β fun x ↦ -fderiv ℝ g x) z

/-- `A² P`: for a function `g` of the position whose derivative is differentiable at `x`,
`A (A g) (x, ω) = D²g(x) ω ω - β⁻¹ Dg(x) ∇Φ(x)`. -/
theorem langevinAnti_langevinAnti_comp_fst {g : EuclideanSpace ℝ ι → ℝ}
    (hg : DifferentiableAt ℝ (fderiv ℝ g) z.1) :
    langevinAnti Φ β (langevinAnti Φ β fun z ↦ g z.1) z =
      fderiv ℝ (fderiv ℝ g) z.1 z.2 z.2 - β⁻¹ * fderiv ℝ g z.1 (∇ Φ z.1) := by
  have hL : HasFDerivAt (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ fderiv ℝ g z.1)
      ((fderiv ℝ (fderiv ℝ g) z.1).comp (ContinuousLinearMap.fst ℝ _ _)) z :=
    hg.hasFDerivAt.comp z hasFDerivAt_fst
  rw [langevinAnti_comp_fst, langevinAnti_def, fderiv_fun_neg,
    (hL.clm_apply hasFDerivAt_snd).fderiv]
  simp only [neg_add_rev, add_apply, neg_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_neg, neg_neg,
    ContinuousLinearMap.coe_snd', map_smul, smul_eq_mul]
  ring

section Integral

variable [DecidableEq ι]

/-- `PAP = 0`: on a function of the position, `A` gives a function whose velocity average is
zero. -/
theorem velocityAverage_langevinAnti_comp_fst (g : EuclideanSpace ℝ ι → ℝ) :
    velocityAverage β (langevinAnti Φ β fun z ↦ g z.1) = 0 := by
  simpa using velocityAverage_clm_apply (ι := ι) β fun x ↦ -fderiv ℝ g x

/-- **`P A² P = β⁻¹ (Δ - ∇Φ · ∇)`.** For `β ≥ 0` and a function `g` of the position whose derivative
is differentiable at `x`, the velocity average of `A (A g)` at `x` is `β⁻¹` times the generator
`Δ g - ⟪∇ Φ, ∇ g⟫` of the Gibbs law of `Φ`. -/
theorem velocityAverage_langevinAnti_langevinAnti_comp_fst (hβ : 0 ≤ β)
    {g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hg : DifferentiableAt ℝ (fderiv ℝ g) x) :
    velocityAverage β (langevinAnti Φ β (langevinAnti Φ β fun z ↦ g z.1)) x =
      β⁻¹ * gibbsGenerator Φ g x := by
  set B := fderiv ℝ (fderiv ℝ g) x
  have hsq : Integrable (fun ω ↦ ‖ω‖ ^ 2) (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) :=
    IsGaussian.memLp_two_id.integrable_norm_pow two_ne_zero
  have hB : Integrable (fun ω ↦ B ω ω) (multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) :=
    (hsq.const_mul ‖B‖).mono' (by fun_prop) (.of_forall fun ω ↦ by
      simpa [sq, mul_assoc] using B.le_opNorm₂ ω ω)
  have hΔ : Δ g x = ∑ i, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    simp [laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun ι ℝ),
      iteratedFDeriv_two_apply, B]
  have hmean : ∫ ω, B ω ω ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)) =
      β⁻¹ * ∑ i, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    -- `B ω ω = ⟪ω, Θ ω⟫` for the matrix `Θ` of `B`, and its mean is `tr(Θ β⁻¹ I)`.
    have hΘ (y : EuclideanSpace ℝ ι) : B y y = ⟪y - 0, (Matrix.of fun i j ↦
        B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)).toEuclideanLin (y - 0)⟫ := by
      conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr y]
      simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]
    rw [integral_congr_ae (.of_forall hΘ), integral_inner_toEuclideanLin_sub_multivariateGaussian 0
      (.smul .one (inv_nonneg.2 hβ)), Matrix.trace, Finset.mul_sum]
    simp
  simp_rw [velocityAverage_def, langevinAnti_langevinAnti_comp_fst (z := (x, _)) hg]
  rw [integral_sub hB (integrable_const _), hmean, integral_const, gibbsGenerator_apply, hΔ,
    ← inner_gradient_left, real_inner_comm]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **The invariant measure is infinitesimally invariant under the transport.** For `β ≥ 0`, `Φ` of
class `C¹` and `f` of class `C¹` with compact support, `∫ A f dμ_{Φ,β} = 0`. -/
theorem integral_langevinAnti_eq_zero (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) : ∫ z, langevinAnti Φ β f z ∂langevinMeasure Φ β = 0 := by
  -- Split `A f` into the position part `-T₁` and the velocity part `β⁻¹ T₂`. Integration by parts
  -- against the Gibbs law and against the Gaussian law turns both `∫ T₁` and `β⁻¹ ∫ T₂` into
  -- `∫ DΦ(x) ω f(x, ω)`.
  have hDf := hf.continuous_fderiv one_ne_zero
  have hsupp (V : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : HasCompactSupport fun z ↦ fderiv ℝ f z (V z) :=
    (hfc.fderiv ℝ).mono fun z hz h ↦ hz (by simp [h])
  set T₁ := fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ fderiv ℝ f z (z.2, 0)
  set T₂ := fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ fderiv ℝ f z (0, ∇ Φ z.1)
  set G := fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ fderiv ℝ Φ z.1 z.2 * f z
  have h₁ : Integrable T₁ (langevinMeasure Φ β) :=
    (hDf.clm_apply (continuous_snd.prodMk continuous_const)).integrable_of_hasCompactSupport
      (hsupp _)
  have h₂ : Integrable T₂ (langevinMeasure Φ β) :=
    (hDf.clm_apply (continuous_const.prodMk ((hΦ.continuous_gradient one_ne_zero).comp
      continuous_fst))).integrable_of_hasCompactSupport (hsupp _)
  have hG : Integrable G (langevinMeasure Φ β) :=
    ((((hΦ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd).mul
      hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have hA : langevinAnti Φ β f = fun z ↦ -T₁ z + β⁻¹ * T₂ z := by
    ext z
    rw [langevinAnti_def, show (-z.2, β⁻¹ • ∇ Φ z.1) = -(z.2, 0) + β⁻¹ • (0, ∇ Φ z.1) by simp,
      map_add, map_neg, map_smul, smul_eq_mul]
  have hT₁ : ∫ z, T₁ z ∂langevinMeasure Φ β = ∫ z, G z ∂langevinMeasure Φ β := by
    rw [langevinMeasure_def] at h₁ hG ⊢
    rw [integral_prod_symm _ h₁, integral_prod_symm _ hG]
    congr 1 with ω
    simp_rw [T₁, fun x ↦ (hf.differentiable one_ne_zero (x, ω)).fderiv_apply_mk_zero ω]
    exact integral_fderiv_apply_gibbsMeasure hΦ (hf.comp (contDiff_prodMk_left ω))
      (hfc.comp_prodMk_left ω) ω
  have hT₂ : β⁻¹ * ∫ z, T₂ z ∂langevinMeasure Φ β = ∫ z, G z ∂langevinMeasure Φ β := by
    rw [langevinMeasure_def] at h₂ hG ⊢
    rw [integral_prod _ h₂, integral_prod _ hG, ← integral_const_mul]
    congr 1 with x
    simp_rw [T₂, fun ω ↦ (hf.differentiable one_ne_zero (x, ω)).fderiv_apply_zero_mk (∇ Φ x)]
    rw [← integral_inner_sub_mul_eq_mul_integral_fderiv_multivariateGaussian_of_hasCompactSupport
      (inv_nonneg.2 hβ) 0 (f := fun w ↦ f (x, w)) (hf.comp (contDiff_prodMk_right x))
      (hfc.comp_prodMk_right x) (∇ Φ x)]
    simp [G, inner_gradient_left]
  simp only [hA]
  rw [integral_add (f := fun z ↦ -T₁ z) h₁.neg (h₂.const_mul _), integral_neg, integral_const_mul,
    hT₁, hT₂, neg_add_cancel]

/-- **The transport is antisymmetric** in `L²(μ_{Φ,β})`: for `β ≥ 0`, `Φ`, `g` and `f` of class `C¹`
and `f` with compact support, `∫ g · A f dμ_{Φ,β} = -∫ A g · f dμ_{Φ,β}`. -/
theorem integral_mul_langevinAnti (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ) (hg : ContDiff ℝ 1 g)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ z, g z * langevinAnti Φ β f z ∂langevinMeasure Φ β =
      -∫ z, langevinAnti Φ β g z * f z ∂langevinMeasure Φ β := by
  have h := integral_langevinAnti_eq_zero hβ hΦ (hg.mul hf) hfc.mul_left
  simp_rw [langevinAnti_mul (hg.differentiable one_ne_zero _) (hf.differentiable one_ne_zero _)]
    at h
  rw [integral_add (f := fun z ↦ g z * langevinAnti Φ β f z)
    (g := fun z ↦ langevinAnti Φ β g z * f z)
    ((hg.continuous.mul (hf.continuous_langevinAnti hΦ)).integrable_of_hasCompactSupport
      (hfc.langevinAnti Φ β).mul_left)
    (((hg.continuous_langevinAnti hΦ).mul hf.continuous).integrable_of_hasCompactSupport
      hfc.mul_left)] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The transport does not contribute to the dissipation: `∫ A f · f dμ_{Φ,β} = 0` for `β ≥ 0`, `Φ`
of class `C¹` and `f` of class `C¹` with compact support. -/
theorem integral_langevinAnti_mul_self (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) : ∫ z, langevinAnti Φ β f z * f z ∂langevinMeasure Φ β = 0 := by
  have h := integral_mul_langevinAnti hβ hΦ hf hf hfc
  simp_rw [mul_comm (f _)] at h
  linarith

/-- **The invariant measure is infinitesimally invariant** under the Langevin dynamics: for `β ≥ 0`,
`Φ` of class `C¹` and `f` of class `C²` with compact support, `∫ L f dμ_{Φ,β} = 0`. -/
theorem integral_langevinOp_eq_zero (α : ℝ) (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ z, langevinOp Φ α β f z ∂langevinMeasure Φ β = 0 := by
  simp_rw [langevinOp_def]
  rw [integral_sub (f := langevinSym α β f)
    ((hf.continuous_langevinSym α β).integrable_of_hasCompactSupport
      (hfc.langevinSym α β))
    (((hf.of_le one_le_two).continuous_langevinAnti hΦ).integrable_of_hasCompactSupport
      (hfc.langevinAnti Φ β)),
    integral_langevinSym_eq_zero α hβ Φ hf hfc,
    integral_langevinAnti_eq_zero hβ hΦ (hf.of_le one_le_two) hfc, sub_zero]

/-- Only the symmetric part of the Langevin generator dissipates: `∫ L f · f dμ_{Φ,β} =
∫ S f · f dμ_{Φ,β}` for `β ≥ 0`, `Φ` of class `C¹` and `f` of class `C²` with compact support. -/
theorem integral_langevinOp_mul_self (α : ℝ) (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ z, langevinOp Φ α β f z * f z ∂langevinMeasure Φ β =
      ∫ z, langevinSym α β f z * f z ∂langevinMeasure Φ β := by
  simp_rw [langevinOp_def, sub_mul]
  rw [integral_sub (f := fun z ↦ langevinSym α β f z * f z)
    (g := fun z ↦ langevinAnti Φ β f z * f z)
    (((hf.continuous_langevinSym α β).mul hf.continuous).integrable_of_hasCompactSupport
      hfc.mul_left)
    ((((hf.of_le one_le_two).continuous_langevinAnti hΦ).mul
      hf.continuous).integrable_of_hasCompactSupport hfc.mul_left),
    integral_langevinAnti_mul_self hβ hΦ (hf.of_le one_le_two) hfc, sub_zero]

/-- **`‖A P f‖² = β⁻¹ ‖∇ f_S‖²`.** For `β ≥ 0` and a function `g` of the position,
`∫ (A g)² dμ_{Φ,β} = β⁻¹ ∫ ‖Dg‖² dμ_Φ`. When `‖Dg‖²` is not `μ_Φ`-integrable, both integrals are
zero by convention. -/
theorem integral_langevinAnti_comp_fst_sq (hβ : 0 ≤ β) (Φ : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ z, langevinAnti Φ β (fun z ↦ g z.1) z ^ 2 ∂langevinMeasure Φ β =
      β⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂gibbsMeasure Φ := by
  set N := multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))
  have hsq : Integrable (fun ω ↦ ‖ω‖ ^ 2) N :=
    IsGaussian.memLp_two_id.integrable_norm_pow two_ne_zero
  -- In the velocity, `∫ (Dg(x) ω)² dN(0, β⁻¹ I) = β⁻¹ ‖Dg(x)‖²`.
  have hfibint (x : EuclideanSpace ℝ ι) : Integrable (fun ω ↦ fderiv ℝ g x ω ^ 2) N :=
    (hsq.const_mul (‖fderiv ℝ g x‖ ^ 2)).mono' (by fun_prop) (.of_forall fun ω ↦ by
      rw [norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ g x).le_opNorm ω) 2)
  have hfib (x : EuclideanSpace ℝ ι) :
      ∫ ω, fderiv ℝ g x ω ^ 2 ∂N = β⁻¹ * ‖fderiv ℝ g x‖ ^ 2 := by
    -- This is the variance `⟪a, β⁻¹ a⟫` of `⟪a, ω⟫` for `a = ∇ g(x)`.
    have h := covarianceBilin_apply (μ := multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)))
      IsGaussian.memLp_two_id (∇ g x) (∇ g x)
    simp only [id, integral_id_multivariateGaussian, sub_zero, ← sq, inner_gradient_left,
      covarianceBilin_multivariateGaussian (.smul .one (inv_nonneg.2 hβ))] at h
    rw [← h, ← norm_gradient_eq_norm_fderiv, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp [Matrix.smul_mulVec, dotProduct, sq, mul_left_comm]
  simp only [langevinAnti_comp_fst, neg_sq, langevinMeasure_def]
  by_cases hF : Integrable
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ fderiv ℝ g z.1 z.2 ^ 2)
      ((gibbsMeasure Φ).prod N)
  · rw [integral_prod _ hF]
    simp_rw [hfib]
    exact integral_const_mul _ _
  · rw [integral_undef hF]
    rw [integral_undef, mul_zero]
    -- If `‖Dg‖²` were integrable, so would be `(Dg(x) ω)²`, by Fubini's theorem.
    intro hint
    have hm : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ fderiv ℝ g z.1 z.2 :=
      Continuous.measurable2 (c := fun (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) w ↦ L w)
        isBoundedBilinearMap_apply.continuous ((measurable_fderiv ℝ g).comp measurable_fst)
        measurable_snd
    refine hF ((integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).2
      ⟨.of_forall hfibint, (hint.const_mul β⁻¹).congr (.of_forall fun x ↦ ?_)⟩)
    simp only [norm_pow, Real.norm_eq_abs, sq_abs, hfib]

/-- **`P A S = -α P A`**, in weak form: for `β ≥ 0`, `Φ` of class `C¹`, `f` of class `C³` with
compact support and a function `g` of class `C¹` of the position,
`∫ A (S f) · g(x) dμ_{Φ,β} = -α ∫ A f · g(x) dμ_{Φ,β}`. -/
theorem integral_langevinAnti_langevinSym_mul_comp_fst (α : ℝ) (hβ : 0 ≤ β)
    (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 3 f) (hfc : HasCompactSupport f)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ z, langevinAnti Φ β (langevinSym α β f) z * g z.1 ∂langevinMeasure Φ β =
      -α * ∫ z, langevinAnti Φ β f z * g z.1 ∂langevinMeasure Φ β := by
  have hS : ContDiff ℝ 1 (langevinSym α β f) := ContDiff.langevinSym α β (n := 1) hf
  -- Move `A` onto `g (x)` by antisymmetry on both sides; then `A g = -Dg(x) ω`.
  have h₁ := integral_mul_langevinAnti hβ hΦ (hg.comp contDiff_fst) hS (hfc.langevinSym α β)
  have h₂ := integral_mul_langevinAnti hβ hΦ (hg.comp contDiff_fst) (hf.of_le (by norm_num)) hfc
  simp only [Function.comp_def, langevinAnti_comp_fst, neg_mul, integral_neg, neg_neg] at h₁ h₂
  simp_rw [mul_comm (langevinAnti Φ β _ _) (g _)]
  rw [h₁, h₂]
  -- It remains to integrate the identity in the velocity at each fixed position.
  have hDg : Continuous fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ fderiv ℝ g z.1 z.2 :=
    ((hg.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  have hI₁ : Integrable (fun z ↦ fderiv ℝ g z.1 z.2 * langevinSym α β f z)
      (langevinMeasure Φ β) :=
    (hDg.mul hS.continuous).integrable_of_hasCompactSupport (hfc.langevinSym α β).mul_left
  have hI₂ : Integrable (fun z ↦ fderiv ℝ g z.1 z.2 * f z) (langevinMeasure Φ β) :=
    (hDg.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  rw [langevinMeasure_def] at hI₁ hI₂ ⊢
  rw [integral_prod _ hI₁, integral_prod _ hI₂, ← integral_const_mul]
  congr 1 with x
  simp_rw [langevinSym_def, ← inner_gradient_left (f := g)]
  -- In the velocity, linear functions are eigenfunctions of the Ornstein–Uhlenbeck generator.
  have h := integral_inner_mul_laplacian_sub_fderiv_multivariateGaussian (inv_nonneg.2 hβ) (∇ g x)
    (f := fun w ↦ f (x, w)) ((hf.of_le (by norm_num)).comp (contDiff_prodMk_right x))
    (hfc.comp_prodMk_right x)
  rw [neg_mul, ← mul_neg, ← h, ← integral_const_mul]
  congr 1 with ω
  ring

end Integral

end TauCeti
