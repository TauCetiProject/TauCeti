/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.PDE.Kinetic.Langevin.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.PDE.FokkerPlanck.Generator.Basic
import TauCeti.Probability.OrnsteinUhlenbeck.Isotropic

/-!
# The transport part of the Langevin dynamics

The generator of the Langevin dynamics with potential `Φ`, friction `α` and inverse temperature `β`
is `L = S - A`, where `S` (`TauCeti.langevinSym`) acts on the velocity alone and

`A f = β⁻¹ ∇Φ · ∇_ω f - ω · ∇_x f`

is the derivative of `f` along a vector field on phase space, up to sign the Hamiltonian vector
field of the energy. This file defines `A`, and proves that it is antisymmetric in `L²(μ_{Φ,β})`,
where `μ_{Φ,β}` is the invariant measure `TauCeti.langevinMeasure Φ β`.

The operator `A` exchanges position and velocity: it maps a function of the position to a function
that is linear in the velocity, which has compact support in the position only. Antisymmetry is
therefore proved for functions of class `C¹` whose derivative grows polynomially in the velocity,
one of which vanishes for positions outside a compact set.

## Main definitions

* `TauCeti.langevinAnti Φ β f`: the function `A f`.

## Main results

* `TauCeti.langevinAnti_mul`: `A` is a derivation.
* `TauCeti.langevinAnti_comp_fst`, `TauCeti.langevinAnti_clm_apply`: `A` on functions of the
  position and on functions that are linear in the velocity.
* `TauCeti.integral_langevinAnti_eq_zero`,
  `TauCeti.integral_langevinAnti_eq_zero_of_hasCompactSupport`: `∫ A f dμ_{Φ,β} = 0`, so the
  measure `μ_{Φ,β}` is infinitesimally invariant under the transport.
* `TauCeti.integral_mul_langevinAnti`,
  `TauCeti.integral_mul_langevinAnti_of_hasCompactSupport`: `A` is antisymmetric.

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

/-- The transport part `A f = β⁻¹ ∇Φ · ∇_ω f - ω · ∇_x f` of the generator of the Langevin dynamics
with potential `Φ` at inverse temperature `β`, evaluated at `z = (x, ω)`. It is the antisymmetric
part of the generator, which is `S - A` with `S = TauCeti.langevinSym α β`. -/
noncomputable def langevinAnti (Φ : E → ℝ) (β : ℝ) (f : E × E → ℝ) (z : E × E) : ℝ :=
  β⁻¹ * fderiv ℝ f z (0, ∇ Φ z.1) - fderiv ℝ f z (z.2, 0)

/-- The defining formula of the transport part of the Langevin generator. -/
theorem langevinAnti_def (Φ : E → ℝ) (β : ℝ) (f : E × E → ℝ) (z : E × E) :
    langevinAnti Φ β f z = β⁻¹ * fderiv ℝ f z (0, ∇ Φ z.1) - fderiv ℝ f z (z.2, 0) := (rfl)

/-- `A f` is the derivative of `f` along the vector field `(x, ω) ↦ (-ω, β⁻¹ ∇Φ(x))`. -/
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

/-- The transport part of the Langevin generator is additive on differentiable functions. -/
theorem langevinAnti_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    langevinAnti Φ β (f + g) z = langevinAnti Φ β f z + langevinAnti Φ β g z := by
  simp only [langevinAnti_eq_fderiv_apply, fderiv_add hf hg, add_apply]

/-- The transport part of the Langevin generator commutes with multiplication by a constant. -/
@[simp]
theorem langevinAnti_smul (Φ : E → ℝ) (β c : ℝ) (f : E × E → ℝ) :
    langevinAnti Φ β (c • f) = c • langevinAnti Φ β f := by
  ext z
  simp only [langevinAnti_eq_fderiv_apply, fderiv_const_smul_field, smul_apply, Pi.smul_apply]

/-- **The transport part of the Langevin generator is a derivation**: `A (f g) = f A g + g A f`. -/
theorem langevinAnti_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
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
`A f (x, ω) = β⁻¹ L x (∇Φ x) - DL(x) ω ω`. -/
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
/-- A function of class `C¹` on phase space whose derivative has polynomial growth in the velocity
has polynomial growth in the velocity itself, uniformly for positions in a compact set. -/
private theorem exists_norm_le_of_norm_fderiv_le (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) {C : ℝ} {m : ℕ}
    (hC : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z.2‖) ^ m) :
    ∃ D : ℝ, ∀ z, z.1 ∈ K → ‖f z‖ ≤ D * (1 + ‖z.2‖) ^ (m + 1) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun x ↦ f (x, 0))
    (hf.continuous.comp (.prodMk_left 0)).continuousOn
  have hd := hf.differentiable one_ne_zero
  refine ⟨M + C, fun z hz ↦ ?_⟩
  refine (Differentiable.norm_le_mul_one_add_norm_pow_succ (f := fun v ↦ f (z.1, v))
    (hd.comp ((differentiable_const _).prodMk differentiable_id)) (C := C) (m := m)
    (fun v ↦ ?_) z.2).trans (by gcongr; exact hM _ hz)
  rw [fderiv_slice_right (hd _)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_inr_le_one ℝ _ _)).trans (hC (z.1, v)))

/-- The pairing of a field `F` of continuous linear functionals of polynomial growth in the velocity
with a vector field `X` of linear growth in the velocity is integrable against the invariant measure
if `F` vanishes for positions outside a set `K` and the growth is uniform for positions in `K`. -/
private theorem integrable_clm_apply_langevinMeasure {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → V →L[ℝ] ℝ}
    {X : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → V} (hF : Continuous F) (hX : Continuous X)
    {K : Set (EuclideanSpace ℝ ι)} (hFK : ∀ z, z.1 ∉ K → F z = 0) {C B : ℝ} {m : ℕ}
    (hFC : ∀ z, z.1 ∈ K → ‖F z‖ ≤ C * (1 + ‖z.2‖) ^ m)
    (hXB : ∀ z, z.1 ∈ K → ‖X z‖ ≤ B * (1 + ‖z.2‖)) :
    Integrable (fun z ↦ F z (X z)) (langevinMeasure Φ β) := by
  refine integrable_langevinMeasure_of_norm_le (hF.clm_apply hX).aestronglyMeasurable
    (C := |C * B|) (m := m + 1) (.of_forall fun z ↦ ?_)
  by_cases hz : z.1 ∈ K
  · calc ‖F z (X z)‖ ≤ ‖F z‖ * ‖X z‖ := (F z).le_opNorm _
      _ ≤ C * (1 + ‖z.2‖) ^ m * (B * (1 + ‖z.2‖)) :=
          mul_le_mul (hFC z hz) (hXB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hFC z hz))
      _ = C * B * (1 + ‖z.2‖) ^ (m + 1) := by ring
      _ ≤ |C * B| * (1 + ‖z.2‖) ^ (m + 1) := by gcongr; exact le_abs_self _
  · rw [hFK z hz, zero_apply, norm_zero]
    positivity

omit [DecidableEq ι] in
/-- The gradient of a potential of class `C¹` is bounded on a compact set. -/
private theorem exists_norm_gradient_le (hΦ : ContDiff ℝ 1 Φ) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, z.1 ∈ K → ‖∇ Φ z.1‖ ≤ B * (1 + ‖z.2‖) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hΦ.continuous_gradient one_ne_zero).continuousOn
  refine ⟨|B|, abs_nonneg B, fun z hz ↦ ((hB _ hz).trans (le_abs_self B)).trans ?_⟩
  exact le_mul_of_one_le_right (abs_nonneg B) (by simp)

/-- The derivative of a function on a product that vanishes for first components outside a compact
set vanishes there too. -/
private theorem fderiv_eq_zero_of_forall_notMem {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × Y → ℝ} {K : Set X}
    (hK : IsCompact K) (hfK : ∀ z, z.1 ∉ K → f z = 0) (z : X × Y) (hz : z.1 ∉ K) :
    fderiv ℝ f z = 0 := by
  have hsupp : tsupport f ⊆ Prod.fst ⁻¹' K := closure_minimal
    (fun z hz ↦ of_not_not fun h ↦ hz (hfK z h)) (hK.isClosed.preimage continuous_fst)
  exact fderiv_of_notMem_tsupport ℝ fun h ↦ hz (hsupp h)

/-- The function `f · A g` is integrable against the invariant measure if `f Dg` vanishes for
positions outside a compact set `K` and has polynomial growth in the velocity, uniformly for
positions in `K`. -/
private theorem integrable_mul_langevinAnti (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (hK₀ : ∀ z, z.1 ∉ K → f z • fderiv ℝ g z = 0) {C : ℝ} {m : ℕ}
    (hC : ∀ z, z.1 ∈ K → ‖f z • fderiv ℝ g z‖ ≤ C * (1 + ‖z.2‖) ^ m) :
    Integrable (fun z ↦ f z * langevinAnti Φ β g z) (langevinMeasure Φ β) := by
  have hΦ' : Continuous (∇ Φ) := hΦ.continuous_gradient one_ne_zero
  obtain ⟨B, hB₀, hB⟩ := exists_norm_gradient_le hΦ hK
  simp_rw [langevinAnti_eq_fderiv_apply]
  refine integrable_clm_apply_langevinMeasure (F := fun z ↦ f z • fderiv ℝ g z)
    (hf.continuous.smul (hg.continuous_fderiv one_ne_zero)) (by fun_prop) hK₀ hC
    (B := 1 + |β⁻¹| * B) fun z hz ↦ ?_
  have := mul_le_mul_of_nonneg_left (hB z hz) (abs_nonneg β⁻¹)
  have : 0 ≤ |β⁻¹| * B * (1 + ‖z.2‖) := by positivity
  rw [Prod.norm_mk, norm_neg, norm_smul, Real.norm_eq_abs, max_le_iff]
  constructor <;> linarith [norm_nonneg z.2]

/-- **The transport part of the Langevin generator has integral zero**: `∫ A f dμ_{Φ,β} = 0` for `f`
of class `C¹` that vanishes for positions outside a compact set and whose derivative grows at most
polynomially in the velocity. -/
theorem integral_langevinAnti_eq_zero (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hfK : ∀ z, z.1 ∉ K → f z = 0) {C : ℝ} {m : ℕ}
    (hC : ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z.2‖) ^ m) :
    ∫ z, langevinAnti Φ β f z ∂langevinMeasure Φ β = 0 := by
  have hd := hf.differentiable one_ne_zero
  have hf' := hf.continuous_fderiv one_ne_zero
  have hf₀ := hf.continuous
  have hΦ' : Continuous (∇ Φ) := hΦ.continuous_gradient one_ne_zero
  obtain ⟨D, hD⟩ := exists_norm_le_of_norm_fderiv_le hf hK hC
  obtain ⟨B, -, hB⟩ := exists_norm_gradient_le hΦ hK
  have hf'K := fderiv_eq_zero_of_forall_notMem hK hfK
  -- The three functions in the two integrations by parts are integrable.
  have h₁ : Integrable (fun z ↦ fderiv ℝ f z (z.2, 0)) (langevinMeasure Φ β) :=
    integrable_clm_apply_langevinMeasure hf' (by fun_prop) hf'K (fun z _ ↦ hC z) (B := 1) (by simp)
  have h₂ : Integrable (fun z ↦ fderiv ℝ f z (0, ∇ Φ z.1)) (langevinMeasure Φ β) :=
    integrable_clm_apply_langevinMeasure hf' (by fun_prop) hf'K (fun z _ ↦ hC z)
      fun z hz ↦ by simpa using hB z hz
  have h₃ : Integrable (fun z ↦ f z * ⟪∇ Φ z.1, z.2⟫_ℝ) (langevinMeasure Φ β) := by
    refine (integrable_clm_apply_langevinMeasure (F := fun z ↦ f z • innerSL ℝ z.2)
      (X := fun z ↦ ∇ Φ z.1) (by fun_prop) (by fun_prop) (K := K) (fun z hz ↦ by simp [hfK z hz])
      (C := D) (m := m + 2) (fun z hz ↦ ?_) hB).congr (.of_forall fun z ↦ by simp)
    rw [norm_smul, innerSL_apply_norm, pow_succ, ← mul_assoc]
    exact mul_le_mul (hD z hz) (by linarith) (norm_nonneg _) ((norm_nonneg _).trans (hD z hz))
  have hx : ∫ z, fderiv ℝ f z (z.2, 0) ∂langevinMeasure Φ β =
      ∫ z, f z * ⟪∇ Φ z.1, z.2⟫_ℝ ∂langevinMeasure Φ β := by
    rw [langevinMeasure_def] at h₁ h₃ ⊢
    rw [integral_prod_symm _ h₁, integral_prod_symm _ h₃]
    congr 1 with v
    simp_rw [fun x ↦ (hd (x, v)).fderiv_apply_mk_zero v]
    exact integral_fderiv_apply_gibbsMeasure hΦ (hf.comp (contDiff_prodMk_left v))
      (.intro hK fun x hx ↦ hfK (x, v) hx) v
  have hv : β⁻¹ * ∫ z, fderiv ℝ f z (0, ∇ Φ z.1) ∂langevinMeasure Φ β =
      ∫ z, f z * ⟪∇ Φ z.1, z.2⟫_ℝ ∂langevinMeasure Φ β := by
    rw [langevinMeasure_def] at h₂ h₃ ⊢
    rw [integral_prod _ h₂, integral_prod _ h₃, ← integral_const_mul]
    congr 1 with x
    simp_rw [fun v ↦ (hd (x, v)).fderiv_apply_zero_mk (∇ Φ x)]
    refine .symm <| Probability.integral_mul_inner_multivariateGaussian (inv_nonneg.2 hβ)
      (f := fun v ↦ f (x, v))
      ((hf.comp (contDiff_prodMk_right x)).differentiable one_ne_zero) (C := C) (m := m)
      (fun v ↦ ?_) _
    rw [fderiv_slice_right (hd _)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ _ _)).trans (hC (x, v)))
  simp_rw [langevinAnti_def]
  rw [integral_sub (h₂.const_mul _) h₁, integral_const_mul, hv, hx, sub_self]

/-- **The transport part of the Langevin generator has integral zero**: `∫ A f dμ_{Φ,β} = 0` for `f`
of class `C¹` with compact support on phase space. -/
theorem integral_langevinAnti_eq_zero_of_hasCompactSupport (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ z, langevinAnti Φ β f z ∂langevinMeasure Φ β = 0 := by
  obtain ⟨C, hC⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  exact integral_langevinAnti_eq_zero hβ hΦ hf (hfc.isCompact.image continuous_fst)
    (fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hz' ↦ hz ⟨z, hz', rfl⟩) (C := C) (m := 0)
    (by simpa using hC)

/-- **The transport part of the Langevin generator is antisymmetric** in `L²(μ_{Φ,β})`:
`∫ f · A g dμ_{Φ,β} = -∫ g · A f dμ_{Φ,β}` for `f` and `g` of class `C¹` whose derivatives grow at
most polynomially in the velocity, if `f` vanishes for positions outside a compact set. -/
theorem integral_mul_langevinAnti (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hfK : ∀ z, z.1 ∉ K → f z = 0)
    {C₁ : ℝ} {m₁ : ℕ} (hfC : ∀ z, ‖fderiv ℝ f z‖ ≤ C₁ * (1 + ‖z.2‖) ^ m₁) (hg : ContDiff ℝ 1 g)
    {C₂ : ℝ} {m₂ : ℕ} (hgC : ∀ z, ‖fderiv ℝ g z‖ ≤ C₂ * (1 + ‖z.2‖) ^ m₂) :
    ∫ z, f z * langevinAnti Φ β g z ∂langevinMeasure Φ β =
      -∫ z, g z * langevinAnti Φ β f z ∂langevinMeasure Φ β := by
  obtain ⟨D₁, hD₁⟩ := exists_norm_le_of_norm_fderiv_le hf hK hfC
  obtain ⟨D₂, hD₂⟩ := exists_norm_le_of_norm_fderiv_le hg hK hgC
  have hf'K := fderiv_eq_zero_of_forall_notMem hK hfK
  have hfg (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (hz : z.1 ∈ K) :
      ‖f z • fderiv ℝ g z‖ ≤ D₁ * C₂ * (1 + ‖z.2‖) ^ (m₁ + 1 + m₂) := by
    rw [norm_smul]
    exact (mul_le_mul (hD₁ z hz) (hgC z) (norm_nonneg _)
      ((norm_nonneg _).trans (hD₁ z hz))).trans_eq (by ring)
  have hgf (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (hz : z.1 ∈ K) :
      ‖g z • fderiv ℝ f z‖ ≤ D₂ * C₁ * (1 + ‖z.2‖) ^ (m₁ + 1 + m₂) := by
    rw [norm_smul]
    exact (mul_le_mul (hD₂ z hz) (hfC z) (norm_nonneg _)
      ((norm_nonneg _).trans (hD₂ z hz))).trans_eq (by ring)
  have h₁ := integrable_mul_langevinAnti (β := β) hΦ hf hg hK (fun z hz ↦ by simp [hfK z hz]) hfg
  have h₂ := integrable_mul_langevinAnti (β := β) hΦ hg hf hK (fun z hz ↦ by simp [hf'K z hz]) hgf
  have hfd := hf.differentiable one_ne_zero
  have hgd := hg.differentiable one_ne_zero
  have h := integral_langevinAnti_eq_zero hβ hΦ (hf.mul hg) hK (fun z hz ↦ by simp [hfK z hz])
    (C := |D₁ * C₂ + D₂ * C₁|) (m := m₁ + 1 + m₂) fun z ↦ by
      rw [fderiv_fun_mul (hfd z) (hgd z)]
      by_cases hz : z.1 ∈ K
      · refine (norm_add_le_of_le (hfg z hz) (hgf z hz)).trans ?_
        rw [← add_mul]
        gcongr
        exact le_abs_self _
      · rw [hfK z hz, hf'K z hz, zero_smul, smul_zero, add_zero, norm_zero]
        positivity
  simp_rw [fun z ↦ langevinAnti_mul (Φ := Φ) (β := β) (hfd z) (hgd z)] at h
  rw [integral_add h₁ h₂] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The transport part of the Langevin generator is antisymmetric**, for `f` of class `C¹` with
compact support on phase space and `g` of class `C¹`. No condition is imposed on `g` at infinity. -/
theorem integral_mul_langevinAnti_of_hasCompactSupport (hβ : 0 ≤ β) (hΦ : ContDiff ℝ 1 Φ)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ 1 g) :
    ∫ z, f z * langevinAnti Φ β g z ∂langevinMeasure Φ β =
      -∫ z, g z * langevinAnti Φ β f z ∂langevinMeasure Φ β := by
  have h := integral_langevinAnti_eq_zero_of_hasCompactSupport (f := fun z ↦ f z * g z) hβ hΦ
    (hf.mul hg) hfc.mul_right
  simp_rw [fun z ↦ langevinAnti_mul (Φ := Φ) (β := β) (hf.differentiable one_ne_zero z)
    (hg.differentiable one_ne_zero z)] at h
  rw [integral_add] at h
  · exact eq_neg_of_add_eq_zero_left h
  · exact (hf.continuous.mul (hΦ.continuous_langevinAnti β hg)).integrable_of_hasCompactSupport
      hfc.mul_right
  · exact (hg.continuous.mul (hΦ.continuous_langevinAnti β hf)).integrable_of_hasCompactSupport
      (hfc.langevinAnti Φ β).mul_left

end PhaseSpace

end TauCeti
