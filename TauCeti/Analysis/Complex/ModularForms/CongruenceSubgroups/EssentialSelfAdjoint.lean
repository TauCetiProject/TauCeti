/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.FriedrichsLaplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.CuspCutoff
import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Hypoelliptic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Essential self-adjointness of the hyperbolic Laplacian of `Γ \ ℍ`

Let `Γ ≤ SL(2, ℤ)` have finite index, for instance a congruence subgroup, and let
`Δ₀ = Subgroup.periodizedLaplacian Γ` be the hyperbolic Laplacian `-y² (∂ₓ² + ∂ᵧ²)` on the
compactly supported smooth functions of the orbifold `Γ \ ℍ`. This file proves that `Δ₀` is
essentially self-adjoint on `L²(Γ \ ℍ, μ_Γ)`, and that its closure, its adjoint and its Friedrichs
extension `Δ = Subgroup.friedrichsLaplacian Γ` coincide. So the domain of `Δ` is the maximal one: a
class `u` in `L²(Γ \ ℍ, μ_Γ)` lies in it exactly when `-y² (∂ₓ² + ∂ᵧ²)`, applied in the sense of
distributions to the lift of `u` to `ℍ`, is the lift of a class `w` in `L²(Γ \ ℍ, μ_Γ)`, and then
`Δ u = w`. No boundary condition is imposed at the cusps.

It suffices that a square-integrable `u` with `Δ u = -λ u` in the sense of distributions, where
`λ > 0`, vanishes. The lift of `u` agrees almost everywhere with a smooth function `g` on `ℍ`,
by elliptic regularity. Then `Δ |g|² = -2 λ |g|² - 2 y² |∇ g|² ≤ -2 λ |g|²`, and pairing with
the cutoffs `χ_n = Subgroup.quotientCuspCutoff Γ n` gives
`2 λ ∫ χ_n |u|² ≤ ∫ |Δ χ_n| |u|² ≤ C / (n + 1) · ∫ |u|²`. As `n → ∞` the left side tends to
`2 λ ∫ |u|²`, so `u = 0`. The argument takes place on `ℍ`, and elliptic points of `Γ` play no
special role in it.

## Main results

* `Subgroup.deficiencySubspace_periodizedLaplacian_eq_bot`: `ker (Δ₀† + λ) = 0` for `λ > 0`.
* `Subgroup.isSelfAdjoint_closure_periodizedLaplacian`: **`Δ₀` is essentially self-adjoint.**
* `Subgroup.adjoint_periodizedLaplacian_eq_friedrichsLaplacian`,
  `Subgroup.closure_periodizedLaplacian_eq_friedrichsLaplacian`: the adjoint and the closure of
  `Δ₀` are the hyperbolic Laplacian `Δ` of `Γ \ ℍ`.
* `Subgroup.eq_friedrichsLaplacian_of_isSelfAdjoint_of_le`: `Δ` is the only self-adjoint extension
  of `Δ₀`.
* `Subgroup.mem_graph_friedrichsLaplacian_iff`, `Subgroup.mem_domain_friedrichsLaplacian_iff`:
  **the domain of `Δ` is the maximal domain.**
* `Subgroup.mem_graph_adjoint_periodizedLaplacian_of_ae_eq`,
  `Subgroup.mem_graph_friedrichsLaplacian_of_ae_eq`: if the lift of `u` is a `C²` function `g`
  and the pointwise hyperbolic Laplacian of `g` is the lift of a class `w` in `L²(Γ \ ℍ, μ_Γ)`,
  then `(u, w)` lies in the graph of `Δ₀†`, and for `Γ` of finite index in that of `Δ`.

## References

* M. Braverman, O. Milatovic, M. Shubin, *Essential self-adjointness of Schrödinger type
  operators on manifolds*, Russian Math. Surveys 57 (2002), arXiv:math/0201231, Corollary 2.10.
-/

public section

open MeasureTheory MulAction Set Filter Topology TopologicalSpace TauCeti.ModularGroup
  TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open scoped CompactlySupported ComplexConjugate Distributions InnerProductSpace LinearPMap
  MatrixGroups

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ))

/-- **The maximal hyperbolic Laplacian of `Γ \ ℍ`**: `(u, w)` belongs to the graph of the adjoint of
`Subgroup.periodizedLaplacian Γ` exactly when the lift of `w` to `ℍ` is the hyperbolic Laplacian of
the lift of `u` in the sense of distributions:
`∫_ℍ u · conj (Δ φ) dμ = ∫_ℍ w · conj φ dμ` for every test function `φ` on `ℍ`. -/
theorem mem_graph_adjoint_periodizedLaplacian_iff {u w : Lp ℂ 2 Γ.quotientVolume} :
    (u, w) ∈ (Γ.periodizedLaplacian†).graph ↔
      ∀ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
        ∫ z, u (Quotient.mk (orbitRel Γ ℍ) z) * conj (hyperbolicLaplacianTestFunction φ z) =
          ∫ z, w (Quotient.mk (orbitRel Γ ℍ) z) * conj (φ z) := by
  -- Both sides are the pairings with the periodizations of `Δ φ` and `φ`.
  have key (φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)) :
      ⟪w, Γ.periodizeLp (restrictTestFunction φ)⟫_ℂ =
          ⟪u, Γ.periodizeLp (hyperbolicLaplacianTestFunction φ)⟫_ℂ ↔
        ∫ z, u (Quotient.mk (orbitRel Γ ℍ) z) * conj (hyperbolicLaplacianTestFunction φ z) =
          ∫ z, w (Quotient.mk (orbitRel Γ ℍ) z) * conj (φ z) := by
    simp only [← restrictTestFunction_apply, ← inner_periodizeLp_left]
    rw [← inner_conj_symm w, ← inner_conj_symm u, (starRingEnd ℂ).injective.eq_iff, eq_comm]
  rw [LinearPMap.mem_graph_adjoint_iff Γ.dense_domain_periodizedLaplacian]
  refine ⟨fun h φ ↦ (key φ).1 ?_, fun h v ↦ ?_⟩
  · simpa only [periodizedLaplacian_apply] using
      h ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain φ⟩
  · obtain ⟨φ, hφ, hv⟩ := Γ.exists_periodizedLaplacian_eq v
    rw [hv, ← hφ]
    exact (key φ).2 (h φ)

/-- **Classical solutions lie in the maximal domain.** If the lift of `u ∈ L²(Γ \ ℍ, μ_Γ)` to `ℍ`
agrees almost everywhere with a function `g` of class `C²` on `ℍ`, and the lift of
`w ∈ L²(Γ \ ℍ, μ_Γ)` agrees almost everywhere with its hyperbolic Laplacian
`Δ g = -y² (∂ₓ² + ∂ᵧ²) g`, then `(u, w)` lies in the graph of the adjoint of
`Subgroup.periodizedLaplacian Γ`. -/
theorem mem_graph_adjoint_periodizedLaplacian_of_ae_eq {u w : Lp ℂ 2 Γ.quotientVolume}
    {g : ℍ → ℂ} (hg : ContDiffOn ℝ 2 (g ∘ ofComplex) upperHalfPlaneSet)
    (hu : ∀ᵐ z : ℍ, u (Quotient.mk (orbitRel Γ ℍ) z) = g z)
    (hw : ∀ᵐ z : ℍ, w (Quotient.mk (orbitRel Γ ℍ) z) = hyperbolicLaplacian g z) :
    (u, w) ∈ (Γ.periodizedLaplacian†).graph := by
  refine (mem_graph_adjoint_periodizedLaplacian_iff Γ).2 fun φ ↦ ?_
  rw [integral_congr_ae (hu.mono fun z hz ↦ by rw [hz]),
    ← integral_hyperbolicLaplacian_mul_conj_testFunction hg]
  exact integral_congr_ae (hw.mono fun z hz ↦ by simp only [hz])

/-- If `Δ g = -λ g`, then for every nonnegative test function `φ`,
`2 λ ∫ |g|² φ dμ ≤ |∫ |g|² · conj (Δ φ) dμ|`, since `Δ |g|² ≤ -2 λ |g|²`. -/
private theorem two_mul_re_integral_norm_sq_mul_le {lam : ℝ} {g : ℍ → ℂ}
    (hg : IsSmoothOnUpperHalfPlane g) (hΔ : ∀ z, hyperbolicLaplacian g z + lam * g z = 0)
    {φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ)} (hφ : ∀ z : ℍ, ∃ r : ℝ, 0 ≤ r ∧ φ z = r) :
    2 * lam * (∫ z : ℍ, ((‖g z‖ ^ 2 : ℝ) : ℂ) * conj (φ z)).re ≤
      ‖∫ z, ((‖g z‖ ^ 2 : ℝ) : ℂ) * conj (hyperbolicLaplacianTestFunction φ z)‖ := by
  have hg2 : ContDiffOn ℝ 2 (g ∘ ofComplex) upperHalfPlaneSet :=
    ((isSmoothOnUpperHalfPlane_iff g).1 hg).of_le (by simp)
  have hN : ContDiffOn ℝ 2 ((fun z ↦ ((‖g z‖ ^ 2 : ℝ) : ℂ)) ∘ ofComplex) upperHalfPlaneSet :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hg2.norm_sq ℝ)
  have hint {k : ℍ → ℂ} (hk : Continuous k) : Integrable fun z ↦ k z * conj (φ z) := by
    simpa using (restrictTestFunction φ).continuous.integrable_inner_of_hasCompactSupport_left
      (𝕜 := ℂ) hk (restrictTestFunction φ).hasCompactSupport
  have h1 := hint (continuous_of_contDiffOn_comp_ofComplex hN)
  have h2 := hint (continuous_hyperbolicLaplacian hN)
  have hpoint (z : ℍ) :
      2 * lam * (((‖g z‖ ^ 2 : ℝ) : ℂ) * conj (φ z)).re ≤
        -(hyperbolicLaplacian (fun z ↦ ((‖g z‖ ^ 2 : ℝ) : ℂ)) z * conj (φ z)).re := by
    obtain ⟨r, hr, hrz⟩ := hφ z
    have hre : (hyperbolicLaplacian g z * conj (g z)).re = -lam * ‖g z‖ ^ 2 := by
      simp [eq_neg_of_add_eq_zero_left (hΔ z), mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow]
    simp only [hyperbolicLaplacian_norm_sq (hg2.contDiffAt_coe_upperHalfPlane z), hre, hrz,
      Complex.conj_ofReal, Complex.re_mul_ofReal, Complex.ofReal_re]
    nlinarith [mul_nonneg (norm_nonneg (dirichletIntegrand g g z)) hr]
  rw [← integral_hyperbolicLaplacian_mul_conj_testFunction hN]
  refine le_trans ?_ ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  have hre1 := integral_re h1
  have hre2 := integral_re h2
  simp only [RCLike.re_to_complex] at hre1 hre2
  rw [← hre1, ← hre2, ← integral_const_mul, ← integral_neg]
  exact integral_mono (h1.re.const_mul _) h2.re.neg hpoint

section FiniteIndex

variable [Γ.FiniteIndex]

/-- Let `u` be a square-integrable function on `Γ \ ℍ`, with `Γ` of finite index, whose lift to `ℍ`
agrees almost everywhere with a smooth solution `g` of `Δ g = -λ g`. Then
`2 λ ∫ |u|² χ_n dμ_Γ ≤ C / (n + 1) · ∫ |u|² dμ_Γ` for the cutoffs `χ_n` in the cusps. -/
private theorem exists_two_mul_re_integral_mul_quotientCuspCutoff_le {lam : ℝ}
    {u : orbitRel.Quotient Γ ℍ → ℂ} (hu : Integrable (fun x ↦ ‖u x‖ ^ 2) Γ.quotientVolume)
    {g : ℍ → ℂ} (hg : IsSmoothOnUpperHalfPlane g)
    (hug : (fun z ↦ u (Quotient.mk (orbitRel Γ ℍ) z)) =ᵐ[volume] g)
    (hΔ : ∀ z, hyperbolicLaplacian g z + lam * g z = 0) :
    ∃ C : ℝ, ∀ n : ℕ,
      2 * lam * (∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) * Γ.quotientCuspCutoff n x ∂Γ.quotientVolume).re ≤
        (∫ x, ‖u x‖ ^ 2 ∂Γ.quotientVolume) * (C / ((n + 1 : ℕ) : ℝ)) := by
  have huc : Integrable (fun x ↦ ((‖u x‖ ^ 2 : ℝ) : ℂ)) Γ.quotientVolume := hu.ofReal
  -- Unfold the integral of `|u|²` against a periodization to `ℍ`.
  have hunfold (k : C_c(ℍ, ℂ)) :
      ∫ z, ((‖g z‖ ^ 2 : ℝ) : ℂ) * conj (k z) =
        ∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) * conj (Γ.periodize k x) ∂Γ.quotientVolume := by
    rw [Γ.integral_mul_conj_periodize huc.locallyIntegrable k.hasCompactSupport k.continuous]
    refine integral_congr_ae ?_
    filter_upwards [hug] with z hz
    rw [hz]
  obtain ⟨C, -, hC⟩ :=
    exists_norm_periodize_hyperbolicLaplacianTestFunction_le_of_periodize_eq_quotientCuspCutoff
  refine ⟨C, fun n ↦ ?_⟩
  obtain ⟨φ, hφ, hφ0⟩ := Γ.exists_periodize_eq_quotientCuspCutoff n
  have hle := two_mul_re_integral_norm_sq_mul_le hg hΔ hφ0
  simp only [← restrictTestFunction_apply φ] at hle
  rw [hunfold, hunfold, hφ] at hle
  simp only [conj_quotientCuspCutoff] at hle
  refine hle.trans ?_
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hu.mul_const _) (.of_forall fun x ↦ ?_)
  rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Nat.cast_add_one]
  exact mul_le_mul_of_nonneg_left (hC hφ x) (by positivity)

/-- On `Γ \ ℍ` with `Γ` of finite index, a square-integrable solution of `Δ u = -λ u` in the sense
of distributions, with `λ > 0`, vanishes almost everywhere. -/
private theorem ae_eq_zero_of_forall_integral_eq_zero {lam : ℝ} (hlam : 0 < lam)
    {u : orbitRel.Quotient Γ ℍ → ℂ} (hu : MemLp u 2 Γ.quotientVolume)
    (h : ∀ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
      ∫ z, u (Quotient.mk (orbitRel Γ ℍ) z) *
        conj (hyperbolicLaplacianTestFunction φ z + lam * φ z) = 0) :
    u =ᵐ[Γ.quotientVolume] 0 := by
  obtain ⟨g, hg, hug, hΔ⟩ := (Γ.locallyIntegrable_comp_quotientMk (hu.locallyIntegrable
      one_le_two)).exists_isSmoothOnUpperHalfPlane_ae_eq_of_hyperbolicLaplacian
    (V := fun _ ↦ lam) contDiffOn_const (isSmoothOnUpperHalfPlane_const 0) (by simpa using h)
  have hN : Integrable (fun x ↦ ‖u x‖ ^ 2) Γ.quotientVolume := hu.integrable_norm_pow two_ne_zero
  obtain ⟨C, hC⟩ := Γ.exists_two_mul_re_integral_mul_quotientCuspCutoff_le hN hg hug hΔ
  have hNc : Integrable (fun x ↦ ((‖u x‖ ^ 2 : ℝ) : ℂ)) Γ.quotientVolume := hN.ofReal
  -- Let `n → ∞`.
  have hle := le_of_tendsto_of_tendsto'
    (((Complex.continuous_re.tendsto _).comp
      (Γ.tendsto_integral_mul_quotientCuspCutoff hNc)).const_mul (2 * lam))
    (((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)).const_mul
      (∫ x, ‖u x‖ ^ 2 ∂Γ.quotientVolume)) hC
  rw [integral_complex_ofReal, Complex.ofReal_re, mul_zero] at hle
  have hzero : ∫ x, ‖u x‖ ^ 2 ∂Γ.quotientVolume = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity))
      (integral_nonneg fun x ↦ by positivity)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hN).1 hzero] with x hx
  simpa using hx

/-- The maximal hyperbolic Laplacian of `Γ \ ℍ` has no negative eigenvalues, for `Γ` of finite
index: the deficiency space `ker (Δ₀† + λ)` of `Δ₀ = Subgroup.periodizedLaplacian Γ` is zero for
`λ > 0`. -/
theorem deficiencySubspace_periodizedLaplacian_eq_bot {lam : ℝ} (hlam : 0 < lam) :
    Γ.periodizedLaplacian.deficiencySubspace ((-lam : ℝ) : ℂ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [LinearPMap.mem_deficiencySubspace_iff] at hw
  refine (Lp.eq_zero_iff_ae_eq_zero).2
    (Γ.ae_eq_zero_of_forall_integral_eq_zero hlam (Lp.memLp w) fun φ ↦ ?_)
  have h : ⟪Γ.periodizeLp
      (hyperbolicLaplacianTestFunction φ + (lam : ℂ) • restrictTestFunction φ), w⟫_ℂ = 0 := by
    have h := hw ⟨_, Γ.periodizeLp_restrictTestFunction_mem_domain φ⟩
    rw [← neg_eq_zero, ← inner_neg_right] at h
    simpa [inner_eq_zero_symm] using h
  rw [inner_periodizeLp_left] at h
  simpa using h

/-- **The maximal hyperbolic Laplacian of `Γ \ ℍ` is the Friedrichs extension**, for `Γ` of finite
index: the adjoint of the Laplacian on periodized test functions is
`Subgroup.friedrichsLaplacian Γ`. -/
theorem adjoint_periodizedLaplacian_eq_friedrichsLaplacian :
    Γ.periodizedLaplacian† = Γ.friedrichsLaplacian :=
  Γ.isSelfAdjoint_friedrichsLaplacian.adjoint_eq_of_le_of_deficiencySubspace_eq_bot_of_lt
    Γ.periodizedLaplacian_le_friedrichsLaplacian Γ.dense_domain_periodizedLaplacian (γ := 0)
    (t := -1) (fun u ↦ by
      rw [zero_mul]
      exact Γ.re_inner_friedrichsLaplacian_self_nonneg u)
    (by norm_num) (Γ.deficiencySubspace_periodizedLaplacian_eq_bot one_pos)

/-- The closure of the hyperbolic Laplacian on periodized test functions is the hyperbolic Laplacian
of `Γ \ ℍ`, for `Γ` of finite index. -/
theorem closure_periodizedLaplacian_eq_friedrichsLaplacian :
    Γ.periodizedLaplacian.closure = Γ.friedrichsLaplacian :=
  (LinearPMap.hasCore_domain_iff_closure_eq Γ.periodizedLaplacian_le_friedrichsLaplacian).1 <|
    (Γ.isSelfAdjoint_friedrichsLaplacian.hasCore_domain_iff_adjoint_eq
      Γ.periodizedLaplacian_le_friedrichsLaplacian Γ.dense_domain_periodizedLaplacian).2
        Γ.adjoint_periodizedLaplacian_eq_friedrichsLaplacian

/-- **The hyperbolic Laplacian of `Γ \ ℍ` is essentially self-adjoint** on the periodized test
functions, that is, on the compactly supported smooth functions of the orbifold, for `Γ` of finite
index. -/
theorem isSelfAdjoint_closure_periodizedLaplacian :
    IsSelfAdjoint Γ.periodizedLaplacian.closure := by
  rw [closure_periodizedLaplacian_eq_friedrichsLaplacian]
  exact Γ.isSelfAdjoint_friedrichsLaplacian

variable {Γ} in
/-- The hyperbolic Laplacian of `Γ \ ℍ` is the only self-adjoint extension of the Laplacian on
periodized test functions, for `Γ` of finite index. -/
theorem eq_friedrichsLaplacian_of_isSelfAdjoint_of_le
    {B : Lp ℂ 2 Γ.quotientVolume →ₗ.[ℂ] Lp ℂ 2 Γ.quotientVolume} (hB : IsSelfAdjoint B)
    (h : Γ.periodizedLaplacian ≤ B) : B = Γ.friedrichsLaplacian :=
  Γ.isSelfAdjoint_friedrichsLaplacian.eq_of_le_of_adjoint_eq hB h
    Γ.dense_domain_periodizedLaplacian Γ.adjoint_periodizedLaplacian_eq_friedrichsLaplacian

/-- **The hyperbolic Laplacian of `Γ \ ℍ` acts in the sense of distributions**, for `Γ` of finite
index: `u` lies in its domain with `Δ u = w` exactly when the lifts of `u` and `w` to `ℍ` satisfy
`∫_ℍ u · conj (Δ φ) dμ = ∫_ℍ w · conj φ dμ` for every test function `φ` on `ℍ`. -/
theorem mem_graph_friedrichsLaplacian_iff {u w : Lp ℂ 2 Γ.quotientVolume} :
    (u, w) ∈ Γ.friedrichsLaplacian.graph ↔
      ∀ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
        ∫ z, u (Quotient.mk (orbitRel Γ ℍ) z) * conj (hyperbolicLaplacianTestFunction φ z) =
          ∫ z, w (Quotient.mk (orbitRel Γ ℍ) z) * conj (φ z) := by
  rw [← adjoint_periodizedLaplacian_eq_friedrichsLaplacian,
    mem_graph_adjoint_periodizedLaplacian_iff]

/-- **The domain of the hyperbolic Laplacian of `Γ \ ℍ` is maximal**, for `Γ` of finite index: it
consists of the classes `u` in `L²(Γ \ ℍ, μ_Γ)` for which `-y² (∂ₓ² + ∂ᵧ²)`, applied in the sense
of distributions to the lift of `u` to `ℍ`, is the lift of a class in `L²(Γ \ ℍ, μ_Γ)`. -/
theorem mem_domain_friedrichsLaplacian_iff {u : Lp ℂ 2 Γ.quotientVolume} :
    u ∈ Γ.friedrichsLaplacian.domain ↔
      ∃ w : Lp ℂ 2 Γ.quotientVolume, ∀ φ : 𝓓(TauCeti.upperHalfPlaneOpens, ℂ),
        ∫ z, u (Quotient.mk (orbitRel Γ ℍ) z) * conj (hyperbolicLaplacianTestFunction φ z) =
          ∫ z, w (Quotient.mk (orbitRel Γ ℍ) z) * conj (φ z) := by
  simp only [← mem_graph_friedrichsLaplacian_iff, LinearPMap.mem_domain_iff]

/-- **Classical solutions.** Let `Γ` have finite index. If the lift of `u ∈ L²(Γ \ ℍ, μ_Γ)` to `ℍ`
agrees almost everywhere with a function `g` of class `C²` on `ℍ`, and the lift of
`w ∈ L²(Γ \ ℍ, μ_Γ)` agrees almost everywhere with its hyperbolic Laplacian
`Δ g = -y² (∂ₓ² + ∂ᵧ²) g`, then `u` lies in the domain of the hyperbolic Laplacian of `Γ \ ℍ` and
`Δ u = w`. -/
theorem mem_graph_friedrichsLaplacian_of_ae_eq {u w : Lp ℂ 2 Γ.quotientVolume} {g : ℍ → ℂ}
    (hg : ContDiffOn ℝ 2 (g ∘ ofComplex) upperHalfPlaneSet)
    (hu : ∀ᵐ z : ℍ, u (Quotient.mk (orbitRel Γ ℍ) z) = g z)
    (hw : ∀ᵐ z : ℍ, w (Quotient.mk (orbitRel Γ ℍ) z) = hyperbolicLaplacian g z) :
    (u, w) ∈ Γ.friedrichsLaplacian.graph := by
  rw [← adjoint_periodizedLaplacian_eq_friedrichsLaplacian]
  exact Γ.mem_graph_adjoint_periodizedLaplacian_of_ae_eq hg hu hw

end FiniteIndex

end Subgroup
